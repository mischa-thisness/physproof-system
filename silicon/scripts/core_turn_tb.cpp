// Fast Verilator C++ batch testbench for `PhysProofSoC.Core64Clint` (`pp_rv64im_clint_core.v`) turn-timing experiments
// (Round 9 TURN: T1a old-kernel leak, T1b 1,000-pair fixed-turn check, T1c planted mistakes, T5 wait-cycle share).
//
// Modeled directly on `silicon/scripts/core_clint_tb.cpp` and compiled with the same Verilator flags:
//   verilator --cc --exe --build -O3 --public-flat-rw -Wno-fatal -Wno-lint \
//     --top-module pp_rv64im_clint_core -Mdir <dir> -o core_turn \
//     silicon/rtl/pp_rv64im_clint_core.v silicon/scripts/core_turn_tb.cpp
//
// Batch input format (read from argv[1]):
//   const satp_a <hex64>
//   const satp_b <hex64>
//   const switch_count_addr <hex64>
//   const dirty <0|1>
//   rom
//   @<hex_addr> <hex_w0> [hex_w1 ...]
//   endrom
//   run <name> <max_cycles> <target_turns>
//   # ext <up> <down>          (optional; default 0 0)
//   @<hex_addr> <hex_w0> ...   (overlays on top of active ROM + optional dirty RAM)
//   endrun
//
// Output format (one line per run):
//   # turn timing 1 core64-clint
//   result <name> end=<turns|halt|limit> total_cycles=<u64> boot_tick=<u64> wait_cycles=<u64> mti_irqs=<u64> switch_count=<u64> uart=<hex|-> turns=<dom:tick:pc:wait,...|->
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <memory>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "Vpp_rv64im_clint_core.h"
#include "Vpp_rv64im_clint_core___024root.h"

namespace {
constexpr uint64_t DRAM = 0x80000000ULL;
constexpr uint64_t DRAM_SIZE = 0x10000ULL;
constexpr int DWORDS = 8192;
constexpr uint64_t DEFAULT_SATP_A = 0x8000100000080008ULL;
constexpr uint64_t DEFAULT_SATP_B = 0x800020000008000BULL;
constexpr uint64_t DEFAULT_SWITCH_ADDR = 0x80001098ULL;

constexpr uint64_t DIRTY_VAULT_START = 0x80001000ULL;
constexpr uint32_t DIRTY_VAULT_WORDS = 0x1000U / 4U;
constexpr uint64_t DIRTY_PT_START = 0x80008000ULL;
constexpr uint32_t DIRTY_PT_WORDS = 0x6000U / 4U;
constexpr uint64_t UNUSED_SENTINEL_ADDR = 0x80006000ULL;
constexpr uint32_t UNUSED_SENTINEL_WORDS[4] = {0xDEADBEEFU, 0xCAFEBABEU, 0x13572468U, 0xA5A55A5AU};

enum Phase : int { FETCH = 0, DECODE = 1, EXEC = 2, MEM = 3, MULDIV = 4, HALTED = 5, TRAP = 6, WALK = 7, ENTRY = 8 };

struct ExtLine {
  int up = 0;
  int down = 0;
  uint64_t state = 1;
  int now = 0;
  void seed(const std::string& name) {
    now = 0;
    state = 14695981039346656037ULL;
    for (unsigned char c : name) state = (state ^ c) * 1099511628211ULL;
  }
  int next() {
    if (up == 0 && down == 0) return 0;
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    const int dice = static_cast<int>((state * 0x2545F4914F6CDD1DULL) >> 54);
    if (now ? dice < down : dice < up) now ^= 1;
    return now;
  }
};

struct TurnEvent {
  char dom;
  uint64_t tick;
  uint64_t pc;
  uint64_t wait_before;
};

struct Core {
  std::unique_ptr<Vpp_rv64im_clint_core> top = std::make_unique<Vpp_rv64im_clint_core>();
  ExtLine ext;

  uint8_t* bank(int i) {
    auto* r = top->rootp;
    uint8_t* banks[8] = {
        &r->pp_rv64im_clint_core__DOT__bank0[0], &r->pp_rv64im_clint_core__DOT__bank1[0],
        &r->pp_rv64im_clint_core__DOT__bank2[0], &r->pp_rv64im_clint_core__DOT__bank3[0],
        &r->pp_rv64im_clint_core__DOT__bank4[0], &r->pp_rv64im_clint_core__DOT__bank5[0],
        &r->pp_rv64im_clint_core__DOT__bank6[0], &r->pp_rv64im_clint_core__DOT__bank7[0],
    };
    return banks[i];
  }
  uint64_t* regs() { return &top->rootp->pp_rv64im_clint_core__DOT__regs[0]; }
  int priv() const { return static_cast<int>(top->rootp->pp_rv64im_clint_core__DOT__priv); }
  uint64_t satp() const { return top->rootp->pp_rv64im_clint_core__DOT__satp; }
  uint64_t mie() const { return top->rootp->pp_rv64im_clint_core__DOT__mie; }

  uint64_t read_u64(uint64_t phys_addr) {
    const uint64_t off = phys_addr - DRAM;
    if (off + 8 > DRAM_SIZE) return 0;
    const int row = static_cast<int>(off / 8);
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= static_cast<uint64_t>(bank(i)[row]) << (8 * i);
    return v;
  }

  void load_image(const uint8_t* image) {
    for (int row = 0; row < DWORDS; row++) {
      for (int b = 0; b < 8; b++) bank(b)[row] = image[row * 8 + b];
    }
    std::memset(regs(), 0, 32 * sizeof(uint64_t));
  }

  void clock() {
    top->clk = 0;
    top->irq_ext = ext.next();
    top->eval();
    top->clk = 1;
    top->eval();
  }

  void settle() {
    top->clk = 0;
    top->eval();
  }
};

uint32_t dirty_word(uint64_t addr) {
  const uint32_t a32 = static_cast<uint32_t>(addr);
  const uint32_t x = static_cast<uint32_t>((a32 ^ 0x5A5AA5A5U) * 0x45D9F3BU);
  return x != 0 ? x : 0xA5A55A5AU;
}

void write_word(uint8_t* image, uint64_t addr, uint32_t word) {
  if (addr < DRAM || addr + 4 > DRAM + DRAM_SIZE) return;
  const uint64_t off = addr - DRAM;
  std::memcpy(image + off, &word, 4);
}

void init_base_image(uint8_t* image, bool dirty) {
  std::memset(image, 0, DRAM_SIZE);
  if (!dirty) return;
  for (uint32_t i = 0; i < DIRTY_VAULT_WORDS; i++) {
    const uint64_t a = DIRTY_VAULT_START + 4ULL * i;
    write_word(image, a, dirty_word(a));
  }
  for (uint32_t i = 0; i < DIRTY_PT_WORDS; i++) {
    const uint64_t a = DIRTY_PT_START + 4ULL * i;
    write_word(image, a, dirty_word(a));
  }
  for (uint32_t i = 0; i < 4; i++) {
    write_word(image, UNUSED_SENTINEL_ADDR + 4ULL * i, UNUSED_SENTINEL_WORDS[i]);
  }
}

void run_case(Core& core, const std::string& name, uint64_t max_cycles, uint64_t target_turns, const uint8_t* image,
              uint64_t satp_a, uint64_t satp_b, uint64_t switch_addr) {
  core.load_image(image);
  core.ext.seed(name);
  core.top->rst = 1;
  core.clock();
  core.top->rst = 0;
  core.settle();

  std::vector<TurnEvent> turns;
  turns.reserve(static_cast<size_t>(target_turns > 0 ? target_turns : 16));
  std::vector<uint8_t> uart;

  uint64_t boot_tick = 0;
  bool booted = false;
  uint64_t wait_cycles = 0;
  uint64_t mti_irqs = 0;
  uint64_t last_u_satp = 0;
  bool have_u = false;
  bool saw_boundary = true;
  const char* end_reason = "limit";

  for (uint64_t cyc = 0; cyc < max_cycles; cyc++) {
    const int phase = static_cast<int>(core.top->phase_o);
    const bool begins = core.top->begins_o != 0;
    const bool irq_take = core.top->irq_take_o != 0;
    const bool irq_wake = core.top->irq_wake_o != 0;
    const int priv = core.priv();

    // Permanent halt: in HALTED with mie == 0 (no interrupt can ever wake the core).
    if (phase == HALTED && !irq_wake && core.mie() == 0) {
      end_reason = "halt";
      break;
    }

    // Record the start of a new turn at the first carried-out U-mode instruction (`begins && !irq_take && priv == 0`).
    if (priv == 0 && begins && !irq_take) {
      const uint64_t cur_satp = core.satp();
      if (!booted) {
        booted = true;
        boot_tick = core.top->tick_o;
      }
      if (!have_u || saw_boundary || cur_satp != last_u_satp) {
        const char dom = (cur_satp == satp_a) ? 'A' : ((cur_satp == satp_b) ? 'B' : '?');
        turns.push_back(TurnEvent{dom, core.top->tick_o, core.top->pc_o, wait_cycles});
        last_u_satp = cur_satp;
        have_u = true;
        saw_boundary = false;
        if (target_turns > 0 && turns.size() >= target_turns) {
          end_reason = "turns";
          break;
        }
      }
    }

    if (phase == HALTED) {
      wait_cycles++;
      saw_boundary = true;
    }
    if (irq_take && core.top->irq_code_o == 7) {
      mti_irqs++;
      saw_boundary = true;
    }
    if (core.top->uart_valid) {
      uart.push_back(static_cast<uint8_t>(core.top->uart_byte));
    }

    core.clock();
    core.settle();
  }

  const uint64_t total_cycles = core.top->tick_o;
  const uint64_t switch_count = core.read_u64(switch_addr);

  std::printf("result %s end=%s total_cycles=%llu boot_tick=%llu wait_cycles=%llu mti_irqs=%llu switch_count=%llu uart=",
              name.c_str(), end_reason, static_cast<unsigned long long>(total_cycles),
              static_cast<unsigned long long>(boot_tick), static_cast<unsigned long long>(wait_cycles),
              static_cast<unsigned long long>(mti_irqs), static_cast<unsigned long long>(switch_count));
  if (uart.empty()) {
    std::putchar('-');
  } else {
    for (uint8_t b : uart) std::printf("%02x", static_cast<unsigned>(b));
  }
  std::fputs(" turns=", stdout);
  if (turns.empty()) {
    std::putchar('-');
  } else {
    for (size_t i = 0; i < turns.size(); i++) {
      if (i > 0) std::putchar(',');
      std::printf("%c:%llu:%llx:%llu", turns[i].dom, static_cast<unsigned long long>(turns[i].tick),
                  static_cast<unsigned long long>(turns[i].pc), static_cast<unsigned long long>(turns[i].wait_before));
    }
  }
  std::putchar('\n');
}

bool parse_at_line(std::istringstream& words, const std::string& first, uint8_t* image) {
  if (first.size() < 2 || first[0] != '@') return false;
  uint64_t addr = std::stoull(first.substr(1), nullptr, 16);
  for (std::string tok; words >> tok; addr += 4) {
    if (addr < DRAM || addr + 4 > DRAM + DRAM_SIZE) return false;
    const uint32_t w = static_cast<uint32_t>(std::stoul(tok, nullptr, 16));
    write_word(image, addr, w);
  }
  return true;
}
}  // namespace

int main(int argc, char** argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: %s <batch_file>\n", argv[0]);
    return 2;
  }
  std::ifstream file(argv[1]);
  if (!file) {
    std::fprintf(stderr, "error: cannot open %s\n", argv[1]);
    return 2;
  }

  std::puts("# turn timing 1 core64-clint");
  Core core;
  auto rom_words = std::vector<std::pair<uint64_t, uint32_t>>{};
  auto image = std::make_unique<uint8_t[]>(DRAM_SIZE);

  uint64_t satp_a = DEFAULT_SATP_A;
  uint64_t satp_b = DEFAULT_SATP_B;
  uint64_t switch_addr = DEFAULT_SWITCH_ADDR;
  bool dirty = true;

  enum Mode { TOP, IN_ROM, IN_RUN };
  Mode mode = TOP;
  std::string run_name;
  uint64_t run_max_cycles = 0;
  uint64_t run_target_turns = 0;

  std::string line;
  while (std::getline(file, line)) {
    std::istringstream words(line);
    std::string first;
    if (!(words >> first)) continue;
    if (first[0] == '#') {
      if (mode == IN_RUN) {
        std::string tag;
        if (words >> tag && tag == "ext") words >> core.ext.up >> core.ext.down;
      }
      continue;
    }
    if (mode == TOP) {
      if (first == "const") {
        std::string key, val;
        if (!(words >> key >> val)) return 2;
        if (key == "satp_a") {
          satp_a = std::stoull(val, nullptr, 16);
        } else if (key == "satp_b") {
          satp_b = std::stoull(val, nullptr, 16);
        } else if (key == "switch_count_addr") {
          switch_addr = std::stoull(val, nullptr, 16);
        } else if (key == "dirty") {
          dirty = (std::stoi(val) != 0);
        }
      } else if (first == "rom") {
        rom_words.clear();
        mode = IN_ROM;
      } else if (first == "run") {
        if (!(words >> run_name >> run_max_cycles >> run_target_turns)) return 2;
        core.ext.up = 0;
        core.ext.down = 0;
        init_base_image(image.get(), dirty);
        for (const auto& kv : rom_words) write_word(image.get(), kv.first, kv.second);
        mode = IN_RUN;
      } else {
        std::fprintf(stderr, "error: unexpected token '%s' at top level\n", first.c_str());
        return 2;
      }
    } else if (mode == IN_ROM) {
      if (first == "endrom") {
        mode = TOP;
      } else if (first[0] == '@') {
        uint64_t addr = std::stoull(first.substr(1), nullptr, 16);
        for (std::string tok; words >> tok; addr += 4) {
          if (addr < DRAM || addr + 4 > DRAM + DRAM_SIZE) return 2;
          rom_words.emplace_back(addr, static_cast<uint32_t>(std::stoul(tok, nullptr, 16)));
        }
      } else {
        std::fprintf(stderr, "error: unexpected token '%s' in rom block\n", first.c_str());
        return 2;
      }
    } else if (mode == IN_RUN) {
      if (first == "endrun") {
        run_case(core, run_name, run_max_cycles, run_target_turns, image.get(), satp_a, satp_b, switch_addr);
        mode = TOP;
      } else if (first[0] == '@') {
        if (!parse_at_line(words, first, image.get())) {
          std::fprintf(stderr, "error: bad @addr line in run '%s'\n", run_name.c_str());
          return 2;
        }
      } else {
        std::fprintf(stderr, "error: unexpected token '%s' in run '%s'\n", first.c_str(), run_name.c_str());
        return 2;
      }
    }
  }
  if (mode != TOP) {
    std::fprintf(stderr, "error: unterminated block at EOF\n");
    return 2;
  }
  return 0;
}
