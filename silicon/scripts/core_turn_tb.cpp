// Fast Verilator C++ batch testbench for `PhysProofSoC.Core64Clint` (`pp_rv64im_clint_core.v`) turn-timing experiments
// aligned verbatim with Round 9 TURN pre-registration plan `020da373e7dc64d87b5b7bce4fb9ce968bccd761`
// (T1a old-kernel leak, T1b 1,000-pair Dual Metric #1 & #2, T1c M1-M4 planted mistakes, T5 steady-state/full-run overhead).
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
//   const slot_c0 <dec_u64>       (optional; >0 enables Dual Metric #2 B-slot hashing for k in {1,3,5})
//   const slot_period <dec_u64>   (optional; >0 enables Dual Metric #2 B-slot hashing)
//   const stop_tick <dec_u64>     (optional; >0 stops cleanly at exact tick == stop_tick, e.g. T_6 = c0 + 6*S)
//   rom
//   @<hex_addr> <hex_w0> [hex_w1 ...]
//   endrom
//   run <name> <max_cycles> <target_turns>
//   # ext <up> <down>             (optional; default 0 0)
//   regs <r1_hex> ... <r31_hex>   (optional; non-zero initial GPRs x1..x31 for Class 8)
//   @<hex_addr> <hex_w0> ...      (overlays on top of active ROM + optional dirty RAM)
//   endrun
//
// Output format (one line per run):
//   # turn timing 2 core64-clint
//   result <name> end=<turns|halt|limit> total_cycles=<u64> boot_tick=<u64>
//          wait_cycles=<u64> wait_post=<u64> kernel_cycles=<u64> kernel_post=<u64> user_post=<u64>
//          mti_irqs=<u64> switch_count=<u64> uart=<hex|->
//          turns=<dom:tick:pc:wait:uinsns,...|->
//          bslots=<k:mailbox_hex:t_end:uinsns:active_sha256:slot_sha256,...|->
#include <array>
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

constexpr uint64_t MAILBOX_ADDR = 0x80001040ULL;
constexpr uint64_t CTX_B_ADDR = 0x80001200ULL;
constexpr uint64_t DOMB_OWN_ADDR = 0x80004000ULL;
constexpr int CTX_B_DW_LO = 0x1200 / 8;       // 576
constexpr int CTX_B_DW_HI = 0x12FF / 8;       // 607 (256 bytes)
constexpr int DOMB_DW_LO = 0x4000 / 8;        // 2048
constexpr int DOMB_DW_HI = 0x5FFF / 8;        // 3071 (8192 bytes)

constexpr uint64_t DIRTY_VAULT_START = 0x80001000ULL;
constexpr uint32_t DIRTY_VAULT_WORDS = 0x1000U / 4U;
constexpr uint64_t DIRTY_PT_START = 0x80008000ULL;
constexpr uint32_t DIRTY_PT_WORDS = 0x6000U / 4U;
constexpr uint64_t UNUSED_SENTINEL_ADDR = 0x80006000ULL;
constexpr uint32_t UNUSED_SENTINEL_WORDS[4] = {0xDEADBEEFU, 0xCAFEBABEU, 0x13572468U, 0xA5A55A5AU};

enum Phase : int { FETCH = 0, DECODE = 1, EXEC = 2, MEM = 3, MULDIV = 4, HALTED = 5, TRAP = 6, WALK = 7, ENTRY = 8 };

// Clean-room FIPS 180-4 SHA-256 for bit-exact Dual Metric #2 streaming digests matching Python `hashlib.sha256`.
struct Sha256 {
  uint32_t h[8];
  uint8_t buf[64];
  size_t len = 0;
  uint64_t total_bits = 0;

  Sha256() { reset(); }

  void reset() {
    h[0] = 0x6a09e667U;
    h[1] = 0xbb67ae85U;
    h[2] = 0x3c6ef372U;
    h[3] = 0xa54ff53aU;
    h[4] = 0x510e527fU;
    h[5] = 0x9b05688cU;
    h[6] = 0x1f83d9abU;
    h[7] = 0x5be0cd19U;
    len = 0;
    total_bits = 0;
  }

  static inline uint32_t rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32U - n)); }

  void compress(const uint8_t block[64]) {
    static constexpr uint32_t K[64] = {
        0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
        0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
        0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
        0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
        0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
        0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
        0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
        0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U,
    };
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
      w[i] = (static_cast<uint32_t>(block[4 * i]) << 24) | (static_cast<uint32_t>(block[4 * i + 1]) << 16) |
             (static_cast<uint32_t>(block[4 * i + 2]) << 8) | static_cast<uint32_t>(block[4 * i + 3]);
    }
    for (int i = 16; i < 64; i++) {
      const uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
      const uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
      w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; i++) {
      const uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      const uint32_t ch = (e & f) ^ ((~e) & g);
      const uint32_t t1 = hh + S1 + ch + K[i] + w[i];
      const uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
      const uint32_t t2 = S0 + maj;
      hh = g;
      g = f;
      f = e;
      e = d + t1;
      d = c;
      c = b;
      b = a;
      a = t1 + t2;
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
    h[5] += f;
    h[6] += g;
    h[7] += hh;
  }

  void update(const void* data, size_t n) {
    const auto* p = static_cast<const uint8_t*>(data);
    total_bits += static_cast<uint64_t>(n) * 8ULL;
    while (n > 0) {
      const size_t take = (64 - len < n) ? (64 - len) : n;
      std::memcpy(buf + len, p, take);
      len += take;
      p += take;
      n -= take;
      if (len == 64) {
        compress(buf);
        len = 0;
      }
    }
  }

  void u8(uint8_t v) { update(&v, 1); }

  void u64le(uint64_t v) {
    uint8_t b[8];
    for (int i = 0; i < 8; i++) b[i] = static_cast<uint8_t>((v >> (8 * i)) & 0xFFU);
    update(b, 8);
  }

  std::string hexdigest() {
    uint8_t pad = 0x80;
    const uint64_t bits = total_bits;
    update(&pad, 1);
    uint8_t zero = 0;
    while (len != 56) update(&zero, 1);
    uint8_t len_be[8];
    for (int i = 0; i < 8; i++) len_be[i] = static_cast<uint8_t>((bits >> (56 - 8 * i)) & 0xFFU);
    update(len_be, 8);
    char out[65];
    for (int i = 0; i < 8; i++) std::snprintf(out + 8 * i, 9, "%08x", h[i]);
    out[64] = '\0';
    return std::string(out);
  }
};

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
  uint64_t u_insns;
};

struct BSlotTracker {
  int slot_k = 0;
  uint64_t t_start = 0;
  uint64_t t_next = 0;
  uint64_t t_end = 0;
  uint64_t u_insns = 0;
  bool started = false;
  bool in_active = false;
  bool active_done = false;
  bool finalized = false;
  std::string mailbox_hex = "-";
  std::string active_digest = "-";
  std::string slot_digest = "-";
  Sha256 active_sha;
  Sha256 slot_sha;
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
  uint64_t mscratch() const { return top->rootp->pp_rv64im_clint_core__DOT__mscratch; }

  uint64_t read_u64_dw(int row) {
    if (row < 0 || row >= DWORDS) return 0;
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= static_cast<uint64_t>(bank(i)[row]) << (8 * i);
    return v;
  }

  uint64_t read_u64(uint64_t phys_addr) {
    const uint64_t off = phys_addr - DRAM;
    if (off + 8 > DRAM_SIZE) return 0;
    return read_u64_dw(static_cast<int>(off / 8));
  }

  void hash_dram_range(Sha256& sha, int dw_lo, int dw_hi) {
    for (int row = dw_lo; row <= dw_hi; row++) {
      uint8_t bytes[8];
      for (int i = 0; i < 8; i++) bytes[i] = bank(i)[row];
      sha.update(bytes, 8);
    }
  }

  std::string mailbox_hex() {
    char out[33];
    const int r0 = static_cast<int>((MAILBOX_ADDR - DRAM) / 8);
    for (int d = 0; d < 2; d++) {
      for (int i = 0; i < 8; i++) {
        std::snprintf(out + 2 * (8 * d + i), 3, "%02x", static_cast<unsigned>(bank(i)[r0 + d]));
      }
    }
    out[32] = '\0';
    return std::string(out);
  }

  void hash_mailbox(Sha256& sha) {
    const int r0 = static_cast<int>((MAILBOX_ADDR - DRAM) / 8);
    hash_dram_range(sha, r0, r0 + 1);
  }

  void load_image(const uint8_t* image, const std::array<uint64_t, 32>& init_regs) {
    for (int row = 0; row < DWORDS; row++) {
      for (int b = 0; b < 8; b++) bank(b)[row] = image[row * 8 + b];
    }
    std::memcpy(regs(), init_regs.data(), 32 * sizeof(uint64_t));
    regs()[0] = 0;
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

void finalize_active(Core& core, BSlotTracker& tr, uint64_t end_tick) {
  if (!tr.active_done) {
    tr.t_end = end_tick;
    tr.in_active = false;
    core.hash_dram_range(tr.active_sha, DOMB_DW_LO, DOMB_DW_HI);
    tr.active_digest = tr.active_sha.hexdigest();
    tr.active_done = true;
  }
}

void finalize_slot(Core& core, BSlotTracker& tr, uint64_t cur_tick) {
  if (tr.started && !tr.finalized) {
    if (tr.in_active || !tr.active_done) finalize_active(core, tr, cur_tick);
    core.hash_dram_range(tr.slot_sha, DOMB_DW_LO, DOMB_DW_HI);
    core.hash_dram_range(tr.slot_sha, CTX_B_DW_LO, CTX_B_DW_HI);
    tr.slot_digest = tr.slot_sha.hexdigest();
    tr.finalized = true;
  }
}

void run_case(Core& core, const std::string& name, uint64_t max_cycles, uint64_t target_turns, const uint8_t* image,
              const std::array<uint64_t, 32>& init_regs, uint64_t satp_a, uint64_t satp_b, uint64_t switch_addr,
              uint64_t slot_c0, uint64_t slot_period, uint64_t stop_tick) {
  core.load_image(image, init_regs);
  core.ext.seed(name);
  core.top->rst = 1;
  core.clock();
  core.top->rst = 0;
  core.settle();

  std::vector<TurnEvent> turns;
  turns.reserve(static_cast<size_t>(target_turns > 0 ? target_turns : 16));
  std::vector<uint8_t> uart;

  const bool track_slots = (slot_c0 > 0 && slot_period > 0);
  std::array<BSlotTracker, 3> bslots;
  if (track_slots) {
    for (int i = 0; i < 3; i++) {
      const int k = 2 * i + 1;
      bslots[i].slot_k = k;
      bslots[i].t_start = slot_c0 + static_cast<uint64_t>(k) * slot_period;
      bslots[i].t_next = slot_c0 + static_cast<uint64_t>(k + 1) * slot_period;
    }
  }

  uint64_t boot_tick = 0;
  bool booted = false;
  uint64_t wait_total = 0;
  uint64_t wait_post = 0;
  uint64_t kernel_total = 0;
  uint64_t kernel_post = 0;
  uint64_t user_post = 0;
  uint64_t mti_irqs = 0;
  uint64_t last_u_satp = 0;
  bool have_u = false;
  bool saw_boundary = true;
  const char* end_reason = "limit";

  auto* r = core.top->rootp;
  for (uint64_t cyc = 0; cyc < max_cycles; cyc++) {
    const uint64_t tick = core.top->tick_o;
    const int phase = static_cast<int>(core.top->phase_o);
    const bool begins = core.top->begins_o != 0;
    const bool irq_take = core.top->irq_take_o != 0;
    const bool irq_wake = core.top->irq_wake_o != 0;
    const int priv = core.priv();

    // Finalize any B slot whose end boundary `T_{k+1}` has arrived.
    if (track_slots) {
      for (auto& tr : bslots) {
        if (tr.started && !tr.finalized && tick >= tr.t_next) finalize_slot(core, tr, tick);
      }
    }

    if (stop_tick > 0 && tick >= stop_tick) {
      end_reason = "turns";
      break;
    }

    // Permanent halt: in HALTED with mie == 0 (no interrupt can ever wake the core).
    if (phase == HALTED && !irq_wake && core.mie() == 0) {
      if (track_slots) {
        for (auto& tr : bslots) {
          if (tr.started && !tr.finalized) finalize_slot(core, tr, tick);
        }
      }
      end_reason = "halt";
      break;
    }

    // Record the start of a new turn / carried-out U-mode instructions (`begins && !irq_take && priv == 0`).
    const bool u_boundary = (priv == 0 && begins && !irq_take);
    if (u_boundary) {
      const uint64_t cur_satp = core.satp();
      if (!booted) {
        booted = true;
        boot_tick = tick;
      }
      if (!have_u || saw_boundary || cur_satp != last_u_satp) {
        const char dom = (cur_satp == satp_a) ? 'A' : ((cur_satp == satp_b) ? 'B' : '?');
        if (target_turns > 0 && turns.size() >= target_turns) {
          end_reason = "turns";
          break;
        }
        turns.push_back(TurnEvent{dom, tick, core.top->pc_o, wait_total, 1});
        last_u_satp = cur_satp;
        have_u = true;
        saw_boundary = false;
      } else if (!turns.empty()) {
        turns.back().u_insns++;
      }
    }

    // Dual Metric #2 slot start & per-cycle active/slot tracking before clock edge.
    BSlotTracker* cur_slot = nullptr;
    if (track_slots) {
      for (auto& tr : bslots) {
        if (!tr.started && tick == tr.t_start) {
          tr.started = true;
          tr.mailbox_hex = core.mailbox_hex();
          tr.active_sha.reset();
          tr.slot_sha.reset();
          core.hash_dram_range(tr.active_sha, DOMB_DW_LO, DOMB_DW_HI);
          core.hash_dram_range(tr.slot_sha, DOMB_DW_LO, DOMB_DW_HI);
          core.hash_dram_range(tr.slot_sha, CTX_B_DW_LO, CTX_B_DW_HI);
          if (u_boundary && core.satp() == satp_b) {
            tr.in_active = true;
          } else {
            finalize_active(core, tr, tick);
          }
        }
        if (tr.started && !tr.finalized && tick >= tr.t_start && tick < tr.t_next) {
          cur_slot = &tr;
        }
      }
    }

    if (cur_slot != nullptr) {
      if (cur_slot->in_active) {
        const bool relinq_mti = (priv == 0 && begins && irq_take && core.top->irq_code_o == 7);
        const bool relinq_exit = (priv == 0 && phase == TRAP && core.top->cause_o == 8 && core.regs()[17] == 5);
        const bool relinq_fault = (priv == 0 && phase == TRAP && core.top->cause_o != 8);
        if (relinq_mti || relinq_exit || relinq_fault) {
          finalize_active(core, *cur_slot, tick);
        } else {
          if (u_boundary && core.satp() == satp_b) cur_slot->u_insns++;
          cur_slot->active_sha.u64le(tick - cur_slot->t_start);
          cur_slot->active_sha.u8(u_boundary ? 1 : 0);
          cur_slot->active_sha.u8(static_cast<uint8_t>(priv));
          cur_slot->active_sha.u8(static_cast<uint8_t>(phase));
          cur_slot->active_sha.u64le(core.top->pc_o);
          for (int ri = 1; ri < 32; ri++) cur_slot->active_sha.u64le(core.regs()[ri]);
          cur_slot->active_sha.u64le(core.mscratch());
          core.hash_mailbox(cur_slot->active_sha);
          cur_slot->active_sha.u8(core.top->uart_valid ? 1 : 0);
          cur_slot->active_sha.u8(core.top->uart_valid ? static_cast<uint8_t>(core.top->uart_byte) : 0);
        }
      }
      if (core.top->uart_valid) {
        cur_slot->slot_sha.u8('U');
        cur_slot->slot_sha.u64le(tick - cur_slot->t_start);
        cur_slot->slot_sha.u8(static_cast<uint8_t>(core.top->uart_byte));
      }
    }

    bool store_b = false;
    bool store_c = false;
    int first_dw = 0;
    int second_dw = 0;
    if (cur_slot != nullptr && r->pp_rv64im_clint_core__DOT__store) {
      first_dw = static_cast<int>((r->pp_rv64im_clint_core__DOT__addr - DRAM) / 8);
      second_dw = static_cast<int>((r->pp_rv64im_clint_core__DOT__last - DRAM) / 8);
      store_b = (first_dw >= DOMB_DW_LO && first_dw <= DOMB_DW_HI) || (second_dw >= DOMB_DW_LO && second_dw <= DOMB_DW_HI);
      store_c = (first_dw >= CTX_B_DW_LO && first_dw <= CTX_B_DW_HI) || (second_dw >= CTX_B_DW_LO && second_dw <= CTX_B_DW_HI);
    }

    // T5 cycle partitioning (boot vs steady-state post-boot).
    if (phase == HALTED) {
      wait_total++;
      if (booted) wait_post++;
      saw_boundary = true;
    } else if (priv == 3) {
      kernel_total++;
      if (booted) kernel_post++;
    } else if (booted) {
      user_post++;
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

    if (cur_slot != nullptr && (store_b || store_c)) {
      const uint64_t v0 = core.read_u64_dw(first_dw);
      const uint64_t v1 = core.read_u64_dw(second_dw);
      if (store_b) {
        if (cur_slot->in_active) {
          cur_slot->active_sha.u8('B');
          cur_slot->active_sha.u64le(tick - cur_slot->t_start);
          cur_slot->active_sha.u64le(static_cast<uint64_t>(first_dw));
          cur_slot->active_sha.u64le(static_cast<uint64_t>(second_dw));
          cur_slot->active_sha.u64le(v0);
          cur_slot->active_sha.u64le(v1);
        }
        cur_slot->slot_sha.u8('B');
        cur_slot->slot_sha.u64le(tick - cur_slot->t_start);
        cur_slot->slot_sha.u64le(static_cast<uint64_t>(first_dw));
        cur_slot->slot_sha.u64le(static_cast<uint64_t>(second_dw));
        cur_slot->slot_sha.u64le(v0);
        cur_slot->slot_sha.u64le(v1);
      }
      if (store_c) {
        cur_slot->slot_sha.u8('C');
        cur_slot->slot_sha.u64le(tick - cur_slot->t_start);
        cur_slot->slot_sha.u64le(static_cast<uint64_t>(first_dw));
        cur_slot->slot_sha.u64le(static_cast<uint64_t>(second_dw));
        cur_slot->slot_sha.u64le(v0);
        cur_slot->slot_sha.u64le(v1);
      }
    }
  }

  const uint64_t total_cycles = core.top->tick_o;
  if (track_slots) {
    for (auto& tr : bslots) {
      if (tr.started && !tr.finalized) finalize_slot(core, tr, total_cycles);
    }
  }
  const uint64_t switch_count = core.read_u64(switch_addr);

  std::printf(
      "result %s end=%s total_cycles=%llu boot_tick=%llu wait_cycles=%llu wait_post=%llu "
      "kernel_cycles=%llu kernel_post=%llu user_post=%llu mti_irqs=%llu switch_count=%llu uart=",
      name.c_str(), end_reason, static_cast<unsigned long long>(total_cycles), static_cast<unsigned long long>(boot_tick),
      static_cast<unsigned long long>(wait_total), static_cast<unsigned long long>(wait_post),
      static_cast<unsigned long long>(kernel_total), static_cast<unsigned long long>(kernel_post),
      static_cast<unsigned long long>(user_post), static_cast<unsigned long long>(mti_irqs),
      static_cast<unsigned long long>(switch_count));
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
      std::printf("%c:%llu:%llx:%llu:%llu", turns[i].dom, static_cast<unsigned long long>(turns[i].tick),
                  static_cast<unsigned long long>(turns[i].pc), static_cast<unsigned long long>(turns[i].wait_before),
                  static_cast<unsigned long long>(turns[i].u_insns));
    }
  }
  std::fputs(" bslots=", stdout);
  if (!track_slots) {
    std::putchar('-');
  } else {
    for (size_t i = 0; i < bslots.size(); i++) {
      if (i > 0) std::putchar(',');
      const auto& tr = bslots[i];
      std::printf("%d:%s:%llu:%llu:%s:%s", tr.slot_k, tr.mailbox_hex.c_str(), static_cast<unsigned long long>(tr.t_end),
                  static_cast<unsigned long long>(tr.u_insns), tr.active_digest.c_str(), tr.slot_digest.c_str());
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

  std::puts("# turn timing 2 core64-clint");
  Core core;
  auto rom_words = std::vector<std::pair<uint64_t, uint32_t>>{};
  auto image = std::make_unique<uint8_t[]>(DRAM_SIZE);
  std::array<uint64_t, 32> init_regs{};

  uint64_t satp_a = DEFAULT_SATP_A;
  uint64_t satp_b = DEFAULT_SATP_B;
  uint64_t switch_addr = DEFAULT_SWITCH_ADDR;
  uint64_t slot_c0 = 0;
  uint64_t slot_period = 0;
  uint64_t stop_tick = 0;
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
        } else if (key == "slot_c0") {
          slot_c0 = std::stoull(val, nullptr, 0);
        } else if (key == "slot_period") {
          slot_period = std::stoull(val, nullptr, 0);
        } else if (key == "stop_tick") {
          stop_tick = std::stoull(val, nullptr, 0);
        }
      } else if (first == "rom") {
        rom_words.clear();
        mode = IN_ROM;
      } else if (first == "run") {
        if (!(words >> run_name >> run_max_cycles >> run_target_turns)) return 2;
        core.ext.up = 0;
        core.ext.down = 0;
        init_regs.fill(0);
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
        run_case(core, run_name, run_max_cycles, run_target_turns, image.get(), init_regs, satp_a, satp_b, switch_addr,
                 slot_c0, slot_period, stop_tick);
        mode = TOP;
      } else if (first == "regs") {
        for (int i = 1; i < 32; i++) {
          std::string tok;
          if (!(words >> tok)) {
            std::fprintf(stderr, "error: expected 31 hex64 values after regs in run '%s'\n", run_name.c_str());
            return 2;
          }
          init_regs[i] = std::stoull(tok, nullptr, 16);
        }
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
