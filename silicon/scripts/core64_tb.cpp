// Runs programs on the Verilog of `PhysProofSoC.Core64` with Verilator and prints one line per instruction, in the format of
// `scripts/lockstep/README.md`. `core_lockstep.py` builds and uses it.
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <string>

#include "Vpp_rv64im_core.h"
#include "Vpp_rv64im_core___024root.h"

namespace {
constexpr uint64_t DRAM = 0x80000000;
constexpr int DWORDS = 8192;
enum Phase { FETCH, DECODE, EXEC, MEM, MULDIV, HALTED, TRAP, WALK, ENTRY };
constexpr int MAX_CYCLES = 68;  // of one instruction without address translation; between 4 and this there is nothing
constexpr int MAX_WALK = 7;     // of the translation of one address

constexpr const char* CSRS[] = {"mstatus",  "mtvec",    "mepc",     "mcause",   "mtval",    "satp",     "pmpcfg0", "pmpaddr0",
                                "pmpaddr1", "pmpaddr2", "pmpaddr3", "pmpaddr4", "pmpaddr5", "pmpaddr6", "pmpaddr7", "stvec",
                                "sscratch", "sepc",     "scause",   "stval",    "mscratch", "menvcfg",  "senvcfg"};
constexpr int CSR_COUNT = sizeof CSRS / sizeof *CSRS;

struct Core {
  std::unique_ptr<Vpp_rv64im_core> top = std::make_unique<Vpp_rv64im_core>();
  uint64_t cycles = 0;

  uint8_t* bank(int i) {
    auto* r = top->rootp;
    uint8_t* banks[] = {&r->pp_rv64im_core__DOT__bank0[0], &r->pp_rv64im_core__DOT__bank1[0], &r->pp_rv64im_core__DOT__bank2[0],
                        &r->pp_rv64im_core__DOT__bank3[0], &r->pp_rv64im_core__DOT__bank4[0], &r->pp_rv64im_core__DOT__bank5[0],
                        &r->pp_rv64im_core__DOT__bank6[0], &r->pp_rv64im_core__DOT__bank7[0]};
    return banks[i];
  }
  uint64_t* regs() { return &top->rootp->pp_rv64im_core__DOT__regs[0]; }
  uint64_t* csr(int i) {
    auto* r = top->rootp;
#define CSR(name) &r->pp_rv64im_core__DOT__##name
    uint64_t* csrs[CSR_COUNT] = {CSR(mstatus),  CSR(mtvec),    CSR(mepc),     CSR(mcause),   CSR(mtval),    CSR(satp),
                                 CSR(pmpcfg0),  CSR(pmpaddr0), CSR(pmpaddr1), CSR(pmpaddr2), CSR(pmpaddr3), CSR(pmpaddr4),
                                 CSR(pmpaddr5), CSR(pmpaddr6), CSR(pmpaddr7), CSR(stvec),    CSR(sscratch), CSR(sepc),
                                 CSR(scause),   CSR(stval),    CSR(mscratch), CSR(menvcfg),  CSR(senvcfg)};
#undef CSR
    return csrs[i];
  }
  int priv() { return top->rootp->pp_rv64im_core__DOT__priv; }
  uint64_t dword(int row) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= uint64_t(bank(i)[row]) << 8 * i;
    return v;
  }
  void clock() {
    top->clk = 0;
    top->eval();
    top->clk = 1;
    top->eval();
    cycles++;
  }
  /** Makes the outputs of the present cycle valid. */
  void settle() {
    top->clk = 0;
    top->eval();
  }
};

void run(Core& core, const std::string& name, long steps, const uint8_t* image) {
  for (int i = 0; i < DWORDS * 8; i++) core.bank(i % 8)[i / 8] = image[i];
  std::memset(core.regs(), 0, 32 * 8);
  core.top->rst = 1;
  core.clock();
  core.top->rst = 0;
  core.settle();
  std::printf("program %s\n", name.c_str());
  const char* result = "limit";
  const uint64_t start = core.cycles;
  auto* r = core.top->rootp;
  for (long n = 0; n < steps; n++) {
    const uint64_t pc = core.top->pc_o;
    const int priv = core.priv();
    uint64_t before[32], csrs[CSR_COUNT];
    std::memcpy(before, core.regs(), sizeof before);
    for (int i = 0; i < CSR_COUNT; i++) csrs[i] = *core.csr(i);
    std::string changes;
    char text[64];
    int first = 0, second = 0;
    uint64_t old[2];
    bool stored = false, fetched = false, trapped = false;
    uint32_t word = 0;
    int cycle = 0, walk = 0;
    do {
      if (core.top->phase_o == WALK || core.top->phase_o == ENTRY || r->pp_rv64im_core__DOT__start_walk) walk++;
      if (core.top->phase_o == EXEC) {
        fetched = true;
        word = r->pp_rv64im_core__DOT__ir;
      }
      if (core.top->phase_o == TRAP) {
        trapped = true;
        std::snprintf(text, sizeof text, " trap=%d:%llx", core.top->cause_o, (unsigned long long)core.top->tval_o);
        changes += text;
      }
      if (core.top->uart_valid) {
        std::snprintf(text, sizeof text, " uart=%x", core.top->uart_byte);
        changes += text;
      }
      if (r->pp_rv64im_core__DOT__store) {
        stored = true;
        first = (r->pp_rv64im_core__DOT__addr - DRAM) / 8;
        second = (r->pp_rv64im_core__DOT__last - DRAM) / 8;
        old[0] = core.dword(first);
        old[1] = core.dword(second);
      }
      core.clock();
      core.settle();
      if (++cycle > MAX_CYCLES + MAX_WALK) {
        std::printf("end stuck\n");
        return;
      }
    } while (!core.top->begins_o && core.top->phase_o != HALTED);
    const int phase = core.top->phase_o;
    // An exception during a translation comes in place of the access.
    const int rest = cycle - walk, usual = !fetched ? 2 : trapped ? 4 : 3;
    if (walk > 2 * MAX_WALK || (rest != usual && !(trapped && walk && rest == usual - 1) && (trapped || (rest != 4 && rest != MAX_CYCLES)))) {
      std::printf("end stuck\n");
      return;
    }
    if (fetched) {
      std::printf("%llx %08x %d", (unsigned long long)pc, word, priv);
    } else {
      std::printf("%llx - %d", (unsigned long long)pc, priv);
    }
    if (core.top->pc_o != pc + 4) std::printf(" pc=%llx", (unsigned long long)core.top->pc_o);
    for (int i = 0; i < 32; i++)
      if (core.regs()[i] != before[i]) std::printf(" x%d=%llx", i, (unsigned long long)core.regs()[i]);
    if (stored) {
      if (core.dword(first) != old[0]) std::printf(" [%llx]=%llx", DRAM + 8ull * first, (unsigned long long)core.dword(first));
      if (second != first && core.dword(second) != old[1])
        std::printf(" [%llx]=%llx", DRAM + 8ull * second, (unsigned long long)core.dword(second));
    }
    if (core.priv() != priv) std::printf(" priv=%d", core.priv());
    for (int i = 0; i < CSR_COUNT; i++)
      if (*core.csr(i) != csrs[i]) std::printf(" %s=%llx", CSRS[i], (unsigned long long)*core.csr(i));
    std::printf("%s\n", changes.c_str());
    if (phase == HALTED) {
      result = "halt";
      // A stopped processor must stay as it is.
      const uint64_t at = core.top->pc_o;
      for (int i = 0; i < 3; i++) core.clock();
      core.settle();
      if (core.top->phase_o != phase || core.top->pc_o != at) result = "not-stopped";
      break;
    }
  }
  std::printf("end %s cycles=%llu\n", result, (unsigned long long)(core.cycles - start));
}
}  // namespace

int main(int argc, char** argv) {
  if (argc != 2) return 2;
  std::ifstream file(argv[1]);
  if (!file) return 2;
  std::puts("# lockstep trace 1 core64");
  Core core;
  auto image = std::make_unique<uint8_t[]>(DWORDS * 8);
  std::string line, name;
  long steps = 0;
  while (std::getline(file, line)) {
    std::istringstream words(line);
    std::string first;
    if (!(words >> first) || first[0] == '#') continue;
    if (first == "program") {
      if (!name.empty()) run(core, name, steps, image.get());
      words >> name >> steps;
      std::memset(image.get(), 0, DWORDS * 8);
      continue;
    }
    uint64_t address = std::stoull(first.substr(1), nullptr, 16) - DRAM;
    for (std::string word; words >> word; address += 4) {
      if (address + 4 > DWORDS * 8) return 2;
      const uint32_t w = std::stoul(word, nullptr, 16);
      std::memcpy(image.get() + address, &w, 4);
    }
  }
  if (!name.empty()) run(core, name, steps, image.get());
  return 0;
}
