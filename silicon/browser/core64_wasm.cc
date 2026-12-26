// The browser's version of the processor `PhysProofSoC.Core64`. Yosys translates the printed Verilog into C++, and this file
// makes that code callable from JavaScript. It gives access to the memories and to every wire, and decides nothing itself.
// `scripts/core_wasm.py` builds it.
#include <cstddef>
#include <cstdint>

#include "core64_cxxrtl.h"

namespace {
constexpr uint32_t MAX_SIGNALS = 256;
constexpr uint8_t HALTED = 5, UNSUPPORTED = 7;  // the phases in which the core has stopped

cxxrtl_design::p_pp__rv64im__core core;
cxxrtl::debug_items items;
static_assert(sizeof(cxxrtl::value<64>) == 8, "core_regs would not point to an array of 64-bit numbers");
struct Signal {
  const char* name;
  const cxxrtl::debug_item* item;
} signals[MAX_SIGNALS];
uint32_t signals_found = 0;

int32_t last_sent = -1;

cxxrtl::memory<8>* const banks[8] = {&core.memory_p_bank0, &core.memory_p_bank1, &core.memory_p_bank2, &core.memory_p_bank3,
                                     &core.memory_p_bank4, &core.memory_p_bank5, &core.memory_p_bank6, &core.memory_p_bank7};

void clock(bool level) {
  core.p_clk.set<bool>(level);
  core.step();
}
bool stopped() {
  const uint8_t phase = core.p_phase__o.get<uint8_t>();
  return phase == HALTED || phase == UNSUPPORTED;
}
bool sends() { return core.p_uart__valid.get<bool>(); }

/** 64 bits of a wire, from the 32-bit word `first` on. */
uint64_t part(uint32_t i, size_t first) {
  const cxxrtl::debug_item& item = *signals[i].item;
  if (item.outline) item.outline->eval();
  uint64_t value = 0;
  if (item.width > 32 * first) value = item.curr[first];
  if (item.width > 32 * (first + 1)) value |= uint64_t(item.curr[first + 1]) << 32;
  return value;
}
}  // namespace

// Exceptions are off. The generated code would throw only for a memory address that no program can reach.
extern "C" void* __cxa_allocate_exception(size_t) { __builtin_trap(); }
extern "C" void __cxa_throw(void*, void*, void (*)(void*)) { __builtin_trap(); }

#define EXPORT(name) extern "C" __attribute__((export_name(#name)))

/** One clock cycle with `rst` high. The memories and the registers x1 to x31 keep their contents. */
EXPORT(core_reset) void core_reset() {
  clock(false);
  core.p_rst.set<bool>(true);
  clock(true);
  core.p_rst.set<bool>(false);
  clock(false);
}

/** Runs up to `n` cycles, but not past a cycle in which the core has stopped or sends a byte. Returns their number. */
EXPORT(core_clock) uint32_t core_clock(uint32_t n) {
  for (uint32_t i = 1; i <= n; i++) {
    clock(true);
    clock(false);
    if (stopped() || sends()) return i;
  }
  return n;
}

/**
 * Runs the core until it has finished an instruction or stopped. Returns the number of cycles, which is at most 68 for a core
 * that works, or 0 after 80 cycles without an end.
 */
EXPORT(core_instruction) uint32_t core_instruction() {
  last_sent = -1;
  for (uint32_t i = 1; i <= 80; i++) {
    if (sends()) last_sent = core.p_uart__byte.get<uint8_t>();
    clock(true);
    clock(false);
    if (core.p_phase__o.get<uint8_t>() == 0 || stopped()) return i;
  }
  return 0;
}
/** The byte that the core sent during the last `core_instruction`, or -1. */
EXPORT(core_sent) int32_t core_sent() { return last_sent; }

EXPORT(core_phase) uint32_t core_phase() { return core.p_phase__o.get<uint8_t>(); }
/** The byte that the core sends in this cycle, or -1. */
EXPORT(core_uart) int32_t core_uart() { return sends() ? core.p_uart__byte.get<uint8_t>() : -1; }
/** `offset` counts from the start of the RAM, 0x80000000. */
EXPORT(core_peek) uint32_t core_peek(uint32_t offset) { return (*banks[offset & 7])[offset >> 3 & 8191].get<uint8_t>(); }
EXPORT(core_poke) void core_poke(uint32_t offset, uint32_t byte) {
  (*banks[offset & 7])[offset >> 3 & 8191].set<uint8_t>(uint8_t(byte));
}
EXPORT(core_pc) uint64_t core_pc() { return core.p_pc__o.get<uint64_t>(); }
/** Address of the registers: 32 numbers of 64 bits, little-endian. */
EXPORT(core_regs) const void* core_regs() { return &core.memory_p_regs[0]; }
EXPORT(core_reg) uint64_t core_reg(uint32_t i) { return core.memory_p_regs[i & 31].get<uint64_t>(); }
EXPORT(core_set_reg) void core_set_reg(uint32_t i, uint64_t value) { core.memory_p_regs[i & 31].set<uint64_t>(value); }

/**
 * Address of the control registers, as they are now: numbers of 64 bits in the order of the list below. The last one is the
 * privilege mode. Every call writes them anew.
 */
EXPORT(core_csrs) const void* core_csrs() {
  static uint64_t values[26];
  uint64_t* next = values;
  for (const auto* csr : {&core.p_mstatus,  &core.p_mtvec,    &core.p_mepc,     &core.p_mcause,   &core.p_mtval,    &core.p_mscratch,
                          &core.p_mcycle,   &core.p_minstret, &core.p_menvcfg,  &core.p_satp,     &core.p_pmpcfg0,  &core.p_pmpaddr0,
                          &core.p_pmpaddr1, &core.p_pmpaddr2, &core.p_pmpaddr3, &core.p_pmpaddr4, &core.p_pmpaddr5, &core.p_pmpaddr6,
                          &core.p_pmpaddr7, &core.p_stvec,    &core.p_sscratch, &core.p_sepc,     &core.p_scause,   &core.p_stval,
                          &core.p_senvcfg})
    *next++ = csr->get<uint64_t>();
  *next = core.p_priv.get<uint8_t>();
  return values;
}

/** How many wires there are. Call this before the other functions about wires, which take a number below it. */
EXPORT(core_signals) uint32_t core_signals() {
  if (signals_found) return signals_found;
  core.debug_info(&items, nullptr, "");
  for (const auto& entry : items.table) {
    const cxxrtl::debug_item& item = entry.second.front();
    if (item.type == CXXRTL_MEMORY) continue;
    if (entry.second.size() != 1 || item.width > 128 || signals_found == MAX_SIGNALS) __builtin_trap();
    signals[signals_found++] = {entry.first.c_str(), &item};
  }
  return signals_found;
}
EXPORT(core_signal_name) const char* core_signal_name(uint32_t i) { return signals[i].name; }
EXPORT(core_signal_width) uint32_t core_signal_width(uint32_t i) { return uint32_t(signals[i].item->width); }
/** The lowest 64 bits of a wire. */
EXPORT(core_signal) uint64_t core_signal(uint32_t i) { return part(i, 0); }
/** The bits from 64 on, 0 if there are none. */
EXPORT(core_signal_high) uint64_t core_signal_high(uint32_t i) { return part(i, 2); }
