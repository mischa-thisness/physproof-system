import PhysProofISA.Stage3Clint
import PhysProofISA.Stage3Spec
import PhysProofOS.Stage3Sv39Ipc
import PhysProofOS.IsolationDefs
import PhysProofOS.IsolationMmu
import PhysProofOS.PreemptStrictRom

/-!
# PhysProofOS.RoundRobinRom — reset-clean, strict-MAC, multi-switch preemptive round-robin Stage-3 kernel ROM

`bootStage3RoundRobinRom` upgrades the Stage-3 M-mode kernel to a true preemptive round-robin
scheduler (`A ↔ B ↔ A ↔ B ...`) with full 31-GPR + `mepc` context save/restore, strict `< 2^61 - 1`
write-once Wegman–Carter MAC IPC, fault/exit containment, and reset-clean initialization (zero
unused-RAM assumption and zero initial-GPR assumption):

1. **Reset-clean boot (`RR_BOOT_STEPS = 9546`):** explicitly zeroes all 3,072 Sv39 PTEs across the
   6 page-table pages (`0x8000_8000..0x8000_DFFF`), writes the 9 Stage-3 PTEs, initializes the Vault
   canary (`0xA5`), keys (`K1`, `K2`), sentinel mailbox `(0, SENTINEL_TAG)`, kernel-only PMP-protected
   scheduler metadata (`CUR_DOM = 0`, `EXITED_A = 0`, `EXITED_B = 0`, `SWITCH_COUNT = 0`), and both
   32-doubleword context slots (`CTX_A` at `0x8000_1100` with `mepc = 0x2000`, `CTX_B` at
   `0x8000_1200` with `mepc = 0x4000`, all `x1..x31 = 0`), locks `STAGE3_PMPCFG0`, arms CLINT
   `mtimecmp := mtime + 8192` with `mie = 0x80`, and enters Domain A via `mret`.
2. **Full context save/restore on every trap (`mscratch`-safe, zero register leak):** on entry to
   `RR_TRAP_HANDLER_PC = 0x8000_0198`, atomically saves user `t6` into `mscratch`, saves all 31 user
   GPRs `x1..x31` and `mepc` verbatim into `CTX_cur`, and immediately scrubs `mscratch := 0`. Every
   return restores all 31 GPRs `x1..x31` (restoring `t6` last) and `mepc` verbatim from `CTX_target`.
3. **True preemptive multi-switch (`CAUSE_MTI`) & exit/fault containment:**
   - Timer interrupt (`CAUSE_MTI`): clears `mcause`/`mtval`, flips `CUR_DOM` to `other = 1 - cur` and
     increments `SWITCH_COUNT` (if `EXITED_{other} == 0`; otherwise stays on `cur`), switches `satp` +
     `sfence.vma`, re-arms CLINT `mtimecmp := mtime + 8192` (`mie = 0x80`), restores `CTX_target`, `mret`.
   - `SYS_IPC_SEND_MAC (a7 = 3, Domain A)`: write-once + strict `< 2^61 - 1`, writes `(msg, tagOf msg)`,
     prints `"IPC_"`, returns `a0 = 0` to Domain A without resetting `mtimecmp` (so an `ecall` loop
     cannot starve Domain B!).
   - `SYS_IPC_VERIFY_MAC (a7 = 4, Domain B)`: strict `< 2^61 - 1`, prints `"MAC_"` (`a0 = 1`) or
     `"REJ_"` (`a0 = 0`), refuses `≥ P61` with `a0 = -1`, returns to Domain B without resetting `mtimecmp`.
   - `SYS_EXIT (a7 = 5)` / non-`ecall` user fault: sets `EXITED_{cur} := 1` and switches to `other` if
     runnable; once both domains have exited/faulted, prints `"OK\n"` (on clean `SYS_EXIT`), clears
     `mie := 0`, and halts (`wfi`).
-/

namespace PhysProofOS.RoundRobin

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofISA.Stage3Spec
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.Isolation (Dom userCauses)
open PhysProofOS.PreemptStrict (P61_BV SENTINEL_TAG CAUSE_MTI CAUSE_LOAD_ACCESS_FAULT
  textIpc textMac textRej textOk inPtPages inVaultFixed inMailbox cleanPtMem
  Regs32 MemWrite applyWrites)

/-! ### Constants, Vault/Scheduler Memory Map & ROM Image -/

def RR_QUANTUM : BitVec 64 := 8192#64
def SYS_EXIT : BitVec 64 := 5#64
def RR_ROM_LEN : Nat := 322
def RR_TRAP_HANDLER_IDX : Nat := 102
def RR_TRAP_HANDLER_PC : BitVec 64 := 0x80000198#64
def RR_BOOT_STEPS : Nat := 9546
def RR_BOOT_ARM_STEP : Nat := 9507

def RR_CUR_DOM_ADDR : BitVec 64 := 0x80001080#64
def RR_EXITED_A_ADDR : BitVec 64 := 0x80001088#64
def RR_EXITED_B_ADDR : BitVec 64 := 0x80001090#64
def RR_SWITCH_COUNT_ADDR : BitVec 64 := 0x80001098#64
def RR_CTX_A_BASE : BitVec 64 := 0x80001100#64
def RR_CTX_B_BASE : BitVec 64 := 0x80001200#64

def ctxBase : Dom → BitVec 64
  | .A => RR_CTX_A_BASE
  | .B => RR_CTX_B_BASE

def exitedAddr : Dom → BitVec 64
  | .A => RR_EXITED_A_ADDR
  | .B => RR_EXITED_B_ADDR

def domCode : Dom → BitVec 64
  | .A => 0#64
  | .B => 1#64

private def x0 : BitVec 5 := 0#5
private def ra : BitVec 5 := 1#5
private def sp : BitVec 5 := 2#5
private def gp : BitVec 5 := 3#5
private def tp : BitVec 5 := 4#5
private def t0 : BitVec 5 := 5#5
private def t1 : BitVec 5 := 6#5
private def t2 : BitVec 5 := 7#5
private def s0 : BitVec 5 := 8#5
private def s1 : BitVec 5 := 9#5
private def a0 : BitVec 5 := 10#5
private def a1 : BitVec 5 := 11#5
private def a2 : BitVec 5 := 12#5
private def a3 : BitVec 5 := 13#5
private def a4 : BitVec 5 := 14#5
private def a5 : BitVec 5 := 15#5
private def a6 : BitVec 5 := 16#5
private def a7 : BitVec 5 := 17#5
private def s2 : BitVec 5 := 18#5
private def s3 : BitVec 5 := 19#5
private def s4 : BitVec 5 := 20#5
private def s5 : BitVec 5 := 21#5
private def s6 : BitVec 5 := 22#5
private def s7 : BitVec 5 := 23#5
private def s8 : BitVec 5 := 24#5
private def s9 : BitVec 5 := 25#5
private def s10 : BitVec 5 := 26#5
private def s11 : BitVec 5 := 27#5
private def t3 : BitVec 5 := 28#5
private def t4 : BitVec 5 := 29#5
private def t5 : BitVec 5 := 30#5
private def t6 : BitVec 5 := 31#5

private def rrRomPart0 : List (BitVec 32) :=
  [ encAuipc t0 8#20
  , encLui   t2 6#20
  , encAdd   t1 t0 t2
  , encSd    t0 x0 0#12
  , encAddi  t0 t0 8#12
  , encBne   t0 t1 (-8#13)
  , encSub   t0 t0 t2
  , encLui   t2 1#20
  , encLui   t1 0x20002#20
  , encAddi  t1 t1 0x401#12
  , encSd    t0 t1 0#12
  , encAdd   t0 t0 t2
  , encAddi  t1 t1 0x400#12
  , encSd    t0 t1 0#12
  , encAdd   t0 t0 t2
  , encLui   t3 0x20001#20
  , encAddi  t3 t3 (-1829#12)
  , encSd    t0 t3 0x010#12
  , encAddi  t3 t3 0x3FC#12
  , encSd    t0 t3 0x018#12
  , encAdd   t0 t0 t2
  , encAdd   t1 t1 t2
  , encAddi  t1 t1 (-2048#12)
  , encSd    t0 t1 0#12
  , encAdd   t0 t0 t2
  , encAddi  t1 t1 0x400#12
  , encSd    t0 t1 0#12
  , encAdd   t0 t0 t2
  , encAddi  t3 t3 0x404#12
  , encSd    t0 t3 0x020#12
  , encAddi  t3 t3 0x3FC#12
  , encSd    t0 t3 0x028#12
  , encSub   t3 t3 t2
  , encSd    t0 t3 8#12
  , encAuipc t0 1#20
  , encAddi  t0 t0 (-136#12)
  , encAddi  t1 x0 0x0A5#12
  , encSb    t0 t1 0#12
  , encLui   t1 0x13370#20
  , encSlli  t1 t1 32#6
  , encOri   t1 t1 0x5A5#12
  , encSd    t0 t1 0x020#12
  , encLui   t1 0x0CAFE#20
  , encSlli  t1 t1 32#6
  , encOri   t1 t1 0x3C3#12
  , encSd    t0 t1 0x028#12
  , encSd    t0 x0 0x040#12
  , encAddi  t1 x0 (-1#12)
  , encSd    t0 t1 0x048#12
  , encSd    t0 x0 0x080#12
  , encSd    t0 x0 0x088#12
  , encSd    t0 x0 0x090#12
  , encSd    t0 x0 0x098#12
  , encAddi  t1 t0 0x100#12
  , encAddi  t2 t0 0x300#12
  , encSd    t1 x0 0#12
  , encAddi  t1 t1 8#12
  , encBne   t1 t2 (-8#13)
  , encLui   t1 2#20
  , encSd    t0 t1 0x100#12
  , encLui   t1 4#20
  , encSd    t0 t1 0x200#12
  , encAuipc t1 0#20
  , encAddi  t1 t1 0x0A0#12
  , encCsrrw x0 t1 CSR_MTVEC
  , encCsrrw x0 x0 CSR_MSCRATCH
  , encLui   t0 0x20000#20
  , encAddi  t0 t0 0x1FF#12
  , encCsrrw x0 t0 CSR_PMPADDR0
  , encAddi  t0 t0 0x400#12
  ]
private def rrRomPart1 : List (BitVec 32) :=
  [ encCsrrw x0 t0 CSR_PMPADDR1
  , encAddi  t0 t0 0x400#12
  , encCsrrw x0 t0 CSR_PMPADDR2
  , encAddi  t0 t0 0x400#12
  , encCsrrw x0 t0 CSR_PMPADDR3
  , encAddi  t0 t0 0x400#12
  , encCsrrw x0 t0 CSR_PMPADDR4
  , encAddi  t0 t0 0x400#12
  , encCsrrw x0 t0 CSR_PMPADDR5
  , encLui   t0 0x20003#20
  , encAddi  t0 t0 (-1#12)
  , encCsrrw x0 t0 CSR_PMPADDR6
  , encCsrrw x0 x0 CSR_PMPADDR7
  , encLui   t0 0x4DCE9#20
  , encAddi  t0 t0 (-1012#12)
  , encSlli  t0 t0 1#6
  , encCsrrc x0 t0 CSR_MSTATUS
  , encLui   t1 0x0099A#20
  , encAddi  t1 t1 (-1123#12)
  , encSlli  t1 t1 32#6
  , encOr    t0 t0 t1
  , encCsrrw x0 t0 CSR_PMPCFG0
  , encLui   t0 0x80001#20
  , encSlli  t0 t0 32#6
  , encLui   t1 0x00080#20
  , encOr    t0 t0 t1
  , encOri   t0 t0 8#12
  , encCsrrw x0 t0 CSR_SATP
  , encSfenceVma x0 x0
  , encAuipc t6 1#20
  , encAddi  t6 t6 (-140#12)
  , encJal   x0 608#21
  , encCsrrw t6 t6 CSR_MSCRATCH
  , encCsrrs t6 x0 CSR_SATP
  , encAndi  t6 t6 1#12
  , encBne   t6 x0 16#13
  , encAuipc t6 1#20
  , encAddi  t6 t6 (-168#12)
  , encJal   x0 12#21
  , encAuipc t6 1#20
  , encAddi  t6 t6 0x04C#12
  , encSd    t6 ra 8#12
  , encSd    t6 sp 0x010#12
  , encSd    t6 gp 0x018#12
  , encSd    t6 tp 0x020#12
  , encSd    t6 t0 0x028#12
  , encSd    t6 t1 0x030#12
  , encSd    t6 t2 0x038#12
  , encSd    t6 s0 0x040#12
  , encSd    t6 s1 0x048#12
  , encSd    t6 a0 0x050#12
  , encSd    t6 a1 0x058#12
  , encSd    t6 a2 0x060#12
  , encSd    t6 a3 0x068#12
  , encSd    t6 a4 0x070#12
  , encSd    t6 a5 0x078#12
  , encSd    t6 a6 0x080#12
  , encSd    t6 a7 0x088#12
  , encSd    t6 s2 0x090#12
  , encSd    t6 s3 0x098#12
  , encSd    t6 s4 0x0A0#12
  , encSd    t6 s5 0x0A8#12
  , encSd    t6 s6 0x0B0#12
  , encSd    t6 s7 0x0B8#12
  , encSd    t6 s8 0x0C0#12
  , encSd    t6 s9 0x0C8#12
  , encSd    t6 s10 0x0D0#12
  , encSd    t6 s11 0x0D8#12
  , encSd    t6 t3 0x0E0#12
  , encSd    t6 t4 0x0E8#12
  ]
private def rrRomPart2 : List (BitVec 32) :=
  [ encSd    t6 t5 0x0F0#12
  , encCsrrw t0 x0 CSR_MSCRATCH
  , encSd    t6 t0 0x0F8#12
  , encCsrrs t0 x0 CSR_MEPC
  , encSd    t6 t0 0#12
  , encAndi  s0 t6 (-1024#12)
  , encLd    s1 s0 0x080#12
  , encCsrrs t0 x0 CSR_MCAUSE
  , encBlt   t0 x0 232#13
  , encAddi  t0 t0 (-8#12)
  , encBne   t0 x0 284#13
  , encLd    s2 t6 0x088#12
  , encLd    s3 t6 0x050#12
  , encAddi  t0 s2 (-5#12)
  , encBeq   t0 x0 260#13
  , encLd    t1 t6 0#12
  , encAddi  t1 t1 4#12
  , encSd    t6 t1 0#12
  , encAddi  t1 s2 (-3#12)
  , encBne   t1 s1 176#13
  , encLd    t3 s0 0x020#12
  , encLd    t4 s0 0x028#12
  , encBne   s1 x0 60#13
  , encLd    t5 s0 0x048#12
  , encAddi  t0 x0 (-1#12)
  , encBne   t5 t0 152#13
  , encAddi  t5 s3 0#12
  , encSrli  t0 t0 3#6
  , encBltu  t5 t0 8#13
  , encJal   x0 136#21
  , encJal   ra 544#21
  , encSd    s0 s3 0x040#12
  , encSd    s0 t1 0x048#12
  , encSd    t6 x0 0x050#12
  , encLui   t2 0x5F435#20
  , encAddi  t2 t2 0x049#12
  , encJal   x0 72#21
  , encLd    t5 s0 0x040#12
  , encXor   t5 t5 s3
  , encLd    s4 s0 0x048#12
  , encAddi  t0 x0 (-1#12)
  , encSrli  t0 t0 3#6
  , encBltu  t5 t0 8#13
  , encJal   x0 80#21
  , encJal   ra 488#21
  , encBne   t1 s4 24#13
  , encAddi  t0 x0 1#12
  , encSd    t6 t0 0x050#12
  , encLui   t2 0x5F434#20
  , encAddi  t2 t2 0x14D#12
  , encJal   x0 16#21
  , encSd    t6 x0 0x050#12
  , encLui   t2 0x5F4A4#20
  , encAddi  t2 t2 0x552#12
  , encLui   t1 0x10000#20
  , encSb    t1 t2 0#12
  , encSrli  t2 t2 8#6
  , encSb    t1 t2 0#12
  , encSrli  t2 t2 8#6
  , encSb    t1 t2 0#12
  , encSrli  t2 t2 8#6
  , encSb    t1 t2 0#12
  , encJal   x0 236#21
  , encAddi  t0 x0 (-1#12)
  , encSd    t6 t0 0x050#12
  , encJal   x0 224#21
  , encCsrrw x0 x0 CSR_MCAUSE
  , encCsrrw x0 x0 CSR_MTVAL
  , encAddi  t0 x0 1#12
  , encSub   s2 t0 s1
  ]
private def rrRomPart3 : List (BitVec 32) :=
  [ encSlli  t1 s2 3#6
  , encAdd   t1 s0 t1
  , encLd    t2 t1 0x088#12
  , encBne   t2 x0 160#13
  , encSd    s0 s2 0x080#12
  , encLd    t1 s0 0x098#12
  , encAddi  t1 t1 1#12
  , encSd    s0 t1 0x098#12
  , encJal   x0 76#21
  , encAddi  s5 x0 1#12
  , encJal   x0 8#21
  , encAddi  s5 x0 0#12
  , encSlli  t1 s1 3#6
  , encAdd   t1 s0 t1
  , encAddi  t2 x0 1#12
  , encSd    t1 t2 0x088#12
  , encCsrrw x0 x0 CSR_MCAUSE
  , encCsrrw x0 x0 CSR_MTVAL
  , encSub   s2 t2 s1
  , encSlli  t1 s2 3#6
  , encAdd   t1 s0 t1
  , encLd    t2 t1 0x088#12
  , encBne   t2 x0 252#13
  , encSd    s0 s2 0x080#12
  , encLd    t1 s0 0x098#12
  , encAddi  t1 t1 1#12
  , encSd    s0 t1 0x098#12
  , encBne   s2 x0 32#13
  , encLui   t0 0x80001#20
  , encSlli  t0 t0 32#6
  , encLui   t1 0x00080#20
  , encOr    t0 t0 t1
  , encOri   t0 t0 8#12
  , encAddi  t6 s0 0x100#12
  , encJal   x0 28#21
  , encLui   t0 0x80002#20
  , encSlli  t0 t0 32#6
  , encLui   t1 0x00080#20
  , encOr    t0 t0 t1
  , encOri   t0 t0 11#12
  , encAddi  t6 s0 0x200#12
  , encCsrrw x0 t0 CSR_SATP
  , encSfenceVma x0 x0
  , encLui   t0 0x02004#20
  , encLui   t1 0x0200C#20
  , encLui   t2 2#20
  , encLd    t1 t1 (-8#12)
  , encAdd   t1 t1 t2
  , encSd    t0 t1 0#12
  , encAddi  t1 x0 0x080#12
  , encCsrrw x0 t1 CSR_MIE
  , encLd    t0 t6 0#12
  , encCsrrw x0 t0 CSR_MEPC
  , encLd    ra t6 8#12
  , encLd    sp t6 0x010#12
  , encLd    gp t6 0x018#12
  , encLd    tp t6 0x020#12
  , encLd    t0 t6 0x028#12
  , encLd    t1 t6 0x030#12
  , encLd    t2 t6 0x038#12
  , encLd    s0 t6 0x040#12
  , encLd    s1 t6 0x048#12
  , encLd    a0 t6 0x050#12
  , encLd    a1 t6 0x058#12
  , encLd    a2 t6 0x060#12
  , encLd    a3 t6 0x068#12
  , encLd    a4 t6 0x070#12
  , encLd    a5 t6 0x078#12
  , encLd    a6 t6 0x080#12
  , encLd    a7 t6 0x088#12
  ]
private def rrRomPart4 : List (BitVec 32) :=
  [ encLd    s2 t6 0x090#12
  , encLd    s3 t6 0x098#12
  , encLd    s4 t6 0x0A0#12
  , encLd    s5 t6 0x0A8#12
  , encLd    s6 t6 0x0B0#12
  , encLd    s7 t6 0x0B8#12
  , encLd    s8 t6 0x0C0#12
  , encLd    s9 t6 0x0C8#12
  , encLd    s10 t6 0x0D0#12
  , encLd    s11 t6 0x0D8#12
  , encLd    t3 t6 0x0E0#12
  , encLd    t4 t6 0x0E8#12
  , encLd    t5 t6 0x0F0#12
  , encLd    t6 t6 0x0F8#12
  , encMret
  , encBeq   s5 x0 32#13
  , encLui   t1 0x10000#20
  , encAddi  t2 x0 0x04F#12
  , encSb    t1 t2 0#12
  , encAddi  t2 x0 0x04B#12
  , encSb    t1 t2 0#12
  , encAddi  t2 x0 10#12
  , encSb    t1 t2 0#12
  , encCsrrw x0 x0 CSR_MIE
  , encWfi
  , encJal   x0 (-4#21)
  , encAddi  t0 x0 (-1#12)
  , encSrli  t0 t0 3#6
  , encMul   t1 t3 t5
  , encMulhu t2 t3 t5
  , encSlli  t2 t2 3#6
  , encSrli  t5 t1 61#6
  , encOr    t2 t2 t5
  , encAnd   t1 t1 t0
  , encAdd   t1 t1 t2
  , encAdd   t1 t1 t4
  , encSrli  t2 t1 61#6
  , encAnd   t1 t1 t0
  , encAdd   t1 t1 t2
  , encBltu  t1 t0 8#13
  , encSub   t1 t1 t0
  , encJalr  x0 ra 0#12
  ]

def bootStage3RoundRobinRom : List (BitVec 32) := rrRomPart0 ++ rrRomPart1 ++ rrRomPart2 ++ rrRomPart3 ++ rrRomPart4

private inductive RRInstrTree where
  | leaf (ins : Stage3Instr)
  | node (mid : Nat) (lo hi : RRInstrTree)

private def RRInstrTree.get : RRInstrTree → Nat → Stage3Instr
  | .leaf ins, _ => ins
  | .node mid lo hi, i => bif (i / mid).beq 0 then lo.get i else hi.get i

private def rrRomTree : RRInstrTree :=
  (.node 161
    (.node 80
      (.node 40
        (.node 20
          (.node 10
            (.node 5
              (.node 2
                (.node 1 (.leaf (.base (.auipc t0 8#20))) (.leaf (.base (.lui t2 6#20))))
                (.node 3 (.leaf (.base (.add t1 t0 t2))) (.node 4 (.leaf (.base (.sd t0 x0 0#12))) (.leaf (.base (.addi t0 t0 8#12))))))
              (.node 7
                (.node 6 (.leaf (.base (.bne t0 t1 (-8#13)))) (.leaf (.base (.sub t0 t0 t2))))
                (.node 8 (.leaf (.base (.lui t2 1#20))) (.node 9 (.leaf (.base (.lui t1 0x20002#20))) (.leaf (.base (.addi t1 t1 0x401#12)))))))
            (.node 15
              (.node 12
                (.node 11 (.leaf (.base (.sd t0 t1 0#12))) (.leaf (.base (.add t0 t0 t2))))
                (.node 13 (.leaf (.base (.addi t1 t1 0x400#12))) (.node 14 (.leaf (.base (.sd t0 t1 0#12))) (.leaf (.base (.add t0 t0 t2))))))
              (.node 17
                (.node 16 (.leaf (.base (.lui t3 0x20001#20))) (.leaf (.base (.addi t3 t3 (-1829#12)))))
                (.node 18 (.leaf (.base (.sd t0 t3 0x010#12))) (.node 19 (.leaf (.base (.addi t3 t3 0x3FC#12))) (.leaf (.base (.sd t0 t3 0x018#12))))))))
          (.node 30
            (.node 25
              (.node 22
                (.node 21 (.leaf (.base (.add t0 t0 t2))) (.leaf (.base (.add t1 t1 t2))))
                (.node 23 (.leaf (.base (.addi t1 t1 (-2048#12)))) (.node 24 (.leaf (.base (.sd t0 t1 0#12))) (.leaf (.base (.add t0 t0 t2))))))
              (.node 27
                (.node 26 (.leaf (.base (.addi t1 t1 0x400#12))) (.leaf (.base (.sd t0 t1 0#12))))
                (.node 28 (.leaf (.base (.add t0 t0 t2))) (.node 29 (.leaf (.base (.addi t3 t3 0x404#12))) (.leaf (.base (.sd t0 t3 0x020#12)))))))
            (.node 35
              (.node 32
                (.node 31 (.leaf (.base (.addi t3 t3 0x3FC#12))) (.leaf (.base (.sd t0 t3 0x028#12))))
                (.node 33 (.leaf (.base (.sub t3 t3 t2))) (.node 34 (.leaf (.base (.sd t0 t3 8#12))) (.leaf (.base (.auipc t0 1#20))))))
              (.node 37
                (.node 36 (.leaf (.base (.addi t0 t0 (-136#12)))) (.leaf (.base (.addi t1 x0 0x0A5#12))))
                (.node 38 (.leaf (.base (.sb t0 t1 0#12))) (.node 39 (.leaf (.base (.lui t1 0x13370#20))) (.leaf (.base (.slli t1 t1 32#6)))))))))
        (.node 60
          (.node 50
            (.node 45
              (.node 42
                (.node 41 (.leaf (.base (.ori t1 t1 0x5A5#12))) (.leaf (.base (.sd t0 t1 0x020#12))))
                (.node 43 (.leaf (.base (.lui t1 0x0CAFE#20))) (.node 44 (.leaf (.base (.slli t1 t1 32#6))) (.leaf (.base (.ori t1 t1 0x3C3#12))))))
              (.node 47
                (.node 46 (.leaf (.base (.sd t0 t1 0x028#12))) (.leaf (.base (.sd t0 x0 0x040#12))))
                (.node 48 (.leaf (.base (.addi t1 x0 (-1#12)))) (.node 49 (.leaf (.base (.sd t0 t1 0x048#12))) (.leaf (.base (.sd t0 x0 0x080#12)))))))
            (.node 55
              (.node 52
                (.node 51 (.leaf (.base (.sd t0 x0 0x088#12))) (.leaf (.base (.sd t0 x0 0x090#12))))
                (.node 53 (.leaf (.base (.sd t0 x0 0x098#12))) (.node 54 (.leaf (.base (.addi t1 t0 0x100#12))) (.leaf (.base (.addi t2 t0 0x300#12))))))
              (.node 57
                (.node 56 (.leaf (.base (.sd t1 x0 0#12))) (.leaf (.base (.addi t1 t1 8#12))))
                (.node 58 (.leaf (.base (.bne t1 t2 (-8#13)))) (.node 59 (.leaf (.base (.lui t1 2#20))) (.leaf (.base (.sd t0 t1 0x100#12))))))))
          (.node 70
            (.node 65
              (.node 62
                (.node 61 (.leaf (.base (.lui t1 4#20))) (.leaf (.base (.sd t0 t1 0x200#12))))
                (.node 63 (.leaf (.base (.auipc t1 0#20))) (.node 64 (.leaf (.base (.addi t1 t1 0x0A0#12))) (.leaf (.base (.csrrw x0 t1 CSR_MTVEC))))))
              (.node 67
                (.node 66 (.leaf (.base (.csrrw x0 x0 CSR_MSCRATCH))) (.leaf (.base (.lui t0 0x20000#20))))
                (.node 68 (.leaf (.base (.addi t0 t0 0x1FF#12))) (.node 69 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR0))) (.leaf (.base (.addi t0 t0 0x400#12)))))))
            (.node 75
              (.node 72
                (.node 71 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR1))) (.leaf (.base (.addi t0 t0 0x400#12))))
                (.node 73 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR2))) (.node 74 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR3))))))
              (.node 77
                (.node 76 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR4))))
                (.node 78 (.leaf (.base (.addi t0 t0 0x400#12))) (.node 79 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR5))) (.leaf (.base (.lui t0 0x20003#20))))))))))
      (.node 120
        (.node 100
          (.node 90
            (.node 85
              (.node 82
                (.node 81 (.leaf (.base (.addi t0 t0 (-1#12)))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR6))))
                (.node 83 (.leaf (.base (.csrrw x0 x0 CSR_PMPADDR7))) (.node 84 (.leaf (.base (.lui t0 0x4DCE9#20))) (.leaf (.base (.addi t0 t0 (-1012#12)))))))
              (.node 87
                (.node 86 (.leaf (.base (.slli t0 t0 1#6))) (.leaf (.base (.csrrc x0 t0 CSR_MSTATUS))))
                (.node 88 (.leaf (.base (.lui t1 0x0099A#20))) (.node 89 (.leaf (.base (.addi t1 t1 (-1123#12)))) (.leaf (.base (.slli t1 t1 32#6)))))))
            (.node 95
              (.node 92
                (.node 91 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.csrrw x0 t0 CSR_PMPCFG0))))
                (.node 93 (.leaf (.base (.lui t0 0x80001#20))) (.node 94 (.leaf (.base (.slli t0 t0 32#6))) (.leaf (.base (.lui t1 0x00080#20))))))
              (.node 97
                (.node 96 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.ori t0 t0 8#12))))
                (.node 98 (.leaf (.base (.csrrw x0 t0 CSR_SATP))) (.node 99 (.leaf (.sfenceVma x0 x0)) (.leaf (.base (.auipc t6 1#20))))))))
          (.node 110
            (.node 105
              (.node 102
                (.node 101 (.leaf (.base (.addi t6 t6 (-140#12)))) (.leaf (.base (.jal x0 608#21))))
                (.node 103 (.leaf (.base (.csrrw t6 t6 CSR_MSCRATCH))) (.node 104 (.leaf (.base (.csrrs t6 x0 CSR_SATP))) (.leaf (.base (.andi t6 t6 1#12))))))
              (.node 107
                (.node 106 (.leaf (.base (.bne t6 x0 16#13))) (.leaf (.base (.auipc t6 1#20))))
                (.node 108 (.leaf (.base (.addi t6 t6 (-168#12)))) (.node 109 (.leaf (.base (.jal x0 12#21))) (.leaf (.base (.auipc t6 1#20)))))))
            (.node 115
              (.node 112
                (.node 111 (.leaf (.base (.addi t6 t6 0x04C#12))) (.leaf (.base (.sd t6 ra 8#12))))
                (.node 113 (.leaf (.base (.sd t6 sp 0x010#12))) (.node 114 (.leaf (.base (.sd t6 gp 0x018#12))) (.leaf (.base (.sd t6 tp 0x020#12))))))
              (.node 117
                (.node 116 (.leaf (.base (.sd t6 t0 0x028#12))) (.leaf (.base (.sd t6 t1 0x030#12))))
                (.node 118 (.leaf (.base (.sd t6 t2 0x038#12))) (.node 119 (.leaf (.base (.sd t6 s0 0x040#12))) (.leaf (.base (.sd t6 s1 0x048#12)))))))))
        (.node 140
          (.node 130
            (.node 125
              (.node 122
                (.node 121 (.leaf (.base (.sd t6 a0 0x050#12))) (.leaf (.base (.sd t6 a1 0x058#12))))
                (.node 123 (.leaf (.base (.sd t6 a2 0x060#12))) (.node 124 (.leaf (.base (.sd t6 a3 0x068#12))) (.leaf (.base (.sd t6 a4 0x070#12))))))
              (.node 127
                (.node 126 (.leaf (.base (.sd t6 a5 0x078#12))) (.leaf (.base (.sd t6 a6 0x080#12))))
                (.node 128 (.leaf (.base (.sd t6 a7 0x088#12))) (.node 129 (.leaf (.base (.sd t6 s2 0x090#12))) (.leaf (.base (.sd t6 s3 0x098#12)))))))
            (.node 135
              (.node 132
                (.node 131 (.leaf (.base (.sd t6 s4 0x0A0#12))) (.leaf (.base (.sd t6 s5 0x0A8#12))))
                (.node 133 (.leaf (.base (.sd t6 s6 0x0B0#12))) (.node 134 (.leaf (.base (.sd t6 s7 0x0B8#12))) (.leaf (.base (.sd t6 s8 0x0C0#12))))))
              (.node 137
                (.node 136 (.leaf (.base (.sd t6 s9 0x0C8#12))) (.leaf (.base (.sd t6 s10 0x0D0#12))))
                (.node 138 (.leaf (.base (.sd t6 s11 0x0D8#12))) (.node 139 (.leaf (.base (.sd t6 t3 0x0E0#12))) (.leaf (.base (.sd t6 t4 0x0E8#12))))))))
          (.node 150
            (.node 145
              (.node 142
                (.node 141 (.leaf (.base (.sd t6 t5 0x0F0#12))) (.leaf (.base (.csrrw t0 x0 CSR_MSCRATCH))))
                (.node 143 (.leaf (.base (.sd t6 t0 0x0F8#12))) (.node 144 (.leaf (.base (.csrrs t0 x0 CSR_MEPC))) (.leaf (.base (.sd t6 t0 0#12))))))
              (.node 147
                (.node 146 (.leaf (.base (.andi s0 t6 (-1024#12)))) (.leaf (.base (.ld s1 s0 0x080#12))))
                (.node 148 (.leaf (.base (.csrrs t0 x0 CSR_MCAUSE))) (.node 149 (.leaf (.base (.blt t0 x0 232#13))) (.leaf (.base (.addi t0 t0 (-8#12))))))))
            (.node 155
              (.node 152
                (.node 151 (.leaf (.base (.bne t0 x0 284#13))) (.leaf (.base (.ld s2 t6 0x088#12))))
                (.node 153 (.leaf (.base (.ld s3 t6 0x050#12))) (.node 154 (.leaf (.base (.addi t0 s2 (-5#12)))) (.leaf (.base (.beq t0 x0 260#13))))))
              (.node 158
                (.node 156 (.leaf (.base (.ld t1 t6 0#12))) (.node 157 (.leaf (.base (.addi t1 t1 4#12))) (.leaf (.base (.sd t6 t1 0#12)))))
                (.node 159 (.leaf (.base (.addi t1 s2 (-3#12)))) (.node 160 (.leaf (.base (.bne t1 s1 176#13))) (.leaf (.base (.ld t3 s0 0x020#12)))))))))))
    (.node 241
      (.node 201
        (.node 181
          (.node 171
            (.node 166
              (.node 163
                (.node 162 (.leaf (.base (.ld t4 s0 0x028#12))) (.leaf (.base (.bne s1 x0 60#13))))
                (.node 164 (.leaf (.base (.ld t5 s0 0x048#12))) (.node 165 (.leaf (.base (.addi t0 x0 (-1#12)))) (.leaf (.base (.bne t5 t0 152#13))))))
              (.node 168
                (.node 167 (.leaf (.base (.addi t5 s3 0#12))) (.leaf (.base (.srli t0 t0 3#6))))
                (.node 169 (.leaf (.base (.bltu t5 t0 8#13))) (.node 170 (.leaf (.base (.jal x0 136#21))) (.leaf (.base (.jal ra 544#21)))))))
            (.node 176
              (.node 173
                (.node 172 (.leaf (.base (.sd s0 s3 0x040#12))) (.leaf (.base (.sd s0 t1 0x048#12))))
                (.node 174 (.leaf (.base (.sd t6 x0 0x050#12))) (.node 175 (.leaf (.base (.lui t2 0x5F435#20))) (.leaf (.base (.addi t2 t2 0x049#12))))))
              (.node 178
                (.node 177 (.leaf (.base (.jal x0 72#21))) (.leaf (.base (.ld t5 s0 0x040#12))))
                (.node 179 (.leaf (.base (.xor t5 t5 s3))) (.node 180 (.leaf (.base (.ld s4 s0 0x048#12))) (.leaf (.base (.addi t0 x0 (-1#12)))))))))
          (.node 191
            (.node 186
              (.node 183
                (.node 182 (.leaf (.base (.srli t0 t0 3#6))) (.leaf (.base (.bltu t5 t0 8#13))))
                (.node 184 (.leaf (.base (.jal x0 80#21))) (.node 185 (.leaf (.base (.jal ra 488#21))) (.leaf (.base (.bne t1 s4 24#13))))))
              (.node 188
                (.node 187 (.leaf (.base (.addi t0 x0 1#12))) (.leaf (.base (.sd t6 t0 0x050#12))))
                (.node 189 (.leaf (.base (.lui t2 0x5F434#20))) (.node 190 (.leaf (.base (.addi t2 t2 0x14D#12))) (.leaf (.base (.jal x0 16#21)))))))
            (.node 196
              (.node 193
                (.node 192 (.leaf (.base (.sd t6 x0 0x050#12))) (.leaf (.base (.lui t2 0x5F4A4#20))))
                (.node 194 (.leaf (.base (.addi t2 t2 0x552#12))) (.node 195 (.leaf (.base (.lui t1 0x10000#20))) (.leaf (.base (.sb t1 t2 0#12))))))
              (.node 198
                (.node 197 (.leaf (.base (.srli t2 t2 8#6))) (.leaf (.base (.sb t1 t2 0#12))))
                (.node 199 (.leaf (.base (.srli t2 t2 8#6))) (.node 200 (.leaf (.base (.sb t1 t2 0#12))) (.leaf (.base (.srli t2 t2 8#6)))))))))
        (.node 221
          (.node 211
            (.node 206
              (.node 203
                (.node 202 (.leaf (.base (.sb t1 t2 0#12))) (.leaf (.base (.jal x0 236#21))))
                (.node 204 (.leaf (.base (.addi t0 x0 (-1#12)))) (.node 205 (.leaf (.base (.sd t6 t0 0x050#12))) (.leaf (.base (.jal x0 224#21))))))
              (.node 208
                (.node 207 (.leaf (.base (.csrrw x0 x0 CSR_MCAUSE))) (.leaf (.base (.csrrw x0 x0 CSR_MTVAL))))
                (.node 209 (.leaf (.base (.addi t0 x0 1#12))) (.node 210 (.leaf (.base (.sub s2 t0 s1))) (.leaf (.base (.slli t1 s2 3#6)))))))
            (.node 216
              (.node 213
                (.node 212 (.leaf (.base (.add t1 s0 t1))) (.leaf (.base (.ld t2 t1 0x088#12))))
                (.node 214 (.leaf (.base (.bne t2 x0 160#13))) (.node 215 (.leaf (.base (.sd s0 s2 0x080#12))) (.leaf (.base (.ld t1 s0 0x098#12))))))
              (.node 218
                (.node 217 (.leaf (.base (.addi t1 t1 1#12))) (.leaf (.base (.sd s0 t1 0x098#12))))
                (.node 219 (.leaf (.base (.jal x0 76#21))) (.node 220 (.leaf (.base (.addi s5 x0 1#12))) (.leaf (.base (.jal x0 8#21))))))))
          (.node 231
            (.node 226
              (.node 223
                (.node 222 (.leaf (.base (.addi s5 x0 0#12))) (.leaf (.base (.slli t1 s1 3#6))))
                (.node 224 (.leaf (.base (.add t1 s0 t1))) (.node 225 (.leaf (.base (.addi t2 x0 1#12))) (.leaf (.base (.sd t1 t2 0x088#12))))))
              (.node 228
                (.node 227 (.leaf (.base (.csrrw x0 x0 CSR_MCAUSE))) (.leaf (.base (.csrrw x0 x0 CSR_MTVAL))))
                (.node 229 (.leaf (.base (.sub s2 t2 s1))) (.node 230 (.leaf (.base (.slli t1 s2 3#6))) (.leaf (.base (.add t1 s0 t1)))))))
            (.node 236
              (.node 233
                (.node 232 (.leaf (.base (.ld t2 t1 0x088#12))) (.leaf (.base (.bne t2 x0 252#13))))
                (.node 234 (.leaf (.base (.sd s0 s2 0x080#12))) (.node 235 (.leaf (.base (.ld t1 s0 0x098#12))) (.leaf (.base (.addi t1 t1 1#12))))))
              (.node 238
                (.node 237 (.leaf (.base (.sd s0 t1 0x098#12))) (.leaf (.base (.bne s2 x0 32#13))))
                (.node 239 (.leaf (.base (.lui t0 0x80001#20))) (.node 240 (.leaf (.base (.slli t0 t0 32#6))) (.leaf (.base (.lui t1 0x00080#20))))))))))
      (.node 281
        (.node 261
          (.node 251
            (.node 246
              (.node 243
                (.node 242 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.ori t0 t0 8#12))))
                (.node 244 (.leaf (.base (.addi t6 s0 0x100#12))) (.node 245 (.leaf (.base (.jal x0 28#21))) (.leaf (.base (.lui t0 0x80002#20))))))
              (.node 248
                (.node 247 (.leaf (.base (.slli t0 t0 32#6))) (.leaf (.base (.lui t1 0x00080#20))))
                (.node 249 (.leaf (.base (.or t0 t0 t1))) (.node 250 (.leaf (.base (.ori t0 t0 11#12))) (.leaf (.base (.addi t6 s0 0x200#12)))))))
            (.node 256
              (.node 253
                (.node 252 (.leaf (.base (.csrrw x0 t0 CSR_SATP))) (.leaf (.sfenceVma x0 x0)))
                (.node 254 (.leaf (.base (.lui t0 0x02004#20))) (.node 255 (.leaf (.base (.lui t1 0x0200C#20))) (.leaf (.base (.lui t2 2#20))))))
              (.node 258
                (.node 257 (.leaf (.base (.ld t1 t1 (-8#12)))) (.leaf (.base (.add t1 t1 t2))))
                (.node 259 (.leaf (.base (.sd t0 t1 0#12))) (.node 260 (.leaf (.base (.addi t1 x0 0x080#12))) (.leaf (.base (.csrrw x0 t1 CSR_MIE))))))))
          (.node 271
            (.node 266
              (.node 263
                (.node 262 (.leaf (.base (.ld t0 t6 0#12))) (.leaf (.base (.csrrw x0 t0 CSR_MEPC))))
                (.node 264 (.leaf (.base (.ld ra t6 8#12))) (.node 265 (.leaf (.base (.ld sp t6 0x010#12))) (.leaf (.base (.ld gp t6 0x018#12))))))
              (.node 268
                (.node 267 (.leaf (.base (.ld tp t6 0x020#12))) (.leaf (.base (.ld t0 t6 0x028#12))))
                (.node 269 (.leaf (.base (.ld t1 t6 0x030#12))) (.node 270 (.leaf (.base (.ld t2 t6 0x038#12))) (.leaf (.base (.ld s0 t6 0x040#12)))))))
            (.node 276
              (.node 273
                (.node 272 (.leaf (.base (.ld s1 t6 0x048#12))) (.leaf (.base (.ld a0 t6 0x050#12))))
                (.node 274 (.leaf (.base (.ld a1 t6 0x058#12))) (.node 275 (.leaf (.base (.ld a2 t6 0x060#12))) (.leaf (.base (.ld a3 t6 0x068#12))))))
              (.node 278
                (.node 277 (.leaf (.base (.ld a4 t6 0x070#12))) (.leaf (.base (.ld a5 t6 0x078#12))))
                (.node 279 (.leaf (.base (.ld a6 t6 0x080#12))) (.node 280 (.leaf (.base (.ld a7 t6 0x088#12))) (.leaf (.base (.ld s2 t6 0x090#12)))))))))
        (.node 301
          (.node 291
            (.node 286
              (.node 283
                (.node 282 (.leaf (.base (.ld s3 t6 0x098#12))) (.leaf (.base (.ld s4 t6 0x0A0#12))))
                (.node 284 (.leaf (.base (.ld s5 t6 0x0A8#12))) (.node 285 (.leaf (.base (.ld s6 t6 0x0B0#12))) (.leaf (.base (.ld s7 t6 0x0B8#12))))))
              (.node 288
                (.node 287 (.leaf (.base (.ld s8 t6 0x0C0#12))) (.leaf (.base (.ld s9 t6 0x0C8#12))))
                (.node 289 (.leaf (.base (.ld s10 t6 0x0D0#12))) (.node 290 (.leaf (.base (.ld s11 t6 0x0D8#12))) (.leaf (.base (.ld t3 t6 0x0E0#12)))))))
            (.node 296
              (.node 293
                (.node 292 (.leaf (.base (.ld t4 t6 0x0E8#12))) (.leaf (.base (.ld t5 t6 0x0F0#12))))
                (.node 294 (.leaf (.base (.ld t6 t6 0x0F8#12))) (.node 295 (.leaf (.base .mret)) (.leaf (.base (.beq s5 x0 32#13))))))
              (.node 298
                (.node 297 (.leaf (.base (.lui t1 0x10000#20))) (.leaf (.base (.addi t2 x0 0x04F#12))))
                (.node 299 (.leaf (.base (.sb t1 t2 0#12))) (.node 300 (.leaf (.base (.addi t2 x0 0x04B#12))) (.leaf (.base (.sb t1 t2 0#12))))))))
          (.node 311
            (.node 306
              (.node 303
                (.node 302 (.leaf (.base (.addi t2 x0 10#12))) (.leaf (.base (.sb t1 t2 0#12))))
                (.node 304 (.leaf (.base (.csrrw x0 x0 CSR_MIE))) (.node 305 (.leaf (.base .wfi)) (.leaf (.base (.jal x0 (-4#21)))))))
              (.node 308
                (.node 307 (.leaf (.base (.addi t0 x0 (-1#12)))) (.leaf (.base (.srli t0 t0 3#6))))
                (.node 309 (.leaf (.mul t1 t3 t5)) (.node 310 (.leaf (.mulhu t2 t3 t5)) (.leaf (.base (.slli t2 t2 3#6)))))))
            (.node 316
              (.node 313
                (.node 312 (.leaf (.base (.srli t5 t1 61#6))) (.leaf (.base (.or t2 t2 t5))))
                (.node 314 (.leaf (.base (.and t1 t1 t0))) (.node 315 (.leaf (.base (.add t1 t1 t2))) (.leaf (.base (.add t1 t1 t4))))))
              (.node 319
                (.node 317 (.leaf (.base (.srli t2 t1 61#6))) (.node 318 (.leaf (.base (.and t1 t1 t0))) (.leaf (.base (.add t1 t1 t2)))))
                (.node 320 (.leaf (.base (.bltu t1 t0 8#13))) (.node 321 (.leaf (.base (.sub t1 t1 t0))) (.leaf (.base (.jalr x0 ra 0#12))))))))))))

theorem rrRom_length : bootStage3RoundRobinRom.length = 322 := by decide +kernel

/-- Physical address of instruction `i` in `bootStage3RoundRobinRom`. -/
def rrPcOf (i : Nat) : BitVec 64 := 0x80000000#64 + BitVec.ofNat 64 (4 * i)

def rrRomArr : Array (BitVec 32) := bootStage3RoundRobinRom.toArray
def rrRomWord (i : Nat) : BitVec 32 := rrRomArr.getD i 0#32

def rrRomInstr (i : Nat) : Option Stage3Instr :=
  bif (i / 322).beq 0 then some (rrRomTree.get i) else none

private theorem rrRomInstr_eq_decode : ∀ i : Fin 322, rrRomInstr i.val = some (decodeStage3 (rrRomWord i.val)) := by
  decide +kernel

/-- Bytes belonging to `bootStage3RoundRobinRom` (`0x8000_0000..0x8000_0507`, 1,288 bytes). -/
def inRRRomBytes (a : BitVec 64) : Bool := 0x80000000#64 <= a && a < 0x80000508#64

/-- Scheduler metadata slots (`CUR_DOM`, `EXITED_A`, `EXITED_B`, `SWITCH_COUNT` at `0x8000_1080..109F`). -/
def inSchedMeta (a : BitVec 64) : Bool := 0x80001080#64 <= a && a <= 0x8000109F#64

/-- Context save slot for domain `d` (32 doublewords = 256 bytes: `mepc` + `x1..x31`). -/
def inCtx (d : Dom) (a : BitVec 64) : Bool := ctxBase d <= a && a < ctxBase d + 0x100#64

/-- Combined context save slots (`CTX_A` and `CTX_B`, `0x8000_1100..0x8000_12FF`). -/
def inCtxAll (a : BitVec 64) : Bool := 0x80001100#64 <= a && a <= 0x800012FF#64

/-- All DRAM bytes visible to or managed by the round-robin kernel. -/
def visibleToRRKernel (a : BitVec 64) : Bool :=
  inRRRomBytes a || inPtPages a || inVaultFixed a || inMailbox a || inSchedMeta a || inCtxAll a

/-- Unused DRAM: completely unconstrained at reset and never modified by boot or execution. -/
def inUnusedDramRR (a : BitVec 64) : Bool :=
  inDram a && !(Dom.A.own a || Dom.B.own a || visibleToRRKernel a)

/-- Reset-time assumption: ONLY the 1,288 bytes of `bootStage3RoundRobinRom` at `0x8000_0000` are fixed. -/
def RRRomLoaded (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ i, i < 322 → readU32 m (rrPcOf i) = rrRomWord i

/-- Memory with `bootStage3RoundRobinRom` loaded at `0x8000_0000` and arbitrary contents `bg` elsewhere. -/
def rrOverlayRom (bg : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun a =>
    match loadWordListByte MROM_BASE bootStage3RoundRobinRom a with
    | some b => b
    | none => bg a

private theorem loadWordListByte_rrRomWord (i : Nat) (hi : i < 322) (j : Nat) (hj : j < 4) :
    loadWordListByte MROM_BASE bootStage3RoundRobinRom (rrPcOf i + BitVec.ofNat 64 j) =
      some (((rrRomWord i) >>> (8 * j)).extractLsb' 0 8) := by
  have key : ∀ idx : Fin 322, ∀ b : Fin 4,
      loadWordListByte MROM_BASE bootStage3RoundRobinRom (rrPcOf idx.val + BitVec.ofNat 64 b.val) =
        some (((rrRomWord idx.val) >>> (8 * b.val)).extractLsb' 0 8) := by
    decide +kernel
  exact key ⟨i, hi⟩ ⟨j, hj⟩

theorem rrOverlayRom_loaded (bg : BitVec 64 → BitVec 8) : RRRomLoaded (rrOverlayRom bg) := by
  intro i hi
  have h0 := loadWordListByte_rrRomWord i hi 0 (by decide)
  rw [BitVec.add_zero] at h0
  have h1 := loadWordListByte_rrRomWord i hi 1 (by decide)
  have h2 := loadWordListByte_rrRomWord i hi 2 (by decide)
  have h3 := loadWordListByte_rrRomWord i hi 3 (by decide)
  unfold readU32 rrOverlayRom
  rw [h0, h1, h2, h3]
  generalize rrRomWord i = w
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals (try rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-! ### Context Slot Read/Write Algebra -/

/-- Saved program counter in `CTX_d` (`ctxBase d + 0`). -/
def ctxPc (m : BitVec 64 → BitVec 8) (d : Dom) : BitVec 64 :=
  readU64 m (ctxBase d)

/-- Saved general-purpose register `r` in `CTX_d` (`x0` is always `0`, `x_i` at `ctxBase d + 8*i`). -/
def ctxReg (m : BitVec 64 → BitVec 8) (d : Dom) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else readU64 m (ctxBase d + (r.zeroExtend 64 <<< 3))

/-- Exact memory update performed by `save_regs` for domain `d`: writes `x1..x31` at offsets
    `8..248` and `pc` at offset `0`. -/
def writeCtx (m : BitVec 64 → BitVec 8) (d : Dom) (pc : BitVec 64) (regs : BitVec 5 → BitVec 64) :
    BitVec 64 → BitVec 8 :=
  let b := ctxBase d
  let m := writeU64 m (b + 8#64)   (regs 1#5)
  let m := writeU64 m (b + 16#64)  (regs 2#5)
  let m := writeU64 m (b + 24#64)  (regs 3#5)
  let m := writeU64 m (b + 32#64)  (regs 4#5)
  let m := writeU64 m (b + 40#64)  (regs 5#5)
  let m := writeU64 m (b + 48#64)  (regs 6#5)
  let m := writeU64 m (b + 56#64)  (regs 7#5)
  let m := writeU64 m (b + 64#64)  (regs 8#5)
  let m := writeU64 m (b + 72#64)  (regs 9#5)
  let m := writeU64 m (b + 80#64)  (regs 10#5)
  let m := writeU64 m (b + 88#64)  (regs 11#5)
  let m := writeU64 m (b + 96#64)  (regs 12#5)
  let m := writeU64 m (b + 104#64) (regs 13#5)
  let m := writeU64 m (b + 112#64) (regs 14#5)
  let m := writeU64 m (b + 120#64) (regs 15#5)
  let m := writeU64 m (b + 128#64) (regs 16#5)
  let m := writeU64 m (b + 136#64) (regs 17#5)
  let m := writeU64 m (b + 144#64) (regs 18#5)
  let m := writeU64 m (b + 152#64) (regs 19#5)
  let m := writeU64 m (b + 160#64) (regs 20#5)
  let m := writeU64 m (b + 168#64) (regs 21#5)
  let m := writeU64 m (b + 176#64) (regs 22#5)
  let m := writeU64 m (b + 184#64) (regs 23#5)
  let m := writeU64 m (b + 192#64) (regs 24#5)
  let m := writeU64 m (b + 200#64) (regs 25#5)
  let m := writeU64 m (b + 208#64) (regs 26#5)
  let m := writeU64 m (b + 216#64) (regs 27#5)
  let m := writeU64 m (b + 224#64) (regs 28#5)
  let m := writeU64 m (b + 232#64) (regs 29#5)
  let m := writeU64 m (b + 240#64) (regs 30#5)
  let m := writeU64 m (b + 248#64) (regs 31#5)
  writeU64 m b pc

/-- Memory with all 6 Sv39 PT pages zeroed and all 64 context doublewords zeroed, preserving all else. -/
def rrZeroPtAndCtx (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun a => if inPtPages a || inCtxAll a then 0#8 else m a

/-- Exact memory produced by the round-robin boot sequence on top of arbitrary initial RAM `m`. -/
def rrBootInitMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := PhysProofOS.PreemptStrict.bootVaultMem
             (PhysProofOS.PreemptStrict.bootPtBMem
               (PhysProofOS.PreemptStrict.bootPtAMem (rrZeroPtAndCtx m)))
  let m := writeU64 m RR_CUR_DOM_ADDR 0#64
  let m := writeU64 m RR_EXITED_A_ADDR 0#64
  let m := writeU64 m RR_EXITED_B_ADDR 0#64
  let m := writeU64 m RR_SWITCH_COUNT_ADDR 0#64
  let m := writeU64 m RR_CTX_A_BASE DOMA_VA_CODE
  writeU64 m RR_CTX_B_BASE DOMB_VA_CODE

/-! ### Address Region & `writeCtx` / `rrBootInitMem` Helpers -/

theorem inRRRomBytes_iff (a : BitVec 64) :
    inRRRomBytes a = true ↔ 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000508 := by
  unfold inRRRomBytes; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]

theorem inSchedMeta_iff (a : BitVec 64) :
    inSchedMeta a = true ↔ 0x80001080 ≤ a.toNat ∧ a.toNat ≤ 0x8000109F := by
  unfold inSchedMeta; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

theorem inCtx_iff (d : Dom) (a : BitVec 64) :
    inCtx d a = true ↔
      match d with
      | .A => 0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200
      | .B => 0x80001200 ≤ a.toNat ∧ a.toNat < 0x80001300 := by
  cases d <;>
    simp only [inCtx, ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem inCtxAll_iff (a : BitVec 64) :
    inCtxAll a = true ↔ 0x80001100 ≤ a.toNat ∧ a.toNat ≤ 0x800012FF := by
  unfold inCtxAll; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

theorem inCtx_other_false (d : Dom) {a : BitVec 64} (h : inCtx d.other a = true) : inCtx d a = false := by
  rw [← Bool.not_eq_true, inCtx_iff]; rw [inCtx_iff] at h
  cases d <;> dsimp only [Dom.other] at h ⊢ <;> omega

private theorem bv5_cases (r : BitVec 5) :
    r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨
    r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨
    r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨
    r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
  rcases r with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl (BitVec.eq_of_toNat_eq rfl)
  | 1, _ => exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))
  | 2, _ => exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))
  | 8, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))
  | 9, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))
  | 10, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))
  | 11, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))
  | 12, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))
  | 13, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))
  | 14, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))
  | 15, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))
  | 16, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))
  | 17, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))
  | 18, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))
  | 19, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))))
  | 20, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))
  | 21, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))))))
  | 22, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))))
  | 23, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))))))))
  | 24, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))))))
  | 25, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))))))))))
  | 26, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))))))))
  | 27, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))))))))))))
  | 28, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))))))))))
  | 29, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl))))))))))))))))))))))))))))))
  | 30, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))))))))))))
  | 31, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq rfl)))))))))))))))))))))))))))))))
  | n + 32, h => omega

private theorem writeU64_disj' {m : BitVec 64 → BitVec 8} {x a : BitVec 64}
    (h : a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) (hx : x.toNat + 8 < 2 ^ 64) (v : BitVec 64) :
    writeU64 m x v a = m a := by
  have hne : ∀ j, j < 8 → a ≠ x + BitVec.ofNat 64 j := fun j hj e => by
    subst e; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have h0 := hne 0 (by decide); rw [BitVec.add_zero] at h0
  simp only [writeU64, writeByte, beq_false_of_ne h0, beq_false_of_ne (hne 1 (by decide)),
    beq_false_of_ne (hne 2 (by decide)), beq_false_of_ne (hne 3 (by decide)),
    beq_false_of_ne (hne 4 (by decide)), beq_false_of_ne (hne 5 (by decide)),
    beq_false_of_ne (hne 6 (by decide)), beq_false_of_ne (hne 7 (by decide)),
    Bool.false_eq_true, ↓reduceIte]

theorem writeCtx_outside (m : BitVec 64 → BitVec 8) (d : Dom) (pc : BitVec 64)
    (regs : BitVec 5 → BitVec 64) {a : BitVec 64} (ha : inCtx d a = false) :
    writeCtx m d pc regs a = m a := by
  have hOut : a.toNat < (ctxBase d).toNat ∨ (ctxBase d).toNat + 256 ≤ a.toNat := by
    have h := (inCtx_iff d a).mpr
    cases d with
    | A =>
      dsimp only [ctxBase, RR_CTX_A_BASE] at h ⊢
      have hna : ¬ (0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200) := fun x => by have := h x; rw [ha] at this; cases this
      simp only [BitVec.toNat_ofNat]; omega
    | B =>
      dsimp only [ctxBase, RR_CTX_B_BASE] at h ⊢
      have hna : ¬ (0x80001200 ≤ a.toNat ∧ a.toNat < 0x80001300) := fun x => by have := h x; rw [ha] at this; cases this
      simp only [BitVec.toNat_ofNat]; omega
  have hSlot : ∀ (off : BitVec 64), off.toNat ≤ 248 →
      (a.toNat < (ctxBase d + off).toNat ∨ (ctxBase d + off).toNat + 8 ≤ a.toNat) ∧
      (ctxBase d + off).toNat + 8 < 2 ^ 64 := fun off hoff => by
    have hBase : (ctxBase d).toNat = 0x80001100 ∨ (ctxBase d).toNat = 0x80001200 := by cases d <;> decide
    rw [BitVec.toNat_add]; omega
  unfold writeCtx
  rw [writeU64_disj' (by cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_ofNat] at hOut ⊢ <;> omega)
        (by cases d <;> decide)]
  repeat (rw [writeU64_disj' (hSlot _ (by decide)).1 (hSlot _ (by decide)).2])

theorem ctxPc_writeCtx (m : BitVec 64 → BitVec 8) (d : Dom) (pc : BitVec 64)
    (regs : BitVec 5 → BitVec 64) : ctxPc (writeCtx m d pc regs) d = pc := by
  unfold ctxPc writeCtx; exact PhysProofOS.Isolation.readU64_on _ _ _

private theorem readU64_writeU64_eq_ite (mm : BitVec 64 → BitVec 8) {x y : BitVec 64} (v : BitVec 64)
    (hx : x.toNat % 8 = 0) (hy : y.toNat % 8 = 0) :
    readU64 (writeU64 mm y v) x = if x = y then v else readU64 mm x := by
  split
  · next e => subst e; exact PhysProofOS.Isolation.readU64_on mm x v
  · next e => exact PhysProofOS.Isolation.readU64_off hx hy e mm v

theorem ctxReg_writeCtx (m : BitVec 64 → BitVec 8) (d : Dom) (pc : BitVec 64)
    (regs : BitVec 5 → BitVec 64) (h0 : regs 0#5 = 0#64) (r : BitVec 5) :
    ctxReg (writeCtx m d pc regs) d r = regs r := by
  by_cases hr0 : r = 0#5
  · subst hr0; exact h0.symm
  have hNe0 : (r == 0#5) = false := beq_false_of_ne hr0
  unfold ctxReg; rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hrPos : 1 ≤ r.toNat := by
    have := r.isLt; cases hn : r.toNat with
    | zero => exact absurd (BitVec.eq_of_toNat_eq hn) hr0
    | succ _ => omega
  have hrLt : r.toNat < 32 := r.isLt
  have hBaseNat : (ctxBase d).toNat = 0x80001100 ∨ (ctxBase d).toNat = 0x80001200 := by cases d <;> decide
  have hShNat : (r.zeroExtend 64 <<< 3).toNat = 8 * r.toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega
  have hRd0 : ∀ (mm : BitVec 64 → BitVec 8) (v : BitVec 64),
      readU64 (writeU64 mm (ctxBase d) v) (ctxBase d + (r.zeroExtend 64 <<< 3)) =
        readU64 mm (ctxBase d + (r.zeroExtend 64 <<< 3)) := fun mm v =>
    PhysProofOS.Isolation.readU64_off
      (by rw [BitVec.toNat_add, hShNat]; omega)
      (by omega)
      (fun e => by have := congrArg BitVec.toNat e; rw [BitVec.toNat_add, hShNat] at this; omega) mm v
  have hStep : ∀ (mm : BitVec 64 → BitVec 8) (k : Nat) (hk : 1 ≤ k ∧ k ≤ 31),
      readU64 (writeU64 mm (ctxBase d + BitVec.ofNat 64 (8 * k)) (regs (BitVec.ofNat 5 k))) (ctxBase d + (r.zeroExtend 64 <<< 3)) =
        if r.toNat = k then regs r else readU64 mm (ctxBase d + (r.zeroExtend 64 <<< 3)) := fun mm k hk => by
    have hx : (ctxBase d + (r.zeroExtend 64 <<< 3)).toNat % 8 = 0 := by rw [BitVec.toNat_add, hShNat]; omega
    have hy : (ctxBase d + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [readU64_writeU64_eq_ite mm _ hx hy]
    by_cases he : r.toNat = k
    · have hA : ctxBase d + (r.zeroExtend 64 <<< 3) = ctxBase d + BitVec.ofNat 64 (8 * k) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_add, hShNat, BitVec.toNat_ofNat]; omega
      have hR : BitVec.ofNat 5 k = r := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      rw [ite_eq_left hA, ite_eq_left he, hR]
    · have hA : ctxBase d + (r.zeroExtend 64 <<< 3) ≠ ctxBase d + BitVec.ofNat 64 (8 * k) := fun e => he (by
        have := congrArg BitVec.toNat e; rw [BitVec.toNat_add, BitVec.toNat_add, hShNat, BitVec.toNat_ofNat] at this; omega)
      rw [ite_eq_right hA, ite_eq_right he]
  have hAll : ∀ (k : Nat), 1 ≤ k → k ≤ 31 → r.toNat = k →
      readU64 (writeCtx m d pc regs) (ctxBase d + (r.zeroExtend 64 <<< 3)) = regs r := by
    intro k hk1 hk2 hrk
    unfold writeCtx; dsimp only; rw [hRd0]
    have hPeel : ∀ (j : Nat) (hj : 1 ≤ j ∧ j ≤ 31) (mm : BitVec 64 → BitVec 8),
        r.toNat ≠ j →
        readU64 (writeU64 mm (ctxBase d + BitVec.ofNat 64 (8 * j)) (regs (BitVec.ofNat 5 j))) (ctxBase d + (r.zeroExtend 64 <<< 3)) =
          readU64 mm (ctxBase d + (r.zeroExtend 64 <<< 3)) := fun j hj mm hne => by
      rw [hStep mm j hj, ite_eq_right hne]
    have hHit : ∀ (j : Nat) (hj : 1 ≤ j ∧ j ≤ 31) (mm : BitVec 64 → BitVec 8),
        r.toNat = j →
        readU64 (writeU64 mm (ctxBase d + BitVec.ofNat 64 (8 * j)) (regs (BitVec.ofNat 5 j))) (ctxBase d + (r.zeroExtend 64 <<< 3)) =
          regs r := fun j hj mm heq => by
      rw [hStep mm j hj, ite_eq_left heq]
    -- Apply hStep from 31 down to 1; each step is O(1)
    rw [hStep _ 31 (by decide), hStep _ 30 (by decide), hStep _ 29 (by decide), hStep _ 28 (by decide),
        hStep _ 27 (by decide), hStep _ 26 (by decide), hStep _ 25 (by decide), hStep _ 24 (by decide),
        hStep _ 23 (by decide), hStep _ 22 (by decide), hStep _ 21 (by decide), hStep _ 20 (by decide),
        hStep _ 19 (by decide), hStep _ 18 (by decide), hStep _ 17 (by decide), hStep _ 16 (by decide),
        hStep _ 15 (by decide), hStep _ 14 (by decide), hStep _ 13 (by decide), hStep _ 12 (by decide),
        hStep _ 11 (by decide), hStep _ 10 (by decide), hStep _ 9 (by decide), hStep _ 8 (by decide),
        hStep _ 7 (by decide), hStep _ 6 (by decide), hStep _ 5 (by decide), hStep _ 4 (by decide),
        hStep _ 3 (by decide), hStep _ 2 (by decide), hStep _ 1 (by decide)]
    rw [hrk]
    match k, hk1, hk2 with
    | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _
    | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _
    | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ | 24, _, _
    | 25, _, _ | 26, _, _ | 27, _, _ | 28, _, _ | 29, _, _ | 30, _, _ | 31, _, _ => simp
    | 0, h1, _ => omega
    | _ + 32, _, h2 => omega
  exact hAll r.toNat hrPos (by omega) rfl

private theorem writeU64_congr_cover {m1 m2 : BitVec 64 → BitVec 8} {x v a : BitVec 64}
    (hx : x.toNat + 8 < 2 ^ 64)
    (h : (a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat) → m1 a = m2 a) :
    writeU64 m1 x v a = writeU64 m2 x v a := by
  by_cases hIn : x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + 8
  · have hEq : a = x + BitVec.ofNat 64 (a.toNat - x.toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hLt : a.toNat - x.toNat < 8 := by omega
    generalize a.toNat - x.toNat = j at hEq hLt
    rw [hEq]
    unfold writeU64 writeByte
    match j, hLt with
    | 0, _ => simp only [BitVec.add_zero, beq_self_eq_true, ↓reduceIte]; repeat' (split; · rfl)
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp only [beq_self_eq_true, ↓reduceIte]; repeat' (split; · rfl)
    | _ + 8, h => omega
  · have hOut : a.toNat < x.toNat ∨ x.toNat + 8 ≤ a.toNat := by omega
    rw [writeU64_disj' hOut hx v, writeU64_disj' hOut hx v]; exact h hOut

theorem writeCtx_congr {m1 m2 : BitVec 64 → BitVec 8} {d : Dom} {pc : BitVec 64}
    {regs : BitVec 5 → BitVec 64} {a : BitVec 64} (h : inCtx d a = false → m1 a = m2 a) :
    writeCtx m1 d pc regs a = writeCtx m2 d pc regs a := by
  unfold writeCtx
  have hBnd : ∀ k : Nat, k < 32 → (ctxBase d + BitVec.ofNat 64 (8 * k)).toNat + 8 < 2 ^ 64 := fun k hk => by
    cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have h0B : (ctxBase d).toNat + 8 < 2 ^ 64 := by cases d <;> decide
  refine writeU64_congr_cover h0B fun c0 =>
    writeU64_congr_cover (hBnd 31 (by decide)) fun c31 =>
    writeU64_congr_cover (hBnd 30 (by decide)) fun c30 =>
    writeU64_congr_cover (hBnd 29 (by decide)) fun c29 =>
    writeU64_congr_cover (hBnd 28 (by decide)) fun c28 =>
    writeU64_congr_cover (hBnd 27 (by decide)) fun c27 =>
    writeU64_congr_cover (hBnd 26 (by decide)) fun c26 =>
    writeU64_congr_cover (hBnd 25 (by decide)) fun c25 =>
    writeU64_congr_cover (hBnd 24 (by decide)) fun c24 =>
    writeU64_congr_cover (hBnd 23 (by decide)) fun c23 =>
    writeU64_congr_cover (hBnd 22 (by decide)) fun c22 =>
    writeU64_congr_cover (hBnd 21 (by decide)) fun c21 =>
    writeU64_congr_cover (hBnd 20 (by decide)) fun c20 =>
    writeU64_congr_cover (hBnd 19 (by decide)) fun c19 =>
    writeU64_congr_cover (hBnd 18 (by decide)) fun c18 =>
    writeU64_congr_cover (hBnd 17 (by decide)) fun c17 =>
    writeU64_congr_cover (hBnd 16 (by decide)) fun c16 =>
    writeU64_congr_cover (hBnd 15 (by decide)) fun c15 =>
    writeU64_congr_cover (hBnd 14 (by decide)) fun c14 =>
    writeU64_congr_cover (hBnd 13 (by decide)) fun c13 =>
    writeU64_congr_cover (hBnd 12 (by decide)) fun c12 =>
    writeU64_congr_cover (hBnd 11 (by decide)) fun c11 =>
    writeU64_congr_cover (hBnd 10 (by decide)) fun c10 =>
    writeU64_congr_cover (hBnd 9 (by decide)) fun c9 =>
    writeU64_congr_cover (hBnd 8 (by decide)) fun c8 =>
    writeU64_congr_cover (hBnd 7 (by decide)) fun c7 =>
    writeU64_congr_cover (hBnd 6 (by decide)) fun c6 =>
    writeU64_congr_cover (hBnd 5 (by decide)) fun c5 =>
    writeU64_congr_cover (hBnd 4 (by decide)) fun c4 =>
    writeU64_congr_cover (hBnd 3 (by decide)) fun c3 =>
    writeU64_congr_cover (hBnd 2 (by decide)) fun c2 =>
    writeU64_congr_cover (hBnd 1 (by decide)) fun c1 => h ?_
  rw [← Bool.not_eq_true, inCtx_iff]
  cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at * <;> omega

/-! ### Direct M-Mode Execution Engine (Save Context, Rearm CLINT, Restore Context + `mret`) -/

/-- Minimal M-mode execution invariant shared by save, rearm, and restore sequences. -/
structure MModeBase (m : ClintState) : Prop where
  priv    : m.irq.base.privMode = PRIV_M
  mieOff  : m.irq.base.mstatus.getLsbD 3 = false
  mprvOff : m.irq.base.mstatus.getLsbD 17 = false
  pmp     : stage3PmpActive m.irq.base
  rom     : RRRomLoaded m.irq.base.mem
  x0      : m.irq.base.regs 0#5 = 0#64
  halted  : m.irq.base.halted = false
  trapped : m.irq.base.trapped = false
  soft    : m.irq.soft = 0#64
  msip    : m.msip = 0#1

private theorem rrRomInstr_some {i : Nat} {ins : Stage3Instr} (h : rrRomInstr i = some ins) :
    i < 322 ∧ decodeStage3 (rrRomWord i) = ins := by
  unfold rrRomInstr at h
  cases hlt : (i / 322).beq 0
  · rw [hlt] at h; cases h
  · rw [hlt] at h
    have hi : i < 322 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 322)).mp (Nat.beq_eq.mp hlt)
    have hEq := rrRomInstr_eq_decode ⟨i, hi⟩
    unfold rrRomInstr at hEq; dsimp only at hEq; rw [hlt] at hEq
    simp only [Bool.cond_true, Option.some.injEq] at h hEq
    exact ⟨hi, hEq.symm.trans h⟩

private theorem rrPcOf_bounds {i : Nat} (hi : i < 322) (j : Nat) (hj : j < 4) :
    0x80000000 ≤ (rrPcOf i + BitVec.ofNat 64 j).toNat ∧ (rrPcOf i + BitVec.ofNat 64 j).toNat < 0x80000508 := by
  unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem rrPcOf_succ (i : Nat) (_hi : i < 322) : rrPcOf i + 4#64 = rrPcOf (i + 1) := by
  unfold rrPcOf; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem rrPcOf_aligned (i : Nat) (_hi : i < 322) : jumpMisaligned (rrPcOf i) = false := by
  unfold jumpMisaligned rrPcOf
  rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
  omega

private theorem rr_pmp_active_rom_or_vault (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64}
    (ha : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80002000) (mask : BitVec 8) :
    pmpAllow8 st PRIV_M a mask = true := by
  obtain ⟨c, a0, a1, a2, a3, a4, a5, a6, a7⟩ := hp
  unfold pmpAllow8 pmpAllow8Raw; rw [c, a0, a1, a2, a3, a4, a5, a6, a7]; dsimp only
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = inMModeRom a := by
    change napotMatch STAGE1_PMPADDR0 a = inMModeRom a; exact stage1_napot0_iff a
  have hm1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = inVault a := by
    change napotMatch STAGE1_PMPADDR1 a = inVault a; exact stage1_napot1_iff a
  rw [hm0, hm1]
  by_cases h1 : a.toNat < 0x80001000
  · have hR : inMModeRom a = true := by
      unfold inMModeRom; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
    rw [hR]; rfl
  · have hR : inMModeRom a = false := by
      unfold inMModeRom; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
    have hV : inVault a = true := by
      unfold inVault; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
    rw [hR, hV]; rfl

private theorem rr_pmp_active_outside_dram (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64}
    (ha : a.toNat < 0x80000000) (mask : BitVec 8) : pmpAllow8 st PRIV_M a mask = true := by
  obtain ⟨c, a0, a1, a2, a3, a4, a5, a6, a7⟩ := hp
  unfold pmpAllow8 pmpAllow8Raw; rw [c, a0, a1, a2, a3, a4, a5, a6, a7]; dsimp only
  have hm0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
    change napotMatch STAGE1_PMPADDR0 a = false; rw [stage1_napot0_iff]
    unfold inMModeRom; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = false := by
    change napotMatch STAGE1_PMPADDR1 a = false; rw [stage1_napot1_iff]
    unfold inVault; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = false := by
    change napotMatch STAGE1_PMPADDR2 a = false; rw [stage1_napot2_iff]
    unfold inUCode; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm3 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = false := by
    change napotMatch STAGE1_PMPADDR3 a = false; rw [stage1_napot3_iff]
    unfold inUData; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = false := by
    change napotMatch STAGE3_PMPADDR4 a = false; rw [stage3_napot4_iff]
    unfold inDomBCode; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm5 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 40 8) STAGE3_PMPADDR4 STAGE3_PMPADDR5 a = false := by
    change napotMatch STAGE3_PMPADDR5 a = false; rw [stage3_napot5_iff]
    unfold inDomBData; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm6 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 48 8) STAGE3_PMPADDR5 STAGE3_PMPADDR6 a = false := by
    change napotMatch STAGE3_PMPADDR6 a = false; rw [stage3_napot6_iff]
    unfold inStage3Pt; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  have hm7 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 56 8) STAGE3_PMPADDR6 STAGE3_PMPADDR7 a = false := rfl
  rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]; rfl

private theorem rr_pmp_active_range_vault (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 4 ∨ w = 8) (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + w ≤ 0x80002000) (mask : BitVec 8) :
    pmpAllow8Range st PRIV_M a w mask = true := by
  have hb : ∀ j, j < w → 0x80000000 ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < 0x80002000 := by
    intro j hj; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80002000 := by omega
  have hnap : PmpNapotOnly st.pmpcfg0 := stage3Pmp_napotOnly st hp
  rcases hw with rfl | rfl | rfl
  · exact rr_pmp_active_rom_or_vault st hp h0 mask
  · simp [pmpAllow8Range, rr_pmp_active_rom_or_vault st hp h0, rr_pmp_active_rom_or_vault st hp (hb 1 (by omega)),
          rr_pmp_active_rom_or_vault st hp (hb 2 (by omega)), rr_pmp_active_rom_or_vault st hp (hb 3 (by omega))]
  · simp [pmpAllow8Range, pmpSplitsDword8_of_napotOnly st hnap,
          rr_pmp_active_rom_or_vault st hp h0, rr_pmp_active_rom_or_vault st hp (hb 1 (by omega)),
          rr_pmp_active_rom_or_vault st hp (hb 2 (by omega)), rr_pmp_active_rom_or_vault st hp (hb 3 (by omega)),
          rr_pmp_active_rom_or_vault st hp (hb 4 (by omega)), rr_pmp_active_rom_or_vault st hp (hb 5 (by omega)),
          rr_pmp_active_rom_or_vault st hp (hb 6 (by omega)), rr_pmp_active_rom_or_vault st hp (hb 7 (by omega))]

private theorem rr_pmp_active_range_low (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 4 ∨ w = 8) (h2 : a.toNat + w ≤ 0x80000000) (mask : BitVec 8) :
    pmpAllow8Range st PRIV_M a w mask = true := by
  have hb : ∀ j, j < w → (a + BitVec.ofNat 64 j).toNat < 0x80000000 := by
    intro j hj; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 : a.toNat < 0x80000000 := by omega
  have hnap : PmpNapotOnly st.pmpcfg0 := stage3Pmp_napotOnly st hp
  rcases hw with rfl | rfl | rfl
  · exact rr_pmp_active_outside_dram st hp h0 mask
  · simp [pmpAllow8Range, rr_pmp_active_outside_dram st hp h0, rr_pmp_active_outside_dram st hp (hb 1 (by omega)),
          rr_pmp_active_outside_dram st hp (hb 2 (by omega)), rr_pmp_active_outside_dram st hp (hb 3 (by omega))]
  · simp [pmpAllow8Range, pmpSplitsDword8_of_napotOnly st hnap,
          rr_pmp_active_outside_dram st hp h0, rr_pmp_active_outside_dram st hp (hb 1 (by omega)),
          rr_pmp_active_outside_dram st hp (hb 2 (by omega)), rr_pmp_active_outside_dram st hp (hb 3 (by omega)),
          rr_pmp_active_outside_dram st hp (hb 4 (by omega)), rr_pmp_active_outside_dram st hp (hb 5 (by omega)),
          rr_pmp_active_outside_dram st hp (hb 6 (by omega)), rr_pmp_active_outside_dram st hp (hb 7 (by omega))]

private theorem rr_inDramRange_of_bounds {a : BitVec 64} {w : Nat} (hw : w = 1 ∨ w = 4 ∨ w = 8)
    (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + w ≤ 0x80010000) : inDramRange a w = true := by
  have hb : ∀ j, j < w → inDram (a + BitVec.ofNat 64 j) = true := by
    intro j hj
    show (0x80000000#64 ≤ a + BitVec.ofNat 64 j && a + BitVec.ofNat 64 j < 0x80010000#64) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h0 : inDram a = true := by have := hb 0 (by omega); rwa [BitVec.add_zero] at this
  rcases hw with rfl | rfl | rfl
  · exact h0
  · simp [inDramRange, h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]
  · simp [inDramRange, h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
          hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem rr_translate_mmode {st : Stage3State} (hM : st.privMode = PRIV_M) {va : BitVec 64} {w : Nat} {acc : MemAccess}
    (hp : pmpAllow8Range st PRIV_M va w (accessToPmpMask acc) = true) : translateStage3 st va w acc = .ok va := by
  cases st; dsimp only at hM hp; subst hM
  change (if pmpAllow8Range _ PRIV_M va w (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault) = TransResult.ok va
  rw [hp]; rfl

private theorem rr_taken_none_mmode {m : IrqState} (hM : m.base.privMode = PRIV_M)
    (hMie : m.base.mstatus.getLsbD 3 = false) (l : BitVec 3) : m.taken l = none := by
  unfold IrqState.taken irqOn; rw [hM, hMie]; rfl

private theorem rr_not_clint_of_dram {a : BitVec 64} (h : 0x80000000 ≤ a.toNat) (w : Nat) : clintAt a w = none := by
  unfold clintAt
  have hne : ∀ x : BitVec 64, x.toNat < 0x80000000 → a ≠ x := fun x hx e => by subst e; omega
  repeat' (first | split | rfl | exact absurd ‹_› (hne _ (by decide)))

private abbrev updBase (m : ClintState) (b : Stage3State) : ClintState :=
  { m with irq := { m.irq with base := b } }

private theorem rr_mmode_fetch {m : ClintState} (hb : MModeBase m) {idx : Nat} (hi : idx < 322)
    (hpc : m.irq.base.pc = rrPcOf idx) :
    PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord idx) := by
  have hbd := rrPcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hbd
  unfold PhysProofISA.Stage3Irq.fetchWord
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [hb.priv]; rfl
  rw [hBw, hpc, rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .exec) hb.priv
        (rr_pmp_active_range_vault { m.irq.base with mcycle := m.irq.base.mcycle + 1 } hb.pmp (.inr (.inl rfl)) hbd.1 (by omega) _)]
  dsimp only
  rw [rr_inDramRange_of_bounds (.inr (.inl rfl)) hbd.1 (by omega), hb.rom idx hi]; rfl

private theorem rr_mmode_exec {m : ClintState} (hb : MModeBase m) {idx : Nat} {ins : Stage3Instr}
    (hpc : m.irq.base.pc = rrPcOf idx) (hins : rrRomInstr idx = some ins)
    (hca : clintAccess m.irq.base = none) (hia : irqAccess m.irq.base = none) (i : Sample) :
    stepClint i m = updBase m (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord idx) ins) := by
  obtain ⟨hi, hDec⟩ := rrRomInstr_some hins
  have hbd := rrPcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hbd
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [hb.priv]; rfl
  have hS3 : stepStage3 m.irq.base = s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord idx) ins := by
    rw [stepStage3_eq_execBody m.irq.base _ (rrPcOf idx) (rrRomWord idx) hb.halted hBw
      (by rw [hpc]; exact rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hb.priv
            (rr_pmp_active_range_vault _ hb.pmp (.inr (.inl rfl)) hbd.1 (by omega) _))
      (rr_inDramRange_of_bounds (.inr (.inl rfl)) hbd.1 (by omega)) (hb.rom idx hi), hDec]
  rw [stepClint_of_none hca]; unfold stepIrq
  rw [hb.halted, rr_taken_none_mmode hb.priv hb.mieOff, hia, hS3]; rfl

private theorem rr_running_mmode {st : Stage3State} (hM : st.privMode = PRIV_M) (hMprv : st.mstatus.getLsbD 17 = false) :
    PhysProofISA.Stage3Clint.running st = { st with mcycle := st.mcycle + 1 } ∧
    (bumpDataWalk (PhysProofISA.Stage3Clint.running st)).dataView = { st with mcycle := st.mcycle + 1 } := by
  have h1 : PhysProofISA.Stage3Clint.running st = { st with mcycle := st.mcycle + 1 } := by
    unfold PhysProofISA.Stage3Clint.running bumpWalk; rw [hM]; rfl
  have h2 : bumpDataWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpDataWalk; rw [effectivePriv_of_mprv hMprv, hM]; rfl
  have h3 : ({ st with mcycle := st.mcycle + 1 } : Stage3State).dataView = { st with mcycle := st.mcycle + 1 } := by
    unfold Stage3State.dataView; rw [effectivePriv_of_mprv hMprv]
  exact ⟨h1, by rw [h1, h2, h3]⟩

private theorem rr_rom_writeU64_vault {mem : BitVec 64 → BitVec 8} (hRom : RRRomLoaded mem)
    {va val : BitVec 64} (hLo : 0x80001000 ≤ va.toNat) (hHi : va.toNat + 8 ≤ 0x80002000) :
    RRRomLoaded (writeU64 mem va val) := fun i hi => by
  have hb : ∀ j, j < 4 → writeU64 mem va val (rrPcOf i + BitVec.ofNat 64 j) = mem (rrPcOf i + BitVec.ofNat 64 j) := fun j hj => by
    have hpc := rrPcOf_bounds hi j hj
    exact writeU64_disj' (.inl (by omega)) (by omega) val
  have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU32; rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]; exact hRom i hi

private theorem rr_privM_lt_csrPriv (ms : BitVec 64) (c : BitVec 12) :
    decide (PRIV_M < csrPriv ms c) = false := by
  apply decide_eq_false
  rw [BitVec.lt_def, show PRIV_M.toNat = 3 from rfl]
  have := (csrPriv ms c).isLt; omega

/-- Generic M-mode `sd rs1 rs2 imm` writing to any aligned Vault slot (`0x8000_1000..0x8000_1FF8`). -/
private theorem mmode_sd_vault {m : ClintState} (hb : MModeBase m) {idx : Nat}
    {rs1 rs2 : BitVec 5} {imm : BitVec 12}
    (hpc : m.irq.base.pc = rrPcOf idx) (hins : rrRomInstr idx = some (.base (.sd rs1 rs2 imm)))
    {va : BitVec 64} (hva : readReg3 m.irq.base rs1 + imm.signExtend 64 = va)
    (hLo : 0x80001000 ≤ va.toNat) (hHi : va.toNat + 8 ≤ 0x80002000) (i : Sample) :
    stepClint i m = updBase m
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (idx + 1), mem := writeU64 m.irq.base.mem va (readReg3 m.irq.base rs2) } ∧
    MModeBase (stepClint i m) := by
  obtain ⟨hi, hDec⟩ := rrRomInstr_some hins
  have hFw := rr_mmode_fetch hb hi hpc
  obtain ⟨_, hDv⟩ := rr_running_mmode hb.priv hb.mprvOff
  have hPmp := rr_pmp_active_range_vault { m.irq.base with mcycle := m.irq.base.mcycle + 1 } hb.pmp (.inr (.inr rfl)) (by omega) hHi PMP_W
  have hTr := rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .write) hb.priv hPmp
  have hca : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
    rw [hDv, hva, hTr]; dsimp only; rw [rr_not_clint_of_dram (by omega)]; rfl
  have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hEq : stepClint i m = updBase m
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (idx + 1), mem := writeU64 m.irq.base.mem va (readReg3 m.irq.base rs2) } := by
    rw [rr_mmode_exec hb hpc hins hca hia i]; dsimp only [s3ExecBody, doStore3]
    have hR1 : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 = readReg3 m.irq.base rs1 := rfl
    have hR2 : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs2 = readReg3 m.irq.base rs2 := rfl
    have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
      unfold bumpDataWalk; rw [effectivePriv_of_mprv hb.mprvOff, hb.priv]; rfl
    have hdv1 : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
      unfold Stage3State.dataView; rw [effectivePriv_of_mprv hb.mprvOff]
    rw [hbd, hdv1, hR1, hR2, hva, hTr]; dsimp only
    rw [rr_inDramRange_of_bounds (.inr (.inr rfl)) (by omega) (by omega), hpc, rrPcOf_succ idx hi]; rfl
  exact ⟨hEq, by rw [hEq]; exact { hb with rom := rr_rom_writeU64_vault hb.rom hLo hHi }⟩

/-- Generic M-mode `ld rd rs1 imm` reading any aligned Vault slot (`0x8000_1000..0x8000_1FF8`). -/
private theorem mmode_ld_vault {m : ClintState} (hb : MModeBase m) {idx : Nat}
    {rd rs1 : BitVec 5} {imm : BitVec 12}
    (hpc : m.irq.base.pc = rrPcOf idx) (hins : rrRomInstr idx = some (.base (.ld rd rs1 imm)))
    {va : BitVec 64} (hva : readReg3 m.irq.base rs1 + imm.signExtend 64 = va)
    (hLo : 0x80001000 ≤ va.toNat) (hHi : va.toNat + 8 ≤ 0x80002000) (i : Sample) :
    stepClint i m = updBase m
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (readU64 m.irq.base.mem va) with pc := rrPcOf (idx + 1) } ∧
    MModeBase (stepClint i m) := by
  obtain ⟨hi, hDec⟩ := rrRomInstr_some hins
  have hFw := rr_mmode_fetch hb hi hpc
  obtain ⟨_, hDv⟩ := rr_running_mmode hb.priv hb.mprvOff
  have hPmp := rr_pmp_active_range_vault { m.irq.base with mcycle := m.irq.base.mcycle + 1 } hb.pmp (.inr (.inr rfl)) (by omega) hHi PMP_R
  have hTr := rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .read) hb.priv hPmp
  have hca : clintAccess m.irq.base = none := by
    unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
    rw [hDv, hva, hTr]; dsimp only; rw [rr_not_clint_of_dram (by omega)]; rfl
  have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hEq : stepClint i m = updBase m
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (readU64 m.irq.base.mem va) with pc := rrPcOf (idx + 1) } := by
    rw [rr_mmode_exec hb hpc hins hca hia i]; dsimp only [s3ExecBody, doLoad3]
    have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
      unfold bumpDataWalk; rw [effectivePriv_of_mprv hb.mprvOff, hb.priv]; rfl
    have hdv1 : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
      unfold Stage3State.dataView; rw [effectivePriv_of_mprv hb.mprvOff]
    have hR1 : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rs1 = readReg3 m.irq.base rs1 := rfl
    rw [hbd, hdv1, hR1, hva, hTr]; dsimp only
    rw [rr_inDramRange_of_bounds (.inr (.inr rfl)) (by omega) (by omega), hpc, rrPcOf_succ idx hi]; rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]; unfold writeReg3
  split
  · exact { hb with }
  · rename_i hNe
    have hNe0 : (0#5 == rd) = false := beq_false_of_ne fun e => hNe (by rw [← e]; rfl)
    exact { hb with x0 := by dsimp only; rw [hNe0]; exact hb.x0 }

private theorem mmode_csrrw_mscratch {m : ClintState} (hb : MModeBase m) {idx : Nat} {rd rs1 : BitVec 5}
    (hpc : m.irq.base.pc = rrPcOf idx) (hins : rrRomInstr idx = some (.base (.csrrw rd rs1 CSR_MSCRATCH))) (i : Sample) :
    stepClint i m = updBase m
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd m.irq.base.aux.mscratch with
          pc := rrPcOf (idx + 1), aux := { m.irq.base.aux with mscratch := readReg3 m.irq.base rs1 } } ∧
    MModeBase (stepClint i m) := by
  obtain ⟨hi, hDec⟩ := rrRomInstr_some hins
  have hFw := rr_mmode_fetch hb hi hpc
  have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hia : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hb.priv]; rfl
  have hEq : stepClint i m = updBase m
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd m.irq.base.aux.mscratch with
          pc := rrPcOf (idx + 1), aux := { m.irq.base.aux with mscratch := readReg3 m.irq.base rs1 } } := by
    rw [rr_mmode_exec hb hpc hins hca hia i]; dsimp only [s3ExecBody]
    have hOk : (decide (PRIV_M < csrPriv m.irq.base.mstatus CSR_MSCRATCH) || csrReadOnly CSR_MSCRATCH || !csrExists CSR_MSCRATCH) = false := by
      rw [rr_privM_lt_csrPriv]; rfl
    have hRd : ∀ st : Stage3State, readCsr3 st CSR_MSCRATCH = st.aux.mscratch := fun _ => rfl
    have hWr : ∀ st : Stage3State, ∀ v, writeCsr3 st CSR_MSCRATCH v = { st with aux := { st.aux with mscratch := v } } := fun _ _ => rfl
    have hAuxW : ∀ st : Stage3State, ∀ v, (writeReg3 st rd v).aux = st.aux := fun st v => by unfold writeReg3; split <;> rfl
    rw [hb.priv, hOk]; simp only [Bool.false_eq_true, ↓reduceIte, hRd, hWr, hAuxW]
    rw [hpc, rrPcOf_succ idx hi]; rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]; unfold writeReg3
  split
  · exact { hb with }
  · rename_i hNe
    have hNe0 : (0#5 == rd) = false := beq_false_of_ne fun e => hNe (by rw [← e]; rfl)
    exact { hb with x0 := by dsimp only; rw [hNe0]; exact hb.x0 }

private theorem mmode_csrrs_zero {m : ClintState} (hb : MModeBase m) {idx : Nat} {rd : BitVec 5} {csr : BitVec 12}
    (hcsr : csr = CSR_SATP ∨ csr = CSR_MEPC)
    (hpc : m.irq.base.pc = rrPcOf idx) (hins : rrRomInstr idx = some (.base (.csrrs rd x0 csr))) (i : Sample) :
    stepClint i m = updBase m
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (if csr = CSR_SATP then m.irq.base.satp else m.irq.base.mepc) with pc := rrPcOf (idx + 1) } ∧
    MModeBase (stepClint i m) := by
  obtain ⟨hi, hDec⟩ := rrRomInstr_some hins
  have hFw := rr_mmode_fetch hb hi hpc
  have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hia : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hb.priv]
    rcases hcsr with rfl | rfl <;> rfl
  have hEq : stepClint i m = updBase m
      { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (if csr = CSR_SATP then m.irq.base.satp else m.irq.base.mepc) with pc := rrPcOf (idx + 1) } := by
    rw [rr_mmode_exec hb hpc hins hca hia i]; dsimp only [s3ExecBody]
    rcases hcsr with rfl | rfl
    · rw [hb.priv, show (x0 != 0#5) = false from rfl, rr_privM_lt_csrPriv, hpc, rrPcOf_succ idx hi]; rfl
    · rw [hb.priv, show (x0 != 0#5) = false from rfl, rr_privM_lt_csrPriv, hpc, rrPcOf_succ idx hi]; rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]; unfold writeReg3
  split
  · exact { hb with }
  · rename_i hNe
    have hNe0 : (0#5 == rd) = false := beq_false_of_ne fun e => hNe (by rw [← e]; rfl)
    exact { hb with x0 := by dsimp only; rw [hNe0]; exact hb.x0 }

private theorem mmode_csrrw_mepc {m : ClintState} (hb : MModeBase m) {idx : Nat} {rs1 : BitVec 5}
    (hpc : m.irq.base.pc = rrPcOf idx) (hins : rrRomInstr idx = some (.base (.csrrw x0 rs1 CSR_MEPC))) (i : Sample) :
    stepClint i m = updBase m
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (idx + 1), mepc := legalEpc (readReg3 m.irq.base rs1) } ∧
    MModeBase (stepClint i m) := by
  obtain ⟨hi, hDec⟩ := rrRomInstr_some hins
  have hFw := rr_mmode_fetch hb hi hpc
  have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
  have hia : irqAccess m.irq.base = none := by
    unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hb.priv]; rfl
  have hEq : stepClint i m = updBase m
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (idx + 1), mepc := legalEpc (readReg3 m.irq.base rs1) } := by
    rw [rr_mmode_exec hb hpc hins hca hia i]; dsimp only [s3ExecBody]
    rw [hb.priv, rr_privM_lt_csrPriv, hpc, rrPcOf_succ idx hi]; rfl
  exact ⟨hEq, by rw [hEq]; exact { hb with }⟩

private theorem mmode_mret_step {m : ClintState} (hb : MModeBase m)
    (hpc : m.irq.base.pc = rrPcOf 294) (hms : m.irq.base.mstatus = 0x0000000A00000000#64) (i : Sample) :
    stepClint i m = updBase m
      { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := legalEpc m.irq.base.mepc, privMode := PRIV_U, mstatus := 0x0000000A00000080#64 } := by
  have hins : rrRomInstr 294 = some (.base .mret) := rfl
  have hFw := rr_mmode_fetch hb (by decide) hpc
  have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [(rrRomInstr_some hins).2]; rfl
  have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [(rrRomInstr_some hins).2]; rfl
  rw [rr_mmode_exec hb hpc hins hca hia i]; dsimp only [s3ExecBody]
  rw [hb.priv, hms]
  have hmretM : mstatusMret 0x0000000A00000000#64 = 0x0000000A00000080#64 := by decide
  have hmpp : (0x0000000A00000000#64 : BitVec 64).extractLsb' 11 2 = PRIV_U := by decide
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmretM, hmpp]

/-- Number of entry + save instructions from `RR_TRAP_HANDLER_PC` (`102`) to `dispatch` (`145`). -/
def nSave : Dom → Nat
  | .A => 41
  | .B => 40

private theorem rr_runClint_succ (n : Nat) (smps : Nat → Sample) (m : ClintState) :
    runClint (n + 1) smps m = runClint n (fun k => smps (k + 1)) (stepClint (smps 0) m) := rfl

private theorem rr_runClint_add (a b : Nat) (smps : Nat → Sample) (m : ClintState) :
    runClint (a + b) smps m = runClint b (fun k => smps (a + k)) (runClint a smps m) :=
  PhysProofOS.PreemptStrict.runClint_add a b smps m

private theorem mmode_save_regs_runs (d : Dom) {m : ClintState} (hb : MModeBase m)
    (hpc : m.irq.base.pc = rrPcOf 111) (ht6 : m.irq.base.regs t6 = ctxBase d)
    (origRegs : BitVec 5 → BitVec 64) (hOrig : ∀ r, r ≠ t6 → m.irq.base.regs r = origRegs r)
    (hOrigT6 : m.irq.base.aux.mscratch = origRegs t6) (smps : Nat → Sample) :
    let m' := runClint 34 smps m
    MModeBase m' ∧
    m'.irq.base.pc = rrPcOf 145 ∧
    m'.irq.base.mem = writeCtx m.irq.base.mem d m.irq.base.mepc origRegs ∧
    m'.irq.base.regs t6 = ctxBase d ∧
    m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.satp = m.irq.base.satp ∧
    m'.irq.base.mstatus = m.irq.base.mstatus ∧
    m'.irq.base.mtvec = m.irq.base.mtvec ∧
    m'.irq.base.mepc = m.irq.base.mepc ∧
    m'.irq.base.mcause = m.irq.base.mcause ∧
    m'.irq.base.mtval = m.irq.base.mtval ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ∧
    m'.irq.mie = m.irq.mie ∧
    m'.mtimecmp = m.mtimecmp ∧ m'.offset = m.offset ∧
    (∀ k, k < 34 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 34 → (runClint k smps m).irq.base.satp = m.irq.base.satp ∧
      ∀ a, inCtx d a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a) := by
  -- Step-by-step induction helper for a single Vault store in `inCtx d`
  have stepSd : ∀ (idx : Nat) (rs : BitVec 5) (off : BitVec 12) (off64 : BitVec 64)
      (hins : rrRomInstr idx = some (.base (.sd t6 rs off)))
      (hoff : off.signExtend 64 = off64) (hoffLe : off64.toNat ≤ 248)
      (st : ClintState) (hst : MModeBase st) (hstPc : st.irq.base.pc = rrPcOf idx) (hstT6 : st.irq.base.regs t6 = ctxBase d)
      (i : Sample),
      stepClint i st = updBase st
        { st.irq.base with mcycle := st.irq.base.mcycle + 1, pc := rrPcOf (idx + 1), mem := writeU64 st.irq.base.mem (ctxBase d + off64) (readReg3 st.irq.base rs) } ∧
      MModeBase (stepClint i st) ∧
      (∀ a, inCtx d a = false → (stepClint i st).irq.base.mem a = st.irq.base.mem a) := by
    intro idx rs off off64 hins hoff hoffLe st hst hstPc hstT6 i
    have hva : readReg3 st.irq.base t6 + off.signExtend 64 = ctxBase d + off64 := by
      unfold readReg3; rw [show (t6 == 0#5) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hstT6, hoff]
    have hB : 0x80001100 ≤ (ctxBase d + off64).toNat ∧ (ctxBase d + off64).toNat + 8 ≤ 0x80001300 := by
      cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    obtain ⟨hEq, hMb⟩ := mmode_sd_vault hst hstPc hins hva (by omega) (by omega) i
    refine ⟨hEq, hMb, fun a ha => ?_⟩
    rw [hEq]; dsimp only
    have hOut : a.toNat < (ctxBase d).toNat ∨ (ctxBase d).toNat + 256 ≤ a.toNat := by
      have h := (inCtx_iff d a).mpr
      cases d with
      | A =>
        dsimp only [ctxBase, RR_CTX_A_BASE] at h ⊢
        have hna : ¬ (0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200) := fun x => by have := h x; rw [ha] at this; cases this
        simp only [BitVec.toNat_ofNat]; omega
      | B =>
        dsimp only [ctxBase, RR_CTX_B_BASE] at h ⊢
        have hna : ¬ (0x80001200 ≤ a.toNat ∧ a.toNat < 0x80001300) := fun x => by have := h x; rw [ha] at this; cases this
        simp only [BitVec.toNat_ofNat]; omega
    exact writeU64_disj' (by cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hOut ⊢ <;> omega) (by omega) _
  -- Fold the 30 register stores `111..140`, then `141..144`
  have hStep : ∀ (n : Nat) (st : ClintState) (smps' : Nat → Sample),
      MModeBase st → st.irq.base.pc = rrPcOf (111 + n) → n ≤ 30 → st.irq.base.regs t6 = ctxBase d →
      (∀ r, r ≠ t6 → st.irq.base.regs r = origRegs r) →
      (∀ a, inCtx d a = false → st.irq.base.mem a = m.irq.base.mem a) →
      let st' := runClint (30 - n) smps' st
      MModeBase st' ∧ st'.irq.base.pc = rrPcOf 141 ∧
      st'.irq.base.regs = st.irq.base.regs ∧
      st'.irq.base.aux = st.irq.base.aux ∧
      st'.irq.base.satp = st.irq.base.satp ∧
      st'.irq.base.mstatus = st.irq.base.mstatus ∧
      st'.irq.base.mtvec = st.irq.base.mtvec ∧
      st'.irq.base.mepc = st.irq.base.mepc ∧
      st'.irq.base.mcause = st.irq.base.mcause ∧
      st'.irq.base.mtval = st.irq.base.mtval ∧
      st'.irq.base.uartTx = st.irq.base.uartTx ∧
      st'.irq.mie = st.irq.mie ∧
      st'.mtimecmp = st.mtimecmp ∧ st'.offset = st.offset ∧
      (∀ k, k < 30 - n → (runClint k smps' st).irq.base.privMode = PRIV_M ∧ (runClint k smps' st).irq.base.halted = false) ∧
      (∀ k, k ≤ 30 - n → (runClint k smps' st).irq.base.satp = st.irq.base.satp ∧
        ∀ a, inCtx d a = false → (runClint k smps' st).irq.base.mem a = st.irq.base.mem a) := by
    intro n
    have hInd : ∀ (rem : Nat), rem ≤ 30 → ∀ (st : ClintState) (smps' : Nat → Sample),
        MModeBase st → st.irq.base.pc = rrPcOf (141 - rem) → st.irq.base.regs t6 = ctxBase d →
        let st' := runClint rem smps' st
        MModeBase st' ∧ st'.irq.base.pc = rrPcOf 141 ∧
        st'.irq.base.regs = st.irq.base.regs ∧
        st'.irq.base.aux = st.irq.base.aux ∧
        st'.irq.base.satp = st.irq.base.satp ∧
        st'.irq.base.mstatus = st.irq.base.mstatus ∧
        st'.irq.base.mtvec = st.irq.base.mtvec ∧
        st'.irq.base.mepc = st.irq.base.mepc ∧
        st'.irq.base.mcause = st.irq.base.mcause ∧
        st'.irq.base.mtval = st.irq.base.mtval ∧
        st'.irq.base.uartTx = st.irq.base.uartTx ∧
        st'.irq.mie = st.irq.mie ∧
        st'.mtimecmp = st.mtimecmp ∧ st'.offset = st.offset ∧
        (∀ k, k < rem → (runClint k smps' st).irq.base.privMode = PRIV_M ∧ (runClint k smps' st).irq.base.halted = false) ∧
        (∀ k, k ≤ rem → (runClint k smps' st).irq.base.satp = st.irq.base.satp ∧
          ∀ a, inCtx d a = false → (runClint k smps' st).irq.base.mem a = st.irq.base.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro _ st _ hst hpc _
        exact ⟨hst, hpc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun _ h => absurd h (Nat.not_lt_zero _),
          fun k hk => by cases Nat.le_zero.mp hk; exact ⟨rfl, fun _ _ => rfl⟩⟩
      | succ rem ih =>
        intro hle st smps' hst hpc ht6'
        have hIdx : 141 - (rem + 1) < 141 ∧ 111 ≤ 141 - (rem + 1) := by omega
        let idx := 141 - (rem + 1)
        let rIdx : Nat := idx - 110
        have hrBnd : 1 ≤ rIdx ∧ rIdx ≤ 30 := by omega
        have hInsAll : ∀ j : Fin 30, rrRomInstr (111 + j.val) =
            some (.base (.sd t6 (BitVec.ofNat 5 (j.val + 1)) (BitVec.ofNat 12 (8 * (j.val + 1))))) := by
          decide +kernel
        have hins : rrRomInstr idx = some (.base (.sd t6 (BitVec.ofNat 5 rIdx) (BitVec.ofNat 12 (8 * rIdx)))) := by
          have := hInsAll ⟨rIdx - 1, by omega⟩
          rwa [show 111 + (rIdx - 1) = idx by omega, show rIdx - 1 + 1 = rIdx by omega] at this
        have hoff : (BitVec.ofNat 12 (8 * rIdx)).signExtend 64 = BitVec.ofNat 64 (8 * rIdx) := by
          rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega))]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        obtain ⟨hEq1, hMb1, hOut1⟩ := stepSd idx (BitVec.ofNat 5 rIdx) (BitVec.ofNat 12 (8 * rIdx)) (BitVec.ofNat 64 (8 * rIdx))
          hins hoff (by simp only [BitVec.toNat_ofNat]; omega) st hst hpc ht6' (smps' 0)
        have h1Pc : (stepClint (smps' 0) st).irq.base.pc = rrPcOf (141 - rem) := by
          rw [hEq1]; dsimp only; congr 1; omega
        have h1T6 : (stepClint (smps' 0) st).irq.base.regs t6 = ctxBase d := by rw [hEq1]; exact ht6'
        obtain ⟨hMbR, hPcR, hRegsR, hAuxR, hSatpR, hMsR, hMtvecR, hMepcR, hMcauseR, hMtvalR, hUartR, hMieR, hCmpR, hOffR, hModeR, hMemR⟩ :=
          ih (by omega) (stepClint (smps' 0) st) (fun k => smps' (k + 1)) hMb1 h1Pc h1T6
        refine ⟨hMbR, hPcR, hRegsR.trans (by rw [hEq1]), hAuxR.trans (by rw [hEq1]),
          hSatpR.trans (by rw [hEq1]), hMsR.trans (by rw [hEq1]), hMtvecR.trans (by rw [hEq1]),
          hMepcR.trans (by rw [hEq1]), hMcauseR.trans (by rw [hEq1]), hMtvalR.trans (by rw [hEq1]),
          hUartR.trans (by rw [hEq1]), hMieR.trans (by rw [hEq1]), hCmpR.trans (by rw [hEq1]),
          hOffR.trans (by rw [hEq1]), fun k hk => ?_, fun k hk => ?_⟩
        · cases k with
          | zero => exact ⟨hst.priv, hst.halted⟩
          | succ k => exact hModeR k (Nat.lt_of_succ_lt_succ hk)
        · cases k with
          | zero => exact ⟨rfl, fun _ _ => rfl⟩
          | succ k =>
            have hk' := hMemR k (Nat.le_of_succ_le_succ hk)
            exact ⟨hk'.1.trans (by rw [hEq1]), fun a ha => (hk'.2 a ha).trans (hOut1 a ha)⟩
    intro st smps' hst hpc hn ht6' _ _
    have h := hInd (30 - n) (by omega) st smps' hst (by rwa [show 141 - (30 - n) = 111 + n by omega]) ht6'
    exact h
  -- Exact memory after 30 stores: fold `writeU64` over `r = 1..30`
  have hMem30 : (runClint 30 smps m).irq.base.mem =
      let b := ctxBase d
      let mm := m.irq.base.mem
      let mm := writeU64 mm (b + 8#64)   (origRegs 1#5)
      let mm := writeU64 mm (b + 16#64)  (origRegs 2#5)
      let mm := writeU64 mm (b + 24#64)  (origRegs 3#5)
      let mm := writeU64 mm (b + 32#64)  (origRegs 4#5)
      let mm := writeU64 mm (b + 40#64)  (origRegs 5#5)
      let mm := writeU64 mm (b + 48#64)  (origRegs 6#5)
      let mm := writeU64 mm (b + 56#64)  (origRegs 7#5)
      let mm := writeU64 mm (b + 64#64)  (origRegs 8#5)
      let mm := writeU64 mm (b + 72#64)  (origRegs 9#5)
      let mm := writeU64 mm (b + 80#64)  (origRegs 10#5)
      let mm := writeU64 mm (b + 88#64)  (origRegs 11#5)
      let mm := writeU64 mm (b + 96#64)  (origRegs 12#5)
      let mm := writeU64 mm (b + 104#64) (origRegs 13#5)
      let mm := writeU64 mm (b + 112#64) (origRegs 14#5)
      let mm := writeU64 mm (b + 120#64) (origRegs 15#5)
      let mm := writeU64 mm (b + 128#64) (origRegs 16#5)
      let mm := writeU64 mm (b + 136#64) (origRegs 17#5)
      let mm := writeU64 mm (b + 144#64) (origRegs 18#5)
      let mm := writeU64 mm (b + 152#64) (origRegs 19#5)
      let mm := writeU64 mm (b + 160#64) (origRegs 20#5)
      let mm := writeU64 mm (b + 168#64) (origRegs 21#5)
      let mm := writeU64 mm (b + 176#64) (origRegs 22#5)
      let mm := writeU64 mm (b + 184#64) (origRegs 23#5)
      let mm := writeU64 mm (b + 192#64) (origRegs 24#5)
      let mm := writeU64 mm (b + 200#64) (origRegs 25#5)
      let mm := writeU64 mm (b + 208#64) (origRegs 26#5)
      let mm := writeU64 mm (b + 216#64) (origRegs 27#5)
      let mm := writeU64 mm (b + 224#64) (origRegs 28#5)
      let mm := writeU64 mm (b + 232#64) (origRegs 29#5)
      writeU64 mm (b + 240#64) (origRegs 30#5) := by
    have hOne : ∀ (k : Nat) (hk : k < 30) (st : ClintState) (i : Sample),
        MModeBase st → st.irq.base.pc = rrPcOf (111 + k) → st.irq.base.regs t6 = ctxBase d →
        (∀ r, r ≠ t6 → st.irq.base.regs r = origRegs r) →
        (stepClint i st).irq.base.mem = writeU64 st.irq.base.mem (ctxBase d + BitVec.ofNat 64 (8 * (k + 1))) (origRegs (BitVec.ofNat 5 (k + 1))) ∧
        MModeBase (stepClint i st) ∧ (stepClint i st).irq.base.pc = rrPcOf (111 + (k + 1)) ∧
        (stepClint i st).irq.base.regs t6 = ctxBase d ∧ (∀ r, r ≠ t6 → (stepClint i st).irq.base.regs r = origRegs r) := by
      intro k hk st i hst hstPc hstT6 hstR
      have hInsAll : ∀ j : Fin 30, rrRomInstr (111 + j.val) =
          some (.base (.sd t6 (BitVec.ofNat 5 (j.val + 1)) (BitVec.ofNat 12 (8 * (j.val + 1))))) := by decide +kernel
      have hoff : (BitVec.ofNat 12 (8 * (k + 1))).signExtend 64 = BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega))]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      obtain ⟨hEq, hMb, _⟩ := stepSd (111 + k) (BitVec.ofNat 5 (k + 1)) (BitVec.ofNat 12 (8 * (k + 1))) (BitVec.ofNat 64 (8 * (k + 1)))
        (hInsAll ⟨k, hk⟩) hoff (by simp only [BitVec.toNat_ofNat]; omega) st hst hstPc hstT6 i
      have hRd : readReg3 st.irq.base (BitVec.ofNat 5 (k + 1)) = origRegs (BitVec.ofNat 5 (k + 1)) := by
        unfold readReg3
        have hNe0 : (BitVec.ofNat 5 (k + 1) == 0#5) = false := beq_false_of_ne fun e => by
          have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
        have hNe31 : BitVec.ofNat 5 (k + 1) ≠ t6 := fun e => by
          have := congrArg BitVec.toNat e; unfold t6 at this; simp only [BitVec.toNat_ofNat] at this; omega
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte]; exact hstR _ hNe31
      refine ⟨by rw [hEq, hRd], hMb, by rw [hEq]; congr 1, by rw [hEq]; exact hstT6, fun r hr => by rw [hEq]; exact hstR r hr⟩
    -- Apply hOne 30 times cleanly via helper loop
    let rec go : ∀ (n : Nat) (hn : n ≤ 30) (st : ClintState) (smps' : Nat → Sample),
        MModeBase st → st.irq.base.pc = rrPcOf (111 + (30 - n)) → st.irq.base.regs t6 = ctxBase d →
        (∀ r, r ≠ t6 → st.irq.base.regs r = origRegs r) →
        (runClint n smps' st).irq.base.mem =
          (List.range n).foldl (fun acc j => writeU64 acc (ctxBase d + BitVec.ofNat 64 (8 * (30 - n + j + 1))) (origRegs (BitVec.ofNat 5 (30 - n + j + 1)))) st.irq.base.mem := by
      intro n
      cases n with
      | zero => intro _ st _ _ _ _ _; rfl
      | succ n =>
        intro hn st smps' hst hstPc hstT6 hstR
        obtain ⟨hM1, hMb1, hPc1, hT61, hR1⟩ := hOne (30 - (n + 1)) (by omega) st (smps' 0) hst hstPc hstT6 hstR
        have ih := go n (by omega) (stepClint (smps' 0) st) (fun k => smps' (k + 1)) hMb1
          (by rw [hPc1]; congr 1; omega) hT61 hR1
        rw [rr_runClint_succ, ih, hM1]
        have hRange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := List.range_succ_eq_map (n := n)
        rw [hRange, List.foldl_cons, List.foldl_map]
        have hZ : 30 - (n + 1) + 0 + 1 = 30 - (n + 1) + 1 := by omega
        rw [hZ]
        congr 1; funext acc j; congr 2 <;> (congr 1; omega)
    have hG := go 30 (Nat.le_refl 30) m smps hb hpc ht6 hOrig
    rw [hG]; rfl
  -- Compose 30 stores + steps 141, 142, 143, 144
  obtain ⟨hMb30, hPc30, hRegs30, hAux30, hSatp30, hMs30, hMtvec30, hMepc30, hMcause30, hMtval30, hUart30, hMie30, hCmp30, hOff30, hMode30, hOut30⟩ :=
    hStep 0 m smps hb hpc (by decide) ht6 hOrig (fun _ _ => rfl)
  have hSub0 : 30 - 0 = 30 := rfl
  rw [hSub0] at hMb30 hPc30 hRegs30 hAux30 hSatp30 hMs30 hMtvec30 hMepc30 hMcause30 hMtval30 hUart30 hMie30 hCmp30 hOff30 hMode30 hOut30
  have h34split : runClint 34 smps m =
      stepClint (smps 33) (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) (runClint 30 smps m)))) := by
    rw [show (34 : Nat) = 30 + 4 by decide, rr_runClint_add]; rfl
  have h31split : runClint 31 smps m = stepClint (smps 30) (runClint 30 smps m) := by
    rw [show (31 : Nat) = 30 + 1 by decide, rr_runClint_add]; rfl
  have h32split : runClint 32 smps m = stepClint (smps 31) (stepClint (smps 30) (runClint 30 smps m)) := by
    rw [show (32 : Nat) = 30 + 2 by decide, rr_runClint_add]; rfl
  have h33split : runClint 33 smps m = stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) (runClint 30 smps m))) := by
    rw [show (33 : Nat) = 30 + 3 by decide, rr_runClint_add]; rfl
  have h30out : (runClint 30 smps m).irq.base.satp = m.irq.base.satp ∧
      ∀ a, inCtx d a = false → (runClint 30 smps m).irq.base.mem a = m.irq.base.mem a := hOut30 30 (Nat.le_refl _)
  -- Step 141..144 on opaque m30
  have hTail : ∀ (m30 : ClintState),
      MModeBase m30 → m30.irq.base.pc = rrPcOf 141 → m30.irq.base.regs = m.irq.base.regs →
      m30.irq.base.aux = m.irq.base.aux → m30.irq.base.satp = m.irq.base.satp →
      m30.irq.base.mstatus = m.irq.base.mstatus → m30.irq.base.mtvec = m.irq.base.mtvec →
      m30.irq.base.mepc = m.irq.base.mepc → m30.irq.base.mcause = m.irq.base.mcause →
      m30.irq.base.mtval = m.irq.base.mtval → m30.irq.base.uartTx = m.irq.base.uartTx →
      m30.irq.mie = m.irq.mie → m30.mtimecmp = m.mtimecmp → m30.offset = m.offset →
      (∀ a, inCtx d a = false → m30.irq.base.mem a = m.irq.base.mem a) →
      let m31 := stepClint (smps 30) m30
      let m32 := stepClint (smps 31) m31
      let m33 := stepClint (smps 32) m32
      let m34 := stepClint (smps 33) m33
      MModeBase m34 ∧ m34.irq.base.pc = rrPcOf 145 ∧
      m34.irq.base.mem = writeU64 (writeU64 m30.irq.base.mem (ctxBase d + 248#64) (origRegs t6)) (ctxBase d) m.irq.base.mepc ∧
      m34.irq.base.regs t6 = ctxBase d ∧ m34.irq.base.aux.mscratch = 0#64 ∧
      m34.irq.base.satp = m.irq.base.satp ∧ m34.irq.base.mstatus = m.irq.base.mstatus ∧
      m34.irq.base.mtvec = m.irq.base.mtvec ∧ m34.irq.base.mepc = m.irq.base.mepc ∧
      m34.irq.base.mcause = m.irq.base.mcause ∧ m34.irq.base.mtval = m.irq.base.mtval ∧
      m34.irq.base.uartTx = m.irq.base.uartTx ∧ m34.irq.mie = m.irq.mie ∧
      m34.mtimecmp = m.mtimecmp ∧ m34.offset = m.offset ∧
      (MModeBase m31 ∧ MModeBase m32 ∧ MModeBase m33) ∧
      (m31.irq.base.satp = m.irq.base.satp ∧ ∀ a, inCtx d a = false → m31.irq.base.mem a = m.irq.base.mem a) ∧
      (m32.irq.base.satp = m.irq.base.satp ∧ ∀ a, inCtx d a = false → m32.irq.base.mem a = m.irq.base.mem a) ∧
      (m33.irq.base.satp = m.irq.base.satp ∧ ∀ a, inCtx d a = false → m33.irq.base.mem a = m.irq.base.mem a) ∧
      (∀ a, inCtx d a = false → m34.irq.base.mem a = m.irq.base.mem a) := by
    intro m30 hMb30 hPc30 hRegs30 hAux30 hSatp30 hMs30 hMtvec30 hMepc30 hMcause30 hMtval30 hUart30 hMie30 hCmp30 hOff30 hMem30Out
    have hWrF : ∀ (st : Stage3State) (v : BitVec 64),
        (writeReg3 st t0 v).mem = st.mem ∧ (writeReg3 st t0 v).satp = st.satp ∧
        (writeReg3 st t0 v).mstatus = st.mstatus ∧ (writeReg3 st t0 v).mtvec = st.mtvec ∧
        (writeReg3 st t0 v).mepc = st.mepc ∧ (writeReg3 st t0 v).mcause = st.mcause ∧
        (writeReg3 st t0 v).mtval = st.mtval ∧ (writeReg3 st t0 v).uartTx = st.uartTx ∧
        (writeReg3 st t0 v).aux = st.aux ∧ (writeReg3 st t0 v).regs t6 = st.regs t6 ∧
        readReg3 (writeReg3 st t0 v) t0 = v := by
      intro st v; unfold readReg3 writeReg3
      simp only [show (t0 == 0#5) = false from rfl, show (t6 == t0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, and_self]
    -- 141: csrrw t0, x0, CSR_MSCRATCH
    obtain ⟨hEq31, hMb31⟩ := mmode_csrrw_mscratch hMb30 hPc30 (idx := 141) (rd := t0) (rs1 := x0) rfl (smps 30)
    have hF31 := hWrF { m30.irq.base with mcycle := m30.irq.base.mcycle + 1 } m30.irq.base.aux.mscratch
    have hPc31 : (stepClint (smps 30) m30).irq.base.pc = rrPcOf 142 := by rw [hEq31]
    have hT6_31 : (stepClint (smps 30) m30).irq.base.regs t6 = ctxBase d := by rw [hEq31]; exact hF31.2.2.2.2.2.2.2.2.2.1.trans (by rw [hRegs30]; exact ht6)
    have hT0_31 : readReg3 (stepClint (smps 30) m30).irq.base t0 = origRegs t6 := by rw [hEq31]; exact hF31.2.2.2.2.2.2.2.2.2.2.trans (by rw [hAux30]; exact hOrigT6)
    have hMem31 : (stepClint (smps 30) m30).irq.base.mem = m30.irq.base.mem := by rw [hEq31]; exact hF31.1
    -- 142: sd t6, t0, 248
    obtain ⟨hEq32, hMb32, hOut32⟩ := stepSd 142 t0 248#12 248#64 rfl (by decide) (by decide) _ hMb31 hPc31 hT6_31 (smps 31)
    have hPc32 : (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.pc = rrPcOf 143 := by rw [hEq32]
    -- 143: csrrs t0, x0, CSR_MEPC
    obtain ⟨hEq33, hMb33⟩ := mmode_csrrs_zero hMb32 (.inr rfl) hPc32 (idx := 143) (rd := t0) rfl (smps 32)
    have hF33 := hWrF { (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base with mcycle := (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.mcycle + 1 }
      (if CSR_MEPC = CSR_SATP then (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.satp else (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.mepc)
    have hPc33 : (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base.pc = rrPcOf 144 := by rw [hEq33]
    have hT6_33 : (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base.regs t6 = ctxBase d := by
      rw [hEq33]; exact hF33.2.2.2.2.2.2.2.2.2.1.trans (by rw [hEq32]; exact hT6_31)
    have hMepc32 : (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.mepc = m.irq.base.mepc := by
      rw [hEq32, hEq31]; exact hF31.2.2.2.2.1.trans hMepc30
    have hT0_33 : readReg3 (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base t0 = m.irq.base.mepc := by
      rw [hEq33]; exact hF33.2.2.2.2.2.2.2.2.2.2.trans (by rw [ite_eq_right (by decide)]; exact hMepc32)
    -- 144: sd t6, t0, 0
    obtain ⟨hEq34, hMb34, hOut34⟩ := stepSd 144 t0 0#12 0#64 rfl (by decide) (by decide) _ hMb33 hPc33 hT6_33 (smps 33)
    have hMem32 : (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.mem = writeU64 m30.irq.base.mem (ctxBase d + 248#64) (origRegs t6) := by
      rw [hEq32, hMem31, hT0_31]
    have hMem33 : (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base.mem = writeU64 m30.irq.base.mem (ctxBase d + 248#64) (origRegs t6) := by
      rw [hEq33]; exact hF33.1.trans hMem32
    have hSatp31 : (stepClint (smps 30) m30).irq.base.satp = m.irq.base.satp := by rw [hEq31]; exact hF31.2.1.trans hSatp30
    have hSatp32 : (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.satp = m.irq.base.satp := by rw [hEq32]; exact hSatp31
    have hSatp33 : (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base.satp = m.irq.base.satp := by rw [hEq33]; exact hF33.2.1.trans hSatp32
    have hM31Out : ∀ a, inCtx d a = false → (stepClint (smps 30) m30).irq.base.mem a = m.irq.base.mem a := fun a ha => by rw [hMem31]; exact hMem30Out a ha
    have hM32Out : ∀ a, inCtx d a = false → (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.mem a = m.irq.base.mem a := fun a ha => (hOut32 a ha).trans (hM31Out a ha)
    have hM33Out : ∀ a, inCtx d a = false → (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base.mem a = m.irq.base.mem a := fun a ha => by rw [hEq33, hF33.1]; exact hM32Out a ha
    have hMsc31 : (stepClint (smps 30) m30).irq.base.aux.mscratch = 0#64 := by rw [hEq31]; rfl
    have hMsc32 : (stepClint (smps 31) (stepClint (smps 30) m30)).irq.base.aux.mscratch = 0#64 := by rw [hEq32]; exact hMsc31
    have hMsc33 : (stepClint (smps 32) (stepClint (smps 31) (stepClint (smps 30) m30))).irq.base.aux.mscratch = 0#64 := by
      rw [hEq33]; exact (congrArg Stage3Aux.mscratch hF33.2.2.2.2.2.2.2.2.1).trans hMsc32
    refine ⟨hMb34, by rw [hEq34], by rw [hEq34, hMem33, hT0_33, BitVec.add_zero],
      by rw [hEq34]; exact hT6_33,
      by rw [hEq34]; exact hMsc33,
      by rw [hEq34]; exact hSatp33,
      by rw [hEq34, hEq33, hF33.2.2.1, hEq32, hEq31, hF31.2.2.1]; exact hMs30,
      by rw [hEq34, hEq33, hF33.2.2.2.1, hEq32, hEq31, hF31.2.2.2.1]; exact hMtvec30,
      by rw [hEq34, hEq33, hF33.2.2.2.2.1]; exact hMepc32,
      by rw [hEq34, hEq33, hF33.2.2.2.2.2.1, hEq32, hEq31, hF31.2.2.2.2.2.1]; exact hMcause30,
      by rw [hEq34, hEq33, hF33.2.2.2.2.2.2.1, hEq32, hEq31, hF31.2.2.2.2.2.2.1]; exact hMtval30,
      by rw [hEq34, hEq33, hF33.2.2.2.2.2.2.2.1, hEq32, hEq31, hF31.2.2.2.2.2.2.2.1]; exact hUart30,
      by rw [hEq34, hEq33, hEq32, hEq31]; exact hMie30,
      by rw [hEq34, hEq33, hEq32, hEq31]; exact hCmp30,
      by rw [hEq34, hEq33, hEq32, hEq31]; exact hOff30,
      ⟨hMb31, hMb32, hMb33⟩, ⟨hSatp31, hM31Out⟩, ⟨hSatp32, hM32Out⟩, ⟨hSatp33, hM33Out⟩,
      fun a ha => (hOut34 a ha).trans (hM33Out a ha)⟩
  obtain ⟨hMb34, hPc34, hMem34, hT6_34, hMsc34, hSatp34, hMs34, hMtvec34, hMepc34, hMcause34, hMtval34, hUart34, hMie34, hCmp34, hOff34, ⟨hMb31, hMb32, hMb33⟩, hO31, hO32, hO33, hO34⟩ :=
    hTail (runClint 30 smps m) hMb30 hPc30 hRegs30 hAux30 hSatp30 hMs30 hMtvec30 hMepc30 hMcause30 hMtval30 hUart30 hMie30 hCmp30 hOff30 h30out.2
  have hMem34Eq : writeU64 (writeU64 (runClint 30 smps m).irq.base.mem (ctxBase d + 248#64) (origRegs t6)) (ctxBase d) m.irq.base.mepc =
      writeCtx m.irq.base.mem d m.irq.base.mepc origRegs := by
    rw [hMem30]; unfold writeCtx; rfl
  refine ⟨by rw [h34split]; exact hMb34, by rw [h34split]; exact hPc34,
    by rw [h34split, hMem34]; exact hMem34Eq,
    by rw [h34split]; exact hT6_34, by rw [h34split]; exact hMsc34, by rw [h34split]; exact hSatp34,
    by rw [h34split]; exact hMs34, by rw [h34split]; exact hMtvec34, by rw [h34split]; exact hMepc34,
    by rw [h34split]; exact hMcause34, by rw [h34split]; exact hMtval34, by rw [h34split]; exact hUart34,
    by rw [h34split]; exact hMie34, by rw [h34split]; exact hCmp34, by rw [h34split]; exact hOff34, ?_, ?_⟩
  · intro k hk
    by_cases hlt : k < 30
    · exact hMode30 k hlt
    · have hk' : k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · exact ⟨hMb30.priv, hMb30.halted⟩
      · rw [h31split]; exact ⟨hMb31.priv, hMb31.halted⟩
      · rw [h32split]; exact ⟨hMb32.priv, hMb32.halted⟩
      · rw [h33split]; exact ⟨hMb33.priv, hMb33.halted⟩
  · intro k hk
    by_cases hle : k ≤ 30
    · exact hOut30 k hle
    · have hk' : k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · rw [h31split]; exact hO31
      · rw [h32split]; exact hO32
      · rw [h33split]; exact hO33
      · rw [h34split]; exact ⟨hSatp34, hO34⟩

/-- **Full context restore + `mret` (`261..294`, 34 steps):** loads `mepc` and ALL 31 GPRs `x1..x31`
    verbatim from `CTX_target` (restoring `t6` last!), keeping `mscratch = 0` and all memory untouched. -/
theorem rr_restore_mret_runs (target : Dom) {m : ClintState} (hb : MModeBase m)
    (hpc : m.irq.base.pc = rrPcOf 261) (ht6 : m.irq.base.regs t6 = ctxBase target)
    (hms : m.irq.base.mstatus = 0x0000000A00000000#64) (hmsc : m.irq.base.aux.mscratch = 0#64)
    (smps : Nat → Sample) :
    let m' := runClint 34 smps m
    m'.irq.base.privMode = PRIV_U ∧
    m'.irq.base.pc = legalEpc (ctxPc m.irq.base.mem target) ∧
    (∀ r : BitVec 5, m'.irq.base.regs r = ctxReg m.irq.base.mem target r) ∧
    m'.irq.base.mepc = legalEpc (ctxPc m.irq.base.mem target) ∧
    m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.mstatus = 0x0000000A00000080#64 ∧
    m'.irq.base.mem = m.irq.base.mem ∧
    m'.irq.base.satp = m.irq.base.satp ∧
    m'.irq.base.mtvec = m.irq.base.mtvec ∧
    m'.irq.base.mcause = m.irq.base.mcause ∧
    m'.irq.base.mtval = m.irq.base.mtval ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ∧
    stage3PmpActive m'.irq.base ∧
    m'.irq.base.halted = false ∧ m'.irq.base.trapped = false ∧
    m'.irq.mie = m.irq.mie ∧ m'.irq.soft = 0#64 ∧ m'.msip = 0#1 ∧
    m'.mtimecmp = m.mtimecmp ∧ m'.offset = m.offset ∧
    (∀ k, k < 34 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 34 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = m.irq.base.satp) := by
  have hWrT0 : ∀ (st : Stage3State) (v : BitVec 64),
      (writeReg3 st t0 v).mem = st.mem ∧ (writeReg3 st t0 v).satp = st.satp ∧
      (writeReg3 st t0 v).mstatus = st.mstatus ∧ (writeReg3 st t0 v).mtvec = st.mtvec ∧
      (writeReg3 st t0 v).mcause = st.mcause ∧ (writeReg3 st t0 v).mtval = st.mtval ∧
      (writeReg3 st t0 v).uartTx = st.uartTx ∧ (writeReg3 st t0 v).aux = st.aux ∧
      (writeReg3 st t0 v).regs t6 = st.regs t6 := by
    intro st v; unfold writeReg3
    simp only [show (t0 == 0#5) = false from rfl, show (t6 == t0) = false from rfl, Bool.false_eq_true, ↓reduceIte, and_self]
  -- Step 261: ld t0, t6, 0
  have hva0 : readReg3 m.irq.base t6 + (0#12).signExtend 64 = ctxBase target := by
    unfold readReg3; rw [show (t6 == 0#5) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, ht6, show (0#12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
  obtain ⟨hEq1, hMb1⟩ := mmode_ld_vault hb hpc (idx := 261) (rd := t0) (rs1 := t6) (imm := 0#12) rfl hva0
    (by cases target <;> decide) (by cases target <;> decide) (smps 0)
  have hF1 := hWrT0 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (readU64 m.irq.base.mem (ctxBase target))
  have hPc1 : (stepClint (smps 0) m).irq.base.pc = rrPcOf 262 := by rw [hEq1]
  have hT0_1 : readReg3 (stepClint (smps 0) m).irq.base t0 = ctxPc m.irq.base.mem target := by
    rw [hEq1]; dsimp only [readReg3, writeReg3]; simp only [show (t0 == 0#5) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
  -- Step 262: csrrw x0, t0, CSR_MEPC
  obtain ⟨hEq2, hMb2⟩ := mmode_csrrw_mepc hMb1 hPc1 (idx := 262) (rs1 := t0) rfl (smps 1)
  have hPc2 : (stepClint (smps 1) (stepClint (smps 0) m)).irq.base.pc = rrPcOf 263 := by rw [hEq2]
  have hT6_2 : (stepClint (smps 1) (stepClint (smps 0) m)).irq.base.regs t6 = ctxBase target := by
    rw [hEq2, hEq1]; exact hF1.2.2.2.2.2.2.2.2.trans ht6
  have hMem2 : (stepClint (smps 1) (stepClint (smps 0) m)).irq.base.mem = m.irq.base.mem := by rw [hEq2, hEq1]; exact hF1.1
  -- Loop 263..292 (30 loads of x1..x30 from CTX_target)
  have hLdLoop : ∀ (n : Nat), n ≤ 30 →
      let st := runClint n (fun k => smps (2 + k)) (stepClint (smps 1) (stepClint (smps 0) m))
      MModeBase st ∧ st.irq.base.pc = rrPcOf (263 + n) ∧
      st.irq.base.regs t6 = ctxBase target ∧
      (∀ r : BitVec 5, 1 ≤ r.toNat → r.toNat ≤ n → st.irq.base.regs r = ctxReg m.irq.base.mem target r) ∧
      st.irq.base.mem = m.irq.base.mem ∧
      st.irq.base.mepc = legalEpc (ctxPc m.irq.base.mem target) ∧
      st.irq.base.aux.mscratch = 0#64 ∧
      st.irq.base.mstatus = 0x0000000A00000000#64 ∧
      st.irq.base.satp = m.irq.base.satp ∧
      st.irq.base.mtvec = m.irq.base.mtvec ∧
      st.irq.base.mcause = m.irq.base.mcause ∧
      st.irq.base.mtval = m.irq.base.mtval ∧
      st.irq.base.uartTx = m.irq.base.uartTx ∧
      st.irq.mie = m.irq.mie ∧ st.mtimecmp = m.mtimecmp ∧ st.offset = m.offset ∧
      (∀ k, k < n → (runClint k (fun j => smps (2 + j)) (stepClint (smps 1) (stepClint (smps 0) m))).irq.base.privMode = PRIV_M ∧
        (runClint k (fun j => smps (2 + j)) (stepClint (smps 1) (stepClint (smps 0) m))).irq.base.halted = false) ∧
      (∀ k, k ≤ n → (runClint k (fun j => smps (2 + j)) (stepClint (smps 1) (stepClint (smps 0) m))).irq.base.mem = m.irq.base.mem ∧
        (runClint k (fun j => smps (2 + j)) (stepClint (smps 1) (stepClint (smps 0) m))).irq.base.satp = m.irq.base.satp) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨hMb2, hPc2, hT6_2, fun _ h1 h2 => by omega, hMem2,
        by rw [hEq2, hT0_1]; rfl,
        by rw [hEq2, hEq1]; exact (congrArg Stage3Aux.mscratch hF1.2.2.2.2.2.2.2.1).trans hmsc,
        by rw [hEq2, hEq1]; exact hF1.2.2.1.trans hms,
        by rw [hEq2, hEq1]; exact hF1.2.1,
        by rw [hEq2, hEq1]; exact hF1.2.2.2.1,
        by rw [hEq2, hEq1]; exact hF1.2.2.2.2.1,
        by rw [hEq2, hEq1]; exact hF1.2.2.2.2.2.1,
        by rw [hEq2, hEq1]; exact hF1.2.2.2.2.2.2.1,
        by rw [hEq2, hEq1]; rfl, by rw [hEq2, hEq1]; rfl, by rw [hEq2, hEq1]; rfl,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun k hk => by cases Nat.le_zero.mp hk; exact ⟨hMem2, by rw [hEq2, hEq1]; exact hF1.2.1⟩⟩
    | succ n ih =>
      intro hle
      obtain ⟨hMbN, hPcN, hT6N, hRegsN, hMemN, hMepcN, hMscN, hMsN, hSatpN, hMtvecN, hMcauseN, hMtvalN, hUartN, hMieN, hCmpN, hOffN, hModeN, hOutN⟩ := ih (by omega)
      have hStepN : runClint (n + 1) (fun k => smps (2 + k)) (stepClint (smps 1) (stepClint (smps 0) m)) =
          stepClint (smps (2 + n)) (runClint n (fun k => smps (2 + k)) (stepClint (smps 1) (stepClint (smps 0) m))) := by
        rw [rr_runClint_add n 1]; rfl
      have hInsAll : ∀ j : Fin 30, rrRomInstr (263 + j.val) =
          some (.base (.ld (BitVec.ofNat 5 (j.val + 1)) t6 (BitVec.ofNat 12 (8 * (j.val + 1))))) := by decide +kernel
      have hoff : (BitVec.ofNat 12 (8 * (n + 1))).signExtend 64 = BitVec.ofNat 64 (8 * (n + 1)) := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega))]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hva : readReg3 (runClint n (fun k => smps (2 + k)) (stepClint (smps 1) (stepClint (smps 0) m))).irq.base t6 + (BitVec.ofNat 12 (8 * (n + 1))).signExtend 64 =
          ctxBase target + BitVec.ofNat 64 (8 * (n + 1)) := by
        unfold readReg3; rw [show (t6 == 0#5) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hT6N, hoff]
      have hB : 0x80001100 ≤ (ctxBase target + BitVec.ofNat 64 (8 * (n + 1))).toNat ∧
          (ctxBase target + BitVec.ofNat 64 (8 * (n + 1))).toNat + 8 ≤ 0x80001300 := by
        cases target <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
      obtain ⟨hEq, hMb'⟩ := mmode_ld_vault hMbN hPcN (hInsAll ⟨n, by omega⟩) hva (by omega) (by omega) (smps (2 + n))
      have hRdNe0 : (BitVec.ofNat 5 (n + 1) == 0#5) = false := beq_false_of_ne fun e => by
        have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
      have hT6Ne : (t6 == BitVec.ofNat 5 (n + 1)) = false := beq_false_of_ne fun e => by
        have := congrArg BitVec.toNat e; unfold t6 at this; simp only [BitVec.toNat_ofNat] at this; omega
      rw [hStepN]
      refine ⟨hMb', by rw [hEq]; congr 1, ?_, ?_,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMemN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMepcN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMscN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMsN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hSatpN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMtvecN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMcauseN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hMtvalN,
        by rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]; exact hUartN,
        by rw [hEq]; exact hMieN, by rw [hEq]; exact hCmpN, by rw [hEq]; exact hOffN, ?_, ?_⟩
      · rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, hT6Ne, Bool.false_eq_true, ↓reduceIte]; exact hT6N
      · intro r h1 h2
        rw [hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : r.toNat = n + 1
        · have hrEq : r = BitVec.ofNat 5 (n + 1) := BitVec.eq_of_toNat_eq (by simp [hr]; omega)
          rw [hrEq, beq_self_eq_true]; simp only [↓reduceIte, hMemN]
          unfold ctxReg; rw [hRdNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
          congr 2; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        · have hNe : (r == BitVec.ofNat 5 (n + 1)) = false := beq_false_of_ne fun e => hr (by rw [e]; simp only [BitVec.toNat_ofNat]; omega)
          rw [hNe]; exact hRegsN r h1 (by omega)
      · intro k hk
        by_cases hlt : k < n
        · exact hModeN k hlt
        · have hkEq : k = n := by omega
          subst hkEq; exact ⟨hMbN.priv, hMbN.halted⟩
      · intro k hk
        by_cases hle' : k ≤ n
        · exact hOutN k hle'
        · have hkEq : k = n + 1 := by omega
          subst hkEq; rw [hStepN, hEq]; dsimp only [writeReg3]; simp only [hRdNe0, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hMemN, hSatpN⟩
  obtain ⟨hMb32, hPc32, hT6_32, hRegs32, hMem32, hMepc32, hMsc32, hMs32, hSatp32, hMtvec32, hMcause32, hMtval32, hUart32, hMie32, hCmp32, hOff32, hMode32, hOut32⟩ :=
    hLdLoop 30 (Nat.le_refl 30)
  have h32split : runClint 32 smps m = runClint 30 (fun k => smps (2 + k)) (stepClint (smps 1) (stepClint (smps 0) m)) := by
    rw [show (32 : Nat) = 2 + 30 by decide, rr_runClint_add]; rfl
  have h33split : runClint 33 smps m = stepClint (smps 32) (runClint 32 smps m) := by
    rw [show (33 : Nat) = 32 + 1 by decide, rr_runClint_add]; rfl
  have h34split : runClint 34 smps m = stepClint (smps 33) (stepClint (smps 32) (runClint 32 smps m)) := by
    rw [show (34 : Nat) = 32 + 2 by decide, rr_runClint_add]; rfl
  -- Steps 293 (ld t6) and 294 (mret) on opaque m32
  have hTail : ∀ (m32 : ClintState),
      MModeBase m32 → m32.irq.base.pc = rrPcOf 293 → m32.irq.base.regs t6 = ctxBase target →
      (∀ r : BitVec 5, 1 ≤ r.toNat → r.toNat ≤ 30 → m32.irq.base.regs r = ctxReg m.irq.base.mem target r) →
      m32.irq.base.mem = m.irq.base.mem →
      m32.irq.base.mepc = legalEpc (ctxPc m.irq.base.mem target) →
      m32.irq.base.aux.mscratch = 0#64 → m32.irq.base.mstatus = 0x0000000A00000000#64 →
      m32.irq.base.satp = m.irq.base.satp → m32.irq.base.mtvec = m.irq.base.mtvec →
      m32.irq.base.mcause = m.irq.base.mcause → m32.irq.base.mtval = m.irq.base.mtval →
      m32.irq.base.uartTx = m.irq.base.uartTx → m32.irq.mie = m.irq.mie →
      m32.mtimecmp = m.mtimecmp → m32.offset = m.offset →
      let m33 := stepClint (smps 32) m32
      let m34 := stepClint (smps 33) m33
      MModeBase m33 ∧ m33.irq.base.mem = m.irq.base.mem ∧ m33.irq.base.satp = m.irq.base.satp ∧
      m34.irq.base.privMode = PRIV_U ∧ m34.irq.base.pc = legalEpc (ctxPc m.irq.base.mem target) ∧
      (∀ r : BitVec 5, m34.irq.base.regs r = ctxReg m.irq.base.mem target r) ∧
      m34.irq.base.mepc = legalEpc (ctxPc m.irq.base.mem target) ∧
      m34.irq.base.aux.mscratch = 0#64 ∧ m34.irq.base.mstatus = 0x0000000A00000080#64 ∧
      m34.irq.base.mem = m.irq.base.mem ∧ m34.irq.base.satp = m.irq.base.satp ∧
      m34.irq.base.mtvec = m.irq.base.mtvec ∧ m34.irq.base.mcause = m.irq.base.mcause ∧
      m34.irq.base.mtval = m.irq.base.mtval ∧ m34.irq.base.uartTx = m.irq.base.uartTx ∧
      stage3PmpActive m34.irq.base ∧ m34.irq.base.halted = false ∧ m34.irq.base.trapped = false ∧
      m34.irq.mie = m.irq.mie ∧ m34.irq.soft = 0#64 ∧ m34.msip = 0#1 ∧
      m34.mtimecmp = m.mtimecmp ∧ m34.offset = m.offset := by
    intro m32 hMb32 hPc32 hT6_32 hRegs32 hMem32 hMepc32 hMsc32 hMs32 hSatp32 hMtvec32 hMcause32 hMtval32 hUart32 hMie32 hCmp32 hOff32
    have hva31 : readReg3 m32.irq.base t6 + (248#12).signExtend 64 = ctxBase target + 248#64 := by
      unfold readReg3; rw [show (t6 == 0#5) = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, hT6_32, show (248#12).signExtend 64 = 248#64 by decide]
    obtain ⟨hEq33, hMb33⟩ := mmode_ld_vault hMb32 hPc32 (idx := 293) (rd := t6) (rs1 := t6) (imm := 248#12) rfl hva31
      (by cases target <;> decide) (by cases target <;> decide) (smps 32)
    have hPc33 : (stepClint (smps 32) m32).irq.base.pc = rrPcOf 294 := by rw [hEq33]
    have hMs33 : (stepClint (smps 32) m32).irq.base.mstatus = 0x0000000A00000000#64 := by
      rw [hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMs32
    have hEq34 := mmode_mret_step hMb33 hPc33 hMs33 (smps 33)
    have hAllRegs : ∀ r : BitVec 5, (stepClint (smps 32) m32).irq.base.regs r = ctxReg m.irq.base.mem target r := by
      intro r
      by_cases h0 : r = 0#5
      · subst h0; exact hMb33.x0
      · by_cases h31 : r = t6
        · subst h31; rw [hEq33]; dsimp only [writeReg3]
          simp only [show (t6 == 0#5) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hMem32]
          unfold ctxReg; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; rfl
        · rw [hEq33]; dsimp only [writeReg3]
          simp only [show (t6 == 0#5) = false from rfl, beq_false_of_ne h31, Bool.false_eq_true, ↓reduceIte]
          have hr1 : 1 ≤ r.toNat := by
            have := r.isLt; cases h : r.toNat with
            | zero => exact absurd (BitVec.eq_of_toNat_eq h) h0
            | succ _ => omega
          have hr30 : r.toNat ≤ 30 := by
            have := r.isLt
            by_cases h31n : r.toNat = 31
            · exact absurd (BitVec.eq_of_toNat_eq h31n) h31
            · omega
          exact hRegs32 r hr1 hr30
    have hMepc33 : (stepClint (smps 32) m32).irq.base.mepc = legalEpc (ctxPc m.irq.base.mem target) := by
      rw [hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMepc32
    have hMem33 : (stepClint (smps 32) m32).irq.base.mem = m.irq.base.mem := by
      rw [hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMem32
    have hSatp33 : (stepClint (smps 32) m32).irq.base.satp = m.irq.base.satp := by
      rw [hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hSatp32
    have hLegalIdem : legalEpc (legalEpc (ctxPc m.irq.base.mem target)) = legalEpc (ctxPc m.irq.base.mem target) := by
      unfold legalEpc; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]; cases (ctxPc m.irq.base.mem target).getLsbD k <;> cases (~~~3#64).getLsbD k <;> rfl
    refine ⟨hMb33, hMem33, hSatp33, by rw [hEq34], by rw [hEq34, hMepc33, hLegalIdem],
      fun r => by rw [hEq34]; exact hAllRegs r, by rw [hEq34, hMepc33],
      by rw [hEq34, hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMsc32,
      by rw [hEq34], by rw [hEq34]; exact hMem33, by rw [hEq34]; exact hSatp33,
      by rw [hEq34, hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMtvec32,
      by rw [hEq34, hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMcause32,
      by rw [hEq34, hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hMtval32,
      by rw [hEq34, hEq33]; dsimp only [writeReg3]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact hUart32,
      by rw [hEq34]; exact hMb33.pmp, by rw [hEq34]; exact hMb33.halted, by rw [hEq34]; exact hMb33.trapped,
      by rw [hEq34, hEq33]; exact hMie32, by rw [hEq34]; exact hMb33.soft, by rw [hEq34]; exact hMb33.msip,
      by rw [hEq34, hEq33]; exact hCmp32, by rw [hEq34, hEq33]; exact hOff32⟩
  obtain ⟨hMb33, hMem33, hSatp33, hPriv34, hPc34, hRegs34, hMepc34, hMsc34, hMs34, hMem34, hSatp34, hMtvec34, hMcause34, hMtval34, hUart34, hPmp34, hHalt34, hTrap34, hMie34, hSoft34, hMsip34, hCmp34, hOff34⟩ :=
    hTail (runClint 32 smps m) (by rw [h32split]; exact hMb32) (by rw [h32split]; exact hPc32) (by rw [h32split]; exact hT6_32)
      (fun r h1 h2 => by rw [h32split]; exact hRegs32 r h1 h2) (by rw [h32split]; exact hMem32) (by rw [h32split]; exact hMepc32)
      (by rw [h32split]; exact hMsc32) (by rw [h32split]; exact hMs32) (by rw [h32split]; exact hSatp32) (by rw [h32split]; exact hMtvec32)
      (by rw [h32split]; exact hMcause32) (by rw [h32split]; exact hMtval32) (by rw [h32split]; exact hUart32)
      (by rw [h32split]; exact hMie32) (by rw [h32split]; exact hCmp32) (by rw [h32split]; exact hOff32)
  refine ⟨by rw [h34split]; exact hPriv34, by rw [h34split]; exact hPc34, fun r => by rw [h34split]; exact hRegs34 r,
    by rw [h34split]; exact hMepc34, by rw [h34split]; exact hMsc34, by rw [h34split]; exact hMs34,
    by rw [h34split]; exact hMem34, by rw [h34split]; exact hSatp34, by rw [h34split]; exact hMtvec34,
    by rw [h34split]; exact hMcause34, by rw [h34split]; exact hMtval34, by rw [h34split]; exact hUart34,
    by rw [h34split]; exact hPmp34, by rw [h34split]; exact hHalt34, by rw [h34split]; exact hTrap34,
    by rw [h34split]; exact hMie34, by rw [h34split]; exact hSoft34, by rw [h34split]; exact hMsip34,
    by rw [h34split]; exact hCmp34, by rw [h34split]; exact hOff34, ?_, ?_⟩
  · intro k hk
    by_cases h0 : k = 0
    · subst h0; exact ⟨hb.priv, hb.halted⟩
    · by_cases h1 : k = 1
      · subst h1; exact ⟨hMb1.priv, hMb1.halted⟩
      · by_cases h32 : k < 32
        · rw [show k = 2 + (k - 2) by omega, rr_runClint_add]; exact hMode32 (k - 2) (by omega)
        · by_cases h32e : k = 32
          · subst h32e; rw [h32split]; exact ⟨hMb32.priv, hMb32.halted⟩
          · have hkEq : k = 33 := by omega
            subst hkEq; rw [h33split]; exact ⟨hMb33.priv, hMb33.halted⟩
  · intro k hk
    by_cases h0 : k = 0
    · subst h0; exact ⟨rfl, rfl⟩
    · by_cases h1 : k = 1
      · subst h1; exact ⟨by rw [show runClint 1 smps m = stepClint (smps 0) m from rfl, hEq1]; exact hF1.1, by rw [show runClint 1 smps m = stepClint (smps 0) m from rfl, hEq1]; exact hF1.2.1⟩
      · by_cases h32 : k ≤ 32
        · rw [show k = 2 + (k - 2) by omega, rr_runClint_add]; exact hOut32 (k - 2) (by omega)
        · by_cases h33e : k = 33
          · subst h33e; rw [h33split]; exact ⟨hMem33, hSatp33⟩
          · have hkEq : k = 34 := by omega
            subst hkEq; rw [h34split]; exact ⟨hMem34, hSatp34⟩

/-! ### Symbolic M-mode executor (`RRMSym`) for boot, trap entry, dispatch, and `wc_mac61` -/

open PhysProofOS.PreemptStrict (Regs32 MemWrite applyWrites zeroPtRange startClint)

private def rrSext12 (k : BitVec 12) : BitVec 64 :=
  BitVec.ofNat 64 (bif (k.toNat / 2048).beq 0 then k.toNat else 0xFFFFFFFFFFFFF000 + k.toNat)
private def rrSext13 (k : BitVec 13) : BitVec 64 :=
  BitVec.ofNat 64 (bif (k.toNat / 4096).beq 0 then k.toNat else 0xFFFFFFFFFFFFE000 + k.toNat)
private def rrSext21 (k : BitVec 21) : BitVec 64 :=
  BitVec.ofNat 64 (bif (k.toNat / 1048576).beq 0 then k.toNat else 0xFFFFFFFFFFE00000 + k.toNat)
private def rrSextU20 (imm : BitVec 20) : BitVec 64 :=
  BitVec.ofNat 64 (bif (imm.toNat / 0x80000).beq 0 then imm.toNat * 4096 else 0xFFFFFFFF00000000 + imm.toNat * 4096)

private theorem rrSext_eq {w : Nat} (hw : 0 < w) (hw64 : w ≤ 64) (x : BitVec w) :
    BitVec.ofNat 64 (bif (x.toNat / 2 ^ (w - 1)).beq 0 then x.toNat else (2 ^ 64 - 2 ^ w) + x.toNat) = x.signExtend 64 := by
  have hlt : x.toNat < 2 ^ w := x.isLt
  have hle : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hw64
  have hpow2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have h1 : w = (w - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by decide)
  have hmsb : x.msb = decide (2 ^ (w - 1) ≤ x.toNat) := BitVec.msb_eq_decide x
  cases h : (x.toNat / 2 ^ (w - 1)).beq 0 with
  | true =>
    have hd : x.toNat / 2 ^ (w - 1) = 0 := Nat.beq_eq.mp h
    have hx : x.toNat < 2 ^ (w - 1) := (Nat.div_eq_zero_iff_lt hpos).mp hd
    have hm : x.msb = false := by rw [hmsb]; exact decide_eq_false (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp only [Bool.cond_true, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  | false =>
    have hx : 2 ^ (w - 1) ≤ x.toNat := Classical.byContradiction fun hlt' => by
      have : (x.toNat / 2 ^ (w - 1)).beq 0 = true := Nat.beq_eq.mpr (Nat.div_eq_of_lt (by omega))
      rw [h] at this; cases this
    apply BitVec.eq_of_toNat_eq; simp only [Bool.cond_false, BitVec.toNat_ofNat]
    have hlt64 : 2 ^ 64 - 2 ^ w + x.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, BitVec.signExtend, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
    have h1 : ((x.toNat : Int) - (2 ^ w : Nat)) % (2 ^ 64 : Nat) = ((2 ^ 64 - 2 ^ w + x.toNat : Nat) : Int) := by
      rw [show ((x.toNat : Int) - (2 ^ w : Nat)) = ((2 ^ 64 - 2 ^ w + x.toNat : Nat) : Int) + (-1) * (2 ^ 64 : Nat) by omega]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1]; exact (Int.toNat_natCast _).symm

private theorem rrSext12_eq (k : BitVec 12) : rrSext12 k = k.signExtend 64 := rrSext_eq (by decide) (by decide) k
private theorem rrSext13_eq (k : BitVec 13) : rrSext13 k = k.signExtend 64 := rrSext_eq (by decide) (by decide) k
private theorem rrSext21_eq (k : BitVec 21) : rrSext21 k = k.signExtend 64 := rrSext_eq (by decide) (by decide) k
private theorem rrSextU20_eq (imm : BitVec 20) : rrSextU20 imm = (imm ++ 0#12).signExtend 64 := by
  have h := rrSext_eq (w := 32) (by decide) (by decide) (imm ++ 0#12)
  have hNat : (imm ++ 0#12).toNat = imm.toNat * 4096 := by
    rw [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp only [Nat.zero_mod, Nat.or_zero]
  unfold rrSextU20; rw [← h, hNat]
  have hlt : (imm.toNat / 0x80000).beq 0 = ((imm.toNat * 4096) / 2 ^ (32 - 1)).beq 0 :=
    Bool.eq_iff_iff.mpr (by simp only [Nat.beq_eq]; omega)
  rw [hlt]

/-- Symbolic M-mode state for `bootStage3RoundRobinRom`. Tracks Vault + scheduler + active-context
    read slots so straight-line boot, trap entry, and trap dispatch reduce in O(1) per instruction. -/
structure RRMSym where
  pcIdx    : Nat
  regs     : Regs32
  writes   : List MemWrite
  uartTx   : List (BitVec 8)
  ctxDom   : Dom
  k1       : Option (BitVec 64)
  k2       : Option (BitVec 64)
  mbMsg    : Option (BitVec 64)
  mbTag    : Option (BitVec 64)
  curDom   : Option (BitVec 64)
  exA      : Option (BitVec 64)
  exB      : Option (BitVec 64)
  swCnt    : Option (BitVec 64)
  ctxPcOpt : Option (BitVec 64)
  ctxA0Opt : Option (BitVec 64)
  ctxA7Opt : Option (BitVec 64)
  mstatus  : BitVec 64
  mtvec    : BitVec 64
  mepc     : BitVec 64
  mcause   : BitVec 64
  mtval    : BitVec 64
  mscratch : BitVec 64
  satp     : BitVec 64
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  pmpaddr1 : BitVec 64
  pmpaddr2 : BitVec 64
  pmpaddr3 : BitVec 64
  pmpaddr4 : BitVec 64
  pmpaddr5 : BitVec 64
  pmpaddr6 : BitVec 64
  pmpaddr7 : BitVec 64
  mie      : BitVec 64
  halted   : Bool

structure RRMSym.Matches (s : RRMSym) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
    (uart0 : List (BitVec 8)) (m : ClintState) : Prop where
  priv      : m.irq.base.privMode = PRIV_M
  pc        : m.irq.base.pc = rrPcOf s.pcIdx
  regs      : ∀ r, m.irq.base.regs r = s.regs.eval r0 r
  mem       : m.irq.base.mem = applyWrites mem0 s.writes
  rom       : RRRomLoaded (applyWrites mem0 s.writes)
  uart      : m.irq.base.uartTx = uart0 ++ s.uartTx
  k1Ok      : ∀ v, s.k1 = some v → readU64 (applyWrites mem0 s.writes) STAGE3_VAULT_K1_ADDR = v
  k2Ok      : ∀ v, s.k2 = some v → readU64 (applyWrites mem0 s.writes) STAGE3_VAULT_K2_ADDR = v
  mbMsgOk   : ∀ v, s.mbMsg = some v → readU64 (applyWrites mem0 s.writes) STAGE3_IPC_MSG_ADDR = v
  mbTagOk   : ∀ v, s.mbTag = some v → readU64 (applyWrites mem0 s.writes) STAGE3_IPC_TAG_ADDR = v
  curDomOk  : ∀ v, s.curDom = some v → readU64 (applyWrites mem0 s.writes) RR_CUR_DOM_ADDR = v
  exAOk     : ∀ v, s.exA = some v → readU64 (applyWrites mem0 s.writes) RR_EXITED_A_ADDR = v
  exBOk     : ∀ v, s.exB = some v → readU64 (applyWrites mem0 s.writes) RR_EXITED_B_ADDR = v
  swCntOk   : ∀ v, s.swCnt = some v → readU64 (applyWrites mem0 s.writes) RR_SWITCH_COUNT_ADDR = v
  ctxPcOk   : ∀ v, s.ctxPcOpt = some v → readU64 (applyWrites mem0 s.writes) (ctxBase s.ctxDom) = v
  ctxA0Ok   : ∀ v, s.ctxA0Opt = some v → readU64 (applyWrites mem0 s.writes) (ctxBase s.ctxDom + 80#64) = v
  ctxA7Ok   : ∀ v, s.ctxA7Opt = some v → readU64 (applyWrites mem0 s.writes) (ctxBase s.ctxDom + 136#64) = v
  mstatus   : m.irq.base.mstatus = s.mstatus
  mieOff    : s.mstatus.getLsbD 3 = false
  mprvOff   : s.mstatus.getLsbD 17 = false
  mtvec     : m.irq.base.mtvec = s.mtvec
  mepc      : m.irq.base.mepc = s.mepc
  mcause    : m.irq.base.mcause = s.mcause
  mtval     : m.irq.base.mtval = s.mtval
  mscratch  : m.irq.base.aux.mscratch = s.mscratch
  satp      : m.irq.base.satp = s.satp
  pmpcfg0   : m.irq.base.pmpcfg0 = s.pmpcfg0
  pmpaddr0  : m.irq.base.pmpaddr0 = s.pmpaddr0
  pmpaddr1  : m.irq.base.pmpaddr1 = s.pmpaddr1
  pmpaddr2  : m.irq.base.pmpaddr2 = s.pmpaddr2
  pmpaddr3  : m.irq.base.pmpaddr3 = s.pmpaddr3
  pmpaddr4  : m.irq.base.pmpaddr4 = s.pmpaddr4
  pmpaddr5  : m.irq.base.pmpaddr5 = s.pmpaddr5
  pmpaddr6  : m.irq.base.pmpaddr6 = s.pmpaddr6
  pmpaddr7  : m.irq.base.pmpaddr7 = s.pmpaddr7
  pmpOk     : s.pmpcfg0 = 0#64 ∨ stage3PmpActive m.irq.base
  mie       : m.irq.mie = s.mie
  soft      : m.irq.soft = 0#64
  msip      : m.msip = 0#1
  halted    : m.irq.base.halted = s.halted
  trapped   : m.irq.base.trapped = false

private inductive RRCsrKind
  | mie | mtvec | mepc | mcause | mtval | mscratch | satp | pmpcfg0 | pmpaddr (idx : Fin 8)

private def RRCsrKind.addr : RRCsrKind → BitVec 12
  | .mie => CSR_MIE | .mtvec => CSR_MTVEC | .mepc => CSR_MEPC | .mcause => CSR_MCAUSE
  | .mtval => CSR_MTVAL | .mscratch => CSR_MSCRATCH | .satp => CSR_SATP | .pmpcfg0 => CSR_PMPCFG0
  | .pmpaddr ⟨0, _⟩ => CSR_PMPADDR0 | .pmpaddr ⟨1, _⟩ => CSR_PMPADDR1
  | .pmpaddr ⟨2, _⟩ => CSR_PMPADDR2 | .pmpaddr ⟨3, _⟩ => CSR_PMPADDR3
  | .pmpaddr ⟨4, _⟩ => CSR_PMPADDR4 | .pmpaddr ⟨5, _⟩ => CSR_PMPADDR5
  | .pmpaddr ⟨6, _⟩ => CSR_PMPADDR6 | .pmpaddr ⟨7, _⟩ => CSR_PMPADDR7

private def rrClassifyCsr (csr : BitVec 12) : Option RRCsrKind :=
  match csr.toNat with
  | 0x304 => some .mie | 0x305 => some .mtvec | 0x340 => some .mscratch
  | 0x341 => some .mepc | 0x342 => some .mcause | 0x343 => some .mtval
  | 0x180 => some .satp | 0x3A0 => some .pmpcfg0
  | 0x3B0 => some (.pmpaddr 0) | 0x3B1 => some (.pmpaddr 1)
  | 0x3B2 => some (.pmpaddr 2) | 0x3B3 => some (.pmpaddr 3)
  | 0x3B4 => some (.pmpaddr 4) | 0x3B5 => some (.pmpaddr 5)
  | 0x3B6 => some (.pmpaddr 6) | 0x3B7 => some (.pmpaddr 7)
  | _ => none

private theorem rrClassifyCsr_eq {csr : BitVec 12} {k : RRCsrKind} (h : rrClassifyCsr csr = some k) :
    csr = k.addr := by
  unfold rrClassifyCsr at h; split at h <;> cases h <;> apply BitVec.eq_of_toNat_eq <;> assumption

private def rrSetPmpAddr (s : RRMSym) (idx : Fin 8) (v : BitVec 64) : RRMSym :=
  match idx with
  | ⟨0, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr0 := v }
  | ⟨1, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr1 := v }
  | ⟨2, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr2 := v }
  | ⟨3, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr3 := v }
  | ⟨4, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr4 := v }
  | ⟨5, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr5 := v }
  | ⟨6, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr6 := v }
  | ⟨7, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr7 := v }

private def rrCsrrwStep (s : RRMSym) (rd a : BitVec 5) (csr : BitVec 12) : Option RRMSym :=
  if rd != 0#5 then none
  else match s.regs.get? a with
  | none => none
  | some v =>
    match rrClassifyCsr csr with
    | some .mie => some { s with pcIdx := s.pcIdx + 1, mie := v &&& MIE_FIELDS }
    | some .mtvec => some { s with pcIdx := s.pcIdx + 1, mtvec := legalTvec s.mtvec v }
    | some .mepc => some { s with pcIdx := s.pcIdx + 1, mepc := legalEpc v }
    | some .mcause => some { s with pcIdx := s.pcIdx + 1, mcause := v }
    | some .mtval => some { s with pcIdx := s.pcIdx + 1, mtval := v }
    | some .mscratch => some { s with pcIdx := s.pcIdx + 1, mscratch := v }
    | some .satp => some { s with pcIdx := s.pcIdx + 1, satp := legalSatp s.satp v }
    | some .pmpcfg0 =>
      let ncfg := writePmpCfg0Locked s.pmpcfg0 v
      if ncfg == STAGE3_PMPCFG0 && s.pmpaddr0 == STAGE3_PMPADDR0 && s.pmpaddr1 == STAGE3_PMPADDR1 &&
         s.pmpaddr2 == STAGE3_PMPADDR2 && s.pmpaddr3 == STAGE3_PMPADDR3 && s.pmpaddr4 == STAGE3_PMPADDR4 &&
         s.pmpaddr5 == STAGE3_PMPADDR5 && s.pmpaddr6 == STAGE3_PMPADDR6 && s.pmpaddr7 == STAGE3_PMPADDR7 then
        some { s with pcIdx := s.pcIdx + 1, pmpcfg0 := ncfg }
      else none
    | some (.pmpaddr idx) =>
      if s.pmpcfg0 == 0#64 then some (rrSetPmpAddr s idx (v &&& 0x003FFFFFFFFFFFFF#64)) else none
    | none => none

private def rrJumpTo (s : RRMSym) (tgt : BitVec 64) (regs' : Regs32) : Option RRMSym :=
  let n := (tgt - 0x80000000#64).toNat
  bif (n / 1288).beq 0 && (n % 4).beq 0 then some { s with pcIdx := n / 4, regs := regs' } else none

private def rrEvalAlu (pc : BitVec 64) (r : Regs32) : Stage3Instr → Option (BitVec 5 × BitVec 64)
  | .base (.auipc rd imm)  => some (rd, pc + rrSextU20 imm)
  | .base (.lui rd imm)    => some (rd, rrSextU20 imm)
  | .base (.addi rd a k)   => match r.get? a with | some va => some (rd, va + rrSext12 k) | none => none
  | .base (.ori rd a k)    => match r.get? a with | some va => some (rd, va ||| rrSext12 k) | none => none
  | .base (.andi rd a k)   => match r.get? a with
      | some va => some (rd, bif k == 1#12 then BitVec.ofNat 64 (va.toNat % 2) else va &&& rrSext12 k)
      | none => none
  | .base (.slli rd a k)   => match r.get? a with | some va => some (rd, va <<< k.toNat) | none => none
  | .base (.srli rd a k)   => match r.get? a with | some va => some (rd, va >>> k.toNat) | none => none
  | .base (.add rd a b)    => match r.get? a, r.get? b with | some va, some vb => some (rd, va + vb) | _, _ => none
  | .base (.sub rd a b)    => match r.get? a, r.get? b with | some va, some vb => some (rd, va - vb) | _, _ => none
  | .base (.or rd a b)     => match r.get? a, r.get? b with | some va, some vb => some (rd, va ||| vb) | _, _ => none
  | .base (.and rd a b)    => match r.get? a, r.get? b with | some va, some vb => some (rd, va &&& vb) | _, _ => none
  | .base (.xor rd a b)    => match r.get? a, r.get? b with | some va, some vb => some (rd, va ^^^ vb) | _, _ => none
  | .mul rd a b            => match r.get? a, r.get? b with | some va, some vb => some (rd, va * vb) | _, _ => none
  | .mulhu rd a b          => match r.get? a, r.get? b with | some va, some vb => some (rd, BitVec.ofNat 64 ((va.toNat * vb.toNat) >>> 64)) | _, _ => none
  | _ => none

private def rrUpdSlot (slot va vb : BitVec 64) : Option (BitVec 64) → Option (BitVec 64)
  | none => none
  | some oldv => some (if va == slot then vb else oldv)

private def rrMStepActive (pcIdx : Nat) (regs : Regs32) (writes : List MemWrite) (uartTx : List (BitVec 8))
    (ctxDom : Dom) (k1 k2 mbMsg mbTag curDom exA exB swCnt ctxPcOpt ctxA0Opt ctxA7Opt : Option (BitVec 64))
    (mstatus mepc mcause satp pmpcfg0 : BitVec 64) (s : RRMSym) : Option RRMSym :=
  match rrRomInstr pcIdx with
  | none => none
  | some ins =>
    let pc := rrPcOf pcIdx
    match rrEvalAlu pc regs ins with
    | some (rd, v) => some { s with pcIdx := pcIdx + 1, regs := regs.set rd v }
    | none =>
      match ins with
      | .base (.bne a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if va != vb then rrJumpTo s (pc + rrSext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.beq a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if va == vb then rrJumpTo s (pc + rrSext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.blt a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if BitVec.slt va vb then rrJumpTo s (pc + rrSext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.bltu a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if BitVec.ult va vb then rrJumpTo s (pc + rrSext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.jal rd off) => rrJumpTo s (pc + rrSext21 off) (regs.set rd (pc + 4#64))
      | .base (.jalr rd a imm) =>
        match regs.get? a with
        | some va => rrJumpTo s ((va + rrSext12 imm) &&& ~~~1#64) (regs.set rd (pc + 4#64))
        | none => none
      | .base (.ld rd a imm) =>
        match regs.get? a with
        | none => none
        | some va0 =>
          let va := va0 + rrSext12 imm
          let val? :=
            if va == STAGE3_VAULT_K1_ADDR then k1
            else if va == STAGE3_VAULT_K2_ADDR then k2
            else if va == STAGE3_IPC_MSG_ADDR then mbMsg
            else if va == STAGE3_IPC_TAG_ADDR then mbTag
            else if va == RR_CUR_DOM_ADDR then curDom
            else if va == RR_EXITED_A_ADDR then exA
            else if va == RR_EXITED_B_ADDR then exB
            else if va == RR_SWITCH_COUNT_ADDR then swCnt
            else if va == ctxBase ctxDom then ctxPcOpt
            else if va == ctxBase ctxDom + 80#64 then ctxA0Opt
            else if va == ctxBase ctxDom + 136#64 then ctxA7Opt
            else none
          match val? with
          | none => none
          | some v => some { s with pcIdx := pcIdx + 1, regs := regs.set rd v }
      | .base (.sd a b imm) =>
        match regs.get? a, regs.get? b with
        | some va0, some vb =>
          let va := va0 + rrSext12 imm
          let isRun := va == STAGE3_IPC_MSG_ADDR || va == STAGE3_IPC_TAG_ADDR ||
            va == RR_CUR_DOM_ADDR || va == RR_EXITED_A_ADDR || va == RR_EXITED_B_ADDR ||
            va == RR_SWITCH_COUNT_ADDR || va == ctxBase ctxDom || va == ctxBase ctxDom + 80#64
          let isBoot := pmpcfg0 == 0#64 &&
            (va == STAGE3_VAULT_K1_ADDR || va == STAGE3_VAULT_K2_ADDR ||
             (((va - 0x80001100#64).toNat.blt 512) && ((va - 0x80001100#64).toNat % 8).beq 0) ||
             (((va - 0x80008000#64) >>> 12).toNat.blt 6 && ((va - 0x80008000#64).toNat % 8).beq 0))
          if isRun || isBoot then
            some { s with
              pcIdx := pcIdx + 1, writes := .u64 va vb :: writes,
              k1 := rrUpdSlot STAGE3_VAULT_K1_ADDR va vb k1,
              k2 := rrUpdSlot STAGE3_VAULT_K2_ADDR va vb k2,
              mbMsg := rrUpdSlot STAGE3_IPC_MSG_ADDR va vb mbMsg,
              mbTag := rrUpdSlot STAGE3_IPC_TAG_ADDR va vb mbTag,
              curDom := rrUpdSlot RR_CUR_DOM_ADDR va vb curDom,
              exA := rrUpdSlot RR_EXITED_A_ADDR va vb exA,
              exB := rrUpdSlot RR_EXITED_B_ADDR va vb exB,
              swCnt := rrUpdSlot RR_SWITCH_COUNT_ADDR va vb swCnt,
              ctxPcOpt := rrUpdSlot (ctxBase ctxDom) va vb ctxPcOpt,
              ctxA0Opt := rrUpdSlot (ctxBase ctxDom + 80#64) va vb ctxA0Opt,
              ctxA7Opt := rrUpdSlot (ctxBase ctxDom + 136#64) va vb ctxA7Opt }
          else none
        | _, _ => none
      | .base (.sb a b imm) =>
        match regs.get? a, regs.get? b with
        | some va0, some vb =>
          let va := va0 + rrSext12 imm
          let byte := vb.extractLsb' 0 8
          if va == UART0_BASE then
            some { s with pcIdx := pcIdx + 1, uartTx := uartTx ++ [byte] }
          else if pmpcfg0 == 0#64 && va == STAGE3_VAULT_CANARY_ADDR then
            some { s with pcIdx := pcIdx + 1, writes := .byte va byte :: writes }
          else none
        | _, _ => none
      | .base (.csrrw rd a csr) => rrCsrrwStep s rd a csr
      | .base (.csrrs rd a csr) =>
        if a != 0#5 then none
        else if csr == CSR_MCAUSE then some { s with pcIdx := pcIdx + 1, regs := regs.set rd mcause }
        else if csr == CSR_MEPC then some { s with pcIdx := pcIdx + 1, regs := regs.set rd mepc }
        else if csr == CSR_SATP then some { s with pcIdx := pcIdx + 1, regs := regs.set rd satp }
        else none
      | .base (.csrrc rd a csr) =>
        if rd != 0#5 || a == 0#5 || csr != CSR_MSTATUS then none
        else match regs.get? a with
        | none => none
        | some va =>
          let nm := legalMstatus mstatus (mstatus &&& ~~~va)
          if nm.getLsbD 3 == false && nm.getLsbD 17 == false then
            some { s with pcIdx := pcIdx + 1, mstatus := nm }
          else none
      | .sfenceVma _ _ => some { s with pcIdx := pcIdx + 1 }
      | .base .wfi => some { s with pcIdx := pcIdx + 1, halted := true }
      | _ => none

def rrMStep (s : RRMSym) : Option RRMSym :=
  match s with
  | { pcIdx, regs, writes, uartTx, ctxDom, k1, k2, mbMsg, mbTag, curDom, exA, exB, swCnt,
      ctxPcOpt, ctxA0Opt, ctxA7Opt, mstatus, mepc, mcause, satp, pmpcfg0, halted, .. } =>
    bif halted then none else
      rrMStepActive pcIdx regs writes uartTx ctxDom k1 k2 mbMsg mbTag curDom exA exB swCnt
        ctxPcOpt ctxA0Opt ctxA7Opt mstatus mepc mcause satp pmpcfg0 s

def rrMRun : Nat → RRMSym → Option RRMSym
  | 0, s => some s
  | n + 1, s => match rrMStep s with | some s' => rrMRun n s' | none => none

private theorem rrMRun_add : ∀ {a b : Nat} {s s1 s2 : RRMSym},
    rrMRun a s = some s1 → rrMRun b s1 = some s2 → rrMRun (a + b) s = some s2
  | 0, _, _, _, _, h1, h2 => by cases h1; rw [Nat.zero_add]; exact h2
  | a + 1, b, s, s1, s2, h1, h2 => by
    rw [Nat.succ_add]; unfold rrMRun at h1 ⊢
    cases hs : rrMStep s with
    | none => rw [hs] at h1; cases h1
    | some t => rw [hs] at h1; exact rrMRun_add h1 h2

private theorem rr_pmp_zero_allow (st : Stage3State) (h0 : st.pmpcfg0 = 0#64) (a : BitVec 64) (mask : BitVec 8) :
    pmpAllow8 st PRIV_M a mask = true := by
  unfold pmpAllow8 pmpAllow8Raw; rw [h0]
  have hz : ∀ k : Nat, (0#64).extractLsb' k 8 = 0#8 := fun k => by apply BitVec.eq_of_toNat_eq; simp
  simp only [hz, pmpEntryMatch, BitVec.zero_ushiftRight, BitVec.zero_and]; rfl

private theorem rr_pmp_zero_range (st : Stage3State) (h0 : st.pmpcfg0 = 0#64) (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 4 ∨ w = 8) (mask : BitVec 8) : pmpAllow8Range st PRIV_M a w mask = true := by
  have hn : PmpNapotOnly st.pmpcfg0 := by
    rw [h0]; intro i; left
    have key : ∀ idx : Fin 8, (0#64).extractLsb' (8 * idx.val) 8 >>> 3 &&& 3#8 = 0#8 := by decide
    exact key i
  rcases hw with rfl | rfl | rfl <;>
    simp [pmpAllow8Range, rr_pmp_zero_allow st h0, pmpSplitsDword8_of_napotOnly st hn]

private theorem rr_pmp_fetch_ok {s : RRMSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hi : s.pcIdx < 322) :
    pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M (rrPcOf s.pcIdx) 4 PMP_X = true := by
  have hb := rrPcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
  rcases hm.pmpOk with h0 | hp
  · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 4 (.inr (.inl rfl)) _
  · exact rr_pmp_active_range_vault _ hp (.inr (.inl rfl)) hb.1 (by omega) _

private theorem rr_fetchWord_matches {s : RRMSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hi : s.pcIdx < 322) :
    PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord s.pcIdx) := by
  unfold PhysProofISA.Stage3Irq.fetchWord
  have hbw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [hm.priv]; rfl
  rw [hbw, hm.pc, rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .exec) hm.priv (rr_pmp_fetch_ok hm hi)]
  dsimp only
  have hb := rrPcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
  rw [rr_inDramRange_of_bounds (.inr (.inl rfl)) hb.1 (by omega), hm.mem, hm.rom s.pcIdx hi]; rfl

private theorem rr_romLoaded_writeByte {m : BitVec 64 → BitVec 8} (hr : RRRomLoaded m) {a : BitVec 64}
    (ha : 0x80001000 ≤ a.toNat) (v : BitVec 8) : RRRomLoaded (writeByte m a v) := fun i hi => by
  have kb : ∀ j, j < 4 → writeByte m a v (rrPcOf i + BitVec.ofNat 64 j) = m (rrPcOf i + BitVec.ofNat 64 j) := fun j hj => by
    have hb := rrPcOf_bounds hi j hj; unfold writeByte
    rw [beq_false_of_ne fun e => by subst e; omega]; rfl
  have k0 := kb 0 (by decide); rw [BitVec.add_zero] at k0
  unfold readU32; rw [k0, kb 1 (by decide), kb 2 (by decide), kb 3 (by decide)]; exact hr i hi

private theorem rr_romLoaded_writeU64 {m : BitVec 64 → BitVec 8} (hr : RRRomLoaded m) {a : BitVec 64}
    (ha : 0x80001000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) (v : BitVec 64) : RRRomLoaded (writeU64 m a v) := by
  have k : ∀ j, j < 8 → 0x80001000 ≤ (a + BitVec.ofNat 64 j).toNat := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeU64
  exact rr_romLoaded_writeByte (rr_romLoaded_writeByte (rr_romLoaded_writeByte (rr_romLoaded_writeByte
    (rr_romLoaded_writeByte (rr_romLoaded_writeByte (rr_romLoaded_writeByte (rr_romLoaded_writeByte hr ha _)
      (k 1 (by decide)) _) (k 2 (by decide)) _) (k 3 (by decide)) _)
      (k 4 (by decide)) _) (k 5 (by decide)) _) (k 6 (by decide)) _) (k 7 (by decide)) _

private theorem rr_readU64_writeU64_slot {mem : BitVec 64 → BitVec 8} {slot va vb : BitVec 64}
    {old : Option (BitVec 64)}
    (hOld : ∀ v, old = some v → readU64 mem slot = v)
    (hAlVa : va.toNat % 8 = 0) (hAlSl : slot.toNat % 8 = 0)
    (hBndVa : va.toNat + 8 < 2 ^ 64) (hBndSl : slot.toNat + 8 < 2 ^ 64) :
    ∀ v, rrUpdSlot slot va vb old = some v → readU64 (writeU64 mem va vb) slot = v := by
  cases old with
  | none => intro _ h; cases h
  | some oldv =>
    intro v hv; unfold rrUpdSlot at hv; cases hv
    by_cases hEq : va = slot
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]
      exact PhysProofOS.Isolation.readU64_on mem va vb
    · rw [beq_false_of_ne hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hDisj : slot.toNat + 8 ≤ va.toNat ∨ va.toNat + 8 ≤ slot.toNat := by
        have hne : va.toNat ≠ slot.toNat := fun e => hEq (BitVec.eq_of_toNat_eq e)
        omega
      have hByte : ∀ j, j < 8 → writeU64 mem va vb (slot + BitVec.ofNat 64 j) = mem (slot + BitVec.ofNat 64 j) := fun j hj =>
        writeU64_disj' (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hBndVa vb
      have h0 := hByte 0 (by decide); rw [BitVec.add_zero] at h0
      have hRd : readU64 (writeU64 mem va vb) slot = readU64 mem slot := by
        unfold readU64; rw [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
          hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide)]
      exact hRd.trans (hOld oldv rfl)

private theorem rr_readU64_writeByte_canary {mem : BitVec 64 → BitVec 8} {slot : BitVec 64}
    (hSl : 0x80001020 ≤ slot.toNat) (hBnd : slot.toNat + 8 < 2 ^ 64) (b : BitVec 8) :
    readU64 (writeByte mem STAGE3_VAULT_CANARY_ADDR b) slot = readU64 mem slot := by
  have hb : ∀ j, j < 8 → writeByte mem STAGE3_VAULT_CANARY_ADDR b (slot + BitVec.ofNat 64 j) = mem (slot + BitVec.ofNat 64 j) := by
    intro j hj; unfold writeByte
    rw [beq_false_of_ne fun e => by
      have := congrArg BitVec.toNat e
      simp only [STAGE3_VAULT_CANARY_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega]; rfl
  have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0
  unfold readU64; rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

private theorem rr_csr_priv_ok (ms : BitVec 64) (c : BitVec 12)
    (hc : c = CSR_MTVEC ∨ c = CSR_MEPC ∨ c = CSR_MCAUSE ∨ c = CSR_MTVAL ∨ c = CSR_MSCRATCH ∨
          c = CSR_SATP ∨ c = CSR_PMPCFG0 ∨ c = CSR_MSTATUS ∨ c = CSR_PMPADDR0 ∨ c = CSR_PMPADDR1 ∨
          c = CSR_PMPADDR2 ∨ c = CSR_PMPADDR3 ∨ c = CSR_PMPADDR4 ∨ c = CSR_PMPADDR5 ∨
          c = CSR_PMPADDR6 ∨ c = CSR_PMPADDR7) :
    (decide (PRIV_M < csrPriv ms c) || csrReadOnly c || !csrExists c) = false := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold csrPriv csrReadOnly csrExists; first | rfl | (split <;> rfl))

private theorem rr_fin8_cases (i : Fin 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact .inl rfl | 1, _ => exact .inr (.inl rfl) | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr (.inl rfl))) | 4, _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 5, _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | 6, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | 7, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) | _ + 8, h => omega

/-- Address belongs to the RR kernel's writable boot region: PT pages, Vault fixed, mailbox, sched meta, or contexts. -/
def inRRBootWritable (a : BitVec 64) : Bool :=
  inPtPages a || inVaultFixed a || inMailbox a || inSchedMeta a || inCtxAll a

/-- Address belongs to the RR kernel's runtime-writable region for active domain `d`: mailbox, sched meta, or `CTX_d`. -/
def inRRRunWritable (d : Dom) (a : BitVec 64) : Bool :=
  inMailbox a || inSchedMeta a || inCtx d a

private theorem rrCsrrwStep_sound {s s' : RRMSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} {rd a : BitVec 5} {csr : BitVec 12} {i : Sample}
    (hm : s.Matches r0 mem0 uart0 m) (hH : s.halted = false) (hTaken : m.irq.taken (m.lines i) = none)
    (hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (rrRomWord s.pcIdx))
    (hDec : decodeStage3 (rrRomWord s.pcIdx) = .base (.csrrw rd a csr))
    (hRead : ∀ r, readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } r = s.regs.eval r0 r)
    (hRead0 : ∀ r, readReg3 m.irq.base r = s.regs.eval r0 r)
    (hNextPc : m.irq.base.pc + 4#64 = rrPcOf (s.pcIdx + 1))
    (hNonClint : clintAccess m.irq.base = none → irqAccess m.irq.base = none →
      stepClint i m = updBase m (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.csrrw rd a csr))))
    (hs : rrCsrrwStep s rd a csr = some s') :
    s'.Matches r0 mem0 uart0 (stepClint i m) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (s.pmpcfg0 ≠ 0#64 → s'.pmpcfg0 ≠ 0#64) ∧
    s'.ctxDom = s.ctxDom ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
  unfold rrCsrrwStep at hs
  split at hs; · cases hs
  rename_i hRd0
  have hrd : rd = 0#5 := Classical.byContradiction fun hne => hRd0 (bne_iff_ne.mpr hne)
  subst hrd
  cases hva : s.regs.get? a with
  | none => rw [hva] at hs; cases hs
  | some v =>
    rw [hva] at hs; dsimp only at hs
    have hRa : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } a = v := (hRead a).trans (Regs32.eval_of_get? r0 s.regs hva)
    have hRa0 : readReg3 m.irq.base a = v := (hRead0 a).trans (Regs32.eval_of_get? r0 s.regs hva)
    have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
    have hWr0 : ∀ st w, writeReg3 st 0#5 w = st := fun _ _ => rfl
    have hExecCsr : ∀ (c : BitVec 12), csr = c →
        (c = CSR_MTVEC ∨ c = CSR_MEPC ∨ c = CSR_MCAUSE ∨ c = CSR_MTVAL ∨ c = CSR_MSCRATCH ∨
         c = CSR_SATP ∨ c = CSR_PMPCFG0 ∨ c = CSR_MSTATUS ∨ c = CSR_PMPADDR0 ∨ c = CSR_PMPADDR1 ∨
         c = CSR_PMPADDR2 ∨ c = CSR_PMPADDR3 ∨ c = CSR_PMPADDR4 ∨ c = CSR_PMPADDR5 ∨
         c = CSR_PMPADDR6 ∨ c = CSR_PMPADDR7) → c ≠ CSR_MIE → c ≠ CSR_MIP →
        stepClint i m = updBase m { writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } c v with pc := rrPcOf (s.pcIdx + 1) } := by
      intro c hc hOkC h1 h2; subst hc
      have hia : irqAccess m.irq.base = none := by
        unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]
        rw [hm.priv, beq_false_of_ne h1, beq_false_of_ne h2]; rfl
      rw [hNonClint hca hia]
      have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.csrrw 0#5 a csr)) =
          { writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } csr v with pc := rrPcOf (s.pcIdx + 1) } := by
        unfold s3ExecBody; dsimp only
        rw [hRa, hm.priv, hNextPc, rr_csr_priv_ok m.irq.base.mstatus csr hOkC]
        simp only [Bool.false_eq_true, ↓reduceIte, hWr0]
      rw [hBody]
    cases hCk : rrClassifyCsr csr with
    | none => rw [hCk] at hs; cases hs
    | some ck =>
      rw [hCk] at hs; have hCsr := rrClassifyCsr_eq hCk; subst hCsr
      cases ck with
      | mie =>
        cases hs
        have hia : irqAccess m.irq.base = some ⟨0#5, CSR_MIE, true, fun _ => v⟩ := by
          unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hm.priv, hRa0]; rfl
        have hSt : stepClint i m = { m with irq := { m.irq with
            base := { m.irq.base with pc := rrPcOf (s.pcIdx + 1), mcycle := m.irq.base.mcycle + 1 },
            mie := v &&& MIE_FIELDS } } := by
          rw [stepClint_of_none hca]; unfold stepIrq; rw [hm.halted.trans hH, hTaken, hia]
          unfold IrqState.access; dsimp only; rw [hWr0, hNextPc]
          simp only [Bool.false_eq_true, beq_self_eq_true, Bool.and_self, ↓reduceIte, show (CSR_MIE == CSR_MIP) = false by decide, Bool.and_false]
        rw [hSt]; exact ⟨{ hm with pc := rfl, mie := rfl }, rfl, id, rfl, rfl, rfl⟩
      | mtvec =>
        cases hs; rw [hExecCsr CSR_MTVEC rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]; rw [hm.mtvec]
        exact ⟨{ hm with pc := rfl, mtvec := rfl }, rfl, id, rfl, rfl, rfl⟩
      | mepc =>
        cases hs; rw [hExecCsr CSR_MEPC rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mepc := rfl }, rfl, id, rfl, rfl, rfl⟩
      | mcause =>
        cases hs; rw [hExecCsr CSR_MCAUSE rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mcause := rfl }, rfl, id, rfl, rfl, rfl⟩
      | mtval =>
        cases hs; rw [hExecCsr CSR_MTVAL rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mtval := rfl }, rfl, id, rfl, rfl, rfl⟩
      | mscratch =>
        cases hs; rw [hExecCsr CSR_MSCRATCH rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mscratch := rfl }, rfl, id, rfl, rfl, rfl⟩
      | satp =>
        cases hs; rw [hExecCsr CSR_SATP rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]; rw [hm.satp]
        exact ⟨{ hm with pc := rfl, satp := rfl }, rfl, id, rfl, rfl, rfl⟩
      | pmpcfg0 =>
        dsimp only at hs
        cases hAct : (writePmpCfg0Locked s.pmpcfg0 v == STAGE3_PMPCFG0 &&
          s.pmpaddr0 == STAGE3_PMPADDR0 && s.pmpaddr1 == STAGE3_PMPADDR1 &&
          s.pmpaddr2 == STAGE3_PMPADDR2 && s.pmpaddr3 == STAGE3_PMPADDR3 &&
          s.pmpaddr4 == STAGE3_PMPADDR4 && s.pmpaddr5 == STAGE3_PMPADDR5 &&
          s.pmpaddr6 == STAGE3_PMPADDR6 && s.pmpaddr7 == STAGE3_PMPADDR7) with
        | false => rw [hAct] at hs; cases hs
        | true =>
          rw [hAct] at hs; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hAct
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcfg, ha0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩ := hAct
          rw [hExecCsr CSR_PMPCFG0 rfl (by decide) (by decide) (by decide)]; dsimp only [writeCsr3]; rw [hm.pmpcfg0]
          have hPmpNew : stage3PmpActive { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), pmpcfg0 := writePmpCfg0Locked s.pmpcfg0 v } :=
            ⟨hcfg, hm.pmpaddr0.trans ha0, hm.pmpaddr1.trans ha1, hm.pmpaddr2.trans ha2,
             hm.pmpaddr3.trans ha3, hm.pmpaddr4.trans ha4, hm.pmpaddr5.trans ha5, hm.pmpaddr6.trans ha6, hm.pmpaddr7.trans ha7⟩
          refine ⟨{ hm with pc := rfl, pmpcfg0 := rfl, pmpOk := .inr hPmpNew }, rfl, fun _ => by rw [hcfg]; decide, rfl, rfl, rfl⟩
      | pmpaddr idx =>
        cases hCfg0 : (s.pmpcfg0 == 0#64) with
        | false => rw [hCfg0] at hs; cases hs
        | true =>
          rw [hCfg0] at hs; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs
          have h0 := eq_of_beq hCfg0
          have hCfgM : m.irq.base.pmpcfg0 = 0#64 := hm.pmpcfg0.trans h0
          rcases rr_fin8_cases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hExecCsr CSR_PMPADDR0 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR0 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr0 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR1 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR1 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr1 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr1 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR2 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR2 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr2 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr2 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR3 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR3 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr3 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr3 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR4 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR4 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr4 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr4 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR5 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR5 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr5 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr5 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR6 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR6 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr6 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr6 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR7 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR7 v = { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr7 := v &&& 0x003FFFFFFFFFFFFF#64 } := by unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr7 := rfl, pmpOk := .inl h0 }, rfl, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩

private theorem rrMStep_halted_false {s s' : RRMSym} (h : rrMStep s = some s') : s.halted = false := by
  cases s; unfold rrMStep at h; cases ‹Bool›
  · rfl
  · cases h

private theorem rrMStep_eq_active {s s' : RRMSym} (h : rrMStep s = some s') :
    rrMStepActive s.pcIdx s.regs s.writes s.uartTx s.ctxDom s.k1 s.k2 s.mbMsg s.mbTag s.curDom
      s.exA s.exB s.swCnt s.ctxPcOpt s.ctxA0Opt s.ctxA7Opt s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s = some s' := by
  have hH := rrMStep_halted_false h
  cases s; dsimp only at hH; subst hH; exact h

set_option maxRecDepth 32768 in
theorem rrMStep_sound {s s' : RRMSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hs0 : rrMStep s = some s') (i : Sample) :
    s'.Matches r0 mem0 uart0 (stepClint i m) ∧
    (∀ a, inRRBootWritable a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
    (s.pmpcfg0 ≠ 0#64 → s'.pmpcfg0 ≠ 0#64 ∧ ∀ a, inRRRunWritable s.ctxDom a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
    s'.ctxDom = s.ctxDom ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
  have hH : s.halted = false := rrMStep_halted_false hs0
  have hs := rrMStep_eq_active hs0
  have hTaken : m.irq.taken (m.lines i) = none := rr_taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) _
  unfold rrMStepActive at hs
  cases hIns : rrRomInstr s.pcIdx with
  | none => rw [hIns] at hs; cases hs
  | some ins =>
    rw [hIns] at hs; dsimp only at hs
    obtain ⟨hi, hDec⟩ := rrRomInstr_some hIns
    have hFw := rr_fetchWord_matches hm hi
    have hRead : ∀ r, readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } r = s.regs.eval r0 r := fun r => by
      unfold readReg3; split
      · rename_i hr; rw [eq_of_beq hr]; rfl
      · exact hm.regs r
    have hRead0 : ∀ r, readReg3 m.irq.base r = s.regs.eval r0 r := hRead
    have hDataView := (rr_running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)).2
    have hNextPc : m.irq.base.pc + 4#64 = rrPcOf (s.pcIdx + 1) := by rw [hm.pc]; exact rrPcOf_succ s.pcIdx hi
    have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
      unfold bumpWalk; rw [hm.priv]; rfl
    have hStepS3 : stepStage3 m.irq.base = s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) ins := by
      have hb := rrPcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
      rw [stepStage3_eq_execBody m.irq.base _ (rrPcOf s.pcIdx) (rrRomWord s.pcIdx) (hm.halted.trans hH) hBw
            (by rw [hm.pc]; exact rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .exec) hm.priv (rr_pmp_fetch_ok hm hi))
            (rr_inDramRange_of_bounds (.inr (.inl rfl)) hb.1 (by omega))
            (by rw [hm.mem, hm.rom s.pcIdx hi]), hDec]
    have hNonClint : clintAccess m.irq.base = none → irqAccess m.irq.base = none →
        stepClint i m = updBase m (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) ins) := fun hca hia => by
      rw [stepClint_of_none hca]; unfold stepIrq; rw [hm.halted.trans hH, hTaken, hia, hStepS3]; rfl
    have hWrReg : ∀ rd v r, (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v).regs r = (s.regs.set rd v).eval r0 r := fun rd v r => by
      rw [Regs32.eval_set]; unfold writeReg3; split
      · exact hm.regs r
      · dsimp only; split
        · rfl
        · exact hm.regs r
    have mkRegOk : ∀ (rd : BitVec 5) (v : BitVec 64) (t : Nat),
        ({ s with pcIdx := t, regs := s.regs.set rd v }).Matches r0 mem0 uart0
          (updBase m { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf t }) ∧
        (∀ a, inRRBootWritable a = false → ({ writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf t }).mem a = m.irq.base.mem a) ∧
        (s.pmpcfg0 ≠ 0#64 → s.pmpcfg0 ≠ 0#64 ∧ ∀ a, inRRRunWritable s.ctxDom a = false →
          ({ writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf t }).mem a = m.irq.base.mem a) ∧
        s.ctxDom = s.ctxDom ∧ m.mtimecmp = m.mtimecmp ∧ m.offset = m.offset := fun rd v t =>
      ⟨{ priv := (by unfold writeReg3; split <;> exact hm.priv), pc := rfl, regs := hWrReg rd v,
         mem := (by unfold writeReg3; split <;> exact hm.mem), rom := hm.rom,
         uart := (by unfold writeReg3; split <;> exact hm.uart),
         k1Ok := hm.k1Ok, k2Ok := hm.k2Ok, mbMsgOk := hm.mbMsgOk, mbTagOk := hm.mbTagOk,
         curDomOk := hm.curDomOk, exAOk := hm.exAOk, exBOk := hm.exBOk, swCntOk := hm.swCntOk,
         ctxPcOk := hm.ctxPcOk, ctxA0Ok := hm.ctxA0Ok, ctxA7Ok := hm.ctxA7Ok,
         mstatus := (by unfold writeReg3; split <;> exact hm.mstatus), mieOff := hm.mieOff, mprvOff := hm.mprvOff,
         mtvec := (by unfold writeReg3; split <;> exact hm.mtvec), mepc := (by unfold writeReg3; split <;> exact hm.mepc),
         mcause := (by unfold writeReg3; split <;> exact hm.mcause), mtval := (by unfold writeReg3; split <;> exact hm.mtval),
         mscratch := (by unfold writeReg3; split <;> exact hm.mscratch), satp := (by unfold writeReg3; split <;> exact hm.satp),
         pmpcfg0 := (by unfold writeReg3; split <;> exact hm.pmpcfg0), pmpaddr0 := (by unfold writeReg3; split <;> exact hm.pmpaddr0),
         pmpaddr1 := (by unfold writeReg3; split <;> exact hm.pmpaddr1), pmpaddr2 := (by unfold writeReg3; split <;> exact hm.pmpaddr2),
         pmpaddr3 := (by unfold writeReg3; split <;> exact hm.pmpaddr3), pmpaddr4 := (by unfold writeReg3; split <;> exact hm.pmpaddr4),
         pmpaddr5 := (by unfold writeReg3; split <;> exact hm.pmpaddr5), pmpaddr6 := (by unfold writeReg3; split <;> exact hm.pmpaddr6),
         pmpaddr7 := (by unfold writeReg3; split <;> exact hm.pmpaddr7),
         pmpOk := hm.pmpOk.imp id (fun hp => by unfold writeReg3; split <;> exact hp),
         mie := hm.mie, soft := hm.soft, msip := hm.msip,
         halted := (by unfold writeReg3; split <;> exact hm.halted), trapped := (by unfold writeReg3; split <;> exact hm.trapped) },
       fun _ _ => by unfold writeReg3; split <;> rfl,
       fun h => ⟨h, fun _ _ => by unfold writeReg3; split <;> rfl⟩, rfl, rfl, rfl⟩
    cases hAlu : rrEvalAlu (rrPcOf s.pcIdx) s.regs ins with
    | some p =>
      rcases p with ⟨rd, v⟩; rw [hAlu] at hs; cases hs
      have hca : clintAccess m.irq.base = none := by
        unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; cases ins with
        | base b => cases b <;> first | rfl | cases hAlu
        | _ => rfl
      have hia : irqAccess m.irq.base = none := by
        unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; cases ins with
        | base b => cases b <;> first | rfl | cases hAlu
        | _ => rfl
      rw [hNonClint hca hia]
      have hExec : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) ins =
          { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf (s.pcIdx + 1) } := by
        cases ins with
        | base b =>
          cases b with
          | auipc _ imm => simp only [rrEvalAlu, Option.some.injEq, Prod.mk.injEq] at hAlu; obtain ⟨rfl, rfl⟩ := hAlu; dsimp only [s3ExecBody]; rw [hNextPc, hm.pc, rrSextU20_eq]
          | lui _ imm => simp only [rrEvalAlu, Option.some.injEq, Prod.mk.injEq] at hAlu; obtain ⟨rfl, rfl⟩ := hAlu; dsimp only [s3ExecBody]; rw [hNextPc, rrSextU20_eq]
          | addi _ a k | ori _ a k =>
            dsimp only [rrEvalAlu] at hAlu; cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va => rw [ha] at hAlu; cases hAlu; dsimp only [s3ExecBody]; rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hNextPc, rrSext12_eq]
          | slli _ a _ | srli _ a _ =>
            dsimp only [rrEvalAlu] at hAlu; cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va => rw [ha] at hAlu; cases hAlu; dsimp only [s3ExecBody]; rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hNextPc]
          | andi _ a k =>
            dsimp only [rrEvalAlu] at hAlu; cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va =>
              rw [ha] at hAlu; cases hAlu; dsimp only [s3ExecBody]; rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hNextPc]
              have hAnd : (bif k == 1#12 then BitVec.ofNat 64 (va.toNat % 2) else va &&& rrSext12 k) = va &&& k.signExtend 64 := by
                cases hk1 : (k == 1#12) with
                | false => simp only [Bool.cond_false, rrSext12_eq]
                | true =>
                  rw [eq_of_beq hk1]; simp only [Bool.cond_true]; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show ((1#12).signExtend 64).toNat = 1 by decide, Nat.and_one_is_mod]
                  exact Nat.mod_eq_of_lt (by omega)
              rw [hAnd]
          | add _ a b | sub _ a b | or _ a b | and _ a b | xor _ a b =>
            dsimp only [rrEvalAlu] at hAlu; cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va => cases hb : s.regs.get? b with
              | none => rw [ha, hb] at hAlu; cases hAlu
              | some vb => rw [ha, hb] at hAlu; cases hAlu; dsimp only [s3ExecBody]; rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
          | _ => cases hAlu
        | mul _ a b | mulhu _ a b =>
          dsimp only [rrEvalAlu] at hAlu; cases ha : s.regs.get? a with
          | none => rw [ha] at hAlu; cases hAlu
          | some va => cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hAlu; cases hAlu
            | some vb => rw [ha, hb] at hAlu; cases hAlu; dsimp only [s3ExecBody]; rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
        | _ => cases hAlu
      rw [hExec]; exact mkRegOk rd v (s.pcIdx + 1)
    | none =>
      rw [hAlu] at hs; dsimp only at hs
      have hJump : ∀ (tgt : BitVec 64) (rs : Regs32) (s1 : RRMSym), rrJumpTo s tgt rs = some s1 →
          ∃ t, t < 322 ∧ tgt = rrPcOf t ∧ s1 = { s with pcIdx := t, regs := rs } ∧ jumpMisaligned tgt = false := by
        intro tgt rs s1 hj; unfold rrJumpTo at hj; dsimp only at hj
        cases hc : (((tgt - 0x80000000#64).toNat / 1288).beq 0 && ((tgt - 0x80000000#64).toNat % 4).beq 0) with
        | false => rw [hc] at hj; cases hj
        | true =>
          rw [hc] at hj; simp only [Bool.cond_true, Option.some.injEq] at hj
          simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          have ht : (tgt - 0x80000000#64).toNat / 4 < 322 := by have h1 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 1288)).mp hc.1; omega
          have heq : tgt = rrPcOf ((tgt - 0x80000000#64).toNat / 4) := by
            unfold rrPcOf; apply BitVec.eq_of_toNat_eq
            have hsub := BitVec.toNat_sub tgt 0x80000000#64
            rw [show (0x80000000#64 : BitVec 64).toNat = 0x80000000 from rfl] at hsub
            have hlt : (tgt - 0x80000000#64).toNat < 1288 := by omega
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := tgt.isLt; omega
          exact ⟨_, ht, heq, hj.symm, heq ▸ rrPcOf_aligned _ ht⟩
      cases ins with
      | sfenceVma a b =>
        cases hs
        have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
        have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
        rw [hNonClint hca hia]
        have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.sfenceVma a b) =
            { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1) } := by
          dsimp only [s3ExecBody]; rw [hm.priv, hNextPc]; rfl
        rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
      | base b =>
        cases b with
        | bne a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va =>
          cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some vb =>
          rw [ha, hb] at hs; dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          split at hs
          · rename_i hc; obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.bne a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf t } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                  show m.irq.base.pc + off.signExtend 64 = rrPcOf t from by rw [hm.pc, ← rrSext13_eq]; exact ht]
              simp only [hc, show jumpMisaligned (rrPcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
          · rename_i hc; cases hs; have hcf := Bool.eq_false_iff.mpr hc
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.bne a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
              simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
        | beq a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va =>
          cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some vb =>
          rw [ha, hb] at hs; dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          split at hs
          · rename_i hc; obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.beq a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf t } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                  show m.irq.base.pc + off.signExtend 64 = rrPcOf t from by rw [hm.pc, ← rrSext13_eq]; exact ht]
              simp only [hc, show jumpMisaligned (rrPcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
          · rename_i hc; cases hs; have hcf := Bool.eq_false_iff.mpr hc
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.beq a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
              simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
        | blt a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va =>
          cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some vb =>
          rw [ha, hb] at hs; dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          split at hs
          · rename_i hc; obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.blt a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf t } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                  show m.irq.base.pc + off.signExtend 64 = rrPcOf t from by rw [hm.pc, ← rrSext13_eq]; exact ht]
              simp only [hc, show jumpMisaligned (rrPcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
          · rename_i hc; cases hs; have hcf := Bool.eq_false_iff.mpr hc
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.blt a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
              simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
        | bltu a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va =>
          cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some vb =>
          rw [ha, hb] at hs; dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          split at hs
          · rename_i hc; obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.bltu a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf t } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                  show m.irq.base.pc + off.signExtend 64 = rrPcOf t from by rw [hm.pc, ← rrSext13_eq]; exact ht]
              simp only [hc, show jumpMisaligned (rrPcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
          · rename_i hc; cases hs; have hcf := Bool.eq_false_iff.mpr hc
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.bltu a b off)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
              simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [hEx]; exact ⟨{ hm with pc := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
        | jal rd off =>
          dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]; obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
          have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.jal rd off)) =
              { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (rrPcOf s.pcIdx + 4#64) with pc := rrPcOf t } := by
            dsimp only [s3ExecBody]
            rw [show m.irq.base.pc + off.signExtend 64 = rrPcOf t from by rw [hm.pc, ← rrSext21_eq]; exact ht,
                show m.irq.base.pc + 4#64 = rrPcOf s.pcIdx + 4#64 from by rw [hm.pc],
                show jumpMisaligned (rrPcOf t) = false from ht ▸ hal]; rfl
          rw [hEx]; exact mkRegOk rd (rrPcOf s.pcIdx + 4#64) t
        | jalr rd a imm =>
          dsimp only at hs; cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va =>
          rw [ha] at hs; dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]; obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
          have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.jalr rd a imm)) =
              { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (rrPcOf s.pcIdx + 4#64) with pc := rrPcOf t } := by
            dsimp only [s3ExecBody]
            rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, ← rrSext12_eq, ht,
                show m.irq.base.pc + 4#64 = rrPcOf s.pcIdx + 4#64 from by rw [hm.pc],
                show jumpMisaligned (rrPcOf t) = false from ht ▸ hal]; rfl
          rw [hEx]; exact mkRegOk rd (rrPcOf s.pcIdx + 4#64) t
        | ld rd a imm =>
          dsimp only at hs; cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va0 =>
          rw [ha, rrSext12_eq] at hs; dsimp only at hs
          generalize hva : va0 + imm.signExtend 64 = va at hs
          have hVal : ∃ v, s' = { s with pcIdx := s.pcIdx + 1, regs := s.regs.set rd v } ∧
              0x80001000 ≤ va.toNat ∧ va.toNat + 8 ≤ 0x80002000 ∧ readU64 (applyWrites mem0 s.writes) va = v := by
            have hSlot : ∀ (slot : BitVec 64) (opt : Option (BitVec 64)),
                0x80001000 ≤ slot.toNat → slot.toNat + 8 ≤ 0x80002000 →
                (∀ v, opt = some v → readU64 (applyWrites mem0 s.writes) slot = v) →
                va = slot → (match opt with | none => none | some v => some { s with pcIdx := s.pcIdx + 1, regs := s.regs.set rd v }) = some s' →
                ∃ v, s' = { s with pcIdx := s.pcIdx + 1, regs := s.regs.set rd v } ∧
                  0x80001000 ≤ va.toNat ∧ va.toNat + 8 ≤ 0x80002000 ∧ readU64 (applyWrites mem0 s.writes) va = v := by
              intro slot opt h1 h2 hok heq hopt; subst heq
              cases h : opt with
              | none => rw [h] at hopt; cases hopt
              | some v => rw [h] at hopt; cases hopt; exact ⟨v, rfl, h1, h2, hok v h⟩
            by_cases h1 : va = STAGE3_VAULT_K1_ADDR
            · rw [h1] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.k1 (by decide) (by decide) hm.k1Ok h1 hs
            rw [beq_false_of_ne h1] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h2 : va = STAGE3_VAULT_K2_ADDR
            · rw [h2] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.k2 (by decide) (by decide) hm.k2Ok h2 hs
            rw [beq_false_of_ne h2] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h3 : va = STAGE3_IPC_MSG_ADDR
            · rw [h3] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.mbMsg (by decide) (by decide) hm.mbMsgOk h3 hs
            rw [beq_false_of_ne h3] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h4 : va = STAGE3_IPC_TAG_ADDR
            · rw [h4] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.mbTag (by decide) (by decide) hm.mbTagOk h4 hs
            rw [beq_false_of_ne h4] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h5 : va = RR_CUR_DOM_ADDR
            · rw [h5] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.curDom (by decide) (by decide) hm.curDomOk h5 hs
            rw [beq_false_of_ne h5] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h6 : va = RR_EXITED_A_ADDR
            · rw [h6] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.exA (by decide) (by decide) hm.exAOk h6 hs
            rw [beq_false_of_ne h6] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h7 : va = RR_EXITED_B_ADDR
            · rw [h7] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.exB (by decide) (by decide) hm.exBOk h7 hs
            rw [beq_false_of_ne h7] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h8 : va = RR_SWITCH_COUNT_ADDR
            · rw [h8] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.swCnt (by decide) (by decide) hm.swCntOk h8 hs
            rw [beq_false_of_ne h8] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h9 : va = ctxBase s.ctxDom
            · rw [h9] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.ctxPcOpt (by cases s.ctxDom <;> decide) (by cases s.ctxDom <;> decide) hm.ctxPcOk h9 hs
            rw [beq_false_of_ne h9] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h10 : va = ctxBase s.ctxDom + 80#64
            · rw [h10] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.ctxA0Opt (by cases s.ctxDom <;> decide) (by cases s.ctxDom <;> decide) hm.ctxA0Ok h10 hs
            rw [beq_false_of_ne h10] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases h11 : va = ctxBase s.ctxDom + 136#64
            · rw [h11] at hs; simp only [beq_self_eq_true, ↓reduceIte] at hs; exact hSlot _ s.ctxA7Opt (by cases s.ctxDom <;> decide) (by cases s.ctxDom <;> decide) hm.ctxA7Ok h11 hs
            rw [beq_false_of_ne h11] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases hs
          obtain ⟨v, rfl, hLo, hHi, hRdV⟩ := hVal
          have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M va 8 PMP_R = true := by
            rcases hm.pmpOk with h0 | hp
            · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
            · exact rr_pmp_active_range_vault _ hp (.inr (.inr rfl)) (by omega) hHi _
          have hTr := rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .read) hm.priv hPmp
          have hca : clintAccess m.irq.base = none := by
            unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
            rw [hDataView, hRead0 a, Regs32.eval_of_get? r0 s.regs ha, hva, hTr]; dsimp only; rw [rr_not_clint_of_dram (by omega)]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.ld rd a imm)) =
              { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf (s.pcIdx + 1) } := by
            dsimp only [s3ExecBody, doLoad3]
            have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
              unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
            have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
              unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
            rw [hbd, hdv, hRead a, Regs32.eval_of_get? r0 s.regs ha, hva, hTr]; dsimp only
            rw [rr_inDramRange_of_bounds (.inr (.inr rfl)) (by omega) (by omega), hm.mem, hRdV, hNextPc]; rfl
          rw [hEx]; exact mkRegOk rd v (s.pcIdx + 1)
        | sd a b imm =>
          dsimp only at hs
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va0 =>
          cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some vb =>
          rw [ha, hb, rrSext12_eq] at hs; dsimp only at hs
          split at hs
          · rename_i hOk; cases hs
            generalize hva : va0 + imm.signExtend 64 = va at hOk ⊢
            simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at hOk
            have hPtRange : ((va - 0x80008000#64) >>> 12).toNat < 6 → (va - 0x80008000#64).toNat % 8 = 0 →
                0x80008000 ≤ va.toNat ∧ va.toNat ≤ 0x8000DFF8 ∧ va.toNat % 8 = 0 := by
              intro h1 h2
              have hsh : ((va - 0x80008000#64) >>> 12).toNat = (va - 0x80008000#64).toNat / 4096 := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hsub := BitVec.toNat_sub va 0x80008000#64
              rw [show (0x80008000#64 : BitVec 64).toNat = 0x80008000 from rfl] at hsub
              have := va.isLt; omega
            have hCtxRange : (va - 0x80001100#64).toNat < 512 → (va - 0x80001100#64).toNat % 8 = 0 →
                0x80001100 ≤ va.toNat ∧ va.toNat ≤ 0x800012F8 ∧ va.toNat % 8 = 0 := by
              intro h1 h2
              have hsub := BitVec.toNat_sub va 0x80001100#64
              rw [show (0x80001100#64 : BitVec 64).toNat = 0x80001100 from rfl] at hsub
              have := va.isLt; omega
            have hBndAl : 0x80001000 ≤ va.toNat ∧ va.toNat + 8 ≤ 0x80010000 ∧ va.toNat % 8 = 0 := by
              rcases hOk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨_, (((rfl | rfl) | ⟨h1, h2⟩) | ⟨h1, h2⟩)⟩
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · cases s.ctxDom <;> decide
              · cases s.ctxDom <;> decide
              · decide
              · decide
              · have := hCtxRange h1 h2; omega
              · have := hPtRange h1 h2; omega
            have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M va 8 PMP_W = true := by
              rcases hOk with hRun | ⟨h0, _⟩
              · have hV : va.toNat + 8 ≤ 0x80002000 := by
                  rcases hRun with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
                    first | decide | (cases s.ctxDom <;> decide)
                rcases hm.pmpOk with h0 | hp
                · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
                · exact rr_pmp_active_range_vault _ hp (.inr (.inr rfl)) (by omega) hV _
              · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
            have hTr := rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .write) hm.priv hPmp
            have hca : clintAccess m.irq.base = none := by
              unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
              rw [hDataView, hRead0 a, Regs32.eval_of_get? r0 s.regs ha, hva, hTr]; dsimp only; rw [rr_not_clint_of_dram (by omega)]; rfl
            have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
            rw [hNonClint hca hia]
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.sd a b imm)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), mem := writeU64 (applyWrites mem0 s.writes) va vb } := by
              dsimp only [s3ExecBody, doStore3]
              have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
              have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
              rw [hbd, hdv, hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hva, hTr]; dsimp only
              rw [rr_inDramRange_of_bounds (.inr (.inr rfl)) (by omega) hBndAl.2.1, hm.mem, hNextPc]; rfl
            rw [hEx]
            have hBndVa : va.toNat + 8 < 2 ^ 64 := by omega
            refine ⟨{ hm with
              pc := rfl, mem := rfl, rom := rr_romLoaded_writeU64 hm.rom hBndAl.1 hBndAl.2.1 vb,
              k1Ok := rr_readU64_writeU64_slot hm.k1Ok hBndAl.2.2 (by decide) hBndVa (by decide),
              k2Ok := rr_readU64_writeU64_slot hm.k2Ok hBndAl.2.2 (by decide) hBndVa (by decide),
              mbMsgOk := rr_readU64_writeU64_slot hm.mbMsgOk hBndAl.2.2 (by decide) hBndVa (by decide),
              mbTagOk := rr_readU64_writeU64_slot hm.mbTagOk hBndAl.2.2 (by decide) hBndVa (by decide),
              curDomOk := rr_readU64_writeU64_slot hm.curDomOk hBndAl.2.2 (by decide) hBndVa (by decide),
              exAOk := rr_readU64_writeU64_slot hm.exAOk hBndAl.2.2 (by decide) hBndVa (by decide),
              exBOk := rr_readU64_writeU64_slot hm.exBOk hBndAl.2.2 (by decide) hBndVa (by decide),
              swCntOk := rr_readU64_writeU64_slot hm.swCntOk hBndAl.2.2 (by decide) hBndVa (by decide),
              ctxPcOk := rr_readU64_writeU64_slot hm.ctxPcOk hBndAl.2.2 (by cases s.ctxDom <;> decide) hBndVa (by cases s.ctxDom <;> decide),
              ctxA0Ok := rr_readU64_writeU64_slot hm.ctxA0Ok hBndAl.2.2 (by cases s.ctxDom <;> decide) hBndVa (by cases s.ctxDom <;> decide),
              ctxA7Ok := rr_readU64_writeU64_slot hm.ctxA7Ok hBndAl.2.2 (by cases s.ctxDom <;> decide) hBndVa (by cases s.ctxDom <;> decide) },
              ?_, ?_, rfl, rfl, rfl⟩
            · intro x hOut; dsimp only; rw [hm.mem]
              have hDisj : x.toNat < va.toNat ∨ va.toNat + 8 ≤ x.toNat := by
                unfold inRRBootWritable inPtPages inVaultFixed inMailbox inSchedMeta inCtxAll at hOut
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
                  BitVec.le_def, BitVec.lt_def, STAGE3_VAULT_CANARY_ADDR, STAGE3_VAULT_K1_ADDR, STAGE3_VAULT_K2_ADDR,
                  BitVec.toNat_add, BitVec.toNat_ofNat] at hOut
                rcases hOk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨_, (((rfl | rfl) | ⟨h1, h2⟩) | ⟨h1, h2⟩)⟩
                · unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · cases s.ctxDom <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_ofNat] <;> omega
                · cases s.ctxDom <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
                · unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · have := hCtxRange h1 h2; omega
                · have := hPtRange h1 h2; omega
              exact writeU64_disj' hDisj hBndVa vb
            · intro hNe; refine ⟨hNe, fun x hOut => ?_⟩; dsimp only; rw [hm.mem]
              have hRun : va = STAGE3_IPC_MSG_ADDR ∨ va = STAGE3_IPC_TAG_ADDR ∨ va = RR_CUR_DOM_ADDR ∨
                  va = RR_EXITED_A_ADDR ∨ va = RR_EXITED_B_ADDR ∨ va = RR_SWITCH_COUNT_ADDR ∨
                  va = ctxBase s.ctxDom ∨ va = ctxBase s.ctxDom + 80#64 := by
                rcases hOk with hR | ⟨h0, _⟩
                · rcases hR with ((((((h | h) | h) | h) | h) | h) | h) | h <;> simp [h]
                · exact absurd h0 hNe
              have hDisj : x.toNat < va.toNat ∨ va.toNat + 8 ≤ x.toNat := by
                unfold inRRRunWritable inMailbox inSchedMeta at hOut
                simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hOut
                rcases hRun with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega
                · have hnc := hOut.2; rw [← Bool.not_eq_true, inCtx_iff] at hnc
                  cases hD : s.ctxDom <;> simp only [hD, ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_ofNat] at hnc ⊢ <;> omega
                · have hnc := hOut.2; rw [← Bool.not_eq_true, inCtx_iff] at hnc
                  cases hD : s.ctxDom <;> simp only [hD, ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hnc ⊢ <;> omega
              exact writeU64_disj' hDisj hBndVa vb
          · cases hs
        | sb a b imm =>
          dsimp only at hs
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va0 =>
          cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some vb =>
          rw [ha, hb, rrSext12_eq] at hs; dsimp only at hs
          generalize hva : va0 + imm.signExtend 64 = va at hs
          by_cases hUart : va = UART0_BASE
          · subst hUart; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs; subst hs
            have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M UART0_BASE 1 PMP_W = true := by
              rcases hm.pmpOk with h0 | hp
              · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 1 (.inl rfl) _
              · exact rr_pmp_active_range_low _ hp (.inl rfl) (by decide) _
            have hTr := rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .write) hm.priv hPmp
            have hca : clintAccess m.irq.base = none := by
              unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
            have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
            rw [hNonClint hca hia]
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.sb a b imm)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), uartTx := m.irq.base.uartTx ++ [vb.extractLsb' 0 8] } := by
              dsimp only [s3ExecBody, doStore3]
              have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
              have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
              rw [hbd, hdv, hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hva, hTr, hNextPc]; rfl
            rw [hEx]; exact ⟨{ hm with pc := rfl, uart := by rw [hm.uart, List.append_assoc] }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
          · rw [beq_false_of_ne hUart] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
            split at hs
            · rename_i hCan; cases hs
              simp only [Bool.and_eq_true, beq_iff_eq] at hCan; obtain ⟨h0, rfl⟩ := hCan
              have hPmp := rr_pmp_zero_range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (hm.pmpcfg0.trans h0) STAGE3_VAULT_CANARY_ADDR 1 (.inl rfl) PMP_W
              have hTr := rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .write) hm.priv hPmp
              have hca : clintAccess m.irq.base = none := by
                unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              rw [hNonClint hca hia]
              have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.sb a b imm)) =
                  { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), mem := writeByte (applyWrites mem0 s.writes) STAGE3_VAULT_CANARY_ADDR (vb.extractLsb' 0 8) } := by
                dsimp only [s3ExecBody, doStore3]
                have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                  unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
                have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                  unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
                rw [hbd, hdv, hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hva, hTr]
                dsimp only [storeBytePhys3]; rw [hm.mem, hNextPc]; rfl
              rw [hEx]
              have hCanM : ({ s with pcIdx := s.pcIdx + 1, writes := .byte STAGE3_VAULT_CANARY_ADDR (vb.extractLsb' 0 8) :: s.writes }).Matches r0 mem0 uart0
                  (updBase m { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), mem := writeByte (applyWrites mem0 s.writes) STAGE3_VAULT_CANARY_ADDR (vb.extractLsb' 0 8) }) :=
                { hm with
                  pc := rfl, mem := rfl, rom := rr_romLoaded_writeByte hm.rom (by decide) _,
                  k1Ok := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.k1Ok v hv),
                  k2Ok := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.k2Ok v hv),
                  mbMsgOk := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.mbMsgOk v hv),
                  mbTagOk := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.mbTagOk v hv),
                  curDomOk := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.curDomOk v hv),
                  exAOk := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.exAOk v hv),
                  exBOk := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.exBOk v hv),
                  swCntOk := fun v hv => (rr_readU64_writeByte_canary (by decide) (by decide) _).trans (hm.swCntOk v hv),
                  ctxPcOk := fun v hv => (rr_readU64_writeByte_canary (by cases s.ctxDom <;> decide) (by cases s.ctxDom <;> decide) _).trans (hm.ctxPcOk v hv),
                  ctxA0Ok := fun v hv => (rr_readU64_writeByte_canary (by cases s.ctxDom <;> decide) (by cases s.ctxDom <;> decide) _).trans (hm.ctxA0Ok v hv),
                  ctxA7Ok := fun v hv => (rr_readU64_writeByte_canary (by cases s.ctxDom <;> decide) (by cases s.ctxDom <;> decide) _).trans (hm.ctxA7Ok v hv) }
              refine ⟨hCanM, fun x hOut => ?_, fun hNe => absurd h0 hNe, rfl, rfl, rfl⟩
              dsimp only; rw [hm.mem]; unfold writeByte
              have hne : x ≠ STAGE3_VAULT_CANARY_ADDR := fun e => by subst e; revert hOut; decide
              rw [beq_false_of_ne hne]; rfl
            · cases hs
        | csrrw rd a csr =>
          obtain ⟨hm', hMem, hCfg, hDom, hCmp, hOff⟩ := rrCsrrwStep_sound hm hH hTaken hFw hDec hRead hRead0 hNextPc hNonClint hs
          exact ⟨hm', fun _ _ => congrFun hMem _, fun h => ⟨hCfg h, fun _ _ => congrFun hMem _⟩, hDom, hCmp, hOff⟩
        | csrrs rd a csr =>
          dsimp only at hs; split at hs; · cases hs
          rename_i ha0; have hae : a = 0#5 := Classical.byContradiction fun hne => ha0 (bne_iff_ne.mpr hne); subst hae
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hCsrOk : ∀ (c : BitVec 12) (v : BitVec 64), csr = c →
              (c = CSR_MCAUSE ∧ v = s.mcause ∨ c = CSR_MEPC ∧ v = s.mepc ∨ c = CSR_SATP ∧ v = s.satp) →
              s' = { s with pcIdx := s.pcIdx + 1, regs := s.regs.set rd v } →
              s'.Matches r0 mem0 uart0 (stepClint i m) ∧
              (∀ a, inRRBootWritable a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
              (s.pmpcfg0 ≠ 0#64 → s'.pmpcfg0 ≠ 0#64 ∧ ∀ a, inRRRunWritable s.ctxDom a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
              s'.ctxDom = s.ctxDom ∧ (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
            intro c v hc hcv hsEq; subst hc hsEq
            have hia : irqAccess m.irq.base = none := by
              unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hm.priv]
              rcases hcv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            rw [hNonClint hca hia]
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.csrrs rd 0#5 csr)) =
                { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := rrPcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody]; rw [hm.priv, hNextPc]
              have hRdMc : ∀ st : Stage3State, readCsr3 st CSR_MCAUSE = st.mcause := fun _ => rfl
              have hRdMe : ∀ st : Stage3State, readCsr3 st CSR_MEPC = st.mepc := fun _ => rfl
              have hRdSa : ∀ st : Stage3State, readCsr3 st CSR_SATP = st.satp := fun _ => rfl
              rcases hcv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [rr_privM_lt_csrPriv, show (0#5 != 0#5) = false from rfl, show (!csrExists CSR_MCAUSE) = false from rfl]; simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rw [hRdMc, hm.mcause]
              · rw [rr_privM_lt_csrPriv, show (0#5 != 0#5) = false from rfl, show (!csrExists CSR_MEPC) = false from rfl]; simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rw [hRdMe, hm.mepc]
              · rw [rr_privM_lt_csrPriv, show (0#5 != 0#5) = false from rfl, show (!csrExists CSR_SATP) = false from rfl]; simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rw [hRdSa, hm.satp]
            rw [hEx]; exact mkRegOk rd v (s.pcIdx + 1)
          by_cases h1 : csr = CSR_MCAUSE
          · rw [h1] at hs; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs; exact hCsrOk _ _ h1 (.inl ⟨rfl, rfl⟩) hs.symm
          rw [beq_false_of_ne h1] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
          by_cases h2 : csr = CSR_MEPC
          · rw [h2] at hs; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs; exact hCsrOk _ _ h2 (.inr (.inl ⟨rfl, rfl⟩)) hs.symm
          rw [beq_false_of_ne h2] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
          by_cases h3 : csr = CSR_SATP
          · rw [h3] at hs; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hs; exact hCsrOk _ _ h3 (.inr (.inr ⟨rfl, rfl⟩)) hs.symm
          rw [beq_false_of_ne h3] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases hs
        | csrrc rd a csr =>
          dsimp only at hs; split at hs; · cases hs
          rename_i hCond; simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or] at hCond
          have hrd : rd = 0#5 := Classical.byContradiction hCond.1.1
          have hcsr : csr = CSR_MSTATUS := Classical.byContradiction hCond.2
          have haNe : a ≠ 0#5 := hCond.1.2
          subst hrd hcsr
          cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some va =>
          rw [ha] at hs; dsimp only at hs; split at hs
          · rename_i hNm; cases hs
            simp only [Bool.and_eq_true, beq_iff_eq] at hNm
            have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
            have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hm.priv]; rfl
            rw [hNonClint hca hia]
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base (.csrrc 0#5 a CSR_MSTATUS)) =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), mstatus := legalMstatus s.mstatus (s.mstatus &&& ~~~va) } := by
              have hRdMs : ∀ st : Stage3State, readCsr3 st CSR_MSTATUS = st.mstatus := fun _ => rfl
              have hWrMs : ∀ (st : Stage3State) (v : BitVec 64), writeCsr3 st CSR_MSTATUS v = { st with mstatus := legalMstatus st.mstatus v } := fun _ _ => rfl
              have hWr0 : ∀ (st : Stage3State) (v : BitVec 64), writeReg3 st 0#5 v = st := fun _ _ => rfl
              dsimp only [s3ExecBody]; rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hm.priv, hNextPc, rr_privM_lt_csrPriv]
              have hNeB : (a != 0#5) = true := bne_iff_ne.mpr haNe
              have hRo : csrReadOnly CSR_MSTATUS = false := rfl
              have hExC : csrExists CSR_MSTATUS = true := rfl
              simp only [hNeB, hRo, hExC, Bool.and_false, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [hRdMs, hWr0, hWrMs, hm.mstatus]
            rw [hEx]; exact ⟨{ hm with pc := rfl, mstatus := rfl, mieOff := hNm.1, mprvOff := hNm.2 }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
          · cases hs
        | wfi =>
          cases hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (rrRomWord s.pcIdx) (.base .wfi) =
              { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := rrPcOf (s.pcIdx + 1), halted := true } := by
            dsimp only [s3ExecBody]; rw [hm.priv, hNextPc]; rfl
          rw [hEx]; exact ⟨{ hm with pc := rfl, halted := rfl }, fun _ _ => rfl, fun h => ⟨h, fun _ _ => rfl⟩, rfl, rfl, rfl⟩
        | _ => cases hs
      | _ => cases hs

theorem rrMRun_sound : ∀ (n : Nat) (s s' : RRMSym) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
    s.Matches r0 mem0 uart0 m → rrMRun n s = some s' →
    s'.Matches r0 mem0 uart0 (runClint n smps m) ∧
    (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ n → ∀ a, inRRBootWritable a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a) ∧
    (s.pmpcfg0 ≠ 0#64 → ∀ k, k ≤ n → ∀ a, inRRRunWritable s.ctxDom a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a) ∧
    (runClint n smps m).mtimecmp = m.mtimecmp ∧ (runClint n smps m).offset = m.offset
  | 0, s, s', _, _, _, m, _, hm, hr => by
    cases hr; exact ⟨hm, fun _ h => absurd h (Nat.not_lt_zero _), fun k hk _ _ => by cases Nat.le_zero.mp hk; rfl,
      fun _ k hk _ _ => by cases Nat.le_zero.mp hk; rfl, rfl, rfl⟩
  | n + 1, s, s', r0, mem0, uart0, m, smps, hm, hr => by
    unfold rrMRun at hr
    cases hs : rrMStep s with
    | none => rw [hs] at hr; cases hr
    | some s1 =>
      rw [hs] at hr
      have hH0 : s.halted = false := rrMStep_halted_false hs
      obtain ⟨hm1, hMem1, hLock1, hDom1, hCmp1, hOff1⟩ := rrMStep_sound hm hs (smps 0)
      obtain ⟨hmN, hModeN, hMemN, hLockN, hCmpN, hOffN⟩ := rrMRun_sound n s1 s' r0 mem0 uart0 (stepClint (smps 0) m) (fun k => smps (k + 1)) hm1 hr
      refine ⟨hmN, fun k hk => ?_, fun k hk a ha => ?_, fun hNe k hk a ha => ?_, hCmpN.trans hCmp1, hOffN.trans hOff1⟩
      · cases k with
        | zero => exact ⟨hm.priv, hm.halted.trans hH0⟩
        | succ k => exact hModeN k (Nat.lt_of_succ_lt_succ hk)
      · cases k with
        | zero => rfl
        | succ k => exact (hMemN k (Nat.le_of_succ_le_succ hk) a ha).trans (hMem1 a ha)
      · cases k with
        | zero => rfl
        | succ k =>
          obtain ⟨h1Ne, h1M⟩ := hLock1 hNe
          exact (hLockN h1Ne k (Nat.le_of_succ_le_succ hk) a (hDom1.symm ▸ ha)).trans (h1M a ha)

/-! ### CLINT rearm (`253..260`, 8 steps), combined rearm+restore (`42` steps), and save entry (`102..144`) -/

private theorem rr_mstep_ld_mtime {s : RRMSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hPc : s.pcIdx = 256)
    (hH : s.halted = false) (hT1 : s.regs.get? t1 = some 0x0200C000#64) (i : Sample) :
    ({ s with pcIdx := 257, regs := s.regs.set t1 (m.mtime i) }).Matches r0 mem0 uart0 (stepClint i m) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
  have hTaken := rr_taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hm.halted.trans hH, hTaken]; rfl
  have hFw := rr_fetchWord_matches hm (by omega)
  have hWord : rrRomWord s.pcIdx = encLd t1 t1 0xFF8#12 := by rw [hPc]; decide +kernel
  have hDec : decodeStage3 (encLd t1 t1 0xFF8#12) = .base (.ld t1 t1 0xFF8#12) := by decide
  have hRead : readReg3 m.irq.base t1 = 0x0200C000#64 := by
    unfold readReg3; rw [hm.regs t1, Regs32.eval_of_get? r0 s.regs hT1]; rfl
  have hVa : (0x0200C000#64 : BitVec 64) + (0xFF8#12).signExtend 64 = MTIME_ADDR := by decide
  obtain ⟨_, hDataView⟩ := rr_running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)
  have hRun : PhysProofISA.Stage3Clint.running m.irq.base = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } :=
    (rr_running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)).1
  have hBd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
  have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M MTIME_ADDR 8 PMP_R = true := by
    rcases hm.pmpOk with h0 | hp
    · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
    · exact rr_pmp_active_range_low _ hp (.inr (.inr rfl)) (by decide) _
  have hCa : clintAccess m.irq.base = some ({ acc := .read, va := MTIME_ADDR, width := 8, rd := t1 }, .mtime, .whole) := by
    unfold clintAccess; rw [hFw, hWord]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
    rw [hRead, hVa, hDataView, rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .read) hm.priv hPmp]; rfl
  have hStep : stepClint i m = m.access i { acc := .read, va := MTIME_ADDR, width := 8, rd := t1 } .mtime .whole := by
    unfold stepClint; simp only [hStarts, ↓reduceIte, hCa]
  rw [hStep]; unfold ClintState.access; dsimp only [ClintState.read, Part.load]
  rw [hRun, hBd, hm.pc, hPc]
  have hWr : ∀ r, (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } t1 (m.mtime i)).regs r =
      (s.regs.set t1 (m.mtime i)).eval r0 r := fun r => by
    rw [Regs32.eval_set]; unfold writeReg3
    simp only [show (t1 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · exact hm.regs r
  refine ⟨{ hm with pc := (show rrPcOf 256 + 4#64 = rrPcOf 257 by decide), regs := hWr }, rfl, rfl, rfl⟩

private theorem rr_mstep_sd_mtimecmp {s : RRMSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hPc : s.pcIdx = 258)
    (hH : s.halted = false) (hT0 : s.regs.get? t0 = some MTIMECMP_ADDR) {v1 : BitVec 64}
    (hT1 : s.regs.get? t1 = some v1) (i : Sample) :
    ({ s with pcIdx := 259 }).Matches r0 mem0 uart0 (stepClint i m) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).mtimecmp = v1 ∧ (stepClint i m).offset = m.offset := by
  have hTaken := rr_taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hm.halted.trans hH, hTaken]; rfl
  have hFw := rr_fetchWord_matches hm (by omega)
  have hWord : rrRomWord s.pcIdx = encSd t0 t1 0#12 := by rw [hPc]; decide +kernel
  have hDec : decodeStage3 (encSd t0 t1 0#12) = .base (.sd t0 t1 0#12) := by decide
  have hR0 : readReg3 m.irq.base t0 = MTIMECMP_ADDR := by
    unfold readReg3; rw [hm.regs t0, Regs32.eval_of_get? r0 s.regs hT0]; rfl
  have hR1 : readReg3 m.irq.base t1 = v1 := by
    unfold readReg3; rw [hm.regs t1, Regs32.eval_of_get? r0 s.regs hT1]; rfl
  have hVa : MTIMECMP_ADDR + (0#12).signExtend 64 = MTIMECMP_ADDR := by decide
  obtain ⟨hRun, hDataView⟩ := rr_running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)
  have hBd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
  have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M MTIMECMP_ADDR 8 PMP_W = true := by
    rcases hm.pmpOk with h0 | hp
    · exact rr_pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
    · exact rr_pmp_active_range_low _ hp (.inr (.inr rfl)) (by decide) _
  have hCa : clintAccess m.irq.base = some ({ acc := .write, va := MTIMECMP_ADDR, width := 8, val := v1 }, .mtimecmp, .whole) := by
    unfold clintAccess; rw [hFw, hWord]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
    rw [hR0, hR1, hVa, hDataView, rr_translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) (acc := .write) hm.priv hPmp]; rfl
  have hStep : stepClint i m = m.access i { acc := .write, va := MTIMECMP_ADDR, width := 8, val := v1 } .mtimecmp .whole := by
    unfold stepClint; simp only [hStarts, ↓reduceIte, hCa]
  rw [hStep]; unfold ClintState.access; dsimp only [ClintState.write, Part.store]
  rw [hRun, hBd, hm.pc, hPc]
  exact ⟨{ hm with pc := (show rrPcOf 258 + 4#64 = rrPcOf 259 by decide) }, rfl, rfl, rfl⟩

/-- Locked M-mode symbolic state helper (`stage3PmpActive`, `mtvec = RR_TRAP_HANDLER_PC`, `mstatus = 0xA_0000_0000`). -/
def rrLockedSym (pcIdx : Nat) (regs : Regs32) (writes : List MemWrite) (uart : List (BitVec 8))
    (ctxDom : Dom) (k1 k2 mbMsg mbTag curDom exA exB swCnt ctxPcOpt ctxA0Opt ctxA7Opt : Option (BitVec 64))
    (mepc mcause mtval mscratch satp mie : BitVec 64) (halted : Bool := false) : RRMSym :=
  { pcIdx, regs, writes, uartTx := uart, ctxDom, k1, k2, mbMsg, mbTag, curDom, exA, exB, swCnt,
    ctxPcOpt, ctxA0Opt, ctxA7Opt, mstatus := 0x0000000A00000000#64, mtvec := RR_TRAP_HANDLER_PC,
    mepc, mcause, mtval, mscratch, satp, pmpcfg0 := STAGE3_PMPCFG0,
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1, pmpaddr2 := STAGE3_PMPADDR2,
    pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5,
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7, mie, halted }

private theorem rr_rearm_step4 (mepc mcause mtval satp mie x : BitVec 64) :
    rrMStep (rrLockedSym 257 ((((Regs32.empty.set t0 MTIMECMP_ADDR).set t1 0x0200C000#64).set t2 RR_QUANTUM).set t1 x)
      [] [] .A none none none none none none none none none none none mepc mcause mtval 0#64 satp mie) =
    some (rrLockedSym 258 ((((Regs32.empty.set t0 MTIMECMP_ADDR).set t1 0x0200C000#64).set t2 RR_QUANTUM).set t1 (x + RR_QUANTUM))
      [] [] .A none none none none none none none none none none none mepc mcause mtval 0#64 satp mie) := rfl

private theorem rr_rearm_tail (mepc mcause mtval satp mie x : BitVec 64) :
    rrMRun 2 (rrLockedSym 259 ((((Regs32.empty.set t0 MTIMECMP_ADDR).set t1 0x0200C000#64).set t2 RR_QUANTUM).set t1 x)
      [] [] .A none none none none none none none none none none none mepc mcause mtval 0#64 satp mie) =
    some (rrLockedSym 261 (((Regs32.empty.set t0 MTIMECMP_ADDR).set t1 0x80#64).set t2 RR_QUANTUM)
      [] [] .A none none none none none none none none none none none mepc mcause mtval 0#64 satp 0x80#64) := rfl

/-- **CLINT rearm (`253..260`, 8 steps):** arms `mtimecmp := m.mtime (smps 3) + RR_QUANTUM`,
    enables `mie := 0x80`, and leaves `t6`, `mem`, `satp`, `mscratch`, `mstatus`, `uartTx`, and `offset` intact. -/
theorem rr_rearm_runs {m : ClintState} (hb : MModeBase m)
    (hpc : m.irq.base.pc = rrPcOf 253) (hms : m.irq.base.mstatus = 0x0000000A00000000#64)
    (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC) (hmsc : m.irq.base.aux.mscratch = 0#64)
    (smps : Nat → Sample) :
    let m' := runClint 8 smps m
    MModeBase m' ∧
    m'.irq.base.pc = rrPcOf 261 ∧
    m'.irq.base.regs t6 = m.irq.base.regs t6 ∧
    m'.irq.base.mstatus = 0x0000000A00000000#64 ∧
    m'.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧
    m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.mem = m.irq.base.mem ∧
    m'.irq.base.satp = m.irq.base.satp ∧
    m'.irq.base.mcause = m.irq.base.mcause ∧
    m'.irq.base.mtval = m.irq.base.mtval ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ∧
    m'.irq.mie = 0x80#64 ∧
    m'.mtimecmp = (smps 3).tick + m.offset + RR_QUANTUM ∧
    m'.offset = m.offset ∧
    (∀ k, k < 8 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 8 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = m.irq.base.satp) := by
  let s0 := rrLockedSym 253 Regs32.empty [] [] .A none none none none none none none none none none none
    m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval 0#64 m.irq.base.satp m.irq.mie
  have hm0 : s0.Matches m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m :=
    { priv := hb.priv, pc := hpc, regs := fun r => (Regs32.eval_empty _ hb.x0 r).symm,
      mem := rfl, rom := hb.rom, uart := (List.append_nil _).symm,
      k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun,
      curDomOk := fun _ => nofun, exAOk := fun _ => nofun, exBOk := fun _ => nofun, swCntOk := fun _ => nofun,
      ctxPcOk := fun _ => nofun, ctxA0Ok := fun _ => nofun, ctxA7Ok := fun _ => nofun,
      mstatus := hms, mieOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 3 = false by decide),
      mprvOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 17 = false by decide), mtvec := hmtvec, mepc := rfl,
      mcause := rfl, mtval := rfl, mscratch := hmsc, satp := rfl,
      pmpcfg0 := hb.pmp.1, pmpaddr0 := hb.pmp.2.1, pmpaddr1 := hb.pmp.2.2.1, pmpaddr2 := hb.pmp.2.2.2.1,
      pmpaddr3 := hb.pmp.2.2.2.2.1, pmpaddr4 := hb.pmp.2.2.2.2.2.1, pmpaddr5 := hb.pmp.2.2.2.2.2.2.1,
      pmpaddr6 := hb.pmp.2.2.2.2.2.2.2.1, pmpaddr7 := hb.pmp.2.2.2.2.2.2.2.2, pmpOk := .inr hb.pmp,
      mie := rfl, soft := hb.soft, msip := hb.msip, halted := hb.halted, trapped := hb.trapped }
  let s3 := rrLockedSym 256 (((Regs32.empty.set t0 MTIMECMP_ADDR).set t1 0x0200C000#64).set t2 RR_QUANTUM) [] [] .A
    none none none none none none none none none none none m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval 0#64 m.irq.base.satp m.irq.mie
  have h03 : rrMRun 3 s0 = some s3 := rfl
  obtain ⟨hm3, hMode03, _, _, _, hOff3⟩ := rrMRun_sound 3 s0 s3 _ _ _ m smps hm0 h03
  have hM03 : ∀ k, k ≤ 3 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = m.irq.base.satp := by
    intro k hk; match k, hk with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨(rrMStep_sound hm0 (show rrMStep s0 = some _ from rfl) (smps 0)).1.mem, (rrMStep_sound hm0 (show rrMStep s0 = some _ from rfl) (smps 0)).1.satp⟩
    | 2, _ =>
      have h1 := (rrMStep_sound hm0 (show rrMStep s0 = some _ from rfl) (smps 0)).1
      have h2 := (rrMStep_sound h1 (show rrMStep _ = some _ from rfl) (smps 1)).1
      exact ⟨h2.mem, h2.satp⟩
    | 3, _ => exact ⟨hm3.mem, hm3.satp⟩
    | _ + 4, h => omega
  have hMtime3 : (runClint 3 smps m).mtime (smps 3) = (smps 3).tick + m.offset := by unfold ClintState.mtime; rw [hOff3]
  -- Step 3 (pcIdx 256): ld t1, mtime
  obtain ⟨hm4, hMem4, _, hOff4⟩ := rr_mstep_ld_mtime hm3 rfl rfl rfl (smps 3)
  -- Step 4 (pcIdx 257): add t1, t1, t2
  let s4 := { s3 with pcIdx := 257, regs := s3.regs.set t1 ((runClint 3 smps m).mtime (smps 3)) }
  let s5 := { s3 with pcIdx := 258, regs := s3.regs.set t1 ((runClint 3 smps m).mtime (smps 3) + RR_QUANTUM) }
  have h45 : rrMStep s4 = some s5 :=
    rr_rearm_step4 m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.base.satp m.irq.mie ((runClint 3 smps m).mtime (smps 3))
  obtain ⟨hm5, _, _, _, _, hOff5⟩ := rrMStep_sound hm4 h45 (smps 4)
  -- Step 5 (pcIdx 258): sd mtimecmp
  obtain ⟨hm6, hMem6, hCmp6, hOff6⟩ := rr_mstep_sd_mtimecmp hm5 rfl rfl rfl rfl (smps 5)
  -- Steps 6..7 (pcIdx 259..260): addi t1, 0x80; csrrw mie, t1
  let s6 := { s5 with pcIdx := 259 }
  let s8 := rrLockedSym 261 (((Regs32.empty.set t0 MTIMECMP_ADDR).set t1 0x80#64).set t2 RR_QUANTUM) [] [] .A
    none none none none none none none none none none none m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval 0#64 m.irq.base.satp 0x80#64
  have h68 : rrMRun 2 s6 = some s8 :=
    rr_rearm_tail m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.base.satp m.irq.mie ((runClint 3 smps m).mtime (smps 3) + RR_QUANTUM)
  obtain ⟨hm8, hMode68, _, _, hCmp8, hOff8⟩ := rrMRun_sound 2 s6 s8 _ _ _ _ (fun k => smps (6 + k)) hm6 h68
  have h6split : runClint 6 smps m = stepClint (smps 5) (stepClint (smps 4) (stepClint (smps 3) (runClint 3 smps m))) := by
    rw [show (6 : Nat) = 3 + 3 by decide, rr_runClint_add]; rfl
  have h8split : runClint 8 smps m = runClint 2 (fun k => smps (6 + k)) (runClint 6 smps m) := by
    rw [show (8 : Nat) = 6 + 2 by decide, rr_runClint_add]
  have h7split : runClint 7 smps m = stepClint (smps 6) (runClint 6 smps m) := by
    rw [show (7 : Nat) = 6 + 1 by decide, rr_runClint_add]; rfl
  have h4split : runClint 4 smps m = stepClint (smps 3) (runClint 3 smps m) := by
    rw [show (4 : Nat) = 3 + 1 by decide, rr_runClint_add]; rfl
  have h5split : runClint 5 smps m = stepClint (smps 4) (stepClint (smps 3) (runClint 3 smps m)) := by
    rw [show (5 : Nat) = 3 + 2 by decide, rr_runClint_add]; rfl
  rw [← h6split] at hm6 hMem6 hCmp6 hOff6 hm8 hCmp8 hOff8
  rw [← h8split] at hm8 hCmp8 hOff8
  have hMb8 : MModeBase (runClint 8 smps m) :=
    ⟨hm8.priv, hm8.mstatus.symm ▸ hm8.mieOff, hm8.mstatus.symm ▸ hm8.mprvOff,
     hm8.pmpOk.resolve_left (show STAGE3_PMPCFG0 ≠ 0#64 by decide), hm8.mem.symm ▸ hm8.rom, hm8.regs 0#5, hm8.halted, hm8.trapped, hm8.soft, hm8.msip⟩
  refine ⟨hMb8, hm8.pc, hm8.regs t6, hm8.mstatus, hm8.mtvec, hm8.mscratch, hm8.mem, hm8.satp, hm8.mcause, hm8.mtval,
    hm8.uart.trans (List.append_nil _), hm8.mie, hCmp8.trans (hCmp6.trans (by rw [hMtime3])),
    hOff8.trans (hOff6.trans (hOff5.trans (hOff4.trans hOff3))), ?_, ?_⟩
  · intro k hk
    by_cases h3 : k < 3
    · exact hMode03 k h3
    · have hk' : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hm3.priv, hm3.halted⟩
      · rw [h4split]; exact ⟨hm4.priv, hm4.halted⟩
      · rw [h5split]; exact ⟨hm5.priv, hm5.halted⟩
      · rw [h6split]; exact ⟨hm6.priv, hm6.halted⟩
      · rw [show (7 : Nat) = 6 + 1 by decide, rr_runClint_add, h6split]; exact hMode68 1 (by decide)
  · intro k hk
    by_cases h3 : k ≤ 3
    · exact hM03 k h3
    · have hk' : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl
      · rw [h4split]; exact ⟨hm4.mem, hm4.satp⟩
      · rw [h5split]; exact ⟨hm5.mem, hm5.satp⟩
      · exact ⟨hm6.mem, hm6.satp⟩
      · rw [h7split, h6split]
        have hm7 := (rrMStep_sound hm6 (show rrMStep s6 = some _ from rfl) (smps 6)).1
        exact ⟨hm7.mem, hm7.satp⟩
      · exact ⟨hm8.mem, hm8.satp⟩

/-- **Combined CLINT rearm + full 31-GPR & `mepc` context restore + `mret` (`253..294`, 42 steps).** -/
theorem rr_rearm_restore_mret_runs (target : Dom) {m : ClintState} (hb : MModeBase m)
    (hpc : m.irq.base.pc = rrPcOf 253) (ht6 : m.irq.base.regs t6 = ctxBase target)
    (hms : m.irq.base.mstatus = 0x0000000A00000000#64) (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC)
    (hmsc : m.irq.base.aux.mscratch = 0#64) (smps : Nat → Sample) :
    let m' := runClint 42 smps m
    m'.irq.base.privMode = PRIV_U ∧
    m'.irq.base.pc = legalEpc (ctxPc m.irq.base.mem target) ∧
    (∀ r : BitVec 5, m'.irq.base.regs r = ctxReg m.irq.base.mem target r) ∧
    m'.irq.base.mepc = legalEpc (ctxPc m.irq.base.mem target) ∧
    m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.mstatus = 0x0000000A00000080#64 ∧
    m'.irq.base.mem = m.irq.base.mem ∧
    m'.irq.base.satp = m.irq.base.satp ∧
    m'.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧
    m'.irq.base.mcause = m.irq.base.mcause ∧
    m'.irq.base.mtval = m.irq.base.mtval ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ∧
    stage3PmpActive m'.irq.base ∧
    m'.irq.base.halted = false ∧ m'.irq.base.trapped = false ∧
    m'.irq.mie = 0x80#64 ∧ m'.irq.soft = 0#64 ∧ m'.msip = 0#1 ∧
    m'.mtimecmp = (smps 3).tick + m.offset + RR_QUANTUM ∧ m'.offset = m.offset ∧
    (∀ k, k < 42 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 42 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = m.irq.base.satp) := by
  obtain ⟨hMb8, hPc8, hT6_8, hMs8, hMtvec8, hMsc8, hMem8, hSatp8, hMcause8, hMtval8, hUart8, hMie8, hCmp8, hOff8, hMode8, hOut8⟩ :=
    rr_rearm_runs hb hpc hms hmtvec hmsc smps
  obtain ⟨hPriv, hPc, hRegs, hMepc, hMsc, hMs, hMem, hSatp, hMtvec, hMcause, hMtval, hUart, hPmp, hHalt, hTrap, hMie, hSoft, hMsip, hCmp, hOff, hMode34, hOut34⟩ :=
    rr_restore_mret_runs target hMb8 hPc8 (hT6_8.trans ht6) hMs8 hMsc8 (fun k => smps (8 + k))
  have h42 : runClint 42 smps m = runClint 34 (fun k => smps (8 + k)) (runClint 8 smps m) := by
    rw [show (42 : Nat) = 8 + 34 by decide, rr_runClint_add]
  refine ⟨by rw [h42]; exact hPriv, by rw [h42, hPc, hMem8], fun r => by rw [h42, hRegs r, hMem8],
    by rw [h42, hMepc, hMem8], by rw [h42]; exact hMsc, by rw [h42]; exact hMs,
    by rw [h42, hMem]; exact hMem8, by rw [h42, hSatp]; exact hSatp8,
    by rw [h42, hMtvec]; exact hMtvec8, by rw [h42, hMcause]; exact hMcause8,
    by rw [h42, hMtval]; exact hMtval8, by rw [h42, hUart]; exact hUart8,
    by rw [h42]; exact hPmp, by rw [h42]; exact hHalt, by rw [h42]; exact hTrap,
    by rw [h42, hMie]; exact hMie8, by rw [h42]; exact hSoft, by rw [h42]; exact hMsip,
    by rw [h42, hCmp]; exact hCmp8, by rw [h42, hOff]; exact hOff8, ?_, ?_⟩
  · intro k hk; by_cases h8 : k < 8
    · exact hMode8 k h8
    · rw [show k = 8 + (k - 8) by omega, rr_runClint_add]; exact hMode34 (k - 8) (by omega)
  · intro k hk; by_cases h8 : k ≤ 8
    · exact hOut8 k h8
    · rw [show k = 8 + (k - 8) by omega, rr_runClint_add]
      have h := hOut34 (k - 8) (by omega); exact ⟨h.1.trans hMem8, h.2.trans hSatp8⟩

/-- **Trap entry + full 31-GPR & `mepc` save (`102..144`, `nSave d` steps = 41 for A, 40 for B):**
    saves EVERY user register `x1..x31` and `mepc` into `CTX_d` using `mscratch` without clobbering any
    user state, scrubs `mscratch := 0`, and reaches `dispatch` (`145`) with `t6 = ctxBase d`. -/
theorem rr_save_entry_runs (d : Dom) {m : ClintState} (hb : MModeBase m)
    (hpc : m.irq.base.pc = RR_TRAP_HANDLER_PC) (hsatp : m.irq.base.satp = d.satp)
    (hms : m.irq.base.mstatus = 0x0000000A00000000#64) (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC)
    (hmsc : m.irq.base.aux.mscratch = 0#64) (smps : Nat → Sample) :
    let m' := runClint (nSave d) smps m
    MModeBase m' ∧
    m'.irq.base.pc = rrPcOf 145 ∧
    m'.irq.base.mem = writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs ∧
    m'.irq.base.regs t6 = ctxBase d ∧
    m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.satp = d.satp ∧
    m'.irq.base.mstatus = 0x0000000A00000000#64 ∧
    m'.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧
    m'.irq.base.mepc = m.irq.base.mepc ∧
    m'.irq.base.mcause = m.irq.base.mcause ∧
    m'.irq.base.mtval = m.irq.base.mtval ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ∧
    m'.irq.mie = m.irq.mie ∧ m'.mtimecmp = m.mtimecmp ∧ m'.offset = m.offset ∧
    (∀ k, k < nSave d → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ nSave d → (runClint k smps m).irq.base.satp = d.satp ∧
      ∀ a, inCtx d a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a) := by
  -- Step 102: csrrw t6, t6, CSR_MSCRATCH (mscratch := orig t6, t6 := 0)
  obtain ⟨hEq1, hMb1⟩ := mmode_csrrw_mscratch hb hpc (idx := 102) (rd := t6) (rs1 := t6) rfl (smps 0)
  have hReadT6 : readReg3 m.irq.base t6 = m.irq.base.regs t6 := by unfold readReg3; rfl
  -- Steps 103..110 (6 steps for A, 5 steps for B) via rrMRun
  let m1 := stepClint (smps 0) m
  have hM1Regs : ∀ r, m1.irq.base.regs r = (Regs32.empty.set t6 0#64).eval m.irq.base.regs r := fun r => by
    dsimp only [m1]; rw [hEq1, Regs32.eval_set]; unfold writeReg3
    simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, hmsc]
    split
    · rfl
    · exact (Regs32.eval_empty m.irq.base.regs hb.x0 r).symm
  have hWrT6F : ∀ (st : Stage3State) (v : BitVec 64),
      (writeReg3 st t6 v).mem = st.mem ∧ (writeReg3 st t6 v).satp = st.satp ∧
      (writeReg3 st t6 v).mstatus = st.mstatus ∧ (writeReg3 st t6 v).mtvec = st.mtvec ∧
      (writeReg3 st t6 v).mepc = st.mepc ∧ (writeReg3 st t6 v).mcause = st.mcause ∧
      (writeReg3 st t6 v).mtval = st.mtval ∧ (writeReg3 st t6 v).uartTx = st.uartTx := by
    intro st v; unfold writeReg3; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, and_self]
  have hF1 := hWrT6F { m.irq.base with mcycle := m.irq.base.mcycle + 1 } m.irq.base.aux.mscratch
  let s1 := rrLockedSym 103 (Regs32.empty.set t6 0#64) [] [] d none none none none none none none none none none none
    m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval (m.irq.base.regs t6) d.satp m.irq.mie
  have hm1 : s1.Matches m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m1 :=
    { priv := hMb1.priv, pc := by dsimp only [m1]; rw [hEq1]; rfl, regs := hM1Regs,
      mem := by dsimp only [m1]; rw [hEq1]; exact hF1.1, rom := hb.rom,
      uart := by dsimp only [m1]; rw [hEq1]; exact hF1.2.2.2.2.2.2.2.trans (List.append_nil _).symm,
      k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun,
      curDomOk := fun _ => nofun, exAOk := fun _ => nofun, exBOk := fun _ => nofun, swCntOk := fun _ => nofun,
      ctxPcOk := fun _ => nofun, ctxA0Ok := fun _ => nofun, ctxA7Ok := fun _ => nofun,
      mstatus := by dsimp only [m1]; rw [hEq1]; exact hF1.2.2.1.trans hms,
      mieOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 3 = false by decide),
      mprvOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 17 = false by decide),
      mtvec := by dsimp only [m1]; rw [hEq1]; exact hF1.2.2.2.1.trans hmtvec,
      mepc := by dsimp only [m1]; rw [hEq1]; exact hF1.2.2.2.2.1,
      mcause := by dsimp only [m1]; rw [hEq1]; exact hF1.2.2.2.2.2.1,
      mtval := by dsimp only [m1]; rw [hEq1]; exact hF1.2.2.2.2.2.2.1,
      mscratch := by dsimp only [m1]; rw [hEq1]; exact hReadT6,
      satp := by dsimp only [m1]; rw [hEq1]; exact hF1.2.1.trans hsatp,
      pmpcfg0 := hMb1.pmp.1, pmpaddr0 := hMb1.pmp.2.1, pmpaddr1 := hMb1.pmp.2.2.1, pmpaddr2 := hMb1.pmp.2.2.2.1,
      pmpaddr3 := hMb1.pmp.2.2.2.2.1, pmpaddr4 := hMb1.pmp.2.2.2.2.2.1, pmpaddr5 := hMb1.pmp.2.2.2.2.2.2.1,
      pmpaddr6 := hMb1.pmp.2.2.2.2.2.2.2.1, pmpaddr7 := hMb1.pmp.2.2.2.2.2.2.2.2, pmpOk := .inr hMb1.pmp,
      mie := by dsimp only [m1]; rw [hEq1]; rfl, soft := hMb1.soft, msip := hMb1.msip,
      halted := hMb1.halted, trapped := hMb1.trapped }
  let nMid : Nat := match d with | .A => 6 | .B => 5
  let sMid := rrLockedSym 111 (Regs32.empty.set t6 (ctxBase d)) [] [] d none none none none none none none none none none none
    m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval (m.irq.base.regs t6) d.satp m.irq.mie
  have hMidRun : rrMRun nMid s1 = some sMid := by cases d <;> (dsimp only [nMid, s1, sMid]; rfl)
  obtain ⟨hmMid, hModeMid, _, _, hCmpMid, hOffMid⟩ := rrMRun_sound nMid s1 sMid _ _ _ m1 (fun k => smps (1 + k)) hm1 hMidRun
  have hMidMemSatp : ∀ k, k ≤ nMid →
      (runClint k (fun j => smps (1 + j)) m1).irq.base.mem = m.irq.base.mem ∧
      (runClint k (fun j => smps (1 + j)) m1).irq.base.satp = d.satp := by
    have hStepEq : ∀ n s s' m0 smps0, s.Matches m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m0 →
        rrMRun n s = some s' → (∀ j sj, j ≤ n → rrMRun j s = some sj → sj.writes = [] ∧ sj.satp = d.satp) →
        ∀ k, k ≤ n → (runClint k smps0 m0).irq.base.mem = m.irq.base.mem ∧ (runClint k smps0 m0).irq.base.satp = d.satp := by
      intro n
      induction n with
      | zero =>
        intro s _ m0 _ hm0 _ hall k hk; cases Nat.le_zero.mp hk
        have h0 := hall 0 s (Nat.le_refl _) rfl; exact ⟨hm0.mem.trans (by rw [h0.1]; rfl), hm0.satp.trans h0.2⟩
      | succ n ih =>
        intro s s' m0 smps0 hm0 hr hall k hk
        unfold rrMRun at hr; cases hs : rrMStep s with | none => rw [hs] at hr; cases hr | some sNext =>
        rw [hs] at hr
        cases k with
        | zero => have h0 := hall 0 s (Nat.zero_le _) rfl; exact ⟨hm0.mem.trans (by rw [h0.1]; rfl), hm0.satp.trans h0.2⟩
        | succ k =>
          exact ih sNext s' (stepClint (smps0 0) m0) (fun j => smps0 (j + 1)) (rrMStep_sound hm0 hs (smps0 0)).1 hr
            (fun j sj hj hrj => hall (j + 1) sj (Nat.succ_le_succ hj) (by unfold rrMRun; rw [hs]; exact hrj)) k (Nat.le_of_succ_le_succ hk)
    refine hStepEq nMid s1 sMid m1 (fun j => smps (1 + j)) hm1 hMidRun fun j sj hj hrj => ?_
    cases d with
    | A =>
      dsimp only [nMid, s1] at hj hrj
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => cases hrj; exact ⟨rfl, rfl⟩
      | _ + 7, h => omega
    | B =>
      dsimp only [nMid, s1] at hj hrj
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => cases hrj; exact ⟨rfl, rfl⟩
      | _ + 6, h => omega
  let mMid := runClint nMid (fun k => smps (1 + k)) m1
  have hMbMid : MModeBase mMid :=
    ⟨hmMid.priv, hmMid.mstatus.symm ▸ hmMid.mieOff, hmMid.mstatus.symm ▸ hmMid.mprvOff,
     hmMid.pmpOk.resolve_left (show STAGE3_PMPCFG0 ≠ 0#64 by decide), hmMid.mem.symm ▸ hmMid.rom, hmMid.regs 0#5, hmMid.halted, hmMid.trapped, hmMid.soft, hmMid.msip⟩
  have hOrigMid : ∀ r, r ≠ t6 → mMid.irq.base.regs r = m.irq.base.regs r := fun r hr => by
    rw [hmMid.regs r]; dsimp only [sMid, rrLockedSym]; rw [Regs32.eval_set]
    simp only [show (t6 == 0#5) = false from rfl, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
    exact Regs32.eval_empty _ hb.x0 r
  obtain ⟨hMbEnd, hPcEnd, hMemEnd, hT6End, hMscEnd, hSatpEnd, hMsEnd, hMtvecEnd, hMepcEnd, hMcauseEnd, hMtvalEnd, hUartEnd, hMieEnd, hCmpEnd, hOffEnd, hMode34, hOut34⟩ :=
    mmode_save_regs_runs d hMbMid hmMid.pc (hmMid.regs t6) m.irq.base.regs hOrigMid hmMid.mscratch (fun k => smps (1 + nMid + k))
  have hNSave : nSave d = 1 + nMid + 34 := by cases d <;> rfl
  have hEndSplit : runClint (nSave d) smps m = runClint 34 (fun k => smps (1 + nMid + k)) mMid := by
    rw [hNSave, rr_runClint_add, rr_runClint_add 1 nMid]; rfl
  have hCmp1 : m1.mtimecmp = m.mtimecmp := by dsimp only [m1]; rw [hEq1]
  have hOff1 : m1.offset = m.offset := by dsimp only [m1]; rw [hEq1]
  refine ⟨by rw [hEndSplit]; exact hMbEnd, by rw [hEndSplit]; exact hPcEnd,
    by rw [hEndSplit, hMemEnd, hmMid.mem, hmMid.mepc]; rfl,
    by rw [hEndSplit]; exact hT6End, by rw [hEndSplit]; exact hMscEnd,
    by rw [hEndSplit, hSatpEnd]; exact hmMid.satp,
    by rw [hEndSplit, hMsEnd]; exact hmMid.mstatus,
    by rw [hEndSplit, hMtvecEnd]; exact hmMid.mtvec,
    by rw [hEndSplit, hMepcEnd]; exact hmMid.mepc,
    by rw [hEndSplit, hMcauseEnd]; exact hmMid.mcause,
    by rw [hEndSplit, hMtvalEnd]; exact hmMid.mtval,
    by rw [hEndSplit, hUartEnd]; exact hmMid.uart.trans (List.append_nil _),
    by rw [hEndSplit, hMieEnd]; exact hmMid.mie,
    by rw [hEndSplit, hCmpEnd]; exact hCmpMid.trans hCmp1,
    by rw [hEndSplit, hOffEnd]; exact hOffMid.trans hOff1, ?_, ?_⟩
  · intro k hk
    by_cases h0 : k = 0
    · subst h0; exact ⟨hb.priv, hb.halted⟩
    · by_cases hm : k < 1 + nMid
      · rw [show k = 1 + (k - 1) by omega, rr_runClint_add]; exact hModeMid (k - 1) (by omega)
      · rw [show k = (1 + nMid) + (k - (1 + nMid)) by omega, rr_runClint_add, rr_runClint_add 1 nMid]
        exact hMode34 (k - (1 + nMid)) (by omega)
  · intro k hk
    by_cases h0 : k = 0
    · subst h0; exact ⟨hsatp, fun _ _ => rfl⟩
    · by_cases hm : k ≤ 1 + nMid
      · rw [show k = 1 + (k - 1) by omega, rr_runClint_add]
        have h := hMidMemSatp (k - 1) (by omega); exact ⟨h.2, fun a _ => congrFun h.1 a⟩
      · rw [show k = (1 + nMid) + (k - (1 + nMid)) by omega, rr_runClint_add, rr_runClint_add 1 nMid]
        have h := hOut34 (k - (1 + nMid)) (by omega)
        exact ⟨h.1.trans hmMid.satp, fun a ha => (h.2 a ha).trans (congrFun hmMid.mem a)⟩

/-! ### Full Reset-Clean Boot Proof (`RR_BOOT_STEPS = 9546`, `RR_BOOT_ARM_STEP = 9507`) -/

private def rrZeroPtPrefix (m : BitVec 64 → BitVec 8) (k : Nat) : BitVec 64 → BitVec 8 :=
  fun a => if 0x80008000 ≤ a.toNat ∧ a.toNat < 0x80008000 + 8 * k then 0#8 else m a

private theorem rrZeroPtPrefix_zero (m : BitVec 64 → BitVec 8) : rrZeroPtPrefix m 0 = m := by
  funext a; unfold rrZeroPtPrefix; split
  · omega
  · rfl

private theorem rrZeroPtPrefix_full (m : BitVec 64 → BitVec 8) : rrZeroPtPrefix m 3072 = zeroPtRange m := by
  funext a; unfold rrZeroPtPrefix zeroPtRange inPtPages
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]
  by_cases h : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000DFFF
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

private theorem writeU64_rrZeroPtPrefix (m : BitVec 64 → BitVec 8) {k : Nat} (hk : k < 3072) :
    writeU64 (rrZeroPtPrefix m k) (0x80008000#64 + BitVec.ofNat 64 (8 * k)) 0#64 = rrZeroPtPrefix m (k + 1) := by
  funext a
  have hBase : (0x80008000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80008000 + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  by_cases hNew : 0x80008000 + 8 * k ≤ a.toNat ∧ a.toNat < 0x80008000 + 8 * (k + 1)
  · unfold rrZeroPtPrefix; rw [ite_eq_left (by omega)]
    obtain ⟨j, hj1, rfl⟩ : ∃ j, j < 8 ∧ a = 0x80008000#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j := by
      refine ⟨a.toNat - (0x80008000 + 8 * k), by omega, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_add, hBase, BitVec.toNat_ofNat]; omega
    generalize 0x80008000#64 + BitVec.ofNat 64 (8 * k) = base
    unfold writeU64 writeByte
    match j, hj1 with
    | 0, _ => simp [BitVec.add_zero]
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 7, _ => simp [BitVec.extractLsb'_zero]
    | _ + 8, h => omega
  · rw [writeU64_disj' (by omega) (by omega)]
    unfold rrZeroPtPrefix
    by_cases hOld : 0x80008000 ≤ a.toNat ∧ a.toNat < 0x80008000 + 8 * k
    · rw [ite_eq_left hOld, ite_eq_left (by omega)]
    · rw [ite_eq_right hOld, ite_eq_right (by omega)]

private def rrZeroCtxPrefix (m : BitVec 64 → BitVec 8) (k : Nat) : BitVec 64 → BitVec 8 :=
  fun a => if 0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001100 + 8 * k then 0#8 else m a

private theorem rrZeroCtxPrefix_zero (m : BitVec 64 → BitVec 8) : rrZeroCtxPrefix m 0 = m := by
  funext a; unfold rrZeroCtxPrefix; split
  · omega
  · rfl

private theorem writeU64_rrZeroCtxPrefix (m : BitVec 64 → BitVec 8) {k : Nat} (hk : k < 64) :
    writeU64 (rrZeroCtxPrefix m k) (0x80001100#64 + BitVec.ofNat 64 (8 * k)) 0#64 = rrZeroCtxPrefix m (k + 1) := by
  funext a
  have hBase : (0x80001100#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80001100 + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  by_cases hNew : 0x80001100 + 8 * k ≤ a.toNat ∧ a.toNat < 0x80001100 + 8 * (k + 1)
  · unfold rrZeroCtxPrefix; rw [ite_eq_left (by omega)]
    obtain ⟨j, hj1, rfl⟩ : ∃ j, j < 8 ∧ a = 0x80001100#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j := by
      refine ⟨a.toNat - (0x80001100 + 8 * k), by omega, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_add, hBase, BitVec.toNat_ofNat]; omega
    generalize 0x80001100#64 + BitVec.ofNat 64 (8 * k) = base
    unfold writeU64 writeByte
    match j, hj1 with
    | 0, _ => simp [BitVec.add_zero]
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 7, _ => simp [BitVec.extractLsb'_zero]
    | _ + 8, h => omega
  · rw [writeU64_disj' (by omega) (by omega)]
    unfold rrZeroCtxPrefix
    by_cases hOld : 0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001100 + 8 * k
    · rw [ite_eq_left hOld, ite_eq_left (by omega)]
    · rw [ite_eq_right hOld, ite_eq_right (by omega)]

private def rrBootStartSym : RRMSym :=
  { pcIdx := 0, regs := Regs32.empty, writes := [], uartTx := [], ctxDom := .A,
    k1 := none, k2 := none, mbMsg := none, mbTag := none, curDom := none, exA := none, exB := none, swCnt := none,
    ctxPcOpt := none, ctxA0Opt := none, ctxA7Opt := none,
    mstatus := 0x0000000A00001800#64, mtvec := 0#64, mepc := 0#64, mcause := 0#64, mtval := 0#64, mscratch := 0#64,
    satp := 0#64, pmpcfg0 := 0#64, pmpaddr0 := 0#64, pmpaddr1 := 0#64, pmpaddr2 := 0#64, pmpaddr3 := 0#64,
    pmpaddr4 := 0#64, pmpaddr5 := 0#64, pmpaddr6 := 0#64, pmpaddr7 := 0#64, mie := 0#64, halted := false }

private def rrPtLoopSym (k : Nat) : RRMSym :=
  { rrBootStartSym with pcIdx := 3, regs := ((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64 }

private theorem rrPtLoop_step1 {k : Nat} (hk : k < 3072) :
    rrMStep (rrPtLoopSym k) = some { rrPtLoopSym k with pcIdx := 4, writes := [.u64 (0x80008000#64 + BitVec.ofNat 64 (8 * k)) 0#64] } := by
  have hSubK : (0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64).toNat = 8 * k := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hBnd : (((0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64) >>> 12).toNat.blt 6 &&
               ((0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64).toNat % 8).beq 0) = true := by
    have hsh : ((0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64) >>> 12).toNat = 8 * k / 4096 := by
      rw [BitVec.toNat_ushiftRight, hSubK, Nat.shiftRight_eq_div_pow]
    rw [hsh, hSubK]; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]; omega
  have hNe : ∀ x : BitVec 64, x.toNat < 0x80008000 → (0x80008000#64 + BitVec.ofNat 64 (8 * k) == x) = false := fun x hx =>
    beq_false_of_ne fun e => by
      have h1 := congrArg BitVec.toNat e
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1; omega
  have h1 : 0x80008000#64 + BitVec.ofNat 64 (8 * k) + rrSext12 0#12 = 0x80008000#64 + BitVec.ofNat 64 (8 * k) := by rw [rrSext12_eq]; simp
  unfold rrMStep rrMStepActive rrPtLoopSym rrBootStartSym; dsimp only [Bool.cond_false]
  rw [show rrRomInstr 3 = some (.base (.sd t0 x0 0#12)) from rfl]; dsimp only [rrEvalAlu]
  rw [show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64).get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * k)) from rfl,
      show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64).get? x0 = some 0#64 from rfl]
  dsimp only [rrUpdSlot, ctxBase]; simp only [h1, hBnd,
    hNe STAGE3_IPC_MSG_ADDR (by decide), hNe STAGE3_IPC_TAG_ADDR (by decide),
    hNe RR_CUR_DOM_ADDR (by decide), hNe RR_EXITED_A_ADDR (by decide),
    hNe RR_EXITED_B_ADDR (by decide), hNe RR_SWITCH_COUNT_ADDR (by decide),
    hNe RR_CTX_A_BASE (by decide), hNe (RR_CTX_A_BASE + 80#64) (by decide),
    hNe STAGE3_VAULT_K1_ADDR (by decide), hNe STAGE3_VAULT_K2_ADDR (by decide),
    Bool.false_or, Bool.or_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]

private theorem rrPtLoop_set_t0 (a b : BitVec 64) :
    (((Regs32.empty.set t0 a).set t2 0x6000#64).set t1 0x8000E000#64).set t0 b =
    ((Regs32.empty.set t0 b).set t2 0x6000#64).set t1 0x8000E000#64 := rfl

private theorem rrPtLoop_step2 (k : Nat) :
    rrMStep { rrPtLoopSym k with pcIdx := 4 } = some { rrPtLoopSym (k + 1) with pcIdx := 5 } := by
  have hNext : 0x80008000#64 + BitVec.ofNat 64 (8 * k) + rrSext12 8#12 = 0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (rrSext12 8#12).toNat = 8 by decide]; omega
  unfold rrMStep rrMStepActive rrPtLoopSym rrBootStartSym; dsimp only [Bool.cond_false]
  rw [show rrRomInstr 4 = some (.base (.addi t0 t0 8#12)) from rfl]; dsimp only [rrEvalAlu]
  rw [show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64).get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * k)) from rfl]
  dsimp only; rw [hNext, rrPtLoop_set_t0]

private theorem rrPtLoop_step3 {k : Nat} (hk : k < 3072) :
    rrMStep { rrPtLoopSym (k + 1) with pcIdx := 5 } =
      some { rrPtLoopSym (k + 1) with pcIdx := if k + 1 = 3072 then 6 else 3 } := by
  have hEq : (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)) != 0x8000E000#64) = decide (k + 1 ≠ 3072) := by
    by_cases he : k + 1 = 3072
    · have hk3 : k = 3071 := by omega
      rw [hk3]; decide
    · rw [decide_eq_true he, bne_iff_ne]; intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  unfold rrMStep rrMStepActive rrPtLoopSym rrBootStartSym; dsimp only [Bool.cond_false]
  rw [show rrRomInstr 5 = some (.base (.bne t0 t1 (-8#13))) from rfl]; dsimp only [rrEvalAlu]
  rw [show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)))).set t2 0x6000#64).set t1 0x8000E000#64).get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1))) from rfl,
      show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)))).set t2 0x6000#64).set t1 0x8000E000#64).get? t1 = some 0x8000E000#64 from rfl]
  dsimp only; rw [hEq]
  by_cases he : k + 1 = 3072
  · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [he, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    unfold rrJumpTo; dsimp only; rw [show (rrPcOf 5 + rrSext13 (-8#13) - 0x80000000#64).toNat = 0xC by decide]; rfl

private theorem rr_pt_zero_loop_runs (r0 : BitVec 5 → BitVec 64) (mem : BitVec 64 → BitVec 8) :
    ∀ (k : Nat), k ≤ 3072 → ∀ (m : ClintState) (smps : Nat → Sample),
      (rrPtLoopSym 0).Matches r0 mem [] m →
      ({ rrPtLoopSym k with pcIdx := if k = 3072 then 6 else 3 }).Matches r0 (rrZeroPtPrefix mem k) [] (runClint (3 * k) smps m) ∧
      (∀ j, j < 3 * k → (runClint j smps m).irq.base.privMode = PRIV_M ∧ (runClint j smps m).irq.base.halted = false) ∧
      (∀ j, j ≤ 3 * k → ∀ a, inRRBootWritable a = false → (runClint j smps m).irq.base.mem a = m.irq.base.mem a) ∧
      (runClint (3 * k) smps m).mtimecmp = m.mtimecmp ∧ (runClint (3 * k) smps m).offset = m.offset := by
  intro k hk
  induction k with
  | zero =>
    intro m _ hm; rw [rrZeroPtPrefix_zero]
    exact ⟨hm, fun _ h => absurd h (Nat.not_lt_zero _), fun j hj _ _ => by cases Nat.le_zero.mp hj; rfl, rfl, rfl⟩
  | succ k ih =>
    intro m smps hm
    have hklt : k < 3072 := by omega
    obtain ⟨hK, hM1, hMem1, hCmp1, hOff1⟩ := ih (by omega) m smps hm
    rw [ite_eq_right (by omega : k ≠ 3072)] at hK
    have hOne : ∀ mk0, (rrPtLoopSym k).Matches r0 (rrZeroPtPrefix mem k) [] mk0 →
        ({ rrPtLoopSym (k + 1) with pcIdx := if k + 1 = 3072 then 6 else 3 }).Matches r0 (rrZeroPtPrefix mem (k + 1)) []
          (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))) ∧
        ((stepClint (smps (3 * k)) mk0).irq.base.privMode = PRIV_M ∧ (stepClint (smps (3 * k)) mk0).irq.base.halted = false) ∧
        ((stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.privMode = PRIV_M ∧ (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.halted = false) ∧
        (∀ a, inRRBootWritable a = false →
          (stepClint (smps (3 * k)) mk0).irq.base.mem a = mk0.irq.base.mem a ∧
          (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.mem a = mk0.irq.base.mem a ∧
          (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).irq.base.mem a = mk0.irq.base.mem a) ∧
        (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).mtimecmp = mk0.mtimecmp ∧
        (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).offset = mk0.offset := by
      intro mk0 hK0
      obtain ⟨hS1, hMemS1, _, _, hCmpS1, hOffS1⟩ := rrMStep_sound hK0 (rrPtLoop_step1 hklt) (smps (3 * k))
      have hS1' : ({ rrPtLoopSym k with pcIdx := 4 }).Matches r0 (rrZeroPtPrefix mem (k + 1)) [] (stepClint (smps (3 * k)) mk0) :=
        { hS1 with
          mem := hS1.mem.trans (writeU64_rrZeroPtPrefix mem hklt),
          rom := by rw [← writeU64_rrZeroPtPrefix mem hklt]; exact hS1.rom,
          k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun,
          curDomOk := fun _ => nofun, exAOk := fun _ => nofun, exBOk := fun _ => nofun, swCntOk := fun _ => nofun,
          ctxPcOk := fun _ => nofun, ctxA0Ok := fun _ => nofun, ctxA7Ok := fun _ => nofun }
      obtain ⟨hS2, hMemS2, _, _, hCmpS2, hOffS2⟩ := rrMStep_sound hS1' (rrPtLoop_step2 k) (smps (3 * k + 1))
      obtain ⟨hS3, hMemS3, _, _, hCmpS3, hOffS3⟩ := rrMStep_sound hS2 (rrPtLoop_step3 hklt) (smps (3 * k + 2))
      exact ⟨hS3, ⟨hS1'.priv, hS1'.halted⟩, ⟨hS2.priv, hS2.halted⟩,
        fun a ha => ⟨hMemS1 a ha, (hMemS2 a ha).trans (hMemS1 a ha), (hMemS3 a ha).trans ((hMemS2 a ha).trans (hMemS1 a ha))⟩,
        hCmpS3.trans (hCmpS2.trans hCmpS1), hOffS3.trans (hOffS2.trans hOffS1)⟩
    obtain ⟨hS3, hP1, hP2, hMemS, hCmpS, hOffS⟩ := hOne (runClint (3 * k) smps m) hK
    have hAdd : 3 * (k + 1) = 3 * k + 3 := by omega
    have hRun3 : runClint 3 (fun j => smps (3 * k + j)) (runClint (3 * k) smps m) =
        stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) (runClint (3 * k) smps m))) := rfl
    refine ⟨by rw [hAdd, rr_runClint_add, hRun3]; exact hS3, fun j hj => ?_, fun j hj a ha => ?_,
            by rw [hAdd, rr_runClint_add, hRun3]; exact hCmpS.trans hCmp1,
            by rw [hAdd, rr_runClint_add, hRun3]; exact hOffS.trans hOff1⟩
    · rcases Nat.lt_or_ge j (3 * k) with hlt | hge
      · exact hM1 j hlt
      · have hc : j = 3 * k ∨ j = 3 * k + 1 ∨ j = 3 * k + 2 := by omega
        rcases hc with rfl | rfl | rfl
        · exact ⟨hK.priv, hK.halted⟩
        · rw [rr_runClint_add (3 * k) 1]; exact hP1
        · rw [rr_runClint_add (3 * k) 2]; exact hP2
    · by_cases hle : j ≤ 3 * k
      · exact hMem1 j hle a ha
      · have hc : j = 3 * k + 1 ∨ j = 3 * k + 2 ∨ j = 3 * k + 3 := by omega
        rcases hc with rfl | rfl | rfl
        · rw [rr_runClint_add (3 * k) 1]; exact (hMemS a ha).1.trans (hMem1 (3 * k) (Nat.le_refl _) a ha)
        · rw [rr_runClint_add (3 * k) 2]; exact (hMemS a ha).2.1.trans (hMem1 (3 * k) (Nat.le_refl _) a ha)
        · rw [rr_runClint_add (3 * k) 3]; exact (hMemS a ha).2.2.trans (hMem1 (3 * k) (Nat.le_refl _) a ha)

private def rrBootMidWrites : List MemWrite :=
  [ .u64 RR_SWITCH_COUNT_ADDR 0#64, .u64 RR_EXITED_B_ADDR 0#64, .u64 RR_EXITED_A_ADDR 0#64,
    .u64 RR_CUR_DOM_ADDR 0#64, .u64 STAGE3_IPC_TAG_ADDR SENTINEL_TAG, .u64 STAGE3_IPC_MSG_ADDR 0#64,
    .u64 STAGE3_VAULT_K2_ADDR STAGE3_WC_K2, .u64 STAGE3_VAULT_K1_ADDR STAGE3_WC_K1,
    .byte STAGE3_VAULT_CANARY_ADDR 0xA5#8, .u64 (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT,
    .u64 (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA, .u64 (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE,
    .u64 DOMB_L1_ADDR PTE_DOMB_L1, .u64 DOMB_L2_ADDR PTE_DOMB_L2,
    .u64 0x8000A018#64 PTE_DOMA_DATA, .u64 0x8000A010#64 PTE_DOMA_CODE,
    .u64 0x80009000#64 PTE_DOMA_L1, .u64 0x80008000#64 PTE_DOMA_L2 ]

private def rrCtxLoopSym (k : Nat) : RRMSym :=
  { rrBootStartSym with pcIdx := 55, regs := ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 (0x80001100#64 + BitVec.ofNat 64 (8 * k))).set t3 PTE_DOMB_ADV_VAULT) }

private theorem rrCtxLoop_step1 {k : Nat} (hk : k < 64) :
    rrMStep (rrCtxLoopSym k) = some { rrCtxLoopSym k with pcIdx := 56, writes := [.u64 (0x80001100#64 + BitVec.ofNat 64 (8 * k)) 0#64] } := by
  have hSubK : (0x80001100#64 + BitVec.ofNat 64 (8 * k) - 0x80001100#64).toNat = 8 * k := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hBnd : ((0x80001100#64 + BitVec.ofNat 64 (8 * k) - 0x80001100#64).toNat.blt 512 &&
               ((0x80001100#64 + BitVec.ofNat 64 (8 * k) - 0x80001100#64).toNat % 8).beq 0) = true := by
    rw [hSubK]; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]; omega
  have h1 : 0x80001100#64 + BitVec.ofNat 64 (8 * k) + rrSext12 0#12 = 0x80001100#64 + BitVec.ofNat 64 (8 * k) := by rw [rrSext12_eq]; simp
  unfold rrMStep rrMStepActive rrCtxLoopSym rrBootStartSym; dsimp only [Bool.cond_false]
  rw [show rrRomInstr 55 = some (.base (.sd t1 x0 0#12)) from rfl]; dsimp only [rrEvalAlu]
  rw [show ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 (0x80001100#64 + BitVec.ofNat 64 (8 * k))).set t3 PTE_DOMB_ADV_VAULT).get? t1 = some (0x80001100#64 + BitVec.ofNat 64 (8 * k)) from rfl,
      show ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 (0x80001100#64 + BitVec.ofNat 64 (8 * k))).set t3 PTE_DOMB_ADV_VAULT).get? x0 = some 0#64 from rfl]
  dsimp only [rrUpdSlot, ctxBase]; simp only [h1, hBnd, Bool.or_true, Bool.true_or, beq_self_eq_true, Bool.true_and, ↓reduceIte]

private theorem rrCtxLoop_set_t1 (a b : BitVec 64) :
    ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 a).set t3 PTE_DOMB_ADV_VAULT).set t1 b =
    ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 b).set t3 PTE_DOMB_ADV_VAULT) := rfl

private theorem rrCtxLoop_step2 (k : Nat) :
    rrMStep { rrCtxLoopSym k with pcIdx := 56 } = some { rrCtxLoopSym (k + 1) with pcIdx := 57 } := by
  have hNext : 0x80001100#64 + BitVec.ofNat 64 (8 * k) + rrSext12 8#12 = 0x80001100#64 + BitVec.ofNat 64 (8 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (rrSext12 8#12).toNat = 8 by decide]; omega
  unfold rrMStep rrMStepActive rrCtxLoopSym rrBootStartSym; dsimp only [Bool.cond_false]
  rw [show rrRomInstr 56 = some (.base (.addi t1 t1 8#12)) from rfl]; dsimp only [rrEvalAlu]
  rw [show ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 (0x80001100#64 + BitVec.ofNat 64 (8 * k))).set t3 PTE_DOMB_ADV_VAULT).get? t1 = some (0x80001100#64 + BitVec.ofNat 64 (8 * k)) from rfl]
  dsimp only; rw [hNext, rrCtxLoop_set_t1]

private theorem rrCtxLoop_step3 {k : Nat} (hk : k < 64) :
    rrMStep { rrCtxLoopSym (k + 1) with pcIdx := 57 } =
      some { rrCtxLoopSym (k + 1) with pcIdx := if k + 1 = 64 then 58 else 55 } := by
  have hEq : (0x80001100#64 + BitVec.ofNat 64 (8 * (k + 1)) != 0x80001300#64) = decide (k + 1 ≠ 64) := by
    by_cases he : k + 1 = 64
    · have hk3 : k = 63 := by omega
      rw [hk3]; decide
    · rw [decide_eq_true he, bne_iff_ne]; intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  unfold rrMStep rrMStepActive rrCtxLoopSym rrBootStartSym; dsimp only [Bool.cond_false]
  rw [show rrRomInstr 57 = some (.base (.bne t1 t2 (-8#13))) from rfl]; dsimp only [rrEvalAlu]
  rw [show ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 (0x80001100#64 + BitVec.ofNat 64 (8 * (k + 1)))).set t3 PTE_DOMB_ADV_VAULT).get? t1 = some (0x80001100#64 + BitVec.ofNat 64 (8 * (k + 1))) from rfl,
      show ((((Regs32.empty.set t0 0x80001000#64).set t2 0x80001300#64).set t1 (0x80001100#64 + BitVec.ofNat 64 (8 * (k + 1)))).set t3 PTE_DOMB_ADV_VAULT).get? t2 = some 0x80001300#64 from rfl]
  dsimp only; rw [hEq]
  by_cases he : k + 1 = 64
  · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [he, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    unfold rrJumpTo; dsimp only; rw [show (rrPcOf 57 + rrSext13 (-8#13) - 0x80000000#64).toNat = 0xDC by decide]; rfl

private theorem rr_ctx_zero_loop_runs (r0 : BitVec 5 → BitVec 64) (mem : BitVec 64 → BitVec 8) :
    ∀ (k : Nat), k ≤ 64 → ∀ (m : ClintState) (smps : Nat → Sample),
      (rrCtxLoopSym 0).Matches r0 mem [] m →
      ({ rrCtxLoopSym k with pcIdx := if k = 64 then 58 else 55 }).Matches r0 (rrZeroCtxPrefix mem k) [] (runClint (3 * k) smps m) ∧
      (∀ j, j < 3 * k → (runClint j smps m).irq.base.privMode = PRIV_M ∧ (runClint j smps m).irq.base.halted = false) ∧
      (∀ j, j ≤ 3 * k → ∀ a, inRRBootWritable a = false → (runClint j smps m).irq.base.mem a = m.irq.base.mem a) ∧
      (runClint (3 * k) smps m).mtimecmp = m.mtimecmp ∧ (runClint (3 * k) smps m).offset = m.offset := by
  intro k hk
  induction k with
  | zero =>
    intro m _ hm; rw [rrZeroCtxPrefix_zero]
    exact ⟨hm, fun _ h => absurd h (Nat.not_lt_zero _), fun j hj _ _ => by cases Nat.le_zero.mp hj; rfl, rfl, rfl⟩
  | succ k ih =>
    intro m smps hm
    have hklt : k < 64 := by omega
    obtain ⟨hK, hM1, hMem1, hCmp1, hOff1⟩ := ih (by omega) m smps hm
    rw [ite_eq_right (by omega : k ≠ 64)] at hK
    have hOne : ∀ mk0, (rrCtxLoopSym k).Matches r0 (rrZeroCtxPrefix mem k) [] mk0 →
        ({ rrCtxLoopSym (k + 1) with pcIdx := if k + 1 = 64 then 58 else 55 }).Matches r0 (rrZeroCtxPrefix mem (k + 1)) []
          (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))) ∧
        ((stepClint (smps (3 * k)) mk0).irq.base.privMode = PRIV_M ∧ (stepClint (smps (3 * k)) mk0).irq.base.halted = false) ∧
        ((stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.privMode = PRIV_M ∧ (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.halted = false) ∧
        (∀ a, inRRBootWritable a = false →
          (stepClint (smps (3 * k)) mk0).irq.base.mem a = mk0.irq.base.mem a ∧
          (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.mem a = mk0.irq.base.mem a ∧
          (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).irq.base.mem a = mk0.irq.base.mem a) ∧
        (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).mtimecmp = mk0.mtimecmp ∧
        (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).offset = mk0.offset := by
      intro mk0 hK0
      obtain ⟨hS1, hMemS1, _, _, hCmpS1, hOffS1⟩ := rrMStep_sound hK0 (rrCtxLoop_step1 hklt) (smps (3 * k))
      have hS1' : ({ rrCtxLoopSym k with pcIdx := 56 }).Matches r0 (rrZeroCtxPrefix mem (k + 1)) [] (stepClint (smps (3 * k)) mk0) :=
        { hS1 with
          mem := hS1.mem.trans (writeU64_rrZeroCtxPrefix mem hklt),
          rom := by rw [← writeU64_rrZeroCtxPrefix mem hklt]; exact hS1.rom,
          k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun,
          curDomOk := fun _ => nofun, exAOk := fun _ => nofun, exBOk := fun _ => nofun, swCntOk := fun _ => nofun,
          ctxPcOk := fun _ => nofun, ctxA0Ok := fun _ => nofun, ctxA7Ok := fun _ => nofun }
      obtain ⟨hS2, hMemS2, _, _, hCmpS2, hOffS2⟩ := rrMStep_sound hS1' (rrCtxLoop_step2 k) (smps (3 * k + 1))
      obtain ⟨hS3, hMemS3, _, _, hCmpS3, hOffS3⟩ := rrMStep_sound hS2 (rrCtxLoop_step3 hklt) (smps (3 * k + 2))
      exact ⟨hS3, ⟨hS1'.priv, hS1'.halted⟩, ⟨hS2.priv, hS2.halted⟩,
        fun a ha => ⟨hMemS1 a ha, (hMemS2 a ha).trans (hMemS1 a ha), (hMemS3 a ha).trans ((hMemS2 a ha).trans (hMemS1 a ha))⟩,
        hCmpS3.trans (hCmpS2.trans hCmpS1), hOffS3.trans (hOffS2.trans hOffS1)⟩
    obtain ⟨hS3, hP1, hP2, hMemS, hCmpS, hOffS⟩ := hOne (runClint (3 * k) smps m) hK
    have hAdd : 3 * (k + 1) = 3 * k + 3 := by omega
    have hRun3 : runClint 3 (fun j => smps (3 * k + j)) (runClint (3 * k) smps m) =
        stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) (runClint (3 * k) smps m))) := rfl
    refine ⟨by rw [hAdd, rr_runClint_add, hRun3]; exact hS3, fun j hj => ?_, fun j hj a ha => ?_,
            by rw [hAdd, rr_runClint_add, hRun3]; exact hCmpS.trans hCmp1,
            by rw [hAdd, rr_runClint_add, hRun3]; exact hOffS.trans hOff1⟩
    · rcases Nat.lt_or_ge j (3 * k) with hlt | hge
      · exact hM1 j hlt
      · have hc : j = 3 * k ∨ j = 3 * k + 1 ∨ j = 3 * k + 2 := by omega
        rcases hc with rfl | rfl | rfl
        · exact ⟨hK.priv, hK.halted⟩
        · rw [rr_runClint_add (3 * k) 1]; exact hP1
        · rw [rr_runClint_add (3 * k) 2]; exact hP2
    · by_cases hle : j ≤ 3 * k
      · exact hMem1 j hle a ha
      · have hc : j = 3 * k + 1 ∨ j = 3 * k + 2 ∨ j = 3 * k + 3 := by omega
        rcases hc with rfl | rfl | rfl
        · rw [rr_runClint_add (3 * k) 1]; exact (hMemS a ha).1.trans (hMem1 (3 * k) (Nat.le_refl _) a ha)
        · rw [rr_runClint_add (3 * k) 2]; exact (hMemS a ha).2.1.trans (hMem1 (3 * k) (Nat.le_refl _) a ha)
        · rw [rr_runClint_add (3 * k) 3]; exact (hMemS a ha).2.2.trans (hMem1 (3 * k) (Nat.le_refl _) a ha)

private def rrBootTailWrites : List MemWrite :=
  [ .u64 RR_CTX_B_BASE DOMB_VA_CODE, .u64 RR_CTX_A_BASE DOMA_VA_CODE ]

private def rrBootPreCtxMem (mem : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := PreemptStrict.bootVaultMem (PreemptStrict.bootPtBMem (PreemptStrict.bootPtAMem (rrZeroPtAndCtx mem)))
  let m := writeU64 m RR_CUR_DOM_ADDR 0#64
  let m := writeU64 m RR_EXITED_A_ADDR 0#64
  let m := writeU64 m RR_EXITED_B_ADDR 0#64
  writeU64 m RR_SWITCH_COUNT_ADDR 0#64

private theorem rrBootInitMem_eq (mem : BitVec 64 → BitVec 8) :
    applyWrites (rrZeroCtxPrefix (applyWrites (zeroPtRange mem) rrBootMidWrites) 64) rrBootTailWrites =
      rrBootInitMem mem := by
  funext a
  have hMid : ∀ b, inCtxAll b = false → applyWrites (zeroPtRange mem) rrBootMidWrites b = rrBootPreCtxMem mem b := by
    intro b hb
    have hWr : ∀ (m1 m2 : BitVec 64 → BitVec 8) (x v : BitVec 64), m1 b = m2 b → writeU64 m1 x v b = writeU64 m2 x v b := fun m1 m2 x v h => by unfold writeU64 writeByte; rw [h]
    have hWb : ∀ (m1 m2 : BitVec 64 → BitVec 8) (x : BitVec 64) (v : BitVec 8), m1 b = m2 b → writeByte m1 x v b = writeByte m2 x v b := fun m1 m2 x v h => by unfold writeByte; rw [h]
    dsimp only [applyWrites, rrBootMidWrites, rrBootPreCtxMem, PreemptStrict.bootVaultMem, PreemptStrict.bootPtBMem, PreemptStrict.bootPtAMem]
    apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWb
    apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr; apply hWr
    unfold zeroPtRange rrZeroPtAndCtx; rw [hb, Bool.or_false]
  have hZero : ∀ b, rrZeroCtxPrefix (applyWrites (zeroPtRange mem) rrBootMidWrites) 64 b = rrBootPreCtxMem mem b := by
    intro b
    by_cases hc : 0x80001100 ≤ b.toNat ∧ b.toNat < 0x80001100 + 8 * 64
    · unfold rrZeroCtxPrefix; rw [ite_eq_left hc]
      have hInC : inCtxAll b = true := by unfold inCtxAll; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
      have hDisj : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64), (b.toNat < x.toNat ∨ x.toNat + 8 ≤ b.toNat) → x.toNat + 8 < 2 ^ 64 → writeU64 m x v b = m b :=
        fun m x v h1 h2 => writeU64_disj' h1 h2 v
      dsimp only [rrBootPreCtxMem, PreemptStrict.bootVaultMem, PreemptStrict.bootPtBMem, PreemptStrict.bootPtAMem]
      rw [hDisj _ RR_SWITCH_COUNT_ADDR _ (.inr (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ RR_EXITED_B_ADDR _ (.inr (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ RR_EXITED_A_ADDR _ (.inr (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ RR_CUR_DOM_ADDR _ (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ STAGE3_IPC_TAG_ADDR _ (.inr (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ STAGE3_IPC_MSG_ADDR _ (.inr (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ STAGE3_VAULT_K2_ADDR _ (.inr (by unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ STAGE3_VAULT_K1_ADDR _ (.inr (by unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      rw [show writeByte _ STAGE3_VAULT_CANARY_ADDR 0xA5#8 b = _ from by unfold writeByte; rw [beq_false_of_ne fun e => by subst e; unfold STAGE3_VAULT_CANARY_ADDR at hc; simp only [BitVec.toNat_ofNat] at hc; omega]]
      rw [hDisj _ (DOMB_L0_ADDR + 8#64) _ (.inl (by unfold DOMB_L0_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ (DOMB_L0_ADDR + 40#64) _ (.inl (by unfold DOMB_L0_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ (DOMB_L0_ADDR + 32#64) _ (.inl (by unfold DOMB_L0_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ DOMB_L1_ADDR _ (.inl (by unfold DOMB_L1_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ DOMB_L2_ADDR _ (.inl (by unfold DOMB_L2_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ 0x8000A018#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ 0x8000A010#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ 0x80009000#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
          hDisj _ 0x80008000#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
      unfold rrZeroPtAndCtx; rw [hInC, Bool.or_true]; rfl
    · unfold rrZeroCtxPrefix; rw [ite_eq_right hc]
      have hOutC : inCtxAll b = false := by unfold inCtxAll; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
      exact hMid b hOutC
  have hFun : rrZeroCtxPrefix (applyWrites (zeroPtRange mem) rrBootMidWrites) 64 = rrBootPreCtxMem mem := funext hZero
  dsimp only [applyWrites, rrBootTailWrites, rrBootInitMem]
  rw [hFun]; unfold rrBootPreCtxMem; rfl

private theorem rr_boot_head_run : rrMRun 3 rrBootStartSym = some (rrPtLoopSym 0) := rfl

private def rrBootMidHalfSym : RRMSym :=
  { rrBootStartSym with
    pcIdx := 34,
    regs := (((Regs32.empty.set t0 0x8000D000#64).set t2 0x1000#64).set t1 PTE_DOMB_L1).set t3 PTE_DOMB_ADV_VAULT,
    writes := [ .u64 (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT,
      .u64 (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA, .u64 (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE,
      .u64 DOMB_L1_ADDR PTE_DOMB_L1, .u64 DOMB_L2_ADDR PTE_DOMB_L2,
      .u64 0x8000A018#64 PTE_DOMA_DATA, .u64 0x8000A010#64 PTE_DOMA_CODE,
      .u64 0x80009000#64 PTE_DOMA_L1, .u64 0x80008000#64 PTE_DOMA_L2 ] }

private theorem rr_boot_mid_1 :
    rrMRun 28 { rrPtLoopSym 3072 with pcIdx := 6 } = some rrBootMidHalfSym := rfl

private def rrBootMidQuarterSym : RRMSym :=
  { rrBootStartSym with
    pcIdx := 46,
    regs := (((Regs32.empty.set t0 0x80001000#64).set t2 0x1000#64).set t1 STAGE3_WC_K2).set t3 PTE_DOMB_ADV_VAULT,
    writes := [ .u64 STAGE3_VAULT_K2_ADDR STAGE3_WC_K2, .u64 STAGE3_VAULT_K1_ADDR STAGE3_WC_K1,
      .byte STAGE3_VAULT_CANARY_ADDR 0xA5#8, .u64 (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT,
      .u64 (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA, .u64 (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE,
      .u64 DOMB_L1_ADDR PTE_DOMB_L1, .u64 DOMB_L2_ADDR PTE_DOMB_L2,
      .u64 0x8000A018#64 PTE_DOMA_DATA, .u64 0x8000A010#64 PTE_DOMA_CODE,
      .u64 0x80009000#64 PTE_DOMA_L1, .u64 0x80008000#64 PTE_DOMA_L2 ] }

private theorem rr_boot_mid_2a :
    rrMRun 12 rrBootMidHalfSym = some rrBootMidQuarterSym := rfl

private theorem rr_boot_mid_2b :
    rrMRun 9 rrBootMidQuarterSym = some { rrCtxLoopSym 0 with writes := rrBootMidWrites } := rfl

private theorem rr_boot_mid_run :
    rrMRun 49 { rrPtLoopSym 3072 with pcIdx := 6 } = some { rrCtxLoopSym 0 with writes := rrBootMidWrites } :=
  rrMRun_add rr_boot_mid_1 (rrMRun_add rr_boot_mid_2a rr_boot_mid_2b)

private def rrBootPreRearmSym : RRMSym :=
  rrLockedSym 253
    (((((Regs32.empty.set t0 SATP_DOMA).set t2 0x80001300#64).set t1 0x00080000#64).set t3 PTE_DOMB_ADV_VAULT).set t6 RR_CTX_A_BASE)
    rrBootTailWrites [] .A none none none none none none none none none none none
    0#64 0#64 0#64 0#64 SATP_DOMA 0#64

private def rrBootTailHalfSym : RRMSym :=
  { rrBootStartSym with
    pcIdx := 83,
    regs := (((Regs32.empty.set t0 STAGE3_PMPADDR6).set t2 0x80001300#64).set t1 RR_TRAP_HANDLER_PC).set t3 PTE_DOMB_ADV_VAULT,
    writes := rrBootTailWrites,
    mtvec := RR_TRAP_HANDLER_PC,
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1, pmpaddr2 := STAGE3_PMPADDR2,
    pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5,
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 }

set_option maxHeartbeats 800000 in
private theorem rr_boot_tail_run :
    rrMRun 44 { rrCtxLoopSym 64 with pcIdx := 58 } = some rrBootPreRearmSym :=
  rrMRun_add (s1 := rrBootTailHalfSym) (show rrMRun 25 { rrCtxLoopSym 64 with pcIdx := 58 } = some rrBootTailHalfSym from rfl)
    (show rrMRun 19 rrBootTailHalfSym = some rrBootPreRearmSym from rfl)

set_option maxRecDepth 32768 in
/-- **Full reset-clean boot theorem for `bootStage3RoundRobinRom` (`RR_BOOT_STEPS = 9546`):**
    starting from ANY DRAM `mem` with `RRRomLoaded mem` (NO zero-RAM assumption on unused DRAM,
    page tables, Vault, or contexts!) and ANY initial GPRs `r0` (NO zero-GPR assumption!), after
    `9,546` steps:
    - Enters Domain A (`PRIV_U`, `pc = 0x2000`, `satp = SATP_DOMA`, `mstatus = 0xA_0000_0080`),
    - ALL 31 GPRs are `0#64` (`regs = fun _ => 0#64`) and `mscratch = 0#64`,
    - `mem = rrBootInitMem mem` (all 3,072 Sv39 PTEs zeroed + 9 PTEs written, Vault canary/keys/sentinel
      mailbox initialized, `CUR_DOM = 0`, `EXITED_A = 0`, `EXITED_B = 0`, `SWITCH_COUNT = 0`, `CTX_A` &
      `CTX_B` zeroed with initial entry PCs `0x2000` / `0x4000`, all other RAM untouched!),
    - `mtimecmp = (smps 9507).tick + RR_QUANTUM`, `mie = 0x80`, `mtvec = RR_TRAP_HANDLER_PC`,
      `stage3PmpActive`, `uartTx = []`, and throughout all intermediate steps `k < 9546` the machine
      stayed in M-mode and never touched any byte outside `inRRBootWritable`. -/
theorem rr_boot_runs (mem : BitVec 64 → BitVec 8) (hRom : RRRomLoaded mem) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) :
    let m0 := startClint mem r0
    let mEnd := runClint RR_BOOT_STEPS smps m0
    mEnd.irq.base.privMode = PRIV_U ∧
    mEnd.irq.base.pc = DOMA_VA_CODE ∧
    mEnd.irq.base.regs = (fun _ => 0#64) ∧
    mEnd.irq.base.mem = rrBootInitMem mem ∧
    mEnd.irq.base.uartTx = [] ∧
    mEnd.irq.base.mstatus = 0x0000000A00000080#64 ∧
    mEnd.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧
    mEnd.irq.base.mepc = DOMA_VA_CODE ∧
    mEnd.irq.base.mcause = 0#64 ∧
    mEnd.irq.base.mtval = 0#64 ∧
    mEnd.irq.base.aux.mscratch = 0#64 ∧
    mEnd.irq.base.satp = SATP_DOMA ∧
    stage3PmpActive mEnd.irq.base ∧
    mEnd.irq.base.halted = false ∧ mEnd.irq.base.trapped = false ∧
    mEnd.irq.mie = 0x80#64 ∧ mEnd.irq.soft = 0#64 ∧ mEnd.msip = 0#1 ∧ mEnd.offset = 0#64 ∧
    mEnd.mtimecmp = (smps RR_BOOT_ARM_STEP).tick + RR_QUANTUM ∧
    (∀ k, k < RR_BOOT_STEPS → (runClint k smps m0).irq.base.privMode = PRIV_M ∧ (runClint k smps m0).irq.base.halted = false) ∧
    (∀ k, k ≤ RR_BOOT_STEPS → ∀ a, inRRBootWritable a = false → (runClint k smps m0).irq.base.mem a = mem a) := by
  intro m0 mEnd
  let r0' : BitVec 5 → BitVec 64 := fun k => if k == 0#5 then 0#64 else r0 k
  have hm0 : rrBootStartSym.Matches r0' mem [] m0 :=
    { priv := rfl, pc := rfl, regs := fun r => (Regs32.eval_empty r0' rfl r).symm,
      mem := rfl, rom := hRom, uart := rfl,
      k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun,
      curDomOk := fun _ => nofun, exAOk := fun _ => nofun, exBOk := fun _ => nofun, swCntOk := fun _ => nofun,
      ctxPcOk := fun _ => nofun, ctxA0Ok := fun _ => nofun, ctxA7Ok := fun _ => nofun,
      mstatus := rfl, mieOff := rfl, mprvOff := rfl, mtvec := rfl, mepc := rfl, mcause := rfl, mtval := rfl,
      mscratch := rfl, satp := rfl, pmpcfg0 := rfl, pmpaddr0 := rfl, pmpaddr1 := rfl, pmpaddr2 := rfl,
      pmpaddr3 := rfl, pmpaddr4 := rfl, pmpaddr5 := rfl, pmpaddr6 := rfl, pmpaddr7 := rfl,
      pmpOk := .inl rfl, mie := rfl, soft := rfl, msip := rfl, halted := rfl, trapped := rfl }
  -- 1. Steps 0..2 (3)
  obtain ⟨hm3, hMode3, hMem3, _, _, hOff3⟩ := rrMRun_sound 3 _ _ r0' mem [] m0 smps hm0 rr_boot_head_run
  -- 2. Steps 3..9218 (9216 = 3 * 3072)
  obtain ⟨hm9219, hModePt, hMemPt, _, hOffPt⟩ := rr_pt_zero_loop_runs r0' mem 3072 (Nat.le_refl _) (runClint 3 smps m0) (fun k => smps (3 + k)) hm3
  rw [ite_eq_left rfl, rrZeroPtPrefix_full] at hm9219
  have hEq9219 : runClint 9219 smps m0 = runClint (3 * 3072) (fun k => smps (3 + k)) (runClint 3 smps m0) := by
    rw [show (9219 : Nat) = 3 + 3 * 3072 by decide, rr_runClint_add]
  rw [← hEq9219] at hm9219 hOffPt
  -- 3. Steps 9219..9267 (49)
  obtain ⟨hm9268, hModeMid, hMemMid, _, _, hOffMid⟩ := rrMRun_sound 49 _ _ r0' (zeroPtRange mem) [] (runClint 9219 smps m0) (fun k => smps (9219 + k)) hm9219 rr_boot_mid_run
  have hEq9268 : runClint 9268 smps m0 = runClint 49 (fun k => smps (9219 + k)) (runClint 9219 smps m0) := by
    rw [show (9268 : Nat) = 9219 + 49 by decide, rr_runClint_add]
  rw [← hEq9268] at hm9268 hOffMid
  have hm9268' : (rrCtxLoopSym 0).Matches r0' (applyWrites (zeroPtRange mem) rrBootMidWrites) [] (runClint 9268 smps m0) :=
    { hm9268 with mem := hm9268.mem, rom := hm9268.rom }
  -- 4. Steps 9268..9459 (192 = 3 * 64)
  obtain ⟨hm9460, hModeCtx, hMemCtx, _, hOffCtx⟩ := rr_ctx_zero_loop_runs r0' (applyWrites (zeroPtRange mem) rrBootMidWrites) 64 (Nat.le_refl _) (runClint 9268 smps m0) (fun k => smps (9268 + k)) hm9268'
  rw [ite_eq_left rfl] at hm9460
  have hEq9460 : runClint 9460 smps m0 = runClint (3 * 64) (fun k => smps (9268 + k)) (runClint 9268 smps m0) := by
    rw [show (9460 : Nat) = 9268 + 3 * 64 by decide, rr_runClint_add]
  rw [← hEq9460] at hm9460 hOffCtx
  -- 5. Steps 9460..9503 (44)
  obtain ⟨hm9504, hModeTail, hMemTail, _, _, hOffTail⟩ := rrMRun_sound 44 _ _ r0' (rrZeroCtxPrefix (applyWrites (zeroPtRange mem) rrBootMidWrites) 64) [] (runClint 9460 smps m0) (fun k => smps (9460 + k)) hm9460 rr_boot_tail_run
  have hEq9504 : runClint 9504 smps m0 = runClint 44 (fun k => smps (9460 + k)) (runClint 9460 smps m0) := by
    rw [show (9504 : Nat) = 9460 + 44 by decide, rr_runClint_add]
  rw [← hEq9504] at hm9504 hOffTail
  -- 6. Steps 9504..9545 (42 = 8 rearm + 34 restore + mret)
  have hMb9504 : MModeBase (runClint 9504 smps m0) :=
    ⟨hm9504.priv, hm9504.mstatus.symm ▸ hm9504.mieOff, hm9504.mstatus.symm ▸ hm9504.mprvOff,
     hm9504.pmpOk.resolve_left (by decide), hm9504.mem.symm ▸ hm9504.rom, hm9504.regs 0#5, hm9504.halted, hm9504.trapped, hm9504.soft, hm9504.msip⟩
  have hT6_9504 : (runClint 9504 smps m0).irq.base.regs t6 = ctxBase .A := hm9504.regs t6
  have hMem9504Eq : (runClint 9504 smps m0).irq.base.mem = rrBootInitMem mem := hm9504.mem.trans (rrBootInitMem_eq mem)
  have hOff9504 : (runClint 9504 smps m0).offset = 0#64 := hOffTail.trans (hOffCtx.trans (hOffMid.trans (hOffPt.trans hOff3)))
  obtain ⟨hPriv, hPc, hRegs, hMepc, hMsc, hMs, hMem, hSatp, hMtvec, hMcause, hMtval, hUart, hPmp, hHalt, hTrap, hMie, hSoft, hMsip, hCmp, hOff, hMode42, hOut42⟩ :=
    rr_rearm_restore_mret_runs .A hMb9504 hm9504.pc hT6_9504 hm9504.mstatus hm9504.mtvec hm9504.mscratch (fun k => smps (9504 + k))
  have hEqEnd : runClint RR_BOOT_STEPS smps m0 = runClint 42 (fun k => smps (9504 + k)) (runClint 9504 smps m0) := by
    rw [show RR_BOOT_STEPS = 9504 + 42 by decide, rr_runClint_add]
  -- Initial CTX_A values in rrBootInitMem mem: pc = DOMA_VA_CODE, all regs = 0#64
  have hCtxPcA : ctxPc (rrBootInitMem mem) .A = DOMA_VA_CODE := by
    have hEq : rrBootInitMem mem = writeU64 (writeU64 (rrBootPreCtxMem mem) RR_CTX_A_BASE DOMA_VA_CODE) RR_CTX_B_BASE DOMB_VA_CODE := rfl
    unfold ctxPc ctxBase; rw [hEq]
    exact (PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide) _ _).trans (PhysProofOS.Isolation.readU64_on _ _ _)
  have hCtxRegA : ∀ r, ctxReg (rrBootInitMem mem) .A r = 0#64 := fun r => by
    unfold ctxReg; split
    · rfl
    · rename_i hNe0
      have hrPos : 1 ≤ r.toNat := by
        cases h : r.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq (show r.toNat = (0#5).toNat from h)) (fun e => hNe0 (by rw [e]; rfl))
        | succ _ => omega
      have hSlot : ∀ j, j < 8 → rrBootInitMem mem (RR_CTX_A_BASE + (r.setWidth 64 <<< 3) + BitVec.ofNat 64 j) = 0#8 := fun j hj => by
        have hLo : 0x80001108 ≤ (RR_CTX_A_BASE + (r.setWidth 64 <<< 3) + BitVec.ofNat 64 j).toNat ∧
            (RR_CTX_A_BASE + (r.setWidth 64 <<< 3) + BitVec.ofNat 64 j).toNat < 0x80001200 := by
          have := r.isLt; simp only [RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        generalize (RR_CTX_A_BASE + (r.setWidth 64 <<< 3) + BitVec.ofNat 64 j) = b at hLo ⊢
        have hD : ∀ (m : BitVec 64 → BitVec 8) (x v : BitVec 64), (b.toNat < x.toNat ∨ x.toNat + 8 ≤ b.toNat) → x.toNat + 8 < 2 ^ 64 → writeU64 m x v b = m b :=
          fun m x v h1 h2 => writeU64_disj' h1 h2 v
        dsimp only [rrBootInitMem, PreemptStrict.bootVaultMem, PreemptStrict.bootPtBMem, PreemptStrict.bootPtAMem]
        rw [hD _ RR_CTX_B_BASE _ (.inl (by unfold RR_CTX_B_BASE; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ RR_CTX_A_BASE _ (.inr (by unfold RR_CTX_A_BASE; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ RR_SWITCH_COUNT_ADDR _ (.inr (by unfold RR_SWITCH_COUNT_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ RR_EXITED_B_ADDR _ (.inr (by unfold RR_EXITED_B_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ RR_EXITED_A_ADDR _ (.inr (by unfold RR_EXITED_A_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ RR_CUR_DOM_ADDR _ (.inr (by unfold RR_CUR_DOM_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ STAGE3_IPC_TAG_ADDR _ (.inr (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ STAGE3_IPC_MSG_ADDR _ (.inr (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ STAGE3_VAULT_K2_ADDR _ (.inr (by unfold STAGE3_VAULT_K2_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ STAGE3_VAULT_K1_ADDR _ (.inr (by unfold STAGE3_VAULT_K1_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
        rw [show writeByte _ STAGE3_VAULT_CANARY_ADDR 0xA5#8 b = _ from by unfold writeByte; rw [beq_false_of_ne fun e => by subst e; unfold STAGE3_VAULT_CANARY_ADDR at hLo; simp only [BitVec.toNat_ofNat] at hLo; omega]]
        rw [hD _ (DOMB_L0_ADDR + 8#64) _ (.inl (by unfold DOMB_L0_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ (DOMB_L0_ADDR + 40#64) _ (.inl (by unfold DOMB_L0_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ (DOMB_L0_ADDR + 32#64) _ (.inl (by unfold DOMB_L0_ADDR; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ DOMB_L1_ADDR _ (.inl (by unfold DOMB_L1_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ DOMB_L2_ADDR _ (.inl (by unfold DOMB_L2_ADDR; simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ 0x8000A018#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ 0x8000A010#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ 0x80009000#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
            hD _ 0x80008000#64 _ (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide)]
        unfold rrZeroPtAndCtx
        have hInC : inCtxAll b = true := by unfold inCtxAll; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
        rw [hInC, Bool.or_true]; rfl
      have h0 := hSlot 0 (by decide); rw [BitVec.add_zero] at h0
      unfold readU64 ctxBase; rw [h0, hSlot 1 (by decide), hSlot 2 (by decide), hSlot 3 (by decide), hSlot 4 (by decide), hSlot 5 (by decide), hSlot 6 (by decide), hSlot 7 (by decide)]; rfl
  have hLegalA : legalEpc DOMA_VA_CODE = DOMA_VA_CODE := by decide
  have hMem9504Out : ∀ a, inRRBootWritable a = false → (runClint 9504 smps m0).irq.base.mem a = mem a := fun a ha => by
    have h1 := hMem3 3 (Nat.le_refl _) a ha
    have h2 : (runClint 9219 smps m0).irq.base.mem a = mem a := by rw [hEq9219]; exact (hMemPt (3 * 3072) (Nat.le_refl _) a ha).trans h1
    have h3 : (runClint 9268 smps m0).irq.base.mem a = mem a := by rw [hEq9268]; exact (hMemMid 49 (Nat.le_refl _) a ha).trans h2
    have h4 : (runClint 9460 smps m0).irq.base.mem a = mem a := by rw [hEq9460]; exact (hMemCtx (3 * 64) (Nat.le_refl _) a ha).trans h3
    rw [hEq9504]; exact (hMemTail 44 (Nat.le_refl _) a ha).trans h4
  dsimp only [mEnd]
  refine ⟨by rw [hEqEnd]; exact hPriv,
    by rw [hEqEnd, hPc, hMem9504Eq, hCtxPcA, hLegalA],
    funext fun r => by rw [hEqEnd, hRegs r, hMem9504Eq, hCtxRegA r],
    by rw [hEqEnd, hMem, hMem9504Eq],
    by rw [hEqEnd, hUart, hm9504.uart]; rfl,
    by rw [hEqEnd]; exact hMs,
    by rw [hEqEnd]; exact hMtvec,
    by rw [hEqEnd, hMepc, hMem9504Eq, hCtxPcA, hLegalA],
    by rw [hEqEnd, hMcause, hm9504.mcause]; rfl,
    by rw [hEqEnd, hMtval, hm9504.mtval]; rfl,
    by rw [hEqEnd]; exact hMsc,
    by rw [hEqEnd, hSatp, hm9504.satp]; rfl,
    by rw [hEqEnd]; exact hPmp,
    by rw [hEqEnd]; exact hHalt, by rw [hEqEnd]; exact hTrap,
    by rw [hEqEnd]; exact hMie, by rw [hEqEnd]; exact hSoft, by rw [hEqEnd]; exact hMsip,
    by rw [hEqEnd, hOff, hOff9504],
    by rw [hEqEnd, hCmp, hOff9504, BitVec.add_zero]; rfl, ?_, ?_⟩
  · intro k hk
    unfold RR_BOOT_STEPS at hk
    rcases Nat.lt_or_ge k 3 with h | h
    · exact hMode3 k h
    · rcases Nat.lt_or_ge k 9219 with h1 | h1
      · rw [show k = 3 + (k - 3) by omega, rr_runClint_add]; exact hModePt (k - 3) (by omega)
      · rcases Nat.lt_or_ge k 9268 with h2 | h2
        · rw [show k = 9219 + (k - 9219) by omega, rr_runClint_add]; exact hModeMid (k - 9219) (by omega)
        · rcases Nat.lt_or_ge k 9460 with h3 | h3
          · rw [show k = 9268 + (k - 9268) by omega, rr_runClint_add]; exact hModeCtx (k - 9268) (by omega)
          · rcases Nat.lt_or_ge k 9504 with h4 | h4
            · rw [show k = 9460 + (k - 9460) by omega, rr_runClint_add]; exact hModeTail (k - 9460) (by omega)
            · rw [show k = 9504 + (k - 9504) by omega, rr_runClint_add]; exact hMode42 (k - 9504) (by omega)
  · intro k hk a ha
    unfold RR_BOOT_STEPS at hk
    by_cases h : k ≤ 3
    · exact hMem3 k h a ha
    · by_cases h1 : k ≤ 9219
      · rw [show k = 3 + (k - 3) by omega, rr_runClint_add]
        exact (hMemPt (k - 3) (by omega) a ha).trans (hMem3 3 (Nat.le_refl _) a ha)
      · by_cases h2 : k ≤ 9268
        · rw [show k = 9219 + (k - 9219) by omega, rr_runClint_add]
          exact (hMemMid (k - 9219) (by omega) a ha).trans (by rw [hEq9219]; exact (hMemPt (3 * 3072) (Nat.le_refl _) a ha).trans (hMem3 3 (Nat.le_refl _) a ha))
        · by_cases h3 : k ≤ 9460
          · rw [show k = 9268 + (k - 9268) by omega, rr_runClint_add]
            exact (hMemCtx (k - 9268) (by omega) a ha).trans (by rw [hEq9268]; exact (hMemMid 49 (Nat.le_refl _) a ha).trans (by rw [hEq9219]; exact (hMemPt (3 * 3072) (Nat.le_refl _) a ha).trans (hMem3 3 (Nat.le_refl _) a ha)))
          · by_cases h4 : k ≤ 9504
            · rw [show k = 9460 + (k - 9460) by omega, rr_runClint_add]
              exact (hMemTail (k - 9460) (by omega) a ha).trans (by rw [hEq9460]; exact (hMemCtx (3 * 64) (Nat.le_refl _) a ha).trans (by rw [hEq9268]; exact (hMemMid 49 (Nat.le_refl _) a ha).trans (by rw [hEq9219]; exact (hMemPt (3 * 3072) (Nat.le_refl _) a ha).trans (hMem3 3 (Nat.le_refl _) a ha))))
            · rw [show k = 9504 + (k - 9504) by omega, rr_runClint_add]
              exact (congrFun (hOut42 (k - 9504) (by omega)).1 a).trans (hMem9504Out a ha)

/-! ### Symbolic branch & `wc_mac61` (`306..321`) helpers for trap dispatch -/

private theorem rrMRun_step {n : Nat} {s s1 s2 : RRMSym}
    (h1 : rrMStep s = some s1) (h2 : rrMRun n s1 = some s2) : rrMRun (n + 1) s = some s2 := by
  unfold rrMRun; rw [h1]; exact h2

private theorem rrMStep_blt {s : RRMSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hIns : rrRomInstr s.pcIdx = some (.base (.blt a b off)))
    (ha : s.regs.get? a = some va) (hb : s.regs.get? b = some vb) :
    rrMStep s = if BitVec.slt va vb then rrJumpTo s (rrPcOf s.pcIdx + rrSext13 off) s.regs
                else some { s with pcIdx := s.pcIdx + 1 } := by
  cases s; dsimp only at hH hIns ha hb ⊢; subst hH
  unfold rrMStep rrMStepActive; dsimp only [Bool.cond_false]
  rw [hIns]; dsimp only [rrEvalAlu]; rw [ha, hb]

private theorem rrMStep_bltu {s : RRMSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hIns : rrRomInstr s.pcIdx = some (.base (.bltu a b off)))
    (ha : s.regs.get? a = some va) (hb : s.regs.get? b = some vb) :
    rrMStep s = if BitVec.ult va vb then rrJumpTo s (rrPcOf s.pcIdx + rrSext13 off) s.regs
                else some { s with pcIdx := s.pcIdx + 1 } := by
  cases s; dsimp only at hH hIns ha hb ⊢; subst hH
  unfold rrMStep rrMStepActive; dsimp only [Bool.cond_false]
  rw [hIns]; dsimp only [rrEvalAlu]; rw [ha, hb]

private theorem rrMStep_bne {s : RRMSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hIns : rrRomInstr s.pcIdx = some (.base (.bne a b off)))
    (ha : s.regs.get? a = some va) (hb : s.regs.get? b = some vb) :
    rrMStep s = if va != vb then rrJumpTo s (rrPcOf s.pcIdx + rrSext13 off) s.regs
                else some { s with pcIdx := s.pcIdx + 1 } := by
  cases s; dsimp only at hH hIns ha hb ⊢; subst hH
  unfold rrMStep rrMStepActive; dsimp only [Bool.cond_false]
  rw [hIns]; dsimp only [rrEvalAlu]; rw [ha, hb]

private theorem rrMStep_beq {s : RRMSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hIns : rrRomInstr s.pcIdx = some (.base (.beq a b off)))
    (ha : s.regs.get? a = some va) (hb : s.regs.get? b = some vb) :
    rrMStep s = if va == vb then rrJumpTo s (rrPcOf s.pcIdx + rrSext13 off) s.regs
                else some { s with pcIdx := s.pcIdx + 1 } := by
  cases s; dsimp only at hH hIns ha hb ⊢; subst hH
  unfold rrMStep rrMStepActive; dsimp only [Bool.cond_false]
  rw [hIns]; dsimp only [rrEvalAlu]; rw [ha, hb]

private theorem rrJumpTo_eq {s : RRMSym} {tgt : BitVec 64} {r' : Regs32} {idx : Nat}
    (h1 : (tgt - 0x80000000#64).toNat = 4 * idx) (h2 : idx < 322) :
    rrJumpTo s tgt r' = some { s with pcIdx := idx, regs := r' } := by
  unfold rrJumpTo; dsimp only; rw [h1]
  have hc : ((4 * idx / 1288).beq 0 && (4 * idx % 4).beq 0) = true := by
    simp only [Bool.and_eq_true, Nat.beq_eq]; omega
  rw [hc, show 4 * idx / 4 = idx by omega]; rfl

private theorem rr_bv64_add_neg_self (k : BitVec 64) : k + (-k) = 0#64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_neg]
  cases hk : k.toNat with
  | zero => decide
  | succ m => simp only [BitVec.toNat_ofNat]; have := k.isLt; omega

private theorem rr_bv64_add_neg_ne {x k : BitVec 64} (h : x ≠ k) : (x + (-k) != 0#64) = true := by
  rw [bne_iff_ne]; intro e; apply h
  have h1 := congrArg (· + k) e
  rw [BitVec.add_assoc, BitVec.add_comm (-k) k, rr_bv64_add_neg_self, BitVec.add_zero, BitVec.zero_add] at h1
  exact h1

private theorem rr_bv64_add_neg_eq {x k : BitVec 64} : x + (-k) = 0#64 ↔ x = k := by
  constructor
  · intro e; have h1 := congrArg (· + k) e
    rw [BitVec.add_assoc, BitVec.add_comm (-k) k, rr_bv64_add_neg_self, BitVec.add_zero, BitVec.zero_add] at h1
    exact h1
  · rintro rfl; exact rr_bv64_add_neg_self _

private theorem rr_userCauses_nonneg {c : BitVec 64} (h : c ∈ userCauses) : BitVec.slt c 0#64 = false := by
  simp only [userCauses, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

abbrev tagOf := PhysProofOS.PreemptStrict.tagOf

/-- `wc_mac61` (`306..321`): computes `rv64mMersenne61Mac k1 k2 msg` into `t1` and returns to `retIdx`
    in 15 or 16 M-mode steps while keeping `t6`, memory, UART, and CSRs untouched. -/
theorem rr_wc_mac61_runs {retIdx : Nat} (hRet : retIdx < 322) (r : Regs32) (ws : List MemWrite)
    (d : Dom) (k1o k2o mo to' cdo exAo exBo swo pco a0o a7o : Option (BitVec 64))
    (mepc mcause mtval satp mie k1 k2 msg : BitVec 64) :
    ∃ n y2 y5, (n = 15 ∨ n = 16) ∧
      rrMRun n (rrLockedSym 306 ((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 msg)
          ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) =
        some (rrLockedSym retIdx (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 y5).set t0 P61_BV).set t2 y2).set t1 (rv64mMersenne61Mac k1 k2 msg))
          ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let lo : BitVec 64 := k1 * msg
  let hi : BitVec 64 := BitVec.ofNat 64 ((k1.toNat * msg.toNat) >>> 64)
  let up : BitVec 64 := (hi <<< 3) ||| (lo >>> 61)
  let s2 : BitVec 64 := (lo &&& P61_BV) + up + k2
  let f  : BitVec 64 := (s2 &&& P61_BV) + (s2 >>> 61)
  let s0 := rrLockedSym 306 ((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 msg)
    ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie
  let s13 := rrLockedSym 319 (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 f)
    ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie
  have h13 : rrMRun 13 s0 = some s13 := rfl
  have hMask : (rrPcOf retIdx + rrSext12 0#12) &&& ~~~1#64 = rrPcOf retIdx := by
    rw [show rrSext12 0#12 = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    have hpc : (rrPcOf retIdx).toNat = 0x80000000 + 4 * retIdx := by
      unfold rrPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hAnd : ∀ n : Nat, n < 2 ^ 64 → n % 2 = 0 → (BitVec.ofNat 64 n &&& ~~~1#64).toNat = n := by
      intro n hn h2
      apply Nat.eq_of_testBit_eq; intro j
      rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_not]
      by_cases hj : j < 64
      · simp only [hj, decide_true, Bool.true_and]
        by_cases hj0 : j = 0
        · subst hj0; simp [Nat.testBit_zero, h2]
        · have : (1#64).getLsbD j = false := by
            rw [BitVec.getLsbD_eq_getElem hj, BitVec.getElem_eq_testBit_toNat]
            exact Bool.eq_false_iff.mpr fun h => hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h)
          simp [this]
      · simp [hj, Nat.testBit_lt_two_pow (show n < 2 ^ j from Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))]
    have hEqBv : rrPcOf retIdx = BitVec.ofNat 64 (0x80000000 + 4 * retIdx) := BitVec.eq_of_toNat_eq (by rw [hpc, BitVec.toNat_ofNat]; omega)
    rw [hEqBv]; exact (hAnd _ (by omega) (by omega)).trans (by rw [BitVec.toNat_ofNat]; omega)
  have hRetSub : (rrPcOf retIdx - 0x80000000#64).toNat = 4 * retIdx := by
    unfold rrPcOf; rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hStep321 : ∀ res : BitVec 64,
      rrMStep (rrLockedSym 321 (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 res)
          ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) =
      some (rrLockedSym retIdx (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 res)
          ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) := fun res => by
    unfold rrMStep rrMStepActive rrLockedSym; dsimp only [Bool.cond_false]
    rw [show rrRomInstr 321 = some (.base (.jalr x0 ra 0#12)) from rfl]; dsimp only [rrEvalAlu]
    rw [show (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 res).get? ra = some (rrPcOf retIdx) from rfl]
    dsimp only; rw [hMask]
    have hSetX0 : ∀ (x : Regs32) (v : BitVec 64), x.set x0 v = x := fun x _ => by rcases x; rfl
    rw [hSetX0]; exact rrJumpTo_eq hRetSub hRet
  have hMacEq : (if BitVec.ult f P61_BV then f else f - P61_BV) = rv64mMersenne61Mac k1 k2 msg := rfl
  cases hUlt : BitVec.ult f P61_BV with
  | true =>
    have h319 : rrMStep s13 = some (rrLockedSym 321 (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 f)
        ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) := by
      rw [rrMStep_bltu rfl (show rrRomInstr 319 = some (.base (.bltu t1 t0 8#13)) from rfl) rfl rfl, hUlt]
      dsimp only [s13, rrLockedSym]
      exact rrJumpTo_eq (idx := 321) (tgt := rrPcOf 319 + rrSext13 8#13) (by decide) (by decide)
    rw [← hMacEq, hUlt]; simp only [↓reduceIte]
    exact ⟨15, s2 >>> 61, lo >>> 61, .inl rfl, rrMRun_add h13 (rrMRun_step h319 (rrMRun_step (hStep321 f) (rfl : rrMRun 0 _ = some _)))⟩
  | false =>
    have h319 : rrMStep s13 = some (rrLockedSym 320 (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 f)
        ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) := by
      rw [rrMStep_bltu rfl (show rrRomInstr 319 = some (.base (.bltu t1 t0 8#13)) from rfl) rfl rfl, hUlt]; rfl
    have hSetT1 : ∀ (x : Regs32) (a b : BitVec 64), (x.set t1 a).set t1 b = x.set t1 b := fun x _ _ => by rcases x; rfl
    have h320 : rrMStep (rrLockedSym 320 (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 f)
          ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) =
        some (rrLockedSym 321 (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 (f - P61_BV))
          ws [] d k1o k2o mo to' cdo exAo exBo swo pco a0o a7o mepc mcause mtval 0#64 satp mie) := by
      unfold rrMStep rrMStepActive rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 320 = some (.base (.sub t1 t1 t0)) from rfl]; dsimp only [rrEvalAlu]
      rw [show (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t1 = some f from rfl,
          show (((((((r.set ra (rrPcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t0 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t0 = some P61_BV from rfl]
      dsimp only; rw [hSetT1]
    rw [← hMacEq, hUlt]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨16, s2 >>> 61, lo >>> 61, .inr rfl, rrMRun_add h13 (rrMRun_step h319 (rrMRun_step h320 (rrMRun_step (hStep321 (f - P61_BV)) (rfl : rrMRun 0 _ = some _))))⟩

/-! ### Unified Trap-Handler Specification (`RROutcome` & `rr_handler_runs`) -/

/-- Exact starting symbolic state at `dispatch` (`pcIdx = 145`), right after `rr_save_entry_runs`. -/
def rrDispatchSym (d : Dom) (msg tag exA exB swCnt epc a0v a7v mcause mtval mie : BitVec 64) : RRMSym :=
  rrLockedSym 145 (Regs32.empty.set t6 (ctxBase d)) [] [] d
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
    (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v)
    epc mcause mtval 0#64 d.satp mie

/-- Outcome classification of a round-robin trap handler invocation from domain `d`. -/
inductive RROutcomeKind where
  | retSame (rearmed : Bool) (retUart : List (BitVec 8))
  | switchOther (parked : Bool)
  | haltBoth (cleanExit : Bool)

/-- Post-state predicate for a single trap handler run of `n` steps from trap entry `m` in domain `d`. -/
structure RROutcome (d : Dom) (m : ClintState) (n : Nat) (smps : Nat → Sample) (k : RROutcomeKind) : Prop where
  pos      : 0 < n
  bound    : n ≤ 132
  mode     : ∀ i, i < n → (runClint i smps m).irq.base.privMode = PRIV_M ∧ (runClint i smps m).irq.base.halted = false
  outMem   : ∀ i, i ≤ n → ∀ a, inRRRunWritable d a = false → (runClint i smps m).irq.base.mem a = m.irq.base.mem a
  rom      : RRRomLoaded (runClint n smps m).irq.base.mem
  pmp      : stage3PmpActive (runClint n smps m).irq.base
  mtvec    : (runClint n smps m).irq.base.mtvec = RR_TRAP_HANDLER_PC
  mscratch : (runClint n smps m).irq.base.aux.mscratch = 0#64
  x0       : (runClint n smps m).irq.base.regs 0#5 = 0#64
  trapped  : (runClint n smps m).irq.base.trapped = false
  soft     : (runClint n smps m).irq.soft = 0#64
  msip     : (runClint n smps m).msip = 0#1
  offset   : (runClint n smps m).offset = m.offset
  -- Exact post-state determined by `k`:
  post     :
    let m' := runClint n smps m
    let memSaved := writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs
    match k with
    | .retSame rearmed txt =>
      m'.irq.base.privMode = PRIV_U ∧ m'.irq.base.halted = false ∧
      m'.irq.base.satp = d.satp ∧ m'.irq.base.mstatus = 0x0000000A00000080#64 ∧
      m'.irq.base.uartTx = m.irq.base.uartTx ++ txt ∧
      m'.irq.mie = (if rearmed then 0x80#64 else m.irq.mie) ∧
      m'.mtimecmp = (if rearmed then (smps (n - 39)).tick + m.offset + RR_QUANTUM else m.mtimecmp) ∧
      (rearmed = true →
        m'.irq.base.mem = memSaved ∧
        m'.irq.base.pc = legalEpc m.irq.base.mepc ∧
        (∀ r, m'.irq.base.regs r = m.irq.base.regs r) ∧
        m'.irq.base.mcause = 0#64 ∧ m'.irq.base.mtval = 0#64) ∧
      (rearmed = false →
        m'.irq.base.pc = legalEpc (m.irq.base.mepc + 4#64) ∧
        (∀ r, r ≠ a0 → m'.irq.base.regs r = m.irq.base.regs r) ∧
        (∀ a, inMailbox a = false → inCtx d a = false → m'.irq.base.mem a = m.irq.base.mem a) ∧
        (d = .B → ∀ a, inMailbox a = true → m'.irq.base.mem a = m.irq.base.mem a))
    | .switchOther parked =>
      let memEx := if parked then writeU64 memSaved (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64 else memSaved
      let memSw := writeU64 (writeU64 memEx RR_CUR_DOM_ADDR (domCode d.other)) RR_SWITCH_COUNT_ADDR
                     (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64)
      m'.irq.base.privMode = PRIV_U ∧ m'.irq.base.halted = false ∧
      m'.irq.base.satp = d.other.satp ∧ m'.irq.base.mstatus = 0x0000000A00000080#64 ∧
      m'.irq.base.mem = memSw ∧
      m'.irq.base.pc = legalEpc (ctxPc m.irq.base.mem d.other) ∧
      (∀ r, m'.irq.base.regs r = ctxReg m.irq.base.mem d.other r) ∧
      m'.irq.base.mcause = 0#64 ∧ m'.irq.base.mtval = 0#64 ∧
      m'.irq.base.uartTx = m.irq.base.uartTx ∧
      m'.irq.mie = 0x80#64 ∧
      m'.mtimecmp = (smps (n - 39)).tick + m.offset + RR_QUANTUM
    | .haltBoth cleanExit =>
      let memEx := writeU64 memSaved (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64
      m'.irq.base.privMode = PRIV_M ∧ m'.irq.base.halted = true ∧
      m'.irq.base.satp = d.satp ∧
      m'.irq.base.mem = memEx ∧
      m'.irq.base.uartTx = m.irq.base.uartTx ++ (if cleanExit then textOk else []) ∧
      m'.irq.mie = 0#64 ∧ m'.mtimecmp = m.mtimecmp

private theorem rr_dispatch_matches (d : Dom) {m m1 : ClintState}
    (hb : MModeBase m) (hSatp : m.irq.base.satp = d.satp)
    (hK1 : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (hK2 : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (hCur : readU64 m.irq.base.mem RR_CUR_DOM_ADDR = domCode d)
    (hMb1 : MModeBase m1) (hPc1 : m1.irq.base.pc = rrPcOf 145)
    (hMem1 : m1.irq.base.mem = writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs)
    (hT6 : m1.irq.base.regs t6 = ctxBase d)
    (hMsc1 : m1.irq.base.aux.mscratch = 0#64) (hSatp1 : m1.irq.base.satp = d.satp)
    (hMs1 : m1.irq.base.mstatus = 0x0000000A00000000#64) (hMtvec1 : m1.irq.base.mtvec = RR_TRAP_HANDLER_PC)
    (hMepc1 : m1.irq.base.mepc = m.irq.base.mepc) (hMcause1 : m1.irq.base.mcause = m.irq.base.mcause)
    (hMtval1 : m1.irq.base.mtval = m.irq.base.mtval) (hUart1 : m1.irq.base.uartTx = m.irq.base.uartTx)
    (hMie1 : m1.irq.mie = m.irq.mie) :
    (rrDispatchSym d
      (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
      (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
      (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)
      m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
      m.irq.base.mcause m.irq.base.mtval m.irq.mie).Matches
      m1.irq.base.regs (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) m.irq.base.uartTx m1 := by
  have hOutRd : ∀ slot : BitVec 64, (∀ j, j < 8 → inCtx d (slot + BitVec.ofNat 64 j) = false) →
      readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) slot = readU64 m.irq.base.mem slot := fun slot hs => by
    have h0 := writeCtx_outside m.irq.base.mem d m.irq.base.mepc m.irq.base.regs (by have := hs 0 (by decide); rwa [BitVec.add_zero] at this)
    unfold readU64
    rw [h0, writeCtx_outside _ _ _ _ (hs 1 (by decide)), writeCtx_outside _ _ _ _ (hs 2 (by decide)),
        writeCtx_outside _ _ _ _ (hs 3 (by decide)), writeCtx_outside _ _ _ _ (hs 4 (by decide)),
        writeCtx_outside _ _ _ _ (hs 5 (by decide)), writeCtx_outside _ _ _ _ (hs 6 (by decide)),
        writeCtx_outside _ _ _ _ (hs 7 (by decide))]
  have hLtCtx : ∀ slot : BitVec 64, slot.toNat + 8 ≤ 0x80001100 →
      ∀ j, j < 8 → inCtx d (slot + BitVec.ofNat 64 j) = false := fun slot hsl j hj => by
    rw [← Bool.not_eq_true, inCtx_iff]
    cases d <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hRegs1 : ∀ r, m1.irq.base.regs r = (Regs32.empty.set t6 (ctxBase d)).eval m1.irq.base.regs r := fun r => by
    rw [Regs32.eval_set]; simp only [show (t6 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    split
    · next h => rw [eq_of_beq h]; exact hT6
    · exact (Regs32.eval_empty _ hMb1.x0 r).symm
  have hCtxA0 : readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) (ctxBase d + 80#64) = m.irq.base.regs a0 := by
    have h := ctxReg_writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs hb.x0 a0
    unfold ctxReg at h; simpa [a0] using h
  have hCtxA7 : readU64 (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) (ctxBase d + 136#64) = m.irq.base.regs a7 := by
    have h := ctxReg_writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs hb.x0 a7
    unfold ctxReg at h; simpa [a7] using h
  exact {
    priv := hMb1.priv, pc := hPc1, regs := hRegs1, mem := hMem1, rom := hMem1 ▸ hMb1.rom,
    uart := hUart1.trans (List.append_nil _).symm,
    k1Ok := fun v hv => by cases hv; exact (hOutRd _ (hLtCtx _ (by decide))).trans hK1,
    k2Ok := fun v hv => by cases hv; exact (hOutRd _ (hLtCtx _ (by decide))).trans hK2,
    mbMsgOk := fun v hv => by cases hv; exact hOutRd _ (hLtCtx _ (by decide)),
    mbTagOk := fun v hv => by cases hv; exact hOutRd _ (hLtCtx _ (by decide)),
    curDomOk := fun v hv => by cases hv; exact (hOutRd _ (hLtCtx _ (by decide))).trans hCur,
    exAOk := fun v hv => by cases hv; exact hOutRd _ (hLtCtx _ (by decide)),
    exBOk := fun v hv => by cases hv; exact hOutRd _ (hLtCtx _ (by decide)),
    swCntOk := fun v hv => by cases hv; exact hOutRd _ (hLtCtx _ (by decide)),
    ctxPcOk := fun v hv => by cases hv; exact ctxPc_writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs,
    ctxA0Ok := fun v hv => by cases hv; exact hCtxA0,
    ctxA7Ok := fun v hv => by cases hv; exact hCtxA7,
    mstatus := hMs1, mieOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 3 = false by decide),
    mprvOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 17 = false by decide),
    mtvec := hMtvec1, mepc := hMepc1, mcause := hMcause1, mtval := hMtval1, mscratch := hMsc1,
    satp := hSatp1, pmpcfg0 := hMb1.pmp.1, pmpaddr0 := hMb1.pmp.2.1, pmpaddr1 := hMb1.pmp.2.2.1,
    pmpaddr2 := hMb1.pmp.2.2.2.1, pmpaddr3 := hMb1.pmp.2.2.2.2.1, pmpaddr4 := hMb1.pmp.2.2.2.2.2.1,
    pmpaddr5 := hMb1.pmp.2.2.2.2.2.2.1, pmpaddr6 := hMb1.pmp.2.2.2.2.2.2.2.1, pmpaddr7 := hMb1.pmp.2.2.2.2.2.2.2.2,
    pmpOk := .inr hMb1.pmp, mie := hMie1, soft := hMb1.soft, msip := hMb1.msip,
    halted := hMb1.halted, trapped := hMb1.trapped }

private theorem inCtx_false_of_runWritable_false (d : Dom) {a : BitVec 64} (h : inRRRunWritable d a = false) :
    inCtx d a = false := by
  unfold inRRRunWritable at h; simp only [Bool.or_eq_false_iff] at h; exact h.2

/-- Compose `rr_save_entry_runs` + `rrMRun nDisp` + `rr_rearm_restore_mret_runs` (used for MTI stay/switch,
    exit switch, and fault switch). -/
private theorem rr_compose_rearm (d dst : Dom) {m : ClintState} {nDisp : Nat} {sEnd : RRMSym}
    (hb : MModeBase m) (hpc : m.irq.base.pc = RR_TRAP_HANDLER_PC)
    (hsatp : m.irq.base.satp = d.satp) (hms : m.irq.base.mstatus = 0x0000000A00000000#64)
    (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC) (hmsc : m.irq.base.aux.mscratch = 0#64)
    (hK1 : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (hK2 : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (hCur : readU64 m.irq.base.mem RR_CUR_DOM_ADDR = domCode d) (smps : Nat → Sample)
    (hDisp : rrMRun nDisp (rrDispatchSym d
      (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
      (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
      (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)
      m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
      m.irq.base.mcause m.irq.base.mtval m.irq.mie) = some sEnd)
    (hEndPc : sEnd.pcIdx = 253) (hEndT6 : sEnd.regs.get? t6 = some (ctxBase dst))
    (hEndSatp : sEnd.satp = dst.satp) (hEndMc : sEnd.mcause = 0#64) (hEndMv : sEnd.mtval = 0#64)
    (hEndUart : sEnd.uartTx = []) (hEndHalt : sEnd.halted = false)
    (hEndMsc : sEnd.mscratch = 0#64) (hEndMs : sEnd.mstatus = 0x0000000A00000000#64)
    (hEndMtvec : sEnd.mtvec = RR_TRAP_HANDLER_PC) (hEndCfg : sEnd.pmpcfg0 = STAGE3_PMPCFG0) :
    let n := nSave d + nDisp + 42
    let m' := runClint n smps m
    let mem' := applyWrites (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) sEnd.writes
    m'.irq.base.privMode = PRIV_U ∧ m'.irq.base.halted = false ∧ m'.irq.base.trapped = false ∧
    m'.irq.base.satp = dst.satp ∧ m'.irq.base.mstatus = 0x0000000A00000080#64 ∧
    m'.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧ m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.mcause = 0#64 ∧ m'.irq.base.mtval = 0#64 ∧
    m'.irq.base.mem = mem' ∧ RRRomLoaded m'.irq.base.mem ∧
    m'.irq.base.pc = legalEpc (ctxPc mem' dst) ∧
    (∀ r, m'.irq.base.regs r = ctxReg mem' dst r) ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ∧ stage3PmpActive m'.irq.base ∧
    m'.irq.mie = 0x80#64 ∧ m'.irq.soft = 0#64 ∧ m'.msip = 0#1 ∧
    m'.mtimecmp = (smps (n - 39)).tick + m.offset + RR_QUANTUM ∧ m'.offset = m.offset ∧
    (∀ i, i < n → (runClint i smps m).irq.base.privMode = PRIV_M ∧ (runClint i smps m).irq.base.halted = false) ∧
    (∀ i, i ≤ n → ∀ a, inRRRunWritable d a = false → (runClint i smps m).irq.base.mem a = m.irq.base.mem a) := by
  obtain ⟨hMb1, hPc1, hMem1, hT6_1, hMsc1, hSatp1, hMs1, hMtvec1, hMepc1, hMc1, hMv1, hUart1, hMie1, _, hOff1, hMode1, hOut1⟩ :=
    rr_save_entry_runs d hb hpc hsatp hms hmtvec hmsc smps
  have hmDisp := rr_dispatch_matches d hb hsatp hK1 hK2 hCur hMb1 hPc1 hMem1 hT6_1 hMsc1 hSatp1 hMs1 hMtvec1 hMepc1 hMc1 hMv1 hUart1 hMie1
  let m1 := runClint (nSave d) smps m
  obtain ⟨hm2, hMode2, _, hLock2, _, hOff2⟩ := rrMRun_sound nDisp _ _ _ _ _ m1 (fun k => smps (nSave d + k)) hmDisp hDisp
  let m2 := runClint nDisp (fun k => smps (nSave d + k)) m1
  have hLock2' := hLock2 (show STAGE3_PMPCFG0 ≠ 0#64 by decide)
  have hMb2 : MModeBase m2 :=
    ⟨hm2.priv, hm2.mstatus.symm ▸ hm2.mieOff, hm2.mstatus.symm ▸ hm2.mprvOff,
     hm2.pmpOk.resolve_left (by rw [hEndCfg]; decide), hm2.mem.symm ▸ hm2.rom, hm2.regs 0#5,
     hm2.halted.trans hEndHalt, hm2.trapped, hm2.soft, hm2.msip⟩
  have hPc2 : m2.irq.base.pc = rrPcOf 253 := hm2.pc.trans (by rw [hEndPc])
  have hT6_2 : m2.irq.base.regs t6 = ctxBase dst := (hm2.regs t6).trans (Regs32.eval_of_get? _ _ hEndT6)
  obtain ⟨hPriv3, hPc3, hRegs3, _, hMsc3, hMs3, hMem3, hSatp3, hMtvec3, hMc3, hMv3, hUart3, hPmp3, hHalt3, hTrap3, hMie3, hSoft3, hMsip3, hCmp3, hOff3, hMode3, hOut3⟩ :=
    rr_rearm_restore_mret_runs dst hMb2 hPc2 hT6_2 (hm2.mstatus.trans hEndMs) (hm2.mtvec.trans hEndMtvec) (hm2.mscratch.trans hEndMsc)
      (fun k => smps (nSave d + nDisp + k))
  have hSplit : runClint (nSave d + nDisp + 42) smps m = runClint 42 (fun k => smps (nSave d + nDisp + k)) m2 := by
    rw [rr_runClint_add, rr_runClint_add]
  have hIdx39 : nSave d + nDisp + 3 = nSave d + nDisp + 42 - 39 := by omega
  refine ⟨by rw [hSplit]; exact hPriv3, by rw [hSplit]; exact hHalt3, by rw [hSplit]; exact hTrap3,
    by rw [hSplit, hSatp3, hm2.satp, hEndSatp], by rw [hSplit]; exact hMs3, by rw [hSplit]; exact hMtvec3,
    by rw [hSplit]; exact hMsc3, by rw [hSplit, hMc3, hm2.mcause, hEndMc], by rw [hSplit, hMv3, hm2.mtval, hEndMv],
    by rw [hSplit, hMem3, hm2.mem], by rw [hSplit, hMem3, hm2.mem]; exact hm2.rom,
    by rw [hSplit, hPc3, hm2.mem], fun r => by rw [hSplit, hRegs3 r, hm2.mem],
    by rw [hSplit, hUart3, hm2.uart, hEndUart, List.append_nil], by rw [hSplit]; exact hPmp3,
    by rw [hSplit]; exact hMie3, by rw [hSplit]; exact hSoft3, by rw [hSplit]; exact hMsip3,
    by rw [hSplit, hCmp3, hOff2, hOff1, hIdx39], by rw [hSplit, hOff3, hOff2, hOff1], ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i (nSave d) with h1 | h1
    · exact hMode1 i h1
    · rcases Nat.lt_or_ge i (nSave d + nDisp) with h2 | h2
      · rw [show i = nSave d + (i - nSave d) by omega, rr_runClint_add]; exact hMode2 (i - nSave d) (by omega)
      · rw [show i = (nSave d + nDisp) + (i - (nSave d + nDisp)) by omega, rr_runClint_add, rr_runClint_add (nSave d) nDisp]
        exact hMode3 (i - (nSave d + nDisp)) (by omega)
  · intro i hi a ha
    have hNotCtx := inCtx_false_of_runWritable_false d ha
    by_cases h1 : i ≤ nSave d
    · exact (hOut1 i h1).2 a hNotCtx
    · by_cases h2 : i ≤ nSave d + nDisp
      · rw [show i = nSave d + (i - nSave d) by omega, rr_runClint_add]
        exact (hLock2' (i - nSave d) (by omega) a ha).trans ((hOut1 (nSave d) (Nat.le_refl _)).2 a hNotCtx)
      · rw [show i = (nSave d + nDisp) + (i - (nSave d + nDisp)) by omega, rr_runClint_add, rr_runClint_add (nSave d) nDisp]
        exact (congrFun (hOut3 (i - (nSave d + nDisp)) (by omega)).1 a).trans
          ((hLock2' nDisp (Nat.le_refl _) a ha).trans ((hOut1 (nSave d) (Nat.le_refl _)).2 a hNotCtx))

/-- Compose `rr_save_entry_runs` + `rrMRun nDisp` + `rr_restore_mret_runs` (used for returning ecalls). -/
private theorem rr_compose_ret (d : Dom) {m : ClintState} {nDisp : Nat} {sEnd : RRMSym}
    (hb : MModeBase m) (hpc : m.irq.base.pc = RR_TRAP_HANDLER_PC)
    (hsatp : m.irq.base.satp = d.satp) (hms : m.irq.base.mstatus = 0x0000000A00000000#64)
    (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC) (hmsc : m.irq.base.aux.mscratch = 0#64)
    (hK1 : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (hK2 : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (hCur : readU64 m.irq.base.mem RR_CUR_DOM_ADDR = domCode d) (smps : Nat → Sample)
    (hDisp : rrMRun nDisp (rrDispatchSym d
      (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
      (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
      (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)
      m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
      m.irq.base.mcause m.irq.base.mtval m.irq.mie) = some sEnd)
    (hEndPc : sEnd.pcIdx = 261) (hEndT6 : sEnd.regs.get? t6 = some (ctxBase d))
    (hEndSatp : sEnd.satp = d.satp) (hEndHalt : sEnd.halted = false)
    (hEndMsc : sEnd.mscratch = 0#64) (hEndMs : sEnd.mstatus = 0x0000000A00000000#64)
    (hEndMtvec : sEnd.mtvec = RR_TRAP_HANDLER_PC) (hEndCfg : sEnd.pmpcfg0 = STAGE3_PMPCFG0)
    (hEndMie : sEnd.mie = m.irq.mie) :
    let n := nSave d + nDisp + 34
    let m' := runClint n smps m
    let mem' := applyWrites (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) sEnd.writes
    m'.irq.base.privMode = PRIV_U ∧ m'.irq.base.halted = false ∧ m'.irq.base.trapped = false ∧
    m'.irq.base.satp = d.satp ∧ m'.irq.base.mstatus = 0x0000000A00000080#64 ∧
    m'.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧ m'.irq.base.aux.mscratch = 0#64 ∧
    m'.irq.base.mem = mem' ∧ RRRomLoaded m'.irq.base.mem ∧
    m'.irq.base.pc = legalEpc (ctxPc mem' d) ∧
    (∀ r, m'.irq.base.regs r = ctxReg mem' d r) ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ++ sEnd.uartTx ∧ stage3PmpActive m'.irq.base ∧
    m'.irq.mie = m.irq.mie ∧ m'.irq.soft = 0#64 ∧ m'.msip = 0#1 ∧
    m'.mtimecmp = m.mtimecmp ∧ m'.offset = m.offset ∧
    (∀ i, i < n → (runClint i smps m).irq.base.privMode = PRIV_M ∧ (runClint i smps m).irq.base.halted = false) ∧
    (∀ i, i ≤ n → ∀ a, inRRRunWritable d a = false → (runClint i smps m).irq.base.mem a = m.irq.base.mem a) := by
  obtain ⟨hMb1, hPc1, hMem1, hT6_1, hMsc1, hSatp1, hMs1, hMtvec1, hMepc1, hMc1, hMv1, hUart1, hMie1, hCmp1, hOff1, hMode1, hOut1⟩ :=
    rr_save_entry_runs d hb hpc hsatp hms hmtvec hmsc smps
  have hmDisp := rr_dispatch_matches d hb hsatp hK1 hK2 hCur hMb1 hPc1 hMem1 hT6_1 hMsc1 hSatp1 hMs1 hMtvec1 hMepc1 hMc1 hMv1 hUart1 hMie1
  let m1 := runClint (nSave d) smps m
  obtain ⟨hm2, hMode2, _, hLock2, hCmp2, hOff2⟩ := rrMRun_sound nDisp _ _ _ _ _ m1 (fun k => smps (nSave d + k)) hmDisp hDisp
  let m2 := runClint nDisp (fun k => smps (nSave d + k)) m1
  have hLock2' := hLock2 (show STAGE3_PMPCFG0 ≠ 0#64 by decide)
  have hMb2 : MModeBase m2 :=
    ⟨hm2.priv, hm2.mstatus.symm ▸ hm2.mieOff, hm2.mstatus.symm ▸ hm2.mprvOff,
     hm2.pmpOk.resolve_left (by rw [hEndCfg]; decide), hm2.mem.symm ▸ hm2.rom, hm2.regs 0#5,
     hm2.halted.trans hEndHalt, hm2.trapped, hm2.soft, hm2.msip⟩
  have hPc2 : m2.irq.base.pc = rrPcOf 261 := hm2.pc.trans (by rw [hEndPc])
  have hT6_2 : m2.irq.base.regs t6 = ctxBase d := (hm2.regs t6).trans (Regs32.eval_of_get? _ _ hEndT6)
  obtain ⟨hPriv3, hPc3, hRegs3, _, hMsc3, hMs3, hMem3, hSatp3, hMtvec3, _, _, hUart3, hPmp3, hHalt3, hTrap3, hMie3, hSoft3, hMsip3, hCmp3, hOff3, hMode3, hOut3⟩ :=
    rr_restore_mret_runs d hMb2 hPc2 hT6_2 (hm2.mstatus.trans hEndMs) (hm2.mscratch.trans hEndMsc) (fun k => smps (nSave d + nDisp + k))
  have hSplit : runClint (nSave d + nDisp + 34) smps m = runClint 34 (fun k => smps (nSave d + nDisp + k)) m2 := by
    rw [rr_runClint_add, rr_runClint_add]
  refine ⟨by rw [hSplit]; exact hPriv3, by rw [hSplit]; exact hHalt3, by rw [hSplit]; exact hTrap3,
    by rw [hSplit, hSatp3, hm2.satp, hEndSatp], by rw [hSplit]; exact hMs3,
    by rw [hSplit, hMtvec3, hm2.mtvec, hEndMtvec], by rw [hSplit]; exact hMsc3,
    by rw [hSplit, hMem3, hm2.mem], by rw [hSplit, hMem3, hm2.mem]; exact hm2.rom,
    by rw [hSplit, hPc3, hm2.mem], fun r => by rw [hSplit, hRegs3 r, hm2.mem],
    by rw [hSplit, hUart3, hm2.uart], by rw [hSplit]; exact hPmp3,
    by rw [hSplit, hMie3, hm2.mie, hEndMie], by rw [hSplit]; exact hSoft3, by rw [hSplit]; exact hMsip3,
    by rw [hSplit, hCmp3, hCmp2, hCmp1], by rw [hSplit, hOff3, hOff2, hOff1], ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i (nSave d) with h1 | h1
    · exact hMode1 i h1
    · rcases Nat.lt_or_ge i (nSave d + nDisp) with h2 | h2
      · rw [show i = nSave d + (i - nSave d) by omega, rr_runClint_add]; exact hMode2 (i - nSave d) (by omega)
      · rw [show i = (nSave d + nDisp) + (i - (nSave d + nDisp)) by omega, rr_runClint_add, rr_runClint_add (nSave d) nDisp]
        exact hMode3 (i - (nSave d + nDisp)) (by omega)
  · intro i hi a ha
    have hNotCtx := inCtx_false_of_runWritable_false d ha
    by_cases h1 : i ≤ nSave d
    · exact (hOut1 i h1).2 a hNotCtx
    · by_cases h2 : i ≤ nSave d + nDisp
      · rw [show i = nSave d + (i - nSave d) by omega, rr_runClint_add]
        exact (hLock2' (i - nSave d) (by omega) a ha).trans ((hOut1 (nSave d) (Nat.le_refl _)).2 a hNotCtx)
      · rw [show i = (nSave d + nDisp) + (i - (nSave d + nDisp)) by omega, rr_runClint_add, rr_runClint_add (nSave d) nDisp]
        exact (congrFun (hOut3 (i - (nSave d + nDisp)) (by omega)).1 a).trans
          ((hLock2' nDisp (Nat.le_refl _) a ha).trans ((hOut1 (nSave d) (Nat.le_refl _)).2 a hNotCtx))

/-- Compose `rr_save_entry_runs` + `rrMRun nDisp` for `haltBoth` paths. -/
private theorem rr_compose_halt (d : Dom) {m : ClintState} {nDisp : Nat} {sEnd : RRMSym}
    (hb : MModeBase m) (hpc : m.irq.base.pc = RR_TRAP_HANDLER_PC)
    (hsatp : m.irq.base.satp = d.satp) (hms : m.irq.base.mstatus = 0x0000000A00000000#64)
    (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC) (hmsc : m.irq.base.aux.mscratch = 0#64)
    (hK1 : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (hK2 : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (hCur : readU64 m.irq.base.mem RR_CUR_DOM_ADDR = domCode d) (smps : Nat → Sample)
    (hDisp : rrMRun nDisp (rrDispatchSym d
      (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
      (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
      (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)
      m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
      m.irq.base.mcause m.irq.base.mtval m.irq.mie) = some sEnd)
    (hEndSatp : sEnd.satp = d.satp) (hEndHalt : sEnd.halted = true)
    (hEndMsc : sEnd.mscratch = 0#64) (hEndMtvec : sEnd.mtvec = RR_TRAP_HANDLER_PC)
    (hEndCfg : sEnd.pmpcfg0 = STAGE3_PMPCFG0) (hEndMie : sEnd.mie = 0#64) :
    let n := nSave d + nDisp
    let m' := runClint n smps m
    let mem' := applyWrites (writeCtx m.irq.base.mem d m.irq.base.mepc m.irq.base.regs) sEnd.writes
    m'.irq.base.privMode = PRIV_M ∧ m'.irq.base.halted = true ∧ m'.irq.base.trapped = false ∧
    m'.irq.base.satp = d.satp ∧ m'.irq.base.mtvec = RR_TRAP_HANDLER_PC ∧
    m'.irq.base.aux.mscratch = 0#64 ∧ m'.irq.base.regs 0#5 = 0#64 ∧
    m'.irq.base.mem = mem' ∧ RRRomLoaded m'.irq.base.mem ∧
    m'.irq.base.uartTx = m.irq.base.uartTx ++ sEnd.uartTx ∧ stage3PmpActive m'.irq.base ∧
    m'.irq.mie = 0#64 ∧ m'.irq.soft = 0#64 ∧ m'.msip = 0#1 ∧
    m'.mtimecmp = m.mtimecmp ∧ m'.offset = m.offset ∧
    (∀ i, i < n → (runClint i smps m).irq.base.privMode = PRIV_M ∧ (runClint i smps m).irq.base.halted = false) ∧
    (∀ i, i ≤ n → ∀ a, inRRRunWritable d a = false → (runClint i smps m).irq.base.mem a = m.irq.base.mem a) := by
  obtain ⟨hMb1, hPc1, hMem1, hT6_1, hMsc1, hSatp1, hMs1, hMtvec1, hMepc1, hMc1, hMv1, hUart1, hMie1, hCmp1, hOff1, hMode1, hOut1⟩ :=
    rr_save_entry_runs d hb hpc hsatp hms hmtvec hmsc smps
  have hmDisp := rr_dispatch_matches d hb hsatp hK1 hK2 hCur hMb1 hPc1 hMem1 hT6_1 hMsc1 hSatp1 hMs1 hMtvec1 hMepc1 hMc1 hMv1 hUart1 hMie1
  let m1 := runClint (nSave d) smps m
  obtain ⟨hm2, hMode2, _, hLock2, hCmp2, hOff2⟩ := rrMRun_sound nDisp _ _ _ _ _ m1 (fun k => smps (nSave d + k)) hmDisp hDisp
  have hLock2' := hLock2 (show STAGE3_PMPCFG0 ≠ 0#64 by decide)
  have hSplit : runClint (nSave d + nDisp) smps m = runClint nDisp (fun k => smps (nSave d + k)) m1 := rr_runClint_add _ _ _ _
  refine ⟨by rw [hSplit]; exact hm2.priv, by rw [hSplit]; exact hm2.halted.trans hEndHalt,
    by rw [hSplit]; exact hm2.trapped, by rw [hSplit, hm2.satp, hEndSatp],
    by rw [hSplit, hm2.mtvec, hEndMtvec], by rw [hSplit, hm2.mscratch, hEndMsc],
    by rw [hSplit]; exact hm2.regs 0#5, by rw [hSplit, hm2.mem], by rw [hSplit, hm2.mem]; exact hm2.rom,
    by rw [hSplit, hm2.uart], by rw [hSplit]; exact hm2.pmpOk.resolve_left (by rw [hEndCfg]; decide),
    by rw [hSplit, hm2.mie, hEndMie], by rw [hSplit]; exact hm2.soft, by rw [hSplit]; exact hm2.msip,
    by rw [hSplit, hCmp2, hCmp1], by rw [hSplit, hOff2, hOff1], ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i (nSave d) with h1 | h1
    · exact hMode1 i h1
    · rw [show i = nSave d + (i - nSave d) by omega, rr_runClint_add]; exact hMode2 (i - nSave d) (by omega)
  · intro i hi a ha
    have hNotCtx := inCtx_false_of_runWritable_false d ha
    by_cases h1 : i ≤ nSave d
    · exact (hOut1 i h1).2 a hNotCtx
    · rw [show i = nSave d + (i - nSave d) by omega, rr_runClint_add]
      exact (hLock2' (i - nSave d) (by omega) a ha).trans ((hOut1 (nSave d) (Nat.le_refl _)).2 a hNotCtx)

/-! ### Exact `rrMRun` dispatch proofs for all 9 handler paths -/

section DispatchProofs
set_option maxRecDepth 65536

private theorem rrMRun_add_eq {a b n : Nat} (hn : a + b = n) {s s1 s2 : RRMSym}
    (h1 : rrMRun a s = some s1) (h2 : rrMRun b s1 = some s2) : rrMRun n s = some s2 :=
  hn ▸ rrMRun_add h1 h2

private theorem rrMRun_step_eq {b n : Nat} (hn : b + 1 = n) {s s1 s2 : RRMSym}
    (h1 : rrMStep s = some s1) (h2 : rrMRun b s1 = some s2) : rrMRun n s = some s2 :=
  hn ▸ rrMRun_step h1 h2

private theorem regs32_set_s5_idem (r : Regs32) (v : BitVec 64) (h : r.get? s5 = some v) : r.set s5 v = r := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  dsimp only [Regs32.get?, Regs32.set, s5] at h ⊢; cases h; rfl

private theorem regs32_set_t2_over (r : Regs32) (v1 v2 : BitVec 64) : (r.set t2 v1).set t2 v2 = r.set t2 v2 := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  rfl

private theorem regs32_get?_set_t2 (r : Regs32) (v : BitVec 64) : (r.set t2 v).get? t2 = some v := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  rfl

private theorem regs32_set_x0 (r : Regs32) (v : BitVec 64) : r.set x0 v = r := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  rfl

private theorem regs32_set_t0_swap (r : Regs32) (a7v a0v v0 v : BitVec 64) :
    (((r.set t0 v0).set s2 a7v).set s3 a0v).set t0 v = ((r.set t0 v).set s2 a7v).set s3 a0v := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  rfl

/-- Shared 4-byte UART + `jal 261` tail (`194..202`, 9 steps). -/
private theorem rr_disp_uart4_tail (r : Regs32) (ws : List MemWrite) (d : Dom)
    (msg tag cur exA exB swCnt pco a0o a7o epc mcause mtval satp mie w32 : BitVec 64)
    (b0 b1 b2 b3 : BitVec 8)
    (hb0 : w32.extractLsb' 0 8 = b0)
    (hb1 : (w32 >>> 8).extractLsb' 0 8 = b1)
    (hb2 : ((w32 >>> 8) >>> 8).extractLsb' 0 8 = b2)
    (hb3 : (((w32 >>> 8) >>> 8) >>> 8).extractLsb' 0 8 = b3) :
    let s0 := rrLockedSym 194 (r.set t2 w32) ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
      epc mcause mtval 0#64 satp mie
    rrMRun 9 s0 = some (rrLockedSym 261 ((r.set t2 (((w32 >>> 8) >>> 8) >>> 8)).set t1 UART0_BASE) ws
      [b0, b1, b2, b3] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
      epc mcause mtval 0#64 satp mie) := by
  subst hb0 hb1 hb2 hb3
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  let r0 := Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  let st4 := rrLockedSym 198 ((r0.set t2 ((w32 >>> 8))).set t1 UART0_BASE) ws [w32.extractLsb' 0 8, (w32 >>> 8).extractLsb' 0 8] d
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
    epc mcause mtval 0#64 satp mie
  have ha : rrMRun 4 (rrLockedSym 194 (r0.set t2 w32) ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
      epc mcause mtval 0#64 satp mie) = some st4 := rfl
  have hb : rrMRun 5 st4 = some (rrLockedSym 261 ((r0.set t2 (((w32 >>> 8) >>> 8) >>> 8)).set t1 UART0_BASE) ws
      [w32.extractLsb' 0 8, (w32 >>> 8).extractLsb' 0 8, ((w32 >>> 8) >>> 8).extractLsb' 0 8, (((w32 >>> 8) >>> 8) >>> 8).extractLsb' 0 8] d
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
      epc mcause mtval 0#64 satp mie) := rfl
  exact rrMRun_add ha hb

/-- Shared switch-SATP & `t6 := ctxBase d.other` tail (`237 -> 253`: 9 steps for A→B, 10 steps for B→A). -/
private theorem rr_disp_switch_tail (d : Dom) (r : Regs32) (ws : List MemWrite)
    (msg tag exA exB swCnt epc a0v a7v mie : BitVec 64) :
    let rIn := (r.set s0 0x80001000#64).set s2 (domCode d.other)
    let rOut := ((rIn.set t0 d.other.satp).set t1 0x00080000#64).set t6 (ctxBase d.other)
    rrMRun (match d with | .A => 9 | .B => 10)
      (rrLockedSym 237 rIn ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d.other)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie) =
      some (rrLockedSym 253 rOut ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d.other)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.other.satp mie) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  let r0 := Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  cases d with
  | A =>
    let rIn := (r0.set s0 0x80001000#64).set s2 1#64
    let rOut := ((rIn.set t0 SATP_DOMB).set t1 0x00080000#64).set t6 (ctxBase .B)
    let stA := rrLockedSym 248 ((rIn.set t0 0x8000200000000000#64).set t1 0x00080000#64) ws [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let stB := rrLockedSym 251 rOut ws [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let stC := rrLockedSym 252 rOut ws [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have h1 : rrMRun 4 (rrLockedSym 237 rIn ws [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie) = some stA := rfl
    have h2 : rrMRun 3 stA = some stB := rfl
    have h3 : rrMStep stB = some stC := rfl
    have h4 : rrMStep stC = some { stC with pcIdx := 253 } := rfl
    exact rrMRun_add h1 (rrMRun_add h2 (rrMRun_step h3 (rrMRun_step h4 (rfl : rrMRun 0 _ = some _))))
  | B =>
    let rIn := (r0.set s0 0x80001000#64).set s2 0#64
    let rOut := ((rIn.set t0 SATP_DOMA).set t1 0x00080000#64).set t6 (ctxBase .A)
    let stA := rrLockedSym 241 ((rIn.set t0 0x8000100000000000#64).set t1 0x00080000#64) ws [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let stB := rrLockedSym 251 rOut ws [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let stC := rrLockedSym 252 rOut ws [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have h1 : rrMRun 4 (rrLockedSym 237 rIn ws [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie) = some stA := rfl
    have h2 : rrMRun 4 stA = some stB := rfl
    have h3 : rrMStep stB = some stC := rfl
    have h4 : rrMStep stC = some { stC with pcIdx := 253 } := rfl
    exact rrMRun_add h1 (rrMRun_add h2 (rrMRun_step h3 (rrMRun_step h4 (rfl : rrMRun 0 _ = some _))))

/-- Shared park-and-check-other body (`222 -> 232`, 10 steps). -/
private theorem rr_disp_park_body (d : Dom) (r : Regs32)
    (msg tag exA exB swCnt epc a0v a7v mcause mtval mie : BitVec 64) :
    let rIn := (r.set s0 0x80001000#64).set s1 (domCode d)
    let t1End : BitVec 64 := match d with | .A => 0x80001008#64 | .B => 0x80001000#64
    let exOth : BitVec 64 := match d with | .A => exB | .B => exA
    let rOut := ((rIn.set s2 (domCode d.other)).set t1 t1End).set t2 exOth
    rrMRun 10 (rrLockedSym 222 rIn [] [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 d.satp mie) =
      some (rrLockedSym 232 rOut [.u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some (if d = .A then 1#64 else exA)) (some (if d = .A then exB else 1#64)) (some swCnt)
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  let r0 := Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  cases d with
  | A =>
    let rIn := (r0.set s0 0x80001000#64).set s1 0#64
    let r4 := (rIn.set t1 0x80001000#64).set t2 1#64
    let st4 := rrLockedSym 226 r4 [.u64 RR_EXITED_A_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some 1#64) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 SATP_DOMA mie
    let st5 := rrLockedSym 227 r4 [.u64 RR_EXITED_A_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some 1#64) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 mtval 0#64 SATP_DOMA mie
    let st6 := rrLockedSym 228 r4 [.u64 RR_EXITED_A_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some 1#64) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have ha : rrMRun 4 (rrLockedSym 222 rIn [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 SATP_DOMA mie) = some st4 := rfl
    have hb : rrMStep st4 = some st5 := rfl
    have hc : rrMStep st5 = some st6 := rfl
    have hd : rrMRun 4 st6 = some (rrLockedSym 232 (((rIn.set s2 1#64).set t1 0x80001008#64).set t2 exB)
      [.u64 RR_EXITED_A_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some 1#64) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie) := rfl
    exact rrMRun_add ha (rrMRun_step hb (rrMRun_step hc hd))
  | B =>
    let rIn := (r0.set s0 0x80001000#64).set s1 1#64
    let r4 := (rIn.set t1 0x80001008#64).set t2 1#64
    let st4 := rrLockedSym 226 r4 [.u64 RR_EXITED_B_ADDR 1#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some 1#64) (some swCnt) (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 SATP_DOMB mie
    let st5 := rrLockedSym 227 r4 [.u64 RR_EXITED_B_ADDR 1#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some 1#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 mtval 0#64 SATP_DOMB mie
    let st6 := rrLockedSym 228 r4 [.u64 RR_EXITED_B_ADDR 1#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some 1#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have ha : rrMRun 4 (rrLockedSym 222 rIn [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 SATP_DOMB mie) = some st4 := rfl
    have hb : rrMStep st4 = some st5 := rfl
    have hc : rrMStep st5 = some st6 := rfl
    have hd : rrMRun 4 st6 = some (rrLockedSym 232 (((rIn.set s2 0#64).set t1 0x80001000#64).set t2 exA)
      [.u64 RR_EXITED_B_ADDR 1#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some 1#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie) := rfl
    exact rrMRun_add ha (rrMRun_step hb (rrMRun_step hc hd))

/-- Shared halt tail (`295 -> 305`: 10 steps for clean exit `s5 = 1`, 3 steps for fault `s5 = 0`). -/
private theorem rr_disp_halt_tail (clean : Bool) (d : Dom) (r : Regs32) (ws : List MemWrite)
    (msg tag exA exB swCnt epc a0v a7v mie : BitVec 64) :
    let rIn := r.set s5 (if clean then 1#64 else 0#64)
    let rOut := if clean then (rIn.set t1 UART0_BASE).set t2 10#64 else rIn
    rrMRun (if clean then 10 else 3) (rrLockedSym 295 rIn ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie) =
      some (rrLockedSym 305 rOut ws (if clean then textOk else []) d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp 0#64 true) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  let r0 := Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  cases clean with
  | true =>
    let rIn := r0.set s5 1#64
    let r4 := (rIn.set t1 UART0_BASE).set t2 0x4F#64
    let r8 := (rIn.set t1 UART0_BASE).set t2 10#64
    let st4 := rrLockedSym 299 r4 ws [0x4F#8] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie
    let st8 := rrLockedSym 303 r8 ws textOk d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie
    let st9 := rrLockedSym 304 r8 ws textOk d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp 0#64
    have h1 : rrMRun 4 (rrLockedSym 295 rIn ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie) = some st4 := rfl
    have h2 : rrMRun 4 st4 = some st8 := rfl
    have h3 : rrMStep st8 = some st9 := rfl
    have h4 : rrMStep st9 = some { st9 with pcIdx := 305, halted := true } := rfl
    exact rrMRun_add h1 (rrMRun_add h2 (rrMRun_step h3 (rrMRun_step h4 (rfl : rrMRun 0 _ = some _))))
  | false =>
    let rIn := r0.set s5 0#64
    let st1 := rrLockedSym 303 rIn ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie
    let st2 := rrLockedSym 304 rIn ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp 0#64
    have h1 : rrMStep (rrLockedSym 295 rIn ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie) = some st1 := rfl
    have h2 : rrMStep st1 = some st2 := rfl
    have h3 : rrMStep st2 = some { st2 with pcIdx := 305, halted := true } := rfl
    exact rrMRun_step h1 (rrMRun_step h2 (rrMRun_step h3 (rfl : rrMRun 0 _ = some _)))

/-- Shared 1-step `addi t1 t1 1#12` helper (rewrites `rrSext12 1#12 = 1#64` cleanly for free `swCnt`). -/
private theorem rr_step_add1 {pcIdx : Nat} (hIns : rrRomInstr pcIdx = some (.base (.addi t1 t1 1#12)))
    (r : Regs32) (ws : List MemWrite) (d : Dom)
    (msg tag cur exA exB swCnt pco a0o a7o epc mcause mtval satp mie : BitVec 64) :
    rrMStep (rrLockedSym pcIdx (r.set t1 swCnt) ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
        epc mcause mtval 0#64 satp mie) =
      some (rrLockedSym (pcIdx + 1) (r.set t1 (swCnt + 1#64)) ws [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some cur) (some exA) (some exB) (some swCnt) (some pco) (some a0o) (some a7o)
        epc mcause mtval 0#64 satp mie) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  unfold rrMStep rrMStepActive rrLockedSym; dsimp only [Bool.cond_false]
  rw [hIns]; dsimp only [rrEvalAlu]
  rw [show rrSext12 1#12 = 1#64 by decide]; rfl

/-- Shared 4-step `155 -> 159` ecall return-PC bump (`ld t1`, `addi t1 t1 4`, `sd t6 t1`, `addi t1 s2 -3`). -/
private theorem rr_disp_ecall_bump (d : Dom) (r : Regs32)
    (msg tag exA exB swCnt epc a0v a7v mtval mie : BitVec 64) :
    let rIn := ((r.set t6 (ctxBase d)).set s2 a7v)
    rrMRun 4 (rrLockedSym 155 rIn [] [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 d.satp mie) =
      some (rrLockedSym 159 (rIn.set t1 (a7v + rrSext12 (-3#12))) [.u64 (ctxBase d) (epc + 4#64)] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt)
        (some (epc + 4#64)) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 d.satp mie) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  let r0 := Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  cases d with
  | A =>
    let rIn := (r0.set t6 (ctxBase .A)).set s2 a7v
    let st1 := rrLockedSym 156 (rIn.set t1 epc) [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    let st2 := rrLockedSym 157 (rIn.set t1 (epc + 4#64)) [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    have h1 : rrMStep (rrLockedSym 155 rIn [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) = some st1 := rfl
    have h2 : rrMStep st1 = some st2 := by
      unfold rrMStep rrMStepActive st1 st2 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 156 = some (.base (.addi t1 t1 4#12)) from rfl]; dsimp only [rrEvalAlu]
      rw [show rrSext12 4#12 = 4#64 by decide]; rfl
    have h34 : rrMRun 2 st2 = some (rrLockedSym 159 (rIn.set t1 (a7v + rrSext12 (-3#12))) [.u64 (ctxBase .A) (epc + 4#64)] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt)
      (some (epc + 4#64)) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
    exact rrMRun_step h1 (rrMRun_step h2 h34)
  | B =>
    let rIn := (r0.set t6 (ctxBase .B)).set s2 a7v
    let st1 := rrLockedSym 156 (rIn.set t1 epc) [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    let st2 := rrLockedSym 157 (rIn.set t1 (epc + 4#64)) [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    have h1 : rrMStep (rrLockedSym 155 rIn [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) = some st1 := rfl
    have h2 : rrMStep st1 = some st2 := by
      unfold rrMStep rrMStepActive st1 st2 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 156 = some (.base (.addi t1 t1 4#12)) from rfl]; dsimp only [rrEvalAlu]
      rw [show rrSext12 4#12 = 4#64 by decide]; rfl
    have h34 : rrMRun 2 st2 = some (rrLockedSym 159 (rIn.set t1 (a7v + rrSext12 (-3#12))) [.u64 (ctxBase .B) (epc + 4#64)] [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt)
      (some (epc + 4#64)) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
    exact rrMRun_step h1 (rrMRun_step h2 h34)

/-- Shared ecall prefix (`145 -> 154`, 9 steps). -/
private theorem rr_disp_ecall_prefix (d : Dom) (msg tag exA exB swCnt epc a0v a7v mtval mie : BitVec 64) :
    let r9 := (((((Regs32.empty.set t6 (ctxBase d)).set s0 0x80001000#64).set s1 (domCode d)).set t0 (a7v + rrSext12 (-5#12))).set s2 a7v).set s3 a0v
    rrMRun 9 (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 154 r9 [] [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2)
        (some msg) (some tag) (some (domCode d)) (some exA) (some exB) (some swCnt)
        (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 d.satp mie) := by
  cases d with
  | A =>
    let st3 := rrLockedSym 148 ((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 CAUSE_ECALL_U)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    let st5 := rrLockedSym 150 ((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    let st7 := rrLockedSym 152 (((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 a7v)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    have h03 : rrMRun 3 (rrDispatchSym .A msg tag exA exB swCnt epc a0v a7v CAUSE_ECALL_U mtval mie) = some st3 := rfl
    have h34 : rrMStep st3 = some { st3 with pcIdx := 149 } := by
      rw [rrMStep_blt rfl (show rrRomInstr 148 = some (.base (.blt t0 x0 232#13)) from rfl) rfl rfl,
          show BitVec.slt CAUSE_ECALL_U 0#64 = false by decide]; rfl
    have h45 : rrMStep { st3 with pcIdx := 149 } = some st5 := rfl
    have h57 : rrMRun 2 st5 = some st7 := rfl
    let st8 := rrLockedSym 153 ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 a7v).set s3 a0v)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    have h78 : rrMStep st7 = some st8 := rfl
    have h89 : rrMStep st8 = some (rrLockedSym 154
      ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (a7v + rrSext12 (-5#12))).set s2 a7v).set s3 a0v)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := by
      unfold rrMStep rrMStepActive st8 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 153 = some (.base (.addi t0 s2 (-5#12))) from rfl]; dsimp only [rrEvalAlu]
      rw [show ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 a7v).set s3 a0v).get? s2 = some a7v from rfl]
      dsimp only; rw [regs32_set_t0_swap (((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64) a7v a0v 0#64 (a7v + rrSext12 (-5#12))]
    exact rrMRun_add_eq (by decide) h03 (rrMRun_step h34 (rrMRun_step h45 (rrMRun_add h57 (rrMRun_step h78 (rrMRun_step h89 (rfl : rrMRun 0 _ = some _))))))
  | B =>
    let st3 := rrLockedSym 148 ((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 CAUSE_ECALL_U)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    let st5 := rrLockedSym 150 ((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    let st7 := rrLockedSym 152 (((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 a7v)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    have h03 : rrMRun 3 (rrDispatchSym .B msg tag exA exB swCnt epc a0v a7v CAUSE_ECALL_U mtval mie) = some st3 := rfl
    have h34 : rrMStep st3 = some { st3 with pcIdx := 149 } := by
      rw [rrMStep_blt rfl (show rrRomInstr 148 = some (.base (.blt t0 x0 232#13)) from rfl) rfl rfl,
          show BitVec.slt CAUSE_ECALL_U 0#64 = false by decide]; rfl
    have h45 : rrMStep { st3 with pcIdx := 149 } = some st5 := rfl
    have h57 : rrMRun 2 st5 = some st7 := rfl
    let st8 := rrLockedSym 153 ((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 a7v).set s3 a0v)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    have h78 : rrMStep st7 = some st8 := rfl
    have h89 : rrMStep st8 = some (rrLockedSym 154
      ((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 (a7v + rrSext12 (-5#12))).set s2 a7v).set s3 a0v)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := by
      unfold rrMStep rrMStepActive st8 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 153 = some (.base (.addi t0 s2 (-5#12))) from rfl]; dsimp only [rrEvalAlu]
      rw [show ((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 a7v).set s3 a0v).get? s2 = some a7v from rfl]
      dsimp only; rw [regs32_set_t0_swap (((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64) a7v a0v 0#64 (a7v + rrSext12 (-5#12))]
    exact rrMRun_add_eq (by decide) h03 (rrMRun_step h34 (rrMRun_step h45 (rrMRun_add h57 (rrMRun_step h78 (rrMRun_step h89 (rfl : rrMRun 0 _ = some _))))))

private theorem rr_disp_mti_prefix (d : Dom) (msg tag exA exB swCnt epc a0v a7v mtval mie : BitVec 64) :
    let t1v : BitVec 64 := match d with | .A => 0x80001008#64 | .B => 0x80001000#64
    let exOth : BitVec 64 := match d with | .A => exB | .B => exA
    let r11 := (((((((Regs32.empty.set t6 (ctxBase d)).set s0 0x80001000#64).set s1 (domCode d)).set t0 1#64).set s2 (domCode d.other)).set t1 t1v).set t2 exOth)
    rrMRun 11 (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v CAUSE_MTI mtval mie) =
      some (rrLockedSym 213 r11 [] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v)
        epc 0#64 0#64 0#64 d.satp mie) := by
  cases d with
  | A =>
    let r3 := (((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 CAUSE_MTI
    let st3 := rrLockedSym 148 r3 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_MTI mtval 0#64 SATP_DOMA mie
    let st4 := rrLockedSym 206 r3 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_MTI mtval 0#64 SATP_DOMA mie
    let st5 := rrLockedSym 207 r3 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 mtval 0#64 SATP_DOMA mie
    let st6 := rrLockedSym 208 r3 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have h03 : rrMRun 3 (rrDispatchSym .A msg tag exA exB swCnt epc a0v a7v CAUSE_MTI mtval mie) = some st3 := rfl
    have h34 : rrMStep st3 = some st4 := by
      rw [rrMStep_blt rfl (show rrRomInstr 148 = some (.base (.blt t0 x0 232#13)) from rfl) rfl rfl,
          show BitVec.slt CAUSE_MTI 0#64 = true by decide]
      simp only [↓reduceIte]; dsimp only [st3, st4, rrLockedSym]
      exact rrJumpTo_eq (idx := 206) (tgt := rrPcOf 148 + rrSext13 232#13) (by decide) (by decide)
    have h45 : rrMStep st4 = some st5 := rfl
    have h56 : rrMStep st5 = some st6 := rfl
    have h611 : rrMRun 5 st6 = some (rrLockedSym 213
      (((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 1#64).set s2 1#64).set t1 0x80001008#64).set t2 exB)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie) := rfl
    exact rrMRun_add h03 (rrMRun_step h34 (rrMRun_step h45 (rrMRun_step h56 h611)))
  | B =>
    let r3 := (((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 CAUSE_MTI
    let st3 := rrLockedSym 148 r3 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_MTI mtval 0#64 SATP_DOMB mie
    let st4 := rrLockedSym 206 r3 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_MTI mtval 0#64 SATP_DOMB mie
    let st5 := rrLockedSym 207 r3 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 mtval 0#64 SATP_DOMB mie
    let st6 := rrLockedSym 208 r3 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have h03 : rrMRun 3 (rrDispatchSym .B msg tag exA exB swCnt epc a0v a7v CAUSE_MTI mtval mie) = some st3 := rfl
    have h34 : rrMStep st3 = some st4 := by
      rw [rrMStep_blt rfl (show rrRomInstr 148 = some (.base (.blt t0 x0 232#13)) from rfl) rfl rfl,
          show BitVec.slt CAUSE_MTI 0#64 = true by decide]
      simp only [↓reduceIte]; dsimp only [st3, st4, rrLockedSym]
      exact rrJumpTo_eq (idx := 206) (tgt := rrPcOf 148 + rrSext13 232#13) (by decide) (by decide)
    have h45 : rrMStep st4 = some st5 := rfl
    have h56 : rrMStep st5 = some st6 := rfl
    have h611 : rrMRun 5 st6 = some (rrLockedSym 213
      (((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 1#64).set s2 0#64).set t1 0x80001000#64).set t2 exA)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie) := rfl
    exact rrMRun_add h03 (rrMRun_step h34 (rrMRun_step h45 (rrMRun_step h56 h611)))

private theorem rr_disp_mti_switch (d : Dom) (msg tag exOwn swCnt epc a0v a7v mtval mie : BitVec 64) :
    let exA := if d = .A then exOwn else 0#64
    let exB := if d = .A then 0#64 else exOwn
    let nD : Nat := match d with | .A => 26 | .B => 27
    ∃ rEnd, rrMRun nD (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v CAUSE_MTI mtval mie) =
      some (rrLockedSym 253 rEnd
        [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR (domCode d.other)] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d.other))
        (some exA) (some exB) (some (swCnt + 1#64)) (some epc) (some a0v) (some a7v)
        epc 0#64 0#64 0#64 d.other.satp mie) ∧
      rEnd.get? t6 = some (ctxBase d.other) := by
  have hSext1 : rrSext12 1#12 = 1#64 := by decide
  cases d with
  | A =>
    have h11 := rr_disp_mti_prefix .A msg tag exOwn 0#64 swCnt epc a0v a7v mtval mie
    let rBase := ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 1#64).set s2 1#64).set t2 0#64)
    let st11 := rrLockedSym 213 (rBase.set t1 0x80001008#64) [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exOwn) (some 0#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let st14 := rrLockedSym 216 (rBase.set t1 swCnt) [.u64 RR_CUR_DOM_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exOwn) (some 0#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let st15 := rrLockedSym 217 (rBase.set t1 (swCnt + 1#64)) [.u64 RR_CUR_DOM_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exOwn) (some 0#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let st17 := rrLockedSym 237 (rBase.set t1 (swCnt + 1#64)) [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR 1#64] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some exOwn) (some 0#64) (some (swCnt + 1#64))
      (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have ha : rrMRun 3 st11 = some st14 := rfl
    have hb : rrMStep st14 = some st15 := rr_step_add1 (pcIdx := 216) rfl rBase [.u64 RR_CUR_DOM_ADDR 1#64] .A msg tag 1#64 exOwn 0#64 swCnt epc a0v a7v epc 0#64 0#64 SATP_DOMA mie
    have hc : rrMRun 2 st15 = some st17 := rfl
    have hTail := rr_disp_switch_tail .A (rBase.set t1 (swCnt + 1#64)) [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR 1#64]
      msg tag exOwn 0#64 (swCnt + 1#64) epc a0v a7v mie
    exact ⟨_, rrMRun_add h11 (rrMRun_add ha (rrMRun_step hb (rrMRun_add hc hTail))), rfl⟩
  | B =>
    have h11 := rr_disp_mti_prefix .B msg tag 0#64 exOwn swCnt epc a0v a7v mtval mie
    let rBase := ((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 1#64).set s2 0#64).set t2 0#64)
    let st11 := rrLockedSym 213 (rBase.set t1 0x80001000#64) [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some 0#64) (some exOwn) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let st14 := rrLockedSym 216 (rBase.set t1 swCnt) [.u64 RR_CUR_DOM_ADDR 0#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some 0#64) (some exOwn) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let st15 := rrLockedSym 217 (rBase.set t1 (swCnt + 1#64)) [.u64 RR_CUR_DOM_ADDR 0#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some 0#64) (some exOwn) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let st17 := rrLockedSym 237 (rBase.set t1 (swCnt + 1#64)) [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR 0#64] [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some 0#64) (some exOwn) (some (swCnt + 1#64))
      (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have ha : rrMRun 3 st11 = some st14 := rfl
    have hb : rrMStep st14 = some st15 := rr_step_add1 (pcIdx := 216) rfl rBase [.u64 RR_CUR_DOM_ADDR 0#64] .B msg tag 0#64 0#64 exOwn swCnt epc a0v a7v epc 0#64 0#64 SATP_DOMB mie
    have hc : rrMRun 2 st15 = some st17 := rfl
    have hTail := rr_disp_switch_tail .B (rBase.set t1 (swCnt + 1#64)) [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR 0#64]
      msg tag 0#64 exOwn (swCnt + 1#64) epc a0v a7v mie
    exact ⟨_, rrMRun_add h11 (rrMRun_add ha (rrMRun_step hb (rrMRun_add hc hTail))), rfl⟩

private theorem rr_disp_mti_stay (d : Dom) (msg tag exOwn exOth swCnt epc a0v a7v mtval mie : BitVec 64)
    (hOth : exOth ≠ 0#64) :
    let exA := if d = .A then exOwn else exOth
    let exB := if d = .A then exOth else exOwn
    ∃ rEnd, rrMRun 12 (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v CAUSE_MTI mtval mie) =
      some (rrLockedSym 253 rEnd [] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v)
        epc 0#64 0#64 0#64 d.satp mie) ∧
      rEnd.get? t6 = some (ctxBase d) := by
  have hNe : (exOth != 0#64) = true := bne_iff_ne.mpr hOth
  cases d with
  | A =>
    let rEnd := (((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 1#64).set s2 1#64).set t1 0x80001008#64).set t2 exOth)
    let st11 := rrLockedSym 213 rEnd [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exOwn) (some exOth) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have h11 : rrMRun 11 (rrDispatchSym .A msg tag exOwn exOth swCnt epc a0v a7v CAUSE_MTI mtval mie) = some st11 :=
      rr_disp_mti_prefix .A msg tag exOwn exOth swCnt epc a0v a7v mtval mie
    have h12 : rrMStep st11 = some { st11 with pcIdx := 253 } := by
      rw [rrMStep_bne rfl (show rrRomInstr 213 = some (.base (.bne t2 x0 160#13)) from rfl) rfl rfl, hNe]
      simp only [↓reduceIte]; dsimp only [st11, rrLockedSym]
      exact rrJumpTo_eq (idx := 253) (tgt := rrPcOf 213 + rrSext13 160#13) (by decide) (by decide)
    exact ⟨rEnd, rrMRun_add h11 (rrMRun_step h12 (rfl : rrMRun 0 _ = some _)), rfl⟩
  | B =>
    let rEnd := (((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 1#64).set s2 0#64).set t1 0x80001000#64).set t2 exOth)
    let st11 := rrLockedSym 213 rEnd [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exOth) (some exOwn) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have h11 : rrMRun 11 (rrDispatchSym .B msg tag exOth exOwn swCnt epc a0v a7v CAUSE_MTI mtval mie) = some st11 :=
      rr_disp_mti_prefix .B msg tag exOth exOwn swCnt epc a0v a7v mtval mie
    have h12 : rrMStep st11 = some { st11 with pcIdx := 253 } := by
      rw [rrMStep_bne rfl (show rrRomInstr 213 = some (.base (.bne t2 x0 160#13)) from rfl) rfl rfl, hNe]
      simp only [↓reduceIte]; dsimp only [st11, rrLockedSym]
      exact rrJumpTo_eq (idx := 253) (tgt := rrPcOf 213 + rrSext13 160#13) (by decide) (by decide)
    exact ⟨rEnd, rrMRun_add h11 (rrMRun_step h12 (rfl : rrMRun 0 _ = some _)), rfl⟩

/-- Shared park-switch continuation (`232 -> 253`, 14 steps for A→B, 15 steps for B→A, when `exOth = 0`). -/
private theorem rr_disp_park_switch_cont (d : Dom) (r : Regs32)
    (msg tag exA exB swCnt epc a0v a7v mie : BitVec 64) :
    let t1End : BitVec 64 := match d with | .A => 0x80001008#64 | .B => 0x80001000#64
    let rIn := ((((r.set s0 0x80001000#64).set s1 (domCode d)).set s2 (domCode d.other)).set t1 t1End).set t2 0#64
    let rOut := ((rIn.set t0 d.other.satp).set t1 0x00080000#64).set t6 (ctxBase d.other)
    let ws0 := [.u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64]
    let ws1 := .u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64) :: .u64 RR_CUR_DOM_ADDR (domCode d.other) :: ws0
    rrMRun (match d with | .A => 14 | .B => 15)
      (rrLockedSym 232 rIn ws0 [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp mie) =
      some (rrLockedSym 253 rOut ws1 [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d.other))
        (some exA) (some exB) (some (swCnt + 1#64)) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.other.satp mie) := by
  have hSext1 : rrSext12 1#12 = 1#64 := by decide
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  let r0 := Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31
  cases d with
  | A =>
    let rIn := ((((r0.set s0 0x80001000#64).set s1 0#64).set s2 1#64).set t1 0x80001008#64).set t2 0#64
    let ws0 : List MemWrite := [.u64 RR_EXITED_A_ADDR 1#64]
    let st3 := rrLockedSym 235 (rIn.set t1 swCnt) (.u64 RR_CUR_DOM_ADDR 1#64 :: ws0) [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let st4 := rrLockedSym 236 (rIn.set t1 (swCnt + 1#64)) (.u64 RR_CUR_DOM_ADDR 1#64 :: ws0) [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 1#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    let st5 := rrLockedSym 237 (rIn.set t1 (swCnt + 1#64)) (.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64) :: .u64 RR_CUR_DOM_ADDR 1#64 :: ws0) [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some exA) (some exB) (some (swCnt + 1#64))
      (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have ha : rrMRun 3 (rrLockedSym 232 rIn ws0 [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie) = some st3 := rfl
    have hb : rrMStep st3 = some st4 := rr_step_add1 (pcIdx := 235) rfl rIn (.u64 RR_CUR_DOM_ADDR 1#64 :: ws0) .A msg tag 1#64 exA exB swCnt epc a0v a7v epc 0#64 0#64 SATP_DOMA mie
    have hc : rrMStep st4 = some st5 := rfl
    have hTail := rr_disp_switch_tail .A (rIn.set t1 (swCnt + 1#64)) (.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64) :: .u64 RR_CUR_DOM_ADDR 1#64 :: ws0)
      msg tag exA exB (swCnt + 1#64) epc a0v a7v mie
    exact rrMRun_add ha (rrMRun_step hb (rrMRun_step hc hTail))
  | B =>
    let rIn := ((((r0.set s0 0x80001000#64).set s1 1#64).set s2 0#64).set t1 0x80001000#64).set t2 0#64
    let ws0 : List MemWrite := [.u64 RR_EXITED_B_ADDR 1#64]
    let st3 := rrLockedSym 235 (rIn.set t1 swCnt) (.u64 RR_CUR_DOM_ADDR 0#64 :: ws0) [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let st4 := rrLockedSym 236 (rIn.set t1 (swCnt + 1#64)) (.u64 RR_CUR_DOM_ADDR 0#64 :: ws0) [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2)
      (some msg) (some tag) (some 0#64) (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    let st5 := rrLockedSym 237 (rIn.set t1 (swCnt + 1#64)) (.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64) :: .u64 RR_CUR_DOM_ADDR 0#64 :: ws0) [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some exA) (some exB) (some (swCnt + 1#64))
      (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have ha : rrMRun 3 (rrLockedSym 232 rIn ws0 [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie) = some st3 := rfl
    have hb : rrMStep st3 = some st4 := rr_step_add1 (pcIdx := 235) rfl rIn (.u64 RR_CUR_DOM_ADDR 0#64 :: ws0) .B msg tag 0#64 exA exB swCnt epc a0v a7v epc 0#64 0#64 SATP_DOMB mie
    have hc : rrMStep st4 = some st5 := rfl
    have hTail := rr_disp_switch_tail .B (rIn.set t1 (swCnt + 1#64)) (.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64) :: .u64 RR_CUR_DOM_ADDR 0#64 :: ws0)
      msg tag exA exB (swCnt + 1#64) epc a0v a7v mie
    exact rrMRun_add ha (rrMRun_step hb (rrMRun_step hc hTail))

private theorem rr_disp_exit_switch (d : Dom) (msg tag exOwn swCnt epc a0v mtval mie : BitVec 64) :
    let exA := if d = .A then exOwn else 0#64
    let exB := if d = .A then 0#64 else exOwn
    let nD : Nat := match d with | .A => 36 | .B => 37
    ∃ rEnd, rrMRun nD (rrDispatchSym d msg tag exA exB swCnt epc a0v SYS_EXIT CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 253 rEnd
        [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR (domCode d.other),
         .u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d.other))
        (some (if d = .A then 1#64 else 0#64)) (some (if d = .A then 0#64 else 1#64)) (some (swCnt + 1#64))
        (some epc) (some a0v) (some SYS_EXIT) epc 0#64 0#64 0#64 d.other.satp mie) ∧
      rEnd.get? t6 = some (ctxBase d.other) := by
  have hEx0 : SYS_EXIT + rrSext12 (-5#12) = 0#64 := by decide
  cases d with
  | A =>
    have h9 := rr_disp_ecall_prefix .A msg tag exOwn 0#64 swCnt epc a0v SYS_EXIT mtval mie
    rw [hEx0] at h9
    let r12 := (((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v).set s5 1#64)
    have h3 : rrMRun 3 (rrLockedSym 154
      ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some exOwn) (some 0#64) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) =
      some (rrLockedSym 222 r12 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some exOwn) (some 0#64) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
    have hBody := rr_disp_park_body .A r12 msg tag exOwn 0#64 swCnt epc a0v SYS_EXIT CAUSE_ECALL_U mtval mie
    have hCont := rr_disp_park_switch_cont .A r12 msg tag 1#64 0#64 swCnt epc a0v SYS_EXIT mie
    exact ⟨_, rrMRun_add_eq (by decide) h9 (rrMRun_add h3 (rrMRun_add hBody hCont)), rfl⟩
  | B =>
    have h9 := rr_disp_ecall_prefix .B msg tag 0#64 exOwn swCnt epc a0v SYS_EXIT mtval mie
    rw [hEx0] at h9
    let r12 := (((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v).set s5 1#64)
    have h3 : rrMRun 3 (rrLockedSym 154
      ((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some 0#64) (some exOwn) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) =
      some (rrLockedSym 222 r12 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some 0#64) (some exOwn) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
    have hBody := rr_disp_park_body .B r12 msg tag 0#64 exOwn swCnt epc a0v SYS_EXIT CAUSE_ECALL_U mtval mie
    have hCont := rr_disp_park_switch_cont .B r12 msg tag 0#64 1#64 swCnt epc a0v SYS_EXIT mie
    exact ⟨_, rrMRun_add_eq (by decide) h9 (rrMRun_add h3 (rrMRun_add hBody hCont)), rfl⟩

private theorem rr_disp_exit_halt (d : Dom) (msg tag exOwn exOth swCnt epc a0v mtval mie : BitVec 64)
    (hOth : exOth ≠ 0#64) :
    let exA := if d = .A then exOwn else exOth
    let exB := if d = .A then exOth else exOwn
    ∃ rEnd, rrMRun 33 (rrDispatchSym d msg tag exA exB swCnt epc a0v SYS_EXIT CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 305 rEnd
        [.u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] textOk d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some (if d = .A then 1#64 else exOth)) (some (if d = .A then exOth else 1#64)) (some swCnt)
        (some epc) (some a0v) (some SYS_EXIT) epc 0#64 0#64 0#64 d.satp 0#64 true) := by
  have hNe : (exOth != 0#64) = true := bne_iff_ne.mpr hOth
  have hEx0 : SYS_EXIT + rrSext12 (-5#12) = 0#64 := by decide
  cases d with
  | A =>
    have h9 := rr_disp_ecall_prefix .A msg tag exOwn exOth swCnt epc a0v SYS_EXIT mtval mie
    rw [hEx0] at h9
    let r12 := (((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v).set s5 1#64)
    have h3 : rrMRun 3 (rrLockedSym 154
      ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some exOwn) (some exOth) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) =
      some (rrLockedSym 222 r12 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64) (some exOwn) (some exOth) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
    have hBody := rr_disp_park_body .A r12 msg tag exOwn exOth swCnt epc a0v SYS_EXIT CAUSE_ECALL_U mtval mie
    let r22 := (((((r12.set s0 0x80001000#64).set s1 0#64).set s2 1#64).set t1 0x80001008#64).set t2 exOth)
    let st22 := rrLockedSym 232 r22 [.u64 RR_EXITED_A_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some 1#64) (some exOth) (some swCnt) (some epc) (some a0v) (some SYS_EXIT) epc 0#64 0#64 0#64 SATP_DOMA mie
    have h23 : rrMStep st22 = some (rrLockedSym 295 (r22.set s5 1#64) [.u64 RR_EXITED_A_ADDR 1#64] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some 1#64) (some exOth) (some swCnt) (some epc) (some a0v) (some SYS_EXIT) epc 0#64 0#64 0#64 SATP_DOMA mie) := by
      rw [rrMStep_bne rfl (show rrRomInstr 232 = some (.base (.bne t2 x0 252#13)) from rfl) rfl rfl, hNe]
      simp only [↓reduceIte]; dsimp only [st22, rrLockedSym]
      rw [rrJumpTo_eq (idx := 295) (tgt := rrPcOf 232 + rrSext13 252#13) (by decide) (by decide), regs32_set_s5_idem _ _ rfl]
    have hHalt := rr_disp_halt_tail true .A r22 [.u64 RR_EXITED_A_ADDR 1#64] msg tag 1#64 exOth swCnt epc a0v SYS_EXIT mie
    exact ⟨_, rrMRun_add_eq (by decide) h9 (rrMRun_add h3 (rrMRun_add hBody (rrMRun_step h23 hHalt)))⟩
  | B =>
    have h9 := rr_disp_ecall_prefix .B msg tag exOth exOwn swCnt epc a0v SYS_EXIT mtval mie
    rw [hEx0] at h9
    let r12 := (((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v).set s5 1#64)
    have h3 : rrMRun 3 (rrLockedSym 154
      ((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 0#64).set s2 SYS_EXIT).set s3 a0v)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some exOth) (some exOwn) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) =
      some (rrLockedSym 222 r12 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64) (some exOth) (some exOwn) (some swCnt)
      (some epc) (some a0v) (some SYS_EXIT) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
    have hBody := rr_disp_park_body .B r12 msg tag exOth exOwn swCnt epc a0v SYS_EXIT CAUSE_ECALL_U mtval mie
    let r22 := (((((r12.set s0 0x80001000#64).set s1 1#64).set s2 0#64).set t1 0x80001000#64).set t2 exOth)
    let st22 := rrLockedSym 232 r22 [.u64 RR_EXITED_B_ADDR 1#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exOth) (some 1#64) (some swCnt) (some epc) (some a0v) (some SYS_EXIT) epc 0#64 0#64 0#64 SATP_DOMB mie
    have h23 : rrMStep st22 = some (rrLockedSym 295 (r22.set s5 1#64) [.u64 RR_EXITED_B_ADDR 1#64] [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exOth) (some 1#64) (some swCnt) (some epc) (some a0v) (some SYS_EXIT) epc 0#64 0#64 0#64 SATP_DOMB mie) := by
      rw [rrMStep_bne rfl (show rrRomInstr 232 = some (.base (.bne t2 x0 252#13)) from rfl) rfl rfl, hNe]
      simp only [↓reduceIte]; dsimp only [st22, rrLockedSym]
      rw [rrJumpTo_eq (idx := 295) (tgt := rrPcOf 232 + rrSext13 252#13) (by decide) (by decide), regs32_set_s5_idem _ _ rfl]
    have hHalt := rr_disp_halt_tail true .B r22 [.u64 RR_EXITED_B_ADDR 1#64] msg tag exOth 1#64 swCnt epc a0v SYS_EXIT mie
    exact ⟨_, rrMRun_add_eq (by decide) h9 (rrMRun_add h3 (rrMRun_add hBody (rrMRun_step h23 hHalt)))⟩

private theorem rr_disp_fault_prefix (d : Dom) (msg tag exA exB swCnt epc a0v a7v mcause mtval mie : BitVec 64)
    (hNonNeg : BitVec.slt mcause 0#64 = false) (hNeEc : mcause ≠ CAUSE_ECALL_U) :
    rrMRun 7 (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v mcause mtval mie) =
      some (rrLockedSym 222 (((((Regs32.empty.set t6 (ctxBase d)).set s0 0x80001000#64).set s1 (domCode d)).set t0 (mcause + rrSext12 (-8#12))).set s5 0#64)
        [] [] d (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v)
        epc mcause mtval 0#64 d.satp mie) := by
  have hNe8 : (mcause + rrSext12 (-8#12) != 0#64) = true := by
    rw [show rrSext12 (-8#12) = -CAUSE_ECALL_U by decide]; exact rr_bv64_add_neg_ne hNeEc
  cases d with
  | A =>
    let st3 := rrLockedSym 148 ((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 mcause)
      [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 SATP_DOMA mie
    let st5 := { st3 with pcIdx := 150, regs := (((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (mcause + rrSext12 (-8#12)) }
    have h03 : rrMRun 3 (rrDispatchSym .A msg tag exA exB swCnt epc a0v a7v mcause mtval mie) = some st3 := rfl
    have h34 : rrMStep st3 = some { st3 with pcIdx := 149 } := by
      rw [rrMStep_blt rfl (show rrRomInstr 148 = some (.base (.blt t0 x0 232#13)) from rfl) rfl rfl, hNonNeg]; rfl
    have h45 : rrMStep { st3 with pcIdx := 149 } = some st5 := rfl
    have h56 : rrMStep st5 = some { st5 with pcIdx := 221 } := by
      rw [rrMStep_bne rfl (show rrRomInstr 150 = some (.base (.bne t0 x0 284#13)) from rfl) rfl rfl, hNe8]
      simp only [↓reduceIte]; dsimp only [st5, st3, rrLockedSym]
      exact rrJumpTo_eq (idx := 221) (tgt := rrPcOf 150 + rrSext13 284#13) (by decide) (by decide)
    have h67 : rrMStep { st5 with pcIdx := 221 } = some { st5 with pcIdx := 222, regs := st5.regs.set s5 0#64 } := rfl
    exact rrMRun_add h03 (rrMRun_step h34 (rrMRun_step h45 (rrMRun_step h56 (rrMRun_step h67 (rfl : rrMRun 0 _ = some _)))))
  | B =>
    let st3 := rrLockedSym 148 ((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 mcause)
      [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc mcause mtval 0#64 SATP_DOMB mie
    let st5 := { st3 with pcIdx := 150, regs := (((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 (mcause + rrSext12 (-8#12)) }
    have h03 : rrMRun 3 (rrDispatchSym .B msg tag exA exB swCnt epc a0v a7v mcause mtval mie) = some st3 := rfl
    have h34 : rrMStep st3 = some { st3 with pcIdx := 149 } := by
      rw [rrMStep_blt rfl (show rrRomInstr 148 = some (.base (.blt t0 x0 232#13)) from rfl) rfl rfl, hNonNeg]; rfl
    have h45 : rrMStep { st3 with pcIdx := 149 } = some st5 := rfl
    have h56 : rrMStep st5 = some { st5 with pcIdx := 221 } := by
      rw [rrMStep_bne rfl (show rrRomInstr 150 = some (.base (.bne t0 x0 284#13)) from rfl) rfl rfl, hNe8]
      simp only [↓reduceIte]; dsimp only [st5, st3, rrLockedSym]
      exact rrJumpTo_eq (idx := 221) (tgt := rrPcOf 150 + rrSext13 284#13) (by decide) (by decide)
    have h67 : rrMStep { st5 with pcIdx := 221 } = some { st5 with pcIdx := 222, regs := st5.regs.set s5 0#64 } := rfl
    exact rrMRun_add h03 (rrMRun_step h34 (rrMRun_step h45 (rrMRun_step h56 (rrMRun_step h67 (rfl : rrMRun 0 _ = some _)))))

private theorem rr_disp_fault_switch (d : Dom) (msg tag exOwn swCnt epc a0v a7v mcause mtval mie : BitVec 64)
    (hNonNeg : BitVec.slt mcause 0#64 = false) (hNeEc : mcause ≠ CAUSE_ECALL_U) :
    let exA := if d = .A then exOwn else 0#64
    let exB := if d = .A then 0#64 else exOwn
    let nD : Nat := match d with | .A => 31 | .B => 32
    ∃ rEnd, rrMRun nD (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v mcause mtval mie) =
      some (rrLockedSym 253 rEnd
        [.u64 RR_SWITCH_COUNT_ADDR (swCnt + 1#64), .u64 RR_CUR_DOM_ADDR (domCode d.other),
         .u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d.other))
        (some (if d = .A then 1#64 else 0#64)) (some (if d = .A then 0#64 else 1#64)) (some (swCnt + 1#64))
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.other.satp mie) ∧
      rEnd.get? t6 = some (ctxBase d.other) := by
  have h7 := rr_disp_fault_prefix d msg tag (if d = .A then exOwn else 0#64) (if d = .A then 0#64 else exOwn) swCnt epc a0v a7v mcause mtval mie hNonNeg hNeEc
  cases d with
  | A =>
    let r7Base := ((Regs32.empty.set t6 (ctxBase .A)).set t0 (mcause + rrSext12 (-8#12))).set s5 0#64
    have hBody := rr_disp_park_body .A r7Base msg tag exOwn 0#64 swCnt epc a0v a7v mcause mtval mie
    have hCont := rr_disp_park_switch_cont .A r7Base msg tag 1#64 0#64 swCnt epc a0v a7v mie
    exact ⟨_, rrMRun_add_eq (by decide) h7 (rrMRun_add hBody hCont), rfl⟩
  | B =>
    let r7Base := ((Regs32.empty.set t6 (ctxBase .B)).set t0 (mcause + rrSext12 (-8#12))).set s5 0#64
    have hBody := rr_disp_park_body .B r7Base msg tag 0#64 exOwn swCnt epc a0v a7v mcause mtval mie
    have hCont := rr_disp_park_switch_cont .B r7Base msg tag 0#64 1#64 swCnt epc a0v a7v mie
    exact ⟨_, rrMRun_add_eq (by decide) h7 (rrMRun_add hBody hCont), rfl⟩

private theorem rr_disp_fault_halt (d : Dom) (msg tag exOwn exOth swCnt epc a0v a7v mcause mtval mie : BitVec 64)
    (hNonNeg : BitVec.slt mcause 0#64 = false) (hNeEc : mcause ≠ CAUSE_ECALL_U) (hOth : exOth ≠ 0#64) :
    let exA := if d = .A then exOwn else exOth
    let exB := if d = .A then exOth else exOwn
    ∃ rEnd, rrMRun 21 (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v mcause mtval mie) =
      some (rrLockedSym 305 rEnd
        [.u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some (if d = .A then 1#64 else exOth)) (some (if d = .A then exOth else 1#64)) (some swCnt)
        (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 d.satp 0#64 true) := by
  have hNe : (exOth != 0#64) = true := bne_iff_ne.mpr hOth
  have h7 := rr_disp_fault_prefix d msg tag (if d = .A then exOwn else exOth) (if d = .A then exOth else exOwn) swCnt epc a0v a7v mcause mtval mie hNonNeg hNeEc
  cases d with
  | A =>
    let r7Base := ((Regs32.empty.set t6 (ctxBase .A)).set t0 (mcause + rrSext12 (-8#12))).set s5 0#64
    have hBody := rr_disp_park_body .A r7Base msg tag exOwn exOth swCnt epc a0v a7v mcause mtval mie
    let r17 := ((((r7Base.set s0 0x80001000#64).set s1 0#64).set s2 1#64).set t1 0x80001008#64).set t2 exOth
    let st17 := rrLockedSym 232 r17 [.u64 RR_EXITED_A_ADDR 1#64] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some 1#64) (some exOth) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie
    have h18 : rrMStep st17 = some (rrLockedSym 295 (r17.set s5 0#64) [.u64 RR_EXITED_A_ADDR 1#64] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some 1#64) (some exOth) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMA mie) := by
      rw [rrMStep_bne rfl (show rrRomInstr 232 = some (.base (.bne t2 x0 252#13)) from rfl) rfl rfl, hNe]
      simp only [↓reduceIte]; dsimp only [st17, rrLockedSym]
      rw [rrJumpTo_eq (idx := 295) (tgt := rrPcOf 232 + rrSext13 252#13) (by decide) (by decide), regs32_set_s5_idem _ _ rfl]
    have hHalt := rr_disp_halt_tail false .A r17 [.u64 RR_EXITED_A_ADDR 1#64] msg tag 1#64 exOth swCnt epc a0v a7v mie
    exact ⟨_, rrMRun_add_eq (by decide) h7 (rrMRun_add hBody (rrMRun_step h18 hHalt))⟩
  | B =>
    let r7Base := ((Regs32.empty.set t6 (ctxBase .B)).set t0 (mcause + rrSext12 (-8#12))).set s5 0#64
    have hBody := rr_disp_park_body .B r7Base msg tag exOth exOwn swCnt epc a0v a7v mcause mtval mie
    let r17 := ((((r7Base.set s0 0x80001000#64).set s1 1#64).set s2 0#64).set t1 0x80001000#64).set t2 exOth
    let st17 := rrLockedSym 232 r17 [.u64 RR_EXITED_B_ADDR 1#64] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exOth) (some 1#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie
    have h18 : rrMStep st17 = some (rrLockedSym 295 (r17.set s5 0#64) [.u64 RR_EXITED_B_ADDR 1#64] [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exOth) (some 1#64) (some swCnt) (some epc) (some a0v) (some a7v) epc 0#64 0#64 0#64 SATP_DOMB mie) := by
      rw [rrMStep_bne rfl (show rrRomInstr 232 = some (.base (.bne t2 x0 252#13)) from rfl) rfl rfl, hNe]
      simp only [↓reduceIte]; dsimp only [st17, rrLockedSym]
      rw [rrJumpTo_eq (idx := 295) (tgt := rrPcOf 232 + rrSext13 252#13) (by decide) (by decide), regs32_set_s5_idem _ _ rfl]
    have hHalt := rr_disp_halt_tail false .B r17 [.u64 RR_EXITED_B_ADDR 1#64] msg tag exOth 1#64 swCnt epc a0v a7v mie
    exact ⟨_, rrMRun_add_eq (by decide) h7 (rrMRun_add hBody (rrMRun_step h18 hHalt))⟩

private theorem rr_disp_eperm (d : Dom) (msg tag exA exB swCnt epc a0v a7v mtval mie : BitVec 64)
    (hNeExit : a7v ≠ SYS_EXIT) (hNeOwn : a7v ≠ if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC) :
    ∃ rEnd, rrMRun 18 (rrDispatchSym d msg tag exA exB swCnt epc a0v a7v CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 261 rEnd
        [.u64 (ctxBase d + 80#64) (-1#64), .u64 (ctxBase d) (epc + 4#64)] [] d
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some (domCode d))
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some a7v)
        epc CAUSE_ECALL_U mtval 0#64 d.satp mie) ∧
      rEnd.get? t6 = some (ctxBase d) := by
  have hNe5 : (a7v + rrSext12 (-5#12) == 0#64) = false := by
    rw [show rrSext12 (-5#12) = -SYS_EXIT by decide]
    exact beq_false_of_ne fun e => hNeExit (rr_bv64_add_neg_eq.mp e)
  have hNeS : (a7v + rrSext12 (-3#12) != domCode d) = true := by
    rw [bne_iff_ne]; intro e; apply hNeOwn
    have h1 := congrArg (· + 3#64) e
    rw [show rrSext12 (-3#12) = -3#64 by decide, BitVec.add_assoc, show (-3#64 : BitVec 64) + 3#64 = 0#64 by decide, BitVec.add_zero] at h1
    cases d <;> (dsimp only [domCode] at h1 ⊢; exact h1)
  have h9 := rr_disp_ecall_prefix d msg tag exA exB swCnt epc a0v a7v mtval mie
  cases d with
  | A =>
    let r9 := (((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (a7v + rrSext12 (-5#12))).set s2 a7v).set s3 a0v
    let st9 := rrLockedSym 154 r9 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    let st14 := rrLockedSym 159 (r9.set t1 (a7v + rrSext12 (-3#12))) [.u64 (ctxBase .A) (epc + 4#64)] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    let rEnd := (r9.set t1 (a7v + rrSext12 (-3#12))).set t0 (-1#64)
    have h10 : rrMStep st9 = some { st9 with pcIdx := 155 } := by
      rw [rrMStep_beq rfl (show rrRomInstr 154 = some (.base (.beq t0 x0 260#13)) from rfl) rfl rfl, hNe5]; rfl
    have h14 := rr_disp_ecall_bump .A ((((Regs32.empty.set s0 0x80001000#64).set s1 0#64).set t0 (a7v + rrSext12 (-5#12))).set s3 a0v) msg tag exA exB swCnt epc a0v a7v mtval mie
    have h15 : rrMStep st14 = some { st14 with pcIdx := 203 } := by
      dsimp only [domCode] at hNeS
      rw [rrMStep_bne rfl (show rrRomInstr 159 = some (.base (.bne t1 s1 176#13)) from rfl) rfl rfl, hNeS]
      simp only [↓reduceIte]; dsimp only [st14, rrLockedSym]
      exact rrJumpTo_eq (idx := 203) (tgt := rrPcOf 159 + rrSext13 176#13) (by decide) (by decide)
    have h16 : rrMStep { st14 with pcIdx := 203 } = some { st14 with pcIdx := 204, regs := rEnd } := by
      unfold rrMStep rrMStepActive st14 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 203 = some (.base (.addi t0 x0 (-1#12))) from rfl]; dsimp only [rrEvalAlu]
      rw [show (r9.set t1 (a7v + rrSext12 (-3#12))).get? x0 = some 0#64 from rfl]; dsimp only
      rw [show (0#64 : BitVec 64) + rrSext12 (-1#12) = -1#64 by decide]
    let st17 := rrLockedSym 205 rEnd [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (epc + 4#64)] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
    have h17 : rrMStep { st14 with pcIdx := 204, regs := rEnd } = some st17 := rfl
    have h18 : rrMStep st17 = some { st17 with pcIdx := 261 } := by
      unfold rrMStep rrMStepActive st17 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 205 = some (.base (.jal x0 224#21)) from rfl]; dsimp only; rw [regs32_set_x0]
      exact rrJumpTo_eq (idx := 261) (tgt := rrPcOf 205 + rrSext21 224#21) (by decide) (by decide)
    exact ⟨rEnd, rrMRun_add_eq (by decide) h9 (rrMRun_step h10 (rrMRun_add h14 (rrMRun_step h15 (rrMRun_step h16 (rrMRun_step h17 (rrMRun_step h18 (rfl : rrMRun 0 _ = some _))))))), rfl⟩
  | B =>
    let r9 := (((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 (a7v + rrSext12 (-5#12))).set s2 a7v).set s3 a0v
    let st9 := rrLockedSym 154 r9 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    let st14 := rrLockedSym 159 (r9.set t1 (a7v + rrSext12 (-3#12))) [.u64 (ctxBase .B) (epc + 4#64)] [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    let rEnd := (r9.set t1 (a7v + rrSext12 (-3#12))).set t0 (-1#64)
    have h10 : rrMStep st9 = some { st9 with pcIdx := 155 } := by
      rw [rrMStep_beq rfl (show rrRomInstr 154 = some (.base (.beq t0 x0 260#13)) from rfl) rfl rfl, hNe5]; rfl
    have h14 := rr_disp_ecall_bump .B ((((Regs32.empty.set s0 0x80001000#64).set s1 1#64).set t0 (a7v + rrSext12 (-5#12))).set s3 a0v) msg tag exA exB swCnt epc a0v a7v mtval mie
    have h15 : rrMStep st14 = some { st14 with pcIdx := 203 } := by
      dsimp only [domCode] at hNeS
      rw [rrMStep_bne rfl (show rrRomInstr 159 = some (.base (.bne t1 s1 176#13)) from rfl) rfl rfl, hNeS]
      simp only [↓reduceIte]; dsimp only [st14, rrLockedSym]
      exact rrJumpTo_eq (idx := 203) (tgt := rrPcOf 159 + rrSext13 176#13) (by decide) (by decide)
    have h16 : rrMStep { st14 with pcIdx := 203 } = some { st14 with pcIdx := 204, regs := rEnd } := by
      unfold rrMStep rrMStepActive st14 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 203 = some (.base (.addi t0 x0 (-1#12))) from rfl]; dsimp only [rrEvalAlu]
      rw [show (r9.set t1 (a7v + rrSext12 (-3#12))).get? x0 = some 0#64 from rfl]; dsimp only
      rw [show (0#64 : BitVec 64) + rrSext12 (-1#12) = -1#64 by decide]
    let st17 := rrLockedSym 205 rEnd [.u64 (ctxBase .B + 80#64) (-1#64), .u64 (ctxBase .B) (epc + 4#64)] [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some a7v) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
    have h17 : rrMStep { st14 with pcIdx := 204, regs := rEnd } = some st17 := rfl
    have h18 : rrMStep st17 = some { st17 with pcIdx := 261 } := by
      unfold rrMStep rrMStepActive st17 rrLockedSym; dsimp only [Bool.cond_false]
      rw [show rrRomInstr 205 = some (.base (.jal x0 224#21)) from rfl]; dsimp only; rw [regs32_set_x0]
      exact rrJumpTo_eq (idx := 261) (tgt := rrPcOf 205 + rrSext21 224#21) (by decide) (by decide)
    exact ⟨rEnd, rrMRun_add_eq (by decide) h9 (rrMRun_step h10 (rrMRun_add h14 (rrMRun_step h15 (rrMRun_step h16 (rrMRun_step h17 (rrMRun_step h18 (rfl : rrMRun 0 _ = some _))))))), rfl⟩

/-- Shared `send_mac` prefix (`145 -> 165`, 20 steps). -/
private theorem rr_disp_send_prefix20 (msg tag exA exB swCnt epc a0v mtval mie : BitVec 64) :
    let r20 := (((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (-1#64)).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 tag
    rrMRun 20 (rrDispatchSym .A msg tag exA exB swCnt epc a0v SYS_IPC_SEND_MAC CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 165 r20 [.u64 (ctxBase .A) (epc + 4#64)] [] .A
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC)
        epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := by
  have h9 := rr_disp_ecall_prefix .A msg tag exA exB swCnt epc a0v SYS_IPC_SEND_MAC mtval mie
  rw [show SYS_IPC_SEND_MAC + rrSext12 (-5#12) = -2#64 by decide] at h9
  let r9 := (((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (-2#64)).set s2 SYS_IPC_SEND_MAC).set s3 a0v
  have h10 : rrMStep (rrLockedSym 154 r9 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) =
    some (rrLockedSym 155 r9 [] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some epc) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
  have h14 := rr_disp_ecall_bump .A ((((Regs32.empty.set s0 0x80001000#64).set s1 0#64).set t0 (-2#64)).set s3 a0v) msg tag exA exB swCnt epc a0v SYS_IPC_SEND_MAC mtval mie
  rw [show SYS_IPC_SEND_MAC + rrSext12 (-3#12) = 0#64 by decide] at h14
  let st14 := rrLockedSym 159 (r9.set t1 0#64) [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
  let st18 := rrLockedSym 163 (((r9.set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2) [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
  have h4 : rrMRun 4 st14 = some st18 := rfl
  have h2 : rrMRun 2 st18 = some (rrLockedSym 165
    ((((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (-1#64)).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 tag)
    [.u64 (ctxBase .A) (epc + 4#64)] [] .A (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
  exact rrMRun_add_eq (by decide) h9 (rrMRun_step h10 (rrMRun_add h14 (rrMRun_add h4 h2)))

private theorem rr_disp_send_already (msg tag exA exB swCnt epc a0v mtval mie : BitVec 64)
    (hSent : tag ≠ SENTINEL_TAG) :
    ∃ rEnd, rrMRun 24 (rrDispatchSym .A msg tag exA exB swCnt epc a0v SYS_IPC_SEND_MAC CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 261 rEnd
        [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (epc + 4#64)] [] .A
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some SYS_IPC_SEND_MAC)
        epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) ∧
      rEnd.get? t6 = some (ctxBase .A) := by
  have hNeS : (tag != -1#64) = true := bne_iff_ne.mpr hSent
  have h20 := rr_disp_send_prefix20 msg tag exA exB swCnt epc a0v mtval mie
  let r20 := (((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (-1#64)).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 tag
  let st20 := rrLockedSym 165 r20 [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
  have h21 : rrMStep st20 = some { st20 with pcIdx := 203 } := by
    rw [rrMStep_bne rfl (show rrRomInstr 165 = some (.base (.bne t5 t0 152#13)) from rfl) rfl rfl, hNeS]
    simp only [↓reduceIte]; dsimp only [st20, rrLockedSym]
    exact rrJumpTo_eq (idx := 203) (tgt := rrPcOf 165 + rrSext13 152#13) (by decide) (by decide)
  have h3 : rrMRun 3 { st20 with pcIdx := 203 } = some (rrLockedSym 261 r20
    [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
  exact ⟨r20, rrMRun_add_eq (by decide) h20 (rrMRun_step h21 h3), rfl⟩

private theorem rr_disp_send_prefix23 (msg exA exB swCnt epc a0v mtval mie : BitVec 64) :
    rrMRun 23 (rrDispatchSym .A msg SENTINEL_TAG exA exB swCnt epc a0v SYS_IPC_SEND_MAC CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 168
        ((((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 P61_BV).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 a0v)
        [.u64 (ctxBase .A) (epc + 4#64)] [] .A
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := by
  have h20 := rr_disp_send_prefix20 msg SENTINEL_TAG exA exB swCnt epc a0v mtval mie
  have hA0z : a0v + rrSext12 0#12 = a0v := by rw [rrSext12_eq]; simp
  let r20 := (((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 (-1#64)).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 SENTINEL_TAG
  have h3 : rrMRun 3 (rrLockedSym 165 r20 [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) =
    some (rrLockedSym 168
      ((((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 P61_BV).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 (a0v + rrSext12 0#12))
      [.u64 (ctxBase .A) (epc + 4#64)] [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
  rw [hA0z] at h3
  exact rrMRun_add_eq (by decide) h20 h3

private theorem rr_disp_send_ge (msg exA exB swCnt epc a0v mtval mie : BitVec 64)
    (hGe : BitVec.ult a0v P61_BV = false) :
    ∃ rEnd, rrMRun 28 (rrDispatchSym .A msg SENTINEL_TAG exA exB swCnt epc a0v SYS_IPC_SEND_MAC CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 261 rEnd
        [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (epc + 4#64)] [] .A
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some SYS_IPC_SEND_MAC)
        epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) ∧
      rEnd.get? t6 = some (ctxBase .A) := by
  have h23 := rr_disp_send_prefix23 msg exA exB swCnt epc a0v mtval mie
  let r23 := (((((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 P61_BV).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 a0v
  let st23 := rrLockedSym 168 r23 [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
  let rEnd := r23.set t0 (-1#64)
  have h24 : rrMStep st23 = some { st23 with pcIdx := 169 } := by
    rw [rrMStep_bltu rfl (show rrRomInstr 168 = some (.base (.bltu t5 t0 8#13)) from rfl) rfl rfl, hGe]; rfl
  have h4 : rrMRun 4 { st23 with pcIdx := 169 } = some (rrLockedSym 261 rEnd
    [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
  exact ⟨rEnd, rrMRun_add_eq (by decide) h23 (rrMRun_step h24 h4), rfl⟩

private theorem rr_disp_send_post (r : Regs32) (ws : List MemWrite)
    (msg exA exB swCnt epc a0v tTag y2 mtval mie : BitVec 64)
    (hs0 : r.get? s0 = some 0x80001000#64) (hs3 : r.get? s3 = some a0v)
    (ht1 : r.get? t1 = some tTag) (ht6 : r.get? t6 = some (ctxBase .A)) :
    rrMRun 15 (rrLockedSym 171 (r.set t2 y2) ws [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC)
      epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) =
    some (rrLockedSym 261 ((r.set t2 (((0x5F435049#64 >>> 8) >>> 8) >>> 8)).set t1 UART0_BASE)
      (.u64 (ctxBase .A + 80#64) 0#64 :: .u64 STAGE3_IPC_TAG_ADDR tTag :: .u64 STAGE3_IPC_MSG_ADDR a0v :: ws)
      textIpc .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some a0v) (some tTag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some 0#64) (some SYS_IPC_SEND_MAC)
      epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  simp only [Regs32.get?, s0, s3, t1, t6] at hs0 hs3 ht1 ht6
  subst hs0 hs3 ht1 ht6
  let r0 : Regs32 := ⟨r1, r2, r3, r4, r5, some tTag, r7, some 0x80001000#64, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, some a0v, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, some (ctxBase .A)⟩
  let wsOut := MemWrite.u64 (ctxBase .A + 80#64) 0#64 :: MemWrite.u64 STAGE3_IPC_TAG_ADDR tTag :: MemWrite.u64 STAGE3_IPC_MSG_ADDR a0v :: ws
  have h6 : rrMRun 6 (rrLockedSym 171 (r0.set t2 y2) ws [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC)
      epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) =
    some (rrLockedSym 194 (r0.set t2 0x5F435049#64) wsOut [] .A
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some a0v) (some tTag) (some 0#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some 0#64) (some SYS_IPC_SEND_MAC)
      epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) := rfl
  have hUart := rr_disp_uart4_tail r0 wsOut .A a0v tTag 0#64 exA exB swCnt (epc + 4#64) 0#64 SYS_IPC_SEND_MAC
    epc CAUSE_ECALL_U mtval SATP_DOMA mie 0x5F435049#64 0x49#8 0x50#8 0x43#8 0x5F#8 rfl rfl rfl rfl
  exact rrMRun_add_eq (by decide) h6 hUart

private theorem regs32_set_t2_t1_swap (r : Regs32) (a b : BitVec 64) :
    (r.set t2 a).set t1 b = (r.set t1 b).set t2 a := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩; rfl

private theorem regs32_set_ra_t345 (r : Regs32) (a b c d : BitVec 64) :
    (((r.set t3 b).set t4 c).set t5 d).set ra a = (((r.set ra a).set t3 b).set t4 c).set t5 d := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩; rfl

private theorem rr_disp_send_ok (msg exA exB swCnt epc a0v mtval mie : BitVec 64)
    (hLt : BitVec.ult a0v P61_BV = true) :
    ∃ nD rEnd, (nD = 55 ∨ nD = 56) ∧
      rrMRun nD (rrDispatchSym .A msg SENTINEL_TAG exA exB swCnt epc a0v SYS_IPC_SEND_MAC CAUSE_ECALL_U mtval mie) =
        some (rrLockedSym 261 rEnd
          [.u64 (ctxBase .A + 80#64) 0#64, .u64 STAGE3_IPC_TAG_ADDR (tagOf a0v),
           .u64 STAGE3_IPC_MSG_ADDR a0v, .u64 (ctxBase .A) (epc + 4#64)] textIpc .A
          (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some a0v) (some (tagOf a0v)) (some 0#64)
          (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some 0#64) (some SYS_IPC_SEND_MAC)
          epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie) ∧
      rEnd.get? t6 = some (ctxBase .A) := by
  have h23 := rr_disp_send_prefix23 msg exA exB swCnt epc a0v mtval mie
  let rBase := ((((((Regs32.empty.set t6 (ctxBase .A)).set s0 0x80001000#64).set s1 0#64).set t0 P61_BV).set s2 SYS_IPC_SEND_MAC).set s3 a0v).set t1 0#64
  let st23 := rrLockedSym 168 (((rBase.set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 a0v) [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
  let st25 := rrLockedSym 306 ((((rBase.set ra (rrPcOf 171)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 a0v) [.u64 (ctxBase .A) (epc + 4#64)] [] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMA mie
  have h24 : rrMStep st23 = some { st23 with pcIdx := 170 } := by
    rw [rrMStep_bltu rfl (show rrRomInstr 168 = some (.base (.bltu t5 t0 8#13)) from rfl) rfl rfl, hLt]
    simp only [↓reduceIte]; dsimp only [st23, rrLockedSym]
    exact rrJumpTo_eq (idx := 170) (tgt := rrPcOf 168 + rrSext13 8#13) (by decide) (by decide)
  have h25 : rrMStep { st23 with pcIdx := 170 } = some st25 := by
    unfold rrMStep rrMStepActive st23 st25 rrLockedSym; dsimp only [Bool.cond_false]
    rw [show rrRomInstr 170 = some (.base (.jal ra 544#21)) from rfl]; dsimp only
    rw [show rrPcOf 170 + 4#64 = rrPcOf 171 by decide, regs32_set_ra_t345]
    exact rrJumpTo_eq (idx := 306) (tgt := rrPcOf 170 + rrSext21 544#21) (by decide) (by decide)
  have hPre := rrMRun_add h23 (rrMRun_step h24 (rrMRun_step h25 (rfl : rrMRun 0 _ = some _)))
  obtain ⟨nw, y2, y5, hNw, hMac⟩ := rr_wc_mac61_runs (retIdx := 171) (by decide) rBase
    [.u64 (ctxBase .A) (epc + 4#64)] .A
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some SENTINEL_TAG) (some 0#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0v) (some SYS_IPC_SEND_MAC)
    epc CAUSE_ECALL_U mtval SATP_DOMA mie STAGE3_WC_K1 STAGE3_WC_K2 a0v
  have hTagEq : rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 a0v = tagOf a0v := rfl
  rw [hTagEq, regs32_set_t2_t1_swap] at hMac
  let rMac := (((((rBase.set ra (rrPcOf 171)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 y5).set t0 P61_BV).set t1 (tagOf a0v)
  have hPost := rr_disp_send_post rMac [.u64 (ctxBase .A) (epc + 4#64)] msg exA exB swCnt epc a0v (tagOf a0v) y2 mtval mie rfl rfl rfl rfl
  exact ⟨25 + nw + 15, _, by rcases hNw with rfl | rfl <;> simp,
    rrMRun_add_eq (by omega) (rrMRun_add hPre hMac) hPost, rfl⟩

private theorem rr_disp_verify_prefix23 (msg tag exA exB swCnt epc mask mtval mie : BitVec 64) :
    rrMRun 23 (rrDispatchSym .B msg tag exA exB swCnt epc mask SYS_IPC_VERIFY_MAC CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 182
        (((((((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 P61_BV).set s2 SYS_IPC_VERIFY_MAC).set s3 mask).set t1 1#64).set s4 tag).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 (msg ^^^ mask))
        [.u64 (ctxBase .B) (epc + 4#64)] [] .B
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := by
  have h9 := rr_disp_ecall_prefix .B msg tag exA exB swCnt epc mask SYS_IPC_VERIFY_MAC mtval mie
  rw [show SYS_IPC_VERIFY_MAC + rrSext12 (-5#12) = -1#64 by decide] at h9
  let r9 := (((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 (-1#64)).set s2 SYS_IPC_VERIFY_MAC).set s3 mask
  have h10 : rrMStep (rrLockedSym 154 r9 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some epc) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) =
    some (rrLockedSym 155 r9 [] [] .B (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some epc) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
  have h14 := rr_disp_ecall_bump .B ((((Regs32.empty.set s0 0x80001000#64).set s1 1#64).set t0 (-1#64)).set s3 mask) msg tag exA exB swCnt epc mask SYS_IPC_VERIFY_MAC mtval mie
  rw [show SYS_IPC_VERIFY_MAC + rrSext12 (-3#12) = 1#64 by decide] at h14
  let st14 := rrLockedSym 159 (r9.set t1 1#64) [.u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
  let st18 := rrLockedSym 177 (((r9.set t1 1#64).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2) [.u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
  have h4 : rrMRun 4 st14 = some st18 := rfl
  have h5b : rrMRun 5 st18 = some (rrLockedSym 182
    (((((((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 P61_BV).set s2 SYS_IPC_VERIFY_MAC).set s3 mask).set t1 1#64).set s4 tag).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 (msg ^^^ mask))
    [.u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
  exact rrMRun_add_eq (by decide) h9 (rrMRun_step h10 (rrMRun_add h14 (rrMRun_add h4 h5b)))

private theorem rr_disp_verify_ge (msg tag exA exB swCnt epc mask mtval mie : BitVec 64)
    (hGe : BitVec.ult (msg ^^^ mask) P61_BV = false) :
    ∃ rEnd, rrMRun 28 (rrDispatchSym .B msg tag exA exB swCnt epc mask SYS_IPC_VERIFY_MAC CAUSE_ECALL_U mtval mie) =
      some (rrLockedSym 261 rEnd
        [.u64 (ctxBase .B + 80#64) (-1#64), .u64 (ctxBase .B) (epc + 4#64)] [] .B
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some SYS_IPC_VERIFY_MAC)
        epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) ∧
      rEnd.get? t6 = some (ctxBase .B) := by
  have h23 := rr_disp_verify_prefix23 msg tag exA exB swCnt epc mask mtval mie
  let r23 := ((((((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 P61_BV).set s2 SYS_IPC_VERIFY_MAC).set s3 mask).set t1 1#64).set s4 tag).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 (msg ^^^ mask)
  let st23 := rrLockedSym 182 r23 [.u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
  let rEnd := r23.set t0 (-1#64)
  have h24 : rrMStep st23 = some { st23 with pcIdx := 183 } := by
    rw [rrMStep_bltu rfl (show rrRomInstr 182 = some (.base (.bltu t5 t0 8#13)) from rfl) rfl rfl, hGe]; rfl
  have h4 : rrMRun 4 { st23 with pcIdx := 183 } = some (rrLockedSym 261 rEnd
    [.u64 (ctxBase .B + 80#64) (-1#64), .u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some (-1#64)) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
  exact ⟨rEnd, rrMRun_add_eq (by decide) h23 (rrMRun_step h24 h4), rfl⟩

private theorem rr_disp_verify_post (r : Regs32) (ws : List MemWrite)
    (msg tag exA exB swCnt epc mask tTag y2 mtval mie : BitVec 64)
    (hs4 : r.get? s4 = some tag) (ht1 : r.get? t1 = some tTag) (ht6 : r.get? t6 = some (ctxBase .B)) :
    let ok := tTag == tag
    let a0' : BitVec 64 := if ok then 1#64 else 0#64
    let txt := if ok then textMac else textRej
    ∃ nP rEnd, (nP = 15 ∨ nP = 13) ∧
      rrMRun nP (rrLockedSym 185 (r.set t2 y2) ws [] .B
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC)
        epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) =
      some (rrLockedSym 261 rEnd (.u64 (ctxBase .B + 80#64) a0' :: ws) txt .B
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
        (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0') (some SYS_IPC_VERIFY_MAC)
        epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) ∧
      rEnd.get? t6 = some (ctxBase .B) := by
  rcases r with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩
  simp only [Regs32.get?, s4, t1, t6] at hs4 ht1 ht6
  subst hs4 ht1 ht6
  let r0 : Regs32 := ⟨r1, r2, r3, r4, r5, some tTag, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, some tag, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, some (ctxBase .B)⟩
  let st0 := rrLockedSym 185 (r0.set t2 y2) ws [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC)
    epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
  dsimp only
  cases hEq : (tTag == tag) with
  | true =>
    simp only [↓reduceIte]
    have hNeB : (tTag != tag) = false := by rw [eq_of_beq hEq]; simp
    have h185 : rrMStep st0 = some { st0 with pcIdx := 186 } := by
      rw [rrMStep_bne rfl (show rrRomInstr 185 = some (.base (.bne t1 s4 24#13)) from rfl) rfl rfl, hNeB]; rfl
    let r1' := r0.set t0 1#64
    let ws1 := MemWrite.u64 (ctxBase .B + 80#64) 1#64 :: ws
    have h5 : rrMRun 5 { st0 with pcIdx := 186 } = some (rrLockedSym 194 (r1'.set t2 0x5F43414D#64) ws1 [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some 1#64) (some SYS_IPC_VERIFY_MAC)
      epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
    have hUart := rr_disp_uart4_tail r1' ws1 .B msg tag 1#64 exA exB swCnt (epc + 4#64) 1#64 SYS_IPC_VERIFY_MAC
      epc CAUSE_ECALL_U mtval SATP_DOMB mie 0x5F43414D#64 0x4D#8 0x41#8 0x43#8 0x5F#8 rfl rfl rfl rfl
    exact ⟨15, _, .inl rfl, rrMRun_add_eq (by decide) (rrMRun_step h185 h5) hUart, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hNeB : (tTag != tag) = true := by
      rw [bne_iff_ne]; intro e; rw [e, beq_self_eq_true] at hEq; cases hEq
    have h185 : rrMStep st0 = some { st0 with pcIdx := 191 } := by
      rw [rrMStep_bne rfl (show rrRomInstr 185 = some (.base (.bne t1 s4 24#13)) from rfl) rfl rfl, hNeB]
      simp only [↓reduceIte]; dsimp only [st0, rrLockedSym]
      exact rrJumpTo_eq (idx := 191) (tgt := rrPcOf 185 + rrSext13 24#13) (by decide) (by decide)
    let ws0 := MemWrite.u64 (ctxBase .B + 80#64) 0#64 :: ws
    have h3 : rrMRun 3 { st0 with pcIdx := 191 } = some (rrLockedSym 194 (r0.set t2 0x5F4A4552#64) ws0 [] .B
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
      (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some 0#64) (some SYS_IPC_VERIFY_MAC)
      epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) := rfl
    have hUart := rr_disp_uart4_tail r0 ws0 .B msg tag 1#64 exA exB swCnt (epc + 4#64) 0#64 SYS_IPC_VERIFY_MAC
      epc CAUSE_ECALL_U mtval SATP_DOMB mie 0x5F4A4552#64 0x52#8 0x45#8 0x4A#8 0x5F#8 rfl rfl rfl rfl
    exact ⟨13, _, .inr rfl, rrMRun_add_eq (by decide) (rrMRun_step h185 h3) hUart, rfl⟩

private theorem rr_disp_verify_lt (msg tag exA exB swCnt epc mask mtval mie : BitVec 64)
    (hLt : BitVec.ult (msg ^^^ mask) P61_BV = true) :
    let ok := tagOf (msg ^^^ mask) == tag
    let a0' : BitVec 64 := if ok then 1#64 else 0#64
    let txt := if ok then textMac else textRej
    ∃ nD rEnd, 53 ≤ nD ∧ nD ≤ 56 ∧
      rrMRun nD (rrDispatchSym .B msg tag exA exB swCnt epc mask SYS_IPC_VERIFY_MAC CAUSE_ECALL_U mtval mie) =
        some (rrLockedSym 261 rEnd
          [.u64 (ctxBase .B + 80#64) a0', .u64 (ctxBase .B) (epc + 4#64)] txt .B
          (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
          (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some a0') (some SYS_IPC_VERIFY_MAC)
          epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie) ∧
      rEnd.get? t6 = some (ctxBase .B) := by
  have h23 := rr_disp_verify_prefix23 msg tag exA exB swCnt epc mask mtval mie
  let rBase := (((((((Regs32.empty.set t6 (ctxBase .B)).set s0 0x80001000#64).set s1 1#64).set t0 P61_BV).set s2 SYS_IPC_VERIFY_MAC).set s3 mask).set t1 1#64).set s4 tag
  let st23 := rrLockedSym 182 (((rBase.set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 (msg ^^^ mask)) [.u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
  let st25 := rrLockedSym 306 ((((rBase.set ra (rrPcOf 185)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 (msg ^^^ mask)) [.u64 (ctxBase .B) (epc + 4#64)] [] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC) epc CAUSE_ECALL_U mtval 0#64 SATP_DOMB mie
  have h24 : rrMStep st23 = some { st23 with pcIdx := 184 } := by
    rw [rrMStep_bltu rfl (show rrRomInstr 182 = some (.base (.bltu t5 t0 8#13)) from rfl) rfl rfl, hLt]
    simp only [↓reduceIte]; dsimp only [st23, rrLockedSym]
    exact rrJumpTo_eq (idx := 184) (tgt := rrPcOf 182 + rrSext13 8#13) (by decide) (by decide)
  have h25 : rrMStep { st23 with pcIdx := 184 } = some st25 := by
    unfold rrMStep rrMStepActive st23 st25 rrLockedSym; dsimp only [Bool.cond_false]
    rw [show rrRomInstr 184 = some (.base (.jal ra 488#21)) from rfl]; dsimp only
    rw [show rrPcOf 184 + 4#64 = rrPcOf 185 by decide, regs32_set_ra_t345]
    exact rrJumpTo_eq (idx := 306) (tgt := rrPcOf 184 + rrSext21 488#21) (by decide) (by decide)
  have hPre := rrMRun_add h23 (rrMRun_step h24 (rrMRun_step h25 (rfl : rrMRun 0 _ = some _)))
  obtain ⟨nw, y2, y5, hNw, hMac⟩ := rr_wc_mac61_runs (retIdx := 185) (by decide) rBase
    [.u64 (ctxBase .B) (epc + 4#64)] .B
    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some tag) (some 1#64)
    (some exA) (some exB) (some swCnt) (some (epc + 4#64)) (some mask) (some SYS_IPC_VERIFY_MAC)
    epc CAUSE_ECALL_U mtval SATP_DOMB mie STAGE3_WC_K1 STAGE3_WC_K2 (msg ^^^ mask)
  have hTagEq : rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (msg ^^^ mask) = tagOf (msg ^^^ mask) := rfl
  rw [hTagEq, regs32_set_t2_t1_swap] at hMac
  let rMac := (((((rBase.set ra (rrPcOf 185)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 y5).set t0 P61_BV).set t1 (tagOf (msg ^^^ mask))
  obtain ⟨nP, rEnd, hNp, hPost, hT6⟩ := rr_disp_verify_post rMac [.u64 (ctxBase .B) (epc + 4#64)]
    msg tag exA exB swCnt epc mask (tagOf (msg ^^^ mask)) y2 mtval mie rfl rfl rfl
  exact ⟨25 + nw + nP, rEnd, by rcases hNw with rfl | rfl <;> rcases hNp with rfl | rfl <;> omega,
    by rcases hNw with rfl | rfl <;> rcases hNp with rfl | rfl <;> omega,
    rrMRun_add_eq (by omega) (rrMRun_add hPre hMac) hPost, hT6⟩

end DispatchProofs

/-! ### Helper for `ctxPc`/`ctxReg` after `applyWrites` on returning ecalls -/

private theorem rr_ret_ctx_ecall_refuse (mem : BitVec 64 → BitVec 8) (d : Dom) (epc : BitVec 64)
    (regs : BitVec 5 → BitVec 64) (h0 : regs 0#5 = 0#64) (vA0 : BitVec 64) :
    let m' := applyWrites (writeCtx mem d epc regs) [.u64 (ctxBase d + 80#64) vA0, .u64 (ctxBase d) (epc + 4#64)]
    ctxPc m' d = epc + 4#64 ∧ ctxReg m' d a0 = vA0 ∧
    (∀ r, r ≠ a0 → ctxReg m' d r = regs r) ∧
    (∀ a, inCtx d a = false → m' a = mem a) := by
  dsimp only [applyWrites]
  have hAl0 : (ctxBase d).toNat % 8 = 0 := by cases d <;> decide
  have hAl80 : (ctxBase d + 80#64).toNat % 8 = 0 := by cases d <;> decide
  have hNe080 : ctxBase d ≠ ctxBase d + 80#64 := by cases d <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ctxPc; rw [PhysProofOS.Isolation.readU64_off hAl0 hAl80 hNe080, PhysProofOS.Isolation.readU64_on]
  · unfold ctxReg; simp only [show (a0 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, show (a0.zeroExtend 64 <<< 3) = 80#64 by decide]
    exact PhysProofOS.Isolation.readU64_on _ _ _
  · intro r hr
    by_cases hr0 : r = 0#5
    · subst hr0; exact h0.symm
    have hNe0 : (r == 0#5) = false := beq_false_of_ne hr0
    unfold ctxReg; rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hAlR : (ctxBase d + (r.zeroExtend 64 <<< 3)).toNat % 8 = 0 := by
      have := r.isLt; cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega)
    have hNeR80 : ctxBase d + (r.zeroExtend 64 <<< 3) ≠ ctxBase d + 80#64 := fun e => hr (by
      have hNat := congrArg BitVec.toNat e
      have := r.isLt; cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hNat; apply BitVec.eq_of_toNat_eq; exact (by omega : r.toNat = 10)))
    have hNeR0 : ctxBase d + (r.zeroExtend 64 <<< 3) ≠ ctxBase d := fun e => hr0 (by
      have hNat := congrArg BitVec.toNat e
      have := r.isLt; cases d <;> (simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hNat; apply BitVec.eq_of_toNat_eq; exact (by omega : r.toNat = 0)))
    rw [PhysProofOS.Isolation.readU64_off hAlR hAl80 hNeR80, PhysProofOS.Isolation.readU64_off hAlR hAl0 hNeR0]
    have h := ctxReg_writeCtx mem d epc regs h0 r
    unfold ctxReg at h; rw [hNe0] at h; simpa using h
  · intro a ha
    have hOut : a.toNat < (ctxBase d).toNat ∨ (ctxBase d).toNat + 256 ≤ a.toNat := by
      have h := (inCtx_iff d a).mpr
      cases d with
      | A =>
        dsimp only [ctxBase, RR_CTX_A_BASE] at h ⊢
        have hna : ¬ (0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200) := fun x => by have := h x; rw [ha] at this; cases this
        simp only [BitVec.toNat_ofNat]; omega
      | B =>
        dsimp only [ctxBase, RR_CTX_B_BASE] at h ⊢
        have hna : ¬ (0x80001200 ≤ a.toNat ∧ a.toNat < 0x80001300) := fun x => by have := h x; rw [ha] at this; cases this
        simp only [BitVec.toNat_ofNat]; omega
    rw [writeU64_disj' (by cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat] at hOut ⊢ <;> omega) (by cases d <;> decide),
        writeU64_disj' (by cases d <;> simp only [ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_ofNat] at hOut ⊢ <;> omega) (by cases d <;> decide)]
    exact writeCtx_outside mem d epc regs ha

private theorem rr_ret_ctx_send_ok (mem : BitVec 64 → BitVec 8) (epc a0v : BitVec 64)
    (regs : BitVec 5 → BitVec 64) (h0 : regs 0#5 = 0#64) :
    let m' := applyWrites (writeCtx mem .A epc regs)
      [.u64 (ctxBase .A + 80#64) 0#64, .u64 STAGE3_IPC_TAG_ADDR (tagOf a0v),
       .u64 STAGE3_IPC_MSG_ADDR a0v, .u64 (ctxBase .A) (epc + 4#64)]
    ctxPc m' .A = epc + 4#64 ∧ ctxReg m' .A a0 = 0#64 ∧
    (∀ r, r ≠ a0 → ctxReg m' .A r = regs r) ∧
    readU64 m' STAGE3_IPC_MSG_ADDR = a0v ∧ readU64 m' STAGE3_IPC_TAG_ADDR = tagOf a0v ∧
    (∀ a, inMailbox a = false → inCtx .A a = false → m' a = mem a) := by
  dsimp only [applyWrites]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ctxPc
    rw [PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide),
        PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide),
        PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide),
        PhysProofOS.Isolation.readU64_on]
  · unfold ctxReg; simp only [show (a0 == 0#5) = false from rfl, Bool.false_eq_true, ↓reduceIte, show (a0.zeroExtend 64 <<< 3) = 80#64 by decide]
    exact PhysProofOS.Isolation.readU64_on _ _ _
  · intro r hr
    by_cases hr0 : r = 0#5
    · subst hr0; exact h0.symm
    have hNe0 : (r == 0#5) = false := beq_false_of_ne hr0
    unfold ctxReg; rw [hNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hAlR : (ctxBase .A + (r.zeroExtend 64 <<< 3)).toNat % 8 = 0 := by
      have := r.isLt; simp only [ctxBase, RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    have hNeR : ∀ x : BitVec 64, x.toNat < 0x80001100 → ctxBase .A + (r.zeroExtend 64 <<< 3) ≠ x := fun x hx e => by
      have hNat := congrArg BitVec.toNat e; have := r.isLt
      simp only [ctxBase, RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hNat; omega
    have hNeR80 : ctxBase .A + (r.zeroExtend 64 <<< 3) ≠ ctxBase .A + 80#64 := fun e => hr (by
      have hNat := congrArg BitVec.toNat e; have := r.isLt
      simp only [ctxBase, RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hNat
      apply BitVec.eq_of_toNat_eq; exact (by omega : r.toNat = 10))
    have hNeR0 : ctxBase .A + (r.zeroExtend 64 <<< 3) ≠ ctxBase .A := fun e => hr0 (by
      have hNat := congrArg BitVec.toNat e; have := r.isLt
      simp only [ctxBase, RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hNat
      apply BitVec.eq_of_toNat_eq; exact (by omega : r.toNat = 0))
    rw [PhysProofOS.Isolation.readU64_off hAlR (by decide) hNeR80,
        PhysProofOS.Isolation.readU64_off hAlR (by decide) (hNeR _ (by decide)),
        PhysProofOS.Isolation.readU64_off hAlR (by decide) (hNeR _ (by decide)),
        PhysProofOS.Isolation.readU64_off hAlR (by decide) hNeR0]
    have h := ctxReg_writeCtx mem .A epc regs h0 r
    unfold ctxReg at h; rw [hNe0] at h; simpa using h
  · rw [PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide),
        PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide),
        PhysProofOS.Isolation.readU64_on]
  · rw [PhysProofOS.Isolation.readU64_off (by decide) (by decide) (by decide),
        PhysProofOS.Isolation.readU64_on]
  · intro a hMb hCtx
    have hOutMb : a.toNat < 0x80001040 ∨ 0x80001050 ≤ a.toNat := by
      unfold inMailbox at hMb; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hMb; omega
    have hOutCtx : a.toNat < 0x80001100 ∨ 0x80001200 ≤ a.toNat := by
      have h := (inCtx_iff .A a).mpr
      have hna : ¬ (0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200) := fun x => by have := h x; rw [hCtx] at this; cases this
      omega
    rw [writeU64_disj' (by simp only [ctxBase, RR_CTX_A_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide),
        writeU64_disj' (by unfold STAGE3_IPC_TAG_ADDR; simp only [BitVec.toNat_ofNat]; omega) (by decide),
        writeU64_disj' (by unfold STAGE3_IPC_MSG_ADDR; simp only [BitVec.toNat_ofNat]; omega) (by decide),
        writeU64_disj' (by simp only [ctxBase, RR_CTX_A_BASE, BitVec.toNat_ofNat]; omega) (by decide)]
    exact writeCtx_outside mem .A epc regs hCtx

private theorem rr_ctxOther_unchanged (mem : BitVec 64 → BitVec 8) (d : Dom) (epc : BitVec 64)
    (regs : BitVec 5 → BitVec 64) (ws : List MemWrite)
    (hWs : ∀ a, inCtx d.other a = true → applyWrites (writeCtx mem d epc regs) ws a = mem a) :
    ctxPc (applyWrites (writeCtx mem d epc regs) ws) d.other = ctxPc mem d.other ∧
    ∀ r, ctxReg (applyWrites (writeCtx mem d epc regs) ws) d.other r = ctxReg mem d.other r := by
  have hRd : ∀ off : BitVec 64, off.toNat ≤ 248 →
      readU64 (applyWrites (writeCtx mem d epc regs) ws) (ctxBase d.other + off) = readU64 mem (ctxBase d.other + off) := fun off hoff => by
    have hIn : ∀ j, j < 8 → inCtx d.other (ctxBase d.other + off + BitVec.ofNat 64 j) = true := fun j hj => by
      rw [inCtx_iff]; cases d <;> (simp only [Dom.other, ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have h0 := hWs _ (by have := hIn 0 (by decide); rwa [BitVec.add_zero] at this)
    unfold readU64
    rw [h0, hWs _ (hIn 1 (by decide)), hWs _ (hIn 2 (by decide)), hWs _ (hIn 3 (by decide)),
        hWs _ (hIn 4 (by decide)), hWs _ (hIn 5 (by decide)), hWs _ (hIn 6 (by decide)), hWs _ (hIn 7 (by decide))]
  refine ⟨by have := hRd 0#64 (by decide); rwa [BitVec.add_zero] at this, fun r => ?_⟩
  unfold ctxReg; split
  · rfl
  · exact hRd (r.zeroExtend 64 <<< 3) (by have := r.isLt; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]; omega)

private theorem rr_inCtx_other_not_runWritable (d : Dom) {a : BitVec 64} (h : inCtx d.other a = true) :
    inRRRunWritable d a = false := by
  rw [inCtx_iff] at h
  unfold inRRRunWritable inMailbox inSchedMeta inCtx
  cases d <;> (simp only [Dom.other, ctxBase, RR_CTX_A_BASE, RR_CTX_B_BASE, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢; omega)

set_option maxHeartbeats 800000 in
/-- **Unified Round-Robin Trap Handler Theorem (`rr_handler_runs`):**
    Covers EVERY reachable trap in Domain `d ∈ {A, B}` (`CAUSE_MTI` or any `mcause ∈ userCauses`),
    producing an exact `RROutcome d m n smps kind` with `0 < n ≤ 132`. -/
theorem rr_handler_runs (d : Dom) {m : ClintState} (smps : Nat → Sample)
    (hb : MModeBase m) (hpc : m.irq.base.pc = RR_TRAP_HANDLER_PC)
    (hsatp : m.irq.base.satp = d.satp) (hms : m.irq.base.mstatus = 0x0000000A00000000#64)
    (hmtvec : m.irq.base.mtvec = RR_TRAP_HANDLER_PC) (hmsc : m.irq.base.aux.mscratch = 0#64)
    (hK1 : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (hK2 : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (hCur : readU64 m.irq.base.mem RR_CUR_DOM_ADDR = domCode d)
    (hCause : m.irq.base.mcause = CAUSE_MTI ∨ m.irq.base.mcause ∈ userCauses) :
    ∃ n kind, RROutcome d m n smps kind ∧
      (m.irq.base.mcause = CAUSE_MTI →
        if readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) = 0#64
        then kind = .switchOther false
        else kind = .retSame true []) ∧
      (m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 = SYS_EXIT →
        if readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) = 0#64
        then kind = .switchOther true
        else kind = .haltBoth true) ∧
      (m.irq.base.mcause ∈ userCauses → m.irq.base.mcause ≠ CAUSE_ECALL_U →
        if readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) = 0#64
        then kind = .switchOther true
        else kind = .haltBoth false) ∧
      (d = .A → m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 = SYS_IPC_SEND_MAC →
        if readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG ∧ BitVec.ult (m.irq.base.regs a0) P61_BV = true
        then kind = .retSame false textIpc ∧
             (runClint n smps m).irq.base.regs a0 = 0#64 ∧
             readU64 (runClint n smps m).irq.base.mem STAGE3_IPC_MSG_ADDR = m.irq.base.regs a0 ∧
             readU64 (runClint n smps m).irq.base.mem STAGE3_IPC_TAG_ADDR = tagOf (m.irq.base.regs a0)
        else kind = .retSame false [] ∧
             (runClint n smps m).irq.base.regs a0 = -1#64 ∧
             (∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a)) ∧
      (d = .B → m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 = SYS_IPC_VERIFY_MAC →
        let cand := readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0
        if BitVec.ult cand P61_BV = false
        then kind = .retSame false [] ∧ (runClint n smps m).irq.base.regs a0 = -1#64
        else let ok := tagOf cand == readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR
             kind = .retSame false (if ok then textMac else textRej) ∧
             (runClint n smps m).irq.base.regs a0 = (if ok then 1#64 else 0#64)) ∧
      (m.irq.base.mcause = CAUSE_ECALL_U → m.irq.base.regs a7 ≠ SYS_EXIT →
        m.irq.base.regs a7 ≠ (if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC) →
        kind = .retSame false [] ∧ (runClint n smps m).irq.base.regs a0 = -1#64 ∧
        (∀ a, inMailbox a = true → (runClint n smps m).irq.base.mem a = m.irq.base.mem a)) := by
  have hMtiNeEc : CAUSE_MTI ≠ CAUSE_ECALL_U := by decide
  have hExOtherEq : readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) =
      if d = .A then readU64 m.irq.base.mem RR_EXITED_B_ADDR else readU64 m.irq.base.mem RR_EXITED_A_ADDR := by
    cases d <;> rfl
  rcases hCause with hMti | hUc
  · -- Case 1: CAUSE_MTI
    by_cases hEx0 : readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) = 0#64
    · -- MTI switch to d.other
      let nD : Nat := match d with | .A => 26 | .B => 27
      obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_mti_switch d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
        (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
        (readU64 m.irq.base.mem (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR))
        (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
        m.irq.base.mtval m.irq.mie
      have hDisp' : rrMRun nD (rrDispatchSym d
          (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
          (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
          (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
          m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
        some (rrLockedSym 253 rEnd
          [.u64 RR_SWITCH_COUNT_ADDR (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64), .u64 RR_CUR_DOM_ADDR (domCode d.other)] [] d
          (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
          (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d.other))
          (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
          (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64))
          (some m.irq.base.mepc) (some (m.irq.base.regs a0)) (some (m.irq.base.regs a7))
          m.irq.base.mepc 0#64 0#64 0#64 d.other.satp m.irq.mie) := by
        rw [hMti]; cases d <;> (simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide] at hEx0 hDisp ⊢; rw [hEx0]; exact hDisp)
      obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMc, hMv, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
        rr_compose_rearm d d.other hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hCtxO := rr_ctxOther_unchanged m.irq.base.mem d m.irq.base.mepc m.irq.base.regs _ fun a ha => by
        have h := hOut _ (Nat.le_refl _) a (rr_inCtx_other_not_runWritable d ha)
        rwa [← hMem]
      refine ⟨nSave d + nD + 42, .switchOther false,
        ⟨by cases d <;> (dsimp only [nD]; decide), by cases d <;> (dsimp only [nD]; decide), hMode, hOut, hRom, hPmp, hMtvec, hMsc,
         by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
         ⟨hPriv, hHalt, hSatp, hMs, hMem, by rw [hPc, hCtxO.1], fun r => (hRegs r).trans (hCtxO.2 r), hMc, hMv, hUart, hMie, hCmp⟩⟩,
        fun _ => by simp only [hEx0, ↓reduceIte], fun h => absurd (hMti.symm.trans h) hMtiNeEc,
        fun hu => absurd (hMti ▸ hu) (by decide), fun _ h => absurd (hMti.symm.trans h) hMtiNeEc,
        fun _ h => absurd (hMti.symm.trans h) hMtiNeEc, fun h => absurd (hMti.symm.trans h) hMtiNeEc⟩
    · -- MTI stay in d (other already exited)
      obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_mti_stay d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
        (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
        (readU64 m.irq.base.mem (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR))
        (readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR))
        (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
        m.irq.base.mtval m.irq.mie hEx0
      have hDisp' : rrMRun 12 (rrDispatchSym d
          (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
          (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
          (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
          m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
        some (rrLockedSym 253 rEnd [] [] d
          (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
          (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d))
          (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
          (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR))
          (some m.irq.base.mepc) (some (m.irq.base.regs a0)) (some (m.irq.base.regs a7))
          m.irq.base.mepc 0#64 0#64 0#64 d.satp m.irq.mie) := by
        rw [hMti]; cases d <;> exact hDisp
      obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMc, hMv, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
        rr_compose_rearm d d hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
      dsimp only [rrLockedSym, applyWrites] at hMem hPc hRegs
      refine ⟨nSave d + 12 + 42, .retSame true [],
        ⟨by cases d <;> decide, by cases d <;> decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
         by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
         ⟨hPriv, hHalt, hSatp, hMs, by simpa using hUart, hMie, hCmp,
          fun _ => ⟨hMem, by rw [hPc, ctxPc_writeCtx], fun r => (hRegs r).trans (ctxReg_writeCtx _ _ _ _ hb.x0 r), hMc, hMv⟩,
          fun h => by cases h⟩⟩,
        fun _ => by simp only [hEx0, ↓reduceIte], fun h => absurd (hMti.symm.trans h) hMtiNeEc,
        fun hu => absurd (hMti ▸ hu) (by decide), fun _ h => absurd (hMti.symm.trans h) hMtiNeEc,
        fun _ h => absurd (hMti.symm.trans h) hMtiNeEc, fun h => absurd (hMti.symm.trans h) hMtiNeEc⟩
  · -- Case 2: mcause ∈ userCauses
    have hNeMti : m.irq.base.mcause ≠ CAUSE_MTI := fun e => absurd (e ▸ hUc) (by decide)
    by_cases hEc : m.irq.base.mcause = CAUSE_ECALL_U
    · by_cases hExit : m.irq.base.regs a7 = SYS_EXIT
      · -- SYS_EXIT
        by_cases hEx0 : readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) = 0#64
        · -- Exit & switch to d.other
          let nD : Nat := match d with | .A => 36 | .B => 37
          obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_exit_switch d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
            (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
            (readU64 m.irq.base.mem (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR))
            (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie
          have hDisp' : rrMRun nD (rrDispatchSym d
              (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
              (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
              (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
              m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
            some (rrLockedSym 253 rEnd
              [.u64 RR_SWITCH_COUNT_ADDR (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64),
               .u64 RR_CUR_DOM_ADDR (domCode d.other),
               .u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
              (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
              (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d.other))
              (some (if d = .A then 1#64 else 0#64)) (some (if d = .A then 0#64 else 1#64))
              (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64))
              (some m.irq.base.mepc) (some (m.irq.base.regs a0)) (some SYS_EXIT)
              m.irq.base.mepc 0#64 0#64 0#64 d.other.satp m.irq.mie) := by
            rw [hEc, hExit]; cases d <;> (simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide] at hEx0 hDisp ⊢; rw [hEx0]; exact hDisp)
          obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMc, hMv, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
            rr_compose_rearm d d.other hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
          have hCtxO := rr_ctxOther_unchanged m.irq.base.mem d m.irq.base.mepc m.irq.base.regs _ fun a ha => by
            have h := hOut _ (Nat.le_refl _) a (rr_inCtx_other_not_runWritable d ha)
            rwa [← hMem]
          refine ⟨nSave d + nD + 42, .switchOther true,
            ⟨by cases d <;> (dsimp only [nD]; decide), by cases d <;> (dsimp only [nD]; decide), hMode, hOut, hRom, hPmp, hMtvec, hMsc,
             by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
             ⟨hPriv, hHalt, hSatp, hMs, hMem, by rw [hPc, hCtxO.1], fun r => (hRegs r).trans (hCtxO.2 r), hMc, hMv, hUart, hMie, hCmp⟩⟩,
            fun h => absurd h hNeMti, fun _ _ => by simp only [hEx0, ↓reduceIte], fun _ h => absurd hEc h,
            fun _ _ h => absurd (hExit.symm.trans h) (by decide),
            fun _ _ h => absurd (hExit.symm.trans h) (by decide), fun _ h => absurd hExit h⟩
        · -- Exit & haltBoth (prints "OK\n")
          obtain ⟨rEnd, hDisp⟩ := rr_disp_exit_halt d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
            (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
            (readU64 m.irq.base.mem (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR))
            (readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR))
            (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie hEx0
          have hDisp' : rrMRun 33 (rrDispatchSym d
              (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
              (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
              (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
              m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
            some (rrLockedSym 305 rEnd
              [.u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] textOk d
              (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
              (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d))
              (some (if d = .A then 1#64 else readU64 m.irq.base.mem RR_EXITED_A_ADDR))
              (some (if d = .A then readU64 m.irq.base.mem RR_EXITED_B_ADDR else 1#64))
              (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR))
              (some m.irq.base.mepc) (some (m.irq.base.regs a0)) (some SYS_EXIT)
              m.irq.base.mepc 0#64 0#64 0#64 d.satp 0#64 true) := by
            rw [hEc, hExit]; cases d <;> exact hDisp
          obtain ⟨hPriv, hHalt, hTrap, hSatp, hMtvec, hMsc, hX0, hMem, hRom, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
            rr_compose_halt d hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl rfl rfl rfl rfl rfl
          refine ⟨nSave d + 33, .haltBoth true,
            ⟨by cases d <;> decide, by cases d <;> decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc, hX0, hTrap, hSoft, hMsip, hOff,
             ⟨hPriv, hHalt, hSatp, hMem, hUart, hMie, hCmp⟩⟩,
            fun h => absurd h hNeMti, fun _ _ => by simp only [hEx0, ↓reduceIte], fun _ h => absurd hEc h,
            fun _ _ h => absurd (hExit.symm.trans h) (by decide),
            fun _ _ h => absurd (hExit.symm.trans h) (by decide), fun _ h => absurd hExit h⟩
      · by_cases hOwn : m.irq.base.regs a7 = if d = .A then SYS_IPC_SEND_MAC else SYS_IPC_VERIFY_MAC
        · cases d with
          | A =>
            by_cases hSent : readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR = SENTINEL_TAG
            · cases hUlt : BitVec.ult (m.irq.base.regs a0) P61_BV with
              | true =>
                obtain ⟨nD, rEnd, hNd, hDisp, hT6⟩ := rr_disp_send_ok (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
                  (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                  (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie hUlt
                have hDisp' : rrMRun nD (rrDispatchSym .A
                    (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                    (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                    (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
                    m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
                  some (rrLockedSym 261 rEnd
                    [.u64 (ctxBase .A + 80#64) 0#64, .u64 STAGE3_IPC_TAG_ADDR (tagOf (m.irq.base.regs a0)),
                     .u64 STAGE3_IPC_MSG_ADDR (m.irq.base.regs a0), .u64 (ctxBase .A) (m.irq.base.mepc + 4#64)] textIpc .A
                    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (m.irq.base.regs a0)) (some (tagOf (m.irq.base.regs a0))) (some 0#64)
                    (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
                    (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)) (some (m.irq.base.mepc + 4#64)) (some 0#64) (some SYS_IPC_SEND_MAC)
                    m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval 0#64 SATP_DOMA m.irq.mie) := by rw [hEc, hOwn, hSent]; exact hDisp
                obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
                  rr_compose_ret .A hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl
                dsimp only [rrLockedSym] at hMem hPc hRegs
                obtain ⟨hCPc, hCA0, hCR, hMsg', hTag', hOutMb⟩ := rr_ret_ctx_send_ok m.irq.base.mem m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.regs hb.x0
                refine ⟨nSave .A + nD + 34, .retSame false textIpc,
                  ⟨by rcases hNd with rfl | rfl <;> decide, by rcases hNd with rfl | rfl <;> decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
                   by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
                   ⟨hPriv, hHalt, hSatp, hMs, hUart, hMie, hCmp, (fun h => by cases h),
                    fun _ => ⟨by rw [hPc, hCPc], fun r hr => (hRegs r).trans (hCR r hr),
                      fun a h1 h2 => by rw [hMem]; exact hOutMb a h1 h2, (fun h => by cases h)⟩⟩⟩,
                  fun h => absurd h hNeMti, fun _ h => absurd h hExit, fun _ h => absurd hEc h,
                  fun _ _ _ => by simp only [hSent, and_self, ↓reduceIte]; exact ⟨trivial, (hRegs a0).trans hCA0, by rw [hMem]; exact hMsg', by rw [hMem]; exact hTag'⟩,
                  (fun h => by cases h), fun _ _ h => absurd hOwn h⟩
              | false =>
                obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_send_ge (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
                  (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                  (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie hUlt
                have hDisp' : rrMRun 28 (rrDispatchSym .A
                    (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                    (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                    (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
                    m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
                  some (rrLockedSym 261 rEnd
                    [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (m.irq.base.mepc + 4#64)] [] .A
                    (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)) (some SENTINEL_TAG) (some 0#64)
                    (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
                    (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)) (some (m.irq.base.mepc + 4#64)) (some (-1#64)) (some SYS_IPC_SEND_MAC)
                    m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval 0#64 SATP_DOMA m.irq.mie) := by rw [hEc, hOwn, hSent]; exact hDisp
                obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
                  rr_compose_ret .A hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl
                dsimp only [rrLockedSym] at hMem hPc hRegs
                obtain ⟨hCPc, hCA0, hCR, hOutCtx⟩ := rr_ret_ctx_ecall_refuse m.irq.base.mem .A m.irq.base.mepc m.irq.base.regs hb.x0 (-1#64)
                refine ⟨nSave .A + 28 + 34, .retSame false [],
                  ⟨by decide, by decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
                   by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
                   ⟨hPriv, hHalt, hSatp, hMs, hUart, hMie, hCmp, (fun h => by cases h),
                    fun _ => ⟨by rw [hPc, hCPc], fun r hr => (hRegs r).trans (hCR r hr),
                      fun a _ h2 => by rw [hMem]; exact hOutCtx a h2, (fun h => by cases h)⟩⟩⟩,
                  fun h => absurd h hNeMti, fun _ h => absurd h hExit, fun _ h => absurd hEc h,
                  fun _ _ _ => by simp only [Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨trivial, (hRegs a0).trans hCA0, fun a ha => by
                    rw [hMem]; exact hOutCtx a (by unfold inMailbox at ha; rw [← Bool.not_eq_true, inCtx_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega)⟩,
                  (fun h => by cases h), fun _ _ h => absurd hOwn h⟩
            · obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_send_already (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
                (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie hSent
              have hDisp' : rrMRun 24 (rrDispatchSym .A
                  (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                  (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                  (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
                  m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
                some (rrLockedSym 261 rEnd
                  [.u64 (ctxBase .A + 80#64) (-1#64), .u64 (ctxBase .A) (m.irq.base.mepc + 4#64)] [] .A
                  (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
                  (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some 0#64)
                  (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
                  (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)) (some (m.irq.base.mepc + 4#64)) (some (-1#64)) (some SYS_IPC_SEND_MAC)
                  m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval 0#64 SATP_DOMA m.irq.mie) := by rw [hEc, hOwn]; exact hDisp
              obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
                rr_compose_ret .A hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl
              dsimp only [rrLockedSym] at hMem hPc hRegs
              obtain ⟨hCPc, hCA0, hCR, hOutCtx⟩ := rr_ret_ctx_ecall_refuse m.irq.base.mem .A m.irq.base.mepc m.irq.base.regs hb.x0 (-1#64)
              refine ⟨nSave .A + 24 + 34, .retSame false [],
                ⟨by decide, by decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
                 by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
                 ⟨hPriv, hHalt, hSatp, hMs, hUart, hMie, hCmp, (fun h => by cases h),
                  fun _ => ⟨by rw [hPc, hCPc], fun r hr => (hRegs r).trans (hCR r hr),
                    fun a _ h2 => by rw [hMem]; exact hOutCtx a h2, (fun h => by cases h)⟩⟩⟩,
                fun h => absurd h hNeMti, fun _ h => absurd h hExit, fun _ h => absurd hEc h,
                fun _ _ _ => by simp only [hSent, false_and, ↓reduceIte]; exact ⟨trivial, (hRegs a0).trans hCA0, fun a ha => by
                  rw [hMem]; exact hOutCtx a (by unfold inMailbox at ha; rw [← Bool.not_eq_true, inCtx_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega)⟩,
                (fun h => by cases h), fun _ _ h => absurd hOwn h⟩
          | B =>
            cases hUlt : BitVec.ult (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0) P61_BV with
            | false =>
              obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_verify_ge (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
                (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie hUlt
              have hDisp' : rrMRun 28 (rrDispatchSym .B
                  (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                  (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                  (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
                  m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
                some (rrLockedSym 261 rEnd
                  [.u64 (ctxBase .B + 80#64) (-1#64), .u64 (ctxBase .B) (m.irq.base.mepc + 4#64)] [] .B
                  (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
                  (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some 1#64)
                  (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
                  (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)) (some (m.irq.base.mepc + 4#64)) (some (-1#64)) (some SYS_IPC_VERIFY_MAC)
                  m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval 0#64 SATP_DOMB m.irq.mie) := by rw [hEc, hOwn]; exact hDisp
              obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
                rr_compose_ret .B hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl
              dsimp only [rrLockedSym] at hMem hPc hRegs
              obtain ⟨hCPc, hCA0, hCR, hOutCtx⟩ := rr_ret_ctx_ecall_refuse m.irq.base.mem .B m.irq.base.mepc m.irq.base.regs hb.x0 (-1#64)
              refine ⟨nSave .B + 28 + 34, .retSame false [],
                ⟨by decide, by decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
                 by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
                 ⟨hPriv, hHalt, hSatp, hMs, hUart, hMie, hCmp, (fun h => by cases h),
                  fun _ => ⟨by rw [hPc, hCPc], fun r hr => (hRegs r).trans (hCR r hr),
                    fun a _ h2 => by rw [hMem]; exact hOutCtx a h2, fun _ a ha => by
                      rw [hMem]; exact hOutCtx a (by unfold inMailbox at ha; rw [← Bool.not_eq_true, inCtx_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega)⟩⟩⟩,
                fun h => absurd h hNeMti, fun _ h => absurd h hExit, fun _ h => absurd hEc h,
                (fun h => by cases h), fun _ _ _ => by simp only [hUlt, ↓reduceIte]; exact ⟨trivial, (hRegs a0).trans hCA0⟩,
                fun _ _ h => absurd hOwn h⟩
            | true =>
              obtain ⟨nD, rEnd, hLo, hHi, hDisp, hT6⟩ := rr_disp_verify_lt (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
                (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) m.irq.base.mtval m.irq.mie hUlt
              let ok := tagOf (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0) == readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR
              have hDisp' : rrMRun nD (rrDispatchSym .B
                  (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
                  (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
                  (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
                  m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
                some (rrLockedSym 261 rEnd
                  [.u64 (ctxBase .B + 80#64) (if ok then 1#64 else 0#64), .u64 (ctxBase .B) (m.irq.base.mepc + 4#64)]
                  (if ok then textMac else textRej) .B
                  (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
                  (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some 1#64)
                  (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
                  (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)) (some (m.irq.base.mepc + 4#64))
                  (some (if ok then 1#64 else 0#64)) (some SYS_IPC_VERIFY_MAC)
                  m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval 0#64 SATP_DOMB m.irq.mie) := by rw [hEc, hOwn]; exact hDisp
              obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
                rr_compose_ret .B hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl
              dsimp only [rrLockedSym] at hMem hPc hRegs
              obtain ⟨hCPc, hCA0, hCR, hOutCtx⟩ := rr_ret_ctx_ecall_refuse m.irq.base.mem .B m.irq.base.mepc m.irq.base.regs hb.x0 (if ok then 1#64 else 0#64)
              refine ⟨nSave .B + nD + 34, .retSame false (if ok then textMac else textRej),
                ⟨by unfold nSave; dsimp only; omega, by unfold nSave; dsimp only; omega, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
                 by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
                 ⟨hPriv, hHalt, hSatp, hMs, hUart, hMie, hCmp, (fun h => by cases h),
                  fun _ => ⟨by rw [hPc, hCPc], fun r hr => (hRegs r).trans (hCR r hr),
                    fun a _ h2 => by rw [hMem]; exact hOutCtx a h2, fun _ a ha => by
                      rw [hMem]; exact hOutCtx a (by unfold inMailbox at ha; rw [← Bool.not_eq_true, inCtx_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; omega)⟩⟩⟩,
                fun h => absurd h hNeMti, fun _ h => absurd h hExit, fun _ h => absurd hEc h,
                (fun h => by cases h), fun _ _ _ => by simp only [hUlt, Bool.true_eq_false, ↓reduceIte]; exact ⟨rfl, (hRegs a0).trans hCA0⟩,
                fun _ _ h => absurd hOwn h⟩
        · -- Unauthorized ecall (`ecall_refuse`)
          obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_eperm d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
            (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
            (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
            (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
            m.irq.base.mtval m.irq.mie hExit hOwn
          have hDisp' : rrMRun 18 (rrDispatchSym d
              (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
              (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
              (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
              m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
            some (rrLockedSym 261 rEnd
              [.u64 (ctxBase d + 80#64) (-1#64), .u64 (ctxBase d) (m.irq.base.mepc + 4#64)] [] d
              (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
              (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d))
              (some (readU64 m.irq.base.mem RR_EXITED_A_ADDR)) (some (readU64 m.irq.base.mem RR_EXITED_B_ADDR))
              (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR)) (some (m.irq.base.mepc + 4#64))
              (some (-1#64)) (some (m.irq.base.regs a7))
              m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval 0#64 d.satp m.irq.mie) := by rw [hEc]; exact hDisp
          obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
            rr_compose_ret d hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl
          dsimp only [rrLockedSym] at hMem hPc hRegs
          obtain ⟨hCPc, hCA0, hCR, hOutCtx⟩ := rr_ret_ctx_ecall_refuse m.irq.base.mem d m.irq.base.mepc m.irq.base.regs hb.x0 (-1#64)
          have hMbUnch : ∀ a, inMailbox a = true → (runClint (nSave d + 18 + 34) smps m).irq.base.mem a = m.irq.base.mem a := fun a ha => by
            rw [hMem]; exact hOutCtx a (by unfold inMailbox at ha; rw [← Bool.not_eq_true, inCtx_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at ha; cases d <;> omega)
          refine ⟨nSave d + 18 + 34, .retSame false [],
            ⟨by cases d <;> decide, by cases d <;> decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc,
             by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
             ⟨hPriv, hHalt, hSatp, hMs, hUart, hMie, hCmp, (fun h => by cases h),
              fun _ => ⟨by rw [hPc, hCPc], fun r hr => (hRegs r).trans (hCR r hr),
                fun a _ h2 => by rw [hMem]; exact hOutCtx a h2, fun _ => hMbUnch⟩⟩⟩,
            fun h => absurd h hNeMti, fun _ h => absurd h hExit, fun _ h => absurd hEc h,
            fun hA _ h => absurd (by subst hA; exact h) hOwn,
            fun hB _ h => absurd (by subst hB; exact h) hOwn,
            fun _ _ _ => ⟨rfl, (hRegs a0).trans hCA0, hMbUnch⟩⟩
    · -- User fault (non-ecall)
      have hNonNeg : BitVec.slt m.irq.base.mcause 0#64 = false := rr_userCauses_nonneg hUc
      by_cases hEx0 : readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR) = 0#64
      · -- Fault & switch to d.other
        let nD : Nat := match d with | .A => 31 | .B => 32
        obtain ⟨rEnd, hDisp, hT6⟩ := rr_disp_fault_switch d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
          (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
          (readU64 m.irq.base.mem (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR))
          (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
          m.irq.base.mcause m.irq.base.mtval m.irq.mie hNonNeg hEc
        have hDisp' : rrMRun nD (rrDispatchSym d
            (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
            (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
            (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
            m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
          some (rrLockedSym 253 rEnd
            [.u64 RR_SWITCH_COUNT_ADDR (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64),
             .u64 RR_CUR_DOM_ADDR (domCode d.other),
             .u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
            (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
            (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d.other))
            (some (if d = .A then 1#64 else 0#64)) (some (if d = .A then 0#64 else 1#64))
            (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR + 1#64))
            (some m.irq.base.mepc) (some (m.irq.base.regs a0)) (some (m.irq.base.regs a7))
            m.irq.base.mepc 0#64 0#64 0#64 d.other.satp m.irq.mie) := by
          cases d <;> (simp only [↓reduceIte, show (Dom.B = Dom.A) = False by decide] at hEx0 hDisp ⊢; rw [hEx0]; exact hDisp)
        obtain ⟨hPriv, hHalt, hTrap, hSatp, hMs, hMtvec, hMsc, hMc, hMv, hMem, hRom, hPc, hRegs, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
          rr_compose_rearm d d.other hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl hT6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hCtxO := rr_ctxOther_unchanged m.irq.base.mem d m.irq.base.mepc m.irq.base.regs _ fun a ha => by
          have h := hOut _ (Nat.le_refl _) a (rr_inCtx_other_not_runWritable d ha)
          rwa [← hMem]
        refine ⟨nSave d + nD + 42, .switchOther true,
          ⟨by cases d <;> (dsimp only [nD]; decide), by cases d <;> (dsimp only [nD]; decide), hMode, hOut, hRom, hPmp, hMtvec, hMsc,
           by rw [hRegs 0#5]; rfl, hTrap, hSoft, hMsip, hOff,
           ⟨hPriv, hHalt, hSatp, hMs, hMem, by rw [hPc, hCtxO.1], fun r => (hRegs r).trans (hCtxO.2 r), hMc, hMv, hUart, hMie, hCmp⟩⟩,
          fun h => absurd h hNeMti, fun h => absurd h hEc, fun _ _ => by simp only [hEx0, ↓reduceIte],
          fun _ h => absurd h hEc, fun _ h => absurd h hEc, fun h => absurd h hEc⟩
      · -- Fault & silent haltBoth
        obtain ⟨rEnd, hDisp⟩ := rr_disp_fault_halt d (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)
          (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
          (readU64 m.irq.base.mem (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR))
          (readU64 m.irq.base.mem (if d = .A then RR_EXITED_B_ADDR else RR_EXITED_A_ADDR))
          (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
          m.irq.base.mcause m.irq.base.mtval m.irq.mie hNonNeg hEc hEx0
        have hDisp' : rrMRun 21 (rrDispatchSym d
            (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
            (readU64 m.irq.base.mem RR_EXITED_A_ADDR) (readU64 m.irq.base.mem RR_EXITED_B_ADDR)
            (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR) m.irq.base.mepc (m.irq.base.regs a0) (m.irq.base.regs a7)
            m.irq.base.mcause m.irq.base.mtval m.irq.mie) =
          some (rrLockedSym 305 rEnd
            [.u64 (if d = .A then RR_EXITED_A_ADDR else RR_EXITED_B_ADDR) 1#64] [] d
            (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR))
            (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)) (some (domCode d))
            (some (if d = .A then 1#64 else readU64 m.irq.base.mem RR_EXITED_A_ADDR))
            (some (if d = .A then readU64 m.irq.base.mem RR_EXITED_B_ADDR else 1#64))
            (some (readU64 m.irq.base.mem RR_SWITCH_COUNT_ADDR))
            (some m.irq.base.mepc) (some (m.irq.base.regs a0)) (some (m.irq.base.regs a7))
            m.irq.base.mepc 0#64 0#64 0#64 d.satp 0#64 true) := by cases d <;> exact hDisp
        obtain ⟨hPriv, hHalt, hTrap, hSatp, hMtvec, hMsc, hX0, hMem, hRom, hUart, hPmp, hMie, hSoft, hMsip, hCmp, hOff, hMode, hOut⟩ :=
          rr_compose_halt d hb hpc hsatp hms hmtvec hmsc hK1 hK2 hCur smps hDisp' rfl rfl rfl rfl rfl rfl
        refine ⟨nSave d + 21, .haltBoth false,
          ⟨by cases d <;> decide, by cases d <;> decide, hMode, hOut, hRom, hPmp, hMtvec, hMsc, hX0, hTrap, hSoft, hMsip, hOff,
           ⟨hPriv, hHalt, hSatp, hMem, hUart, hMie, hCmp⟩⟩,
          fun h => absurd h hNeMti, fun h => absurd h hEc, fun _ _ => by simp only [hEx0, ↓reduceIte],
          fun _ h => absurd h hEc, fun _ h => absurd h hEc, fun h => absurd h hEc⟩

end PhysProofOS.RoundRobin
