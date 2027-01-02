import PhysProofISA.Stage3Clint
import PhysProofISA.Stage3Spec
import PhysProofOS.Stage3Sv39Ipc
import PhysProofOS.IsolationDefs
import PhysProofOS.IsolationMmu
import PhysProofOS.PreemptStrictRom

/-!
# PhysProofOS.FixedTurnRom — reset-clean, fixed-schedule, multi-switch Stage-3 kernel ROM

`bootStage3FixedTurnRom` implements fixed-schedule turn isolation on `Core64Clint` without touching
`RoundRobinRom.lean`, `Stage3Isa.lean`, or `pp_rv64im_clint_core.v`:

1. **Zero `ld mtime` (`0x0200_BFF8`):** every wake and turn-end alarm is computed purely from the
   PMP-protected Vault schedule slot `FT_NEXT_WAKE_ADDR = 0x8000_10A0`, initialized at boot to
   `FT_W0 = 32630` (`FT_C0 - FT_W_SUFFIX = 32768 - 138`) and stepped by `FT_S = 10240`.
2. **Exact arithmetic turn grid `T_k = 32768 + 10240 * k`:** reset-clean boot (`FT_BOOT_WFI_STEPS = 9524`,
   entering `wfi` at cycle `28573` with `4057` cycles to spare) and every turn-ending branch converge
   on the shared `arm_wfi_and_enter` block (`FT_ARM_WFI_IDX = 254`) followed by a branch-free
   `138`-cycle wake suffix (`FT_WAKE_IDX = 272`: `1` wake + `3` CLINT `sd mtimecmp` + `4` `ld mepc`
   + `3` `csrrw mepc` + `31 * 4` GPR `ld`s + `3` `mret`), placing every runnable turn `k` at exact
   cycle `FT_C0 + k * FT_S` with active window `[T_k, T_k + FT_Q)` (`FT_Q = 8192`).
3. **Idle-turn retention & silent double-exit halt:**
   - Returning syscalls (`SYS_IPC_SEND_MAC`, `SYS_IPC_VERIFY_MAC`, refused `ecall`) jump directly to
     `FT_RESTORE_IDX = 273` without touching `mtimecmp`, `FT_NEXT_WAKE`, or `wfi`.
   - `CAUSE_MTI` with `EXITED_{other} = 0` (`Branch A`) switches to `other` at `W_{k+1} -> T_{k+1}`.
   - `CAUSE_MTI` with `EXITED_{other} = 1` (`Branch B`) skips `other`'s idle turn via
     `FT_ARM_WFI_SKIP_IDX = 256` (`W_{k+1} -> W_{k+2} -> T_{k+2}`).
   - `SYS_EXIT` or user fault with `EXITED_{other} = 0` (`Branch C`) marks `EXITED_{cur} = 1`,
     switches to `other`, and sleeps until `W_{k+1} -> T_{k+1}`.
   - `SYS_EXIT` or user fault with `EXITED_{other} = 1` (`Branch D`) clears `mie := 0` and halts
     silently (`FT_HALT_IDX = 307`, zero UART bytes).
-/

namespace PhysProofOS.FixedTurn

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofISA.Stage3Spec
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.Isolation (Dom userCauses)
open PhysProofOS.PreemptStrict (P61_BV SENTINEL_TAG CAUSE_MTI CAUSE_LOAD_ACCESS_FAULT
  textIpc textMac textRej inPtPages inVaultFixed inMailbox cleanPtMem
  Regs32 MemWrite applyWrites)

/-! ### Fixed-Turn Schedule Constants, Vault Memory Map & ROM Image -/

def FT_C0 : Nat := 32768
def FT_Q : Nat := 8192
def FT_S : Nat := 10240
def FT_W_SUFFIX : Nat := 138
def FT_W0 : Nat := 32630

abbrev FT_QUANTUM : Nat := FT_Q
abbrev FT_TURN_LEN : Nat := FT_S
abbrev FT_WAKE_SUFFIX : Nat := FT_W_SUFFIX

def SYS_EXIT : BitVec 64 := 5#64

def FT_ROM_LEN : Nat := 326
def FT_TRAP_HANDLER_IDX : Nat := 106
def FT_TRAP_HANDLER_PC : BitVec 64 := 0x800001A8#64
def FT_ARM_WFI_IDX : Nat := 254
def FT_ARM_WFI_PC : BitVec 64 := 0x800003F8#64
def FT_ARM_WFI_SKIP_IDX : Nat := 256
def FT_ARM_WFI_SKIP_PC : BitVec 64 := 0x80000400#64
def FT_WAKE_IDX : Nat := 272
def FT_WAKE_PC : BitVec 64 := 0x80000440#64
def FT_RESTORE_IDX : Nat := 273
def FT_RESTORE_PC : BitVec 64 := 0x80000444#64
def FT_HALT_IDX : Nat := 307
def FT_HALT_PC : BitVec 64 := 0x800004CC#64
def FT_MAC_HELPER_IDX : Nat := 310
def FT_MAC_HELPER_PC : BitVec 64 := 0x800004D8#64
def FT_BOOT_WFI_STEPS : Nat := 9524

def FT_CUR_DOM_ADDR : BitVec 64 := 0x80001080#64
def FT_EXITED_A_ADDR : BitVec 64 := 0x80001088#64
def FT_EXITED_B_ADDR : BitVec 64 := 0x80001090#64
def FT_SWITCH_COUNT_ADDR : BitVec 64 := 0x80001098#64
def FT_NEXT_WAKE_ADDR : BitVec 64 := 0x800010A0#64
def FT_CTX_A_BASE : BitVec 64 := 0x80001100#64
def FT_CTX_B_BASE : BitVec 64 := 0x80001200#64

def ftCtxBase : Dom → BitVec 64
  | .A => FT_CTX_A_BASE
  | .B => FT_CTX_B_BASE

def ftExitedAddr : Dom → BitVec 64
  | .A => FT_EXITED_A_ADDR
  | .B => FT_EXITED_B_ADDR

def ftDomCode : Dom → BitVec 64
  | .A => 0#64
  | .B => 1#64

/-- Scheduled start cycle `T_k = FT_C0 + k * FT_S` of turn `k`. -/
def ftTurnStart (k : Nat) : Nat := FT_C0 + k * FT_S

/-- Scheduled active-window end alarm `E_k = T_k + FT_Q` of turn `k`. -/
def ftTurnEnd (k : Nat) : Nat := ftTurnStart k + FT_Q

/-- Scheduled `wfi` wake alarm `W_k = T_k - FT_W_SUFFIX` of turn `k`. -/
def ftTurnWake (k : Nat) : Nat := FT_W0 + k * FT_S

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

private def ftRomPart0 : List (BitVec 32) :=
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
  , encLui   t1 8#20
  , encAddi  t1 t1 (-138#12)
  , encSd    t0 t1 0x0A0#12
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
  , encAddi  t1 t1 0x0A4#12
  , encCsrrw x0 t1 CSR_MTVEC
  , encCsrrw x0 x0 CSR_MSCRATCH
  , encLui   t0 0x20000#20
  ]
private def ftRomPart1 : List (BitVec 32) :=
  [ encAddi  t0 t0 0x1FF#12
  , encCsrrw x0 t0 CSR_PMPADDR0
  , encAddi  t0 t0 0x400#12
  , encCsrrw x0 t0 CSR_PMPADDR1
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
  , encAddi  t6 t6 (-152#12)
  , encAddi  s0 t6 (-256#12)
  , encJal   x0 596#21
  , encCsrrw t6 t6 CSR_MSCRATCH
  , encCsrrs t6 x0 CSR_SATP
  , encAndi  t6 t6 1#12
  , encBne   t6 x0 16#13
  , encAuipc t6 1#20
  , encAddi  t6 t6 (-184#12)
  , encJal   x0 12#21
  , encAuipc t6 1#20
  , encAddi  t6 t6 0x03C#12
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
  ]
private def ftRomPart2 : List (BitVec 32) :=
  [ encSd    t6 s10 0x0D0#12
  , encSd    t6 s11 0x0D8#12
  , encSd    t6 t3 0x0E0#12
  , encSd    t6 t4 0x0E8#12
  , encSd    t6 t5 0x0F0#12
  , encCsrrw t0 x0 CSR_MSCRATCH
  , encSd    t6 t0 0x0F8#12
  , encCsrrs t0 x0 CSR_MEPC
  , encSd    t6 t0 0#12
  , encAndi  s0 t6 (-1024#12)
  , encLd    s1 s0 0x080#12
  , encCsrrs t0 x0 CSR_MCAUSE
  , encBlt   t0 x0 232#13
  , encAddi  t0 t0 (-8#12)
  , encBne   t0 x0 276#13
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
  , encJal   x0 268#21
  , encAddi  t0 x0 (-1#12)
  , encSd    t6 t0 0x050#12
  , encJal   x0 256#21
  ]
private def ftRomPart3 : List (BitVec 32) :=
  [ encCsrrw x0 x0 CSR_MCAUSE
  , encCsrrw x0 x0 CSR_MTVAL
  , encAddi  t0 x0 1#12
  , encSub   s2 t0 s1
  , encSlli  t1 s2 3#6
  , encAdd   t1 s0 t1
  , encLd    t2 t1 0x088#12
  , encBne   t2 x0 156#13
  , encSd    s0 s2 0x080#12
  , encLd    t1 s0 0x098#12
  , encAddi  t1 t1 1#12
  , encSd    s0 t1 0x098#12
  , encJal   x0 64#21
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
  , encBne   t2 x0 296#13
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
  , encAddi  t0 x0 0#12
  , encJal   x0 8#21
  , encAddi  t0 x0 1#12
  , encLd    t1 s0 0x0A0#12
  , encLui   t2 3#20
  , encAddi  t2 t2 (-2048#12)
  , encBeq   t0 x0 8#13
  , encAdd   t1 t1 t2
  , encAdd   t2 t1 t2
  , encSd    s0 t2 0x0A0#12
  , encLui   t0 0x02004#20
  , encSd    t0 t1 0#12
  , encLui   t2 2#20
  , encAddi  t2 t2 138#12
  , encAdd   t1 t1 t2
  , encAddi  t2 x0 0x080#12
  , encCsrrw x0 t2 CSR_MIE
  , encWfi
  , encSd    t0 t1 0#12
  , encLd    t0 t6 0#12
  , encCsrrw x0 t0 CSR_MEPC
  , encLd    ra t6 8#12
  , encLd    sp t6 0x010#12
  , encLd    gp t6 0x018#12
  , encLd    tp t6 0x020#12
  , encLd    t0 t6 0x028#12
  ]
private def ftRomPart4 : List (BitVec 32) :=
  [ encLd    t1 t6 0x030#12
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
  , encLd    s2 t6 0x090#12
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

def bootStage3FixedTurnRom : List (BitVec 32) := ftRomPart0 ++ ftRomPart1 ++ ftRomPart2 ++ ftRomPart3 ++ ftRomPart4

private inductive FTInstrTree where
  | leaf (ins : Stage3Instr)
  | node (mid : Nat) (lo hi : FTInstrTree)

private def FTInstrTree.get : FTInstrTree → Nat → Stage3Instr
  | .leaf ins, _ => ins
  | .node mid lo hi, i => bif (i / mid).beq 0 then lo.get i else hi.get i

private def ftRomTree : FTInstrTree :=
  (.node 163
    (.node 81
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
                (.node 53 (.leaf (.base (.sd t0 x0 0x098#12))) (.node 54 (.leaf (.base (.lui t1 8#20))) (.leaf (.base (.addi t1 t1 (-138#12)))))))
              (.node 57
                (.node 56 (.leaf (.base (.sd t0 t1 0x0A0#12))) (.leaf (.base (.addi t1 t0 0x100#12))))
                (.node 58 (.leaf (.base (.addi t2 t0 0x300#12))) (.node 59 (.leaf (.base (.sd t1 x0 0#12))) (.leaf (.base (.addi t1 t1 8#12))))))))
          (.node 70
            (.node 65
              (.node 62
                (.node 61 (.leaf (.base (.bne t1 t2 (-8#13)))) (.leaf (.base (.lui t1 2#20))))
                (.node 63 (.leaf (.base (.sd t0 t1 0x100#12))) (.node 64 (.leaf (.base (.lui t1 4#20))) (.leaf (.base (.sd t0 t1 0x200#12))))))
              (.node 67
                (.node 66 (.leaf (.base (.auipc t1 0#20))) (.leaf (.base (.addi t1 t1 0x0A4#12))))
                (.node 68 (.leaf (.base (.csrrw x0 t1 CSR_MTVEC))) (.node 69 (.leaf (.base (.csrrw x0 x0 CSR_MSCRATCH))) (.leaf (.base (.lui t0 0x20000#20)))))))
            (.node 75
              (.node 72
                (.node 71 (.leaf (.base (.addi t0 t0 0x1FF#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR0))))
                (.node 73 (.leaf (.base (.addi t0 t0 0x400#12))) (.node 74 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR1))) (.leaf (.base (.addi t0 t0 0x400#12))))))
              (.node 78
                (.node 76 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR2))) (.node 77 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR3)))))
                (.node 79 (.leaf (.base (.addi t0 t0 0x400#12))) (.node 80 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR4))) (.leaf (.base (.addi t0 t0 0x400#12))))))))))
      (.node 122
        (.node 101
          (.node 91
            (.node 86
              (.node 83
                (.node 82 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR5))) (.leaf (.base (.lui t0 0x20003#20))))
                (.node 84 (.leaf (.base (.addi t0 t0 (-1#12)))) (.node 85 (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR6))) (.leaf (.base (.csrrw x0 x0 CSR_PMPADDR7))))))
              (.node 88
                (.node 87 (.leaf (.base (.lui t0 0x4DCE9#20))) (.leaf (.base (.addi t0 t0 (-1012#12)))))
                (.node 89 (.leaf (.base (.slli t0 t0 1#6))) (.node 90 (.leaf (.base (.csrrc x0 t0 CSR_MSTATUS))) (.leaf (.base (.lui t1 0x0099A#20)))))))
            (.node 96
              (.node 93
                (.node 92 (.leaf (.base (.addi t1 t1 (-1123#12)))) (.leaf (.base (.slli t1 t1 32#6))))
                (.node 94 (.leaf (.base (.or t0 t0 t1))) (.node 95 (.leaf (.base (.csrrw x0 t0 CSR_PMPCFG0))) (.leaf (.base (.lui t0 0x80001#20))))))
              (.node 98
                (.node 97 (.leaf (.base (.slli t0 t0 32#6))) (.leaf (.base (.lui t1 0x00080#20))))
                (.node 99 (.leaf (.base (.or t0 t0 t1))) (.node 100 (.leaf (.base (.ori t0 t0 8#12))) (.leaf (.base (.csrrw x0 t0 CSR_SATP))))))))
          (.node 111
            (.node 106
              (.node 103
                (.node 102 (.leaf (.sfenceVma x0 x0)) (.leaf (.base (.auipc t6 1#20))))
                (.node 104 (.leaf (.base (.addi t6 t6 (-152#12)))) (.node 105 (.leaf (.base (.addi s0 t6 (-256#12)))) (.leaf (.base (.jal x0 596#21))))))
              (.node 108
                (.node 107 (.leaf (.base (.csrrw t6 t6 CSR_MSCRATCH))) (.leaf (.base (.csrrs t6 x0 CSR_SATP))))
                (.node 109 (.leaf (.base (.andi t6 t6 1#12))) (.node 110 (.leaf (.base (.bne t6 x0 16#13))) (.leaf (.base (.auipc t6 1#20)))))))
            (.node 116
              (.node 113
                (.node 112 (.leaf (.base (.addi t6 t6 (-184#12)))) (.leaf (.base (.jal x0 12#21))))
                (.node 114 (.leaf (.base (.auipc t6 1#20))) (.node 115 (.leaf (.base (.addi t6 t6 0x03C#12))) (.leaf (.base (.sd t6 ra 8#12))))))
              (.node 119
                (.node 117 (.leaf (.base (.sd t6 sp 0x010#12))) (.node 118 (.leaf (.base (.sd t6 gp 0x018#12))) (.leaf (.base (.sd t6 tp 0x020#12)))))
                (.node 120 (.leaf (.base (.sd t6 t0 0x028#12))) (.node 121 (.leaf (.base (.sd t6 t1 0x030#12))) (.leaf (.base (.sd t6 t2 0x038#12)))))))))
        (.node 142
          (.node 132
            (.node 127
              (.node 124
                (.node 123 (.leaf (.base (.sd t6 s0 0x040#12))) (.leaf (.base (.sd t6 s1 0x048#12))))
                (.node 125 (.leaf (.base (.sd t6 a0 0x050#12))) (.node 126 (.leaf (.base (.sd t6 a1 0x058#12))) (.leaf (.base (.sd t6 a2 0x060#12))))))
              (.node 129
                (.node 128 (.leaf (.base (.sd t6 a3 0x068#12))) (.leaf (.base (.sd t6 a4 0x070#12))))
                (.node 130 (.leaf (.base (.sd t6 a5 0x078#12))) (.node 131 (.leaf (.base (.sd t6 a6 0x080#12))) (.leaf (.base (.sd t6 a7 0x088#12)))))))
            (.node 137
              (.node 134
                (.node 133 (.leaf (.base (.sd t6 s2 0x090#12))) (.leaf (.base (.sd t6 s3 0x098#12))))
                (.node 135 (.leaf (.base (.sd t6 s4 0x0A0#12))) (.node 136 (.leaf (.base (.sd t6 s5 0x0A8#12))) (.leaf (.base (.sd t6 s6 0x0B0#12))))))
              (.node 139
                (.node 138 (.leaf (.base (.sd t6 s7 0x0B8#12))) (.leaf (.base (.sd t6 s8 0x0C0#12))))
                (.node 140 (.leaf (.base (.sd t6 s9 0x0C8#12))) (.node 141 (.leaf (.base (.sd t6 s10 0x0D0#12))) (.leaf (.base (.sd t6 s11 0x0D8#12))))))))
          (.node 152
            (.node 147
              (.node 144
                (.node 143 (.leaf (.base (.sd t6 t3 0x0E0#12))) (.leaf (.base (.sd t6 t4 0x0E8#12))))
                (.node 145 (.leaf (.base (.sd t6 t5 0x0F0#12))) (.node 146 (.leaf (.base (.csrrw t0 x0 CSR_MSCRATCH))) (.leaf (.base (.sd t6 t0 0x0F8#12))))))
              (.node 149
                (.node 148 (.leaf (.base (.csrrs t0 x0 CSR_MEPC))) (.leaf (.base (.sd t6 t0 0#12))))
                (.node 150 (.leaf (.base (.andi s0 t6 (-1024#12)))) (.node 151 (.leaf (.base (.ld s1 s0 0x080#12))) (.leaf (.base (.csrrs t0 x0 CSR_MCAUSE)))))))
            (.node 157
              (.node 154
                (.node 153 (.leaf (.base (.blt t0 x0 232#13))) (.leaf (.base (.addi t0 t0 (-8#12)))))
                (.node 155 (.leaf (.base (.bne t0 x0 276#13))) (.node 156 (.leaf (.base (.ld s2 t6 0x088#12))) (.leaf (.base (.ld s3 t6 0x050#12))))))
              (.node 160
                (.node 158 (.leaf (.base (.addi t0 s2 (-5#12)))) (.node 159 (.leaf (.base (.beq t0 x0 260#13))) (.leaf (.base (.ld t1 t6 0#12)))))
                (.node 161 (.leaf (.base (.addi t1 t1 4#12))) (.node 162 (.leaf (.base (.sd t6 t1 0#12))) (.leaf (.base (.addi t1 s2 (-3#12))))))))))))
    (.node 244
      (.node 203
        (.node 183
          (.node 173
            (.node 168
              (.node 165
                (.node 164 (.leaf (.base (.bne t1 s1 176#13))) (.leaf (.base (.ld t3 s0 0x020#12))))
                (.node 166 (.leaf (.base (.ld t4 s0 0x028#12))) (.node 167 (.leaf (.base (.bne s1 x0 60#13))) (.leaf (.base (.ld t5 s0 0x048#12))))))
              (.node 170
                (.node 169 (.leaf (.base (.addi t0 x0 (-1#12)))) (.leaf (.base (.bne t5 t0 152#13))))
                (.node 171 (.leaf (.base (.addi t5 s3 0#12))) (.node 172 (.leaf (.base (.srli t0 t0 3#6))) (.leaf (.base (.bltu t5 t0 8#13)))))))
            (.node 178
              (.node 175
                (.node 174 (.leaf (.base (.jal x0 136#21))) (.leaf (.base (.jal ra 544#21))))
                (.node 176 (.leaf (.base (.sd s0 s3 0x040#12))) (.node 177 (.leaf (.base (.sd s0 t1 0x048#12))) (.leaf (.base (.sd t6 x0 0x050#12))))))
              (.node 180
                (.node 179 (.leaf (.base (.lui t2 0x5F435#20))) (.leaf (.base (.addi t2 t2 0x049#12))))
                (.node 181 (.leaf (.base (.jal x0 72#21))) (.node 182 (.leaf (.base (.ld t5 s0 0x040#12))) (.leaf (.base (.xor t5 t5 s3))))))))
          (.node 193
            (.node 188
              (.node 185
                (.node 184 (.leaf (.base (.ld s4 s0 0x048#12))) (.leaf (.base (.addi t0 x0 (-1#12)))))
                (.node 186 (.leaf (.base (.srli t0 t0 3#6))) (.node 187 (.leaf (.base (.bltu t5 t0 8#13))) (.leaf (.base (.jal x0 80#21))))))
              (.node 190
                (.node 189 (.leaf (.base (.jal ra 488#21))) (.leaf (.base (.bne t1 s4 24#13))))
                (.node 191 (.leaf (.base (.addi t0 x0 1#12))) (.node 192 (.leaf (.base (.sd t6 t0 0x050#12))) (.leaf (.base (.lui t2 0x5F434#20)))))))
            (.node 198
              (.node 195
                (.node 194 (.leaf (.base (.addi t2 t2 0x14D#12))) (.leaf (.base (.jal x0 16#21))))
                (.node 196 (.leaf (.base (.sd t6 x0 0x050#12))) (.node 197 (.leaf (.base (.lui t2 0x5F4A4#20))) (.leaf (.base (.addi t2 t2 0x552#12))))))
              (.node 200
                (.node 199 (.leaf (.base (.lui t1 0x10000#20))) (.leaf (.base (.sb t1 t2 0#12))))
                (.node 201 (.leaf (.base (.srli t2 t2 8#6))) (.node 202 (.leaf (.base (.sb t1 t2 0#12))) (.leaf (.base (.srli t2 t2 8#6)))))))))
        (.node 223
          (.node 213
            (.node 208
              (.node 205
                (.node 204 (.leaf (.base (.sb t1 t2 0#12))) (.leaf (.base (.srli t2 t2 8#6))))
                (.node 206 (.leaf (.base (.sb t1 t2 0#12))) (.node 207 (.leaf (.base (.jal x0 268#21))) (.leaf (.base (.addi t0 x0 (-1#12)))))))
              (.node 210
                (.node 209 (.leaf (.base (.sd t6 t0 0x050#12))) (.leaf (.base (.jal x0 256#21))))
                (.node 211 (.leaf (.base (.csrrw x0 x0 CSR_MCAUSE))) (.node 212 (.leaf (.base (.csrrw x0 x0 CSR_MTVAL))) (.leaf (.base (.addi t0 x0 1#12)))))))
            (.node 218
              (.node 215
                (.node 214 (.leaf (.base (.sub s2 t0 s1))) (.leaf (.base (.slli t1 s2 3#6))))
                (.node 216 (.leaf (.base (.add t1 s0 t1))) (.node 217 (.leaf (.base (.ld t2 t1 0x088#12))) (.leaf (.base (.bne t2 x0 156#13))))))
              (.node 220
                (.node 219 (.leaf (.base (.sd s0 s2 0x080#12))) (.leaf (.base (.ld t1 s0 0x098#12))))
                (.node 221 (.leaf (.base (.addi t1 t1 1#12))) (.node 222 (.leaf (.base (.sd s0 t1 0x098#12))) (.leaf (.base (.jal x0 64#21))))))))
          (.node 233
            (.node 228
              (.node 225
                (.node 224 (.leaf (.base (.slli t1 s1 3#6))) (.leaf (.base (.add t1 s0 t1))))
                (.node 226 (.leaf (.base (.addi t2 x0 1#12))) (.node 227 (.leaf (.base (.sd t1 t2 0x088#12))) (.leaf (.base (.csrrw x0 x0 CSR_MCAUSE))))))
              (.node 230
                (.node 229 (.leaf (.base (.csrrw x0 x0 CSR_MTVAL))) (.leaf (.base (.sub s2 t2 s1))))
                (.node 231 (.leaf (.base (.slli t1 s2 3#6))) (.node 232 (.leaf (.base (.add t1 s0 t1))) (.leaf (.base (.ld t2 t1 0x088#12)))))))
            (.node 238
              (.node 235
                (.node 234 (.leaf (.base (.bne t2 x0 296#13))) (.leaf (.base (.sd s0 s2 0x080#12))))
                (.node 236 (.leaf (.base (.ld t1 s0 0x098#12))) (.node 237 (.leaf (.base (.addi t1 t1 1#12))) (.leaf (.base (.sd s0 t1 0x098#12))))))
              (.node 241
                (.node 239 (.leaf (.base (.bne s2 x0 32#13))) (.node 240 (.leaf (.base (.lui t0 0x80001#20))) (.leaf (.base (.slli t0 t0 32#6)))))
                (.node 242 (.leaf (.base (.lui t1 0x00080#20))) (.node 243 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.ori t0 t0 8#12))))))))))
      (.node 285
        (.node 264
          (.node 254
            (.node 249
              (.node 246
                (.node 245 (.leaf (.base (.addi t6 s0 0x100#12))) (.leaf (.base (.jal x0 28#21))))
                (.node 247 (.leaf (.base (.lui t0 0x80002#20))) (.node 248 (.leaf (.base (.slli t0 t0 32#6))) (.leaf (.base (.lui t1 0x00080#20))))))
              (.node 251
                (.node 250 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.ori t0 t0 11#12))))
                (.node 252 (.leaf (.base (.addi t6 s0 0x200#12))) (.node 253 (.leaf (.base (.csrrw x0 t0 CSR_SATP))) (.leaf (.sfenceVma x0 x0))))))
            (.node 259
              (.node 256
                (.node 255 (.leaf (.base (.addi t0 x0 0#12))) (.leaf (.base (.jal x0 8#21))))
                (.node 257 (.leaf (.base (.addi t0 x0 1#12))) (.node 258 (.leaf (.base (.ld t1 s0 0x0A0#12))) (.leaf (.base (.lui t2 3#20))))))
              (.node 261
                (.node 260 (.leaf (.base (.addi t2 t2 (-2048#12)))) (.leaf (.base (.beq t0 x0 8#13))))
                (.node 262 (.leaf (.base (.add t1 t1 t2))) (.node 263 (.leaf (.base (.add t2 t1 t2))) (.leaf (.base (.sd s0 t2 0x0A0#12))))))))
          (.node 274
            (.node 269
              (.node 266
                (.node 265 (.leaf (.base (.lui t0 0x02004#20))) (.leaf (.base (.sd t0 t1 0#12))))
                (.node 267 (.leaf (.base (.lui t2 2#20))) (.node 268 (.leaf (.base (.addi t2 t2 138#12))) (.leaf (.base (.add t1 t1 t2))))))
              (.node 271
                (.node 270 (.leaf (.base (.addi t2 x0 0x080#12))) (.leaf (.base (.csrrw x0 t2 CSR_MIE))))
                (.node 272 (.leaf (.base .wfi)) (.node 273 (.leaf (.base (.sd t0 t1 0#12))) (.leaf (.base (.ld t0 t6 0#12)))))))
            (.node 279
              (.node 276
                (.node 275 (.leaf (.base (.csrrw x0 t0 CSR_MEPC))) (.leaf (.base (.ld ra t6 8#12))))
                (.node 277 (.leaf (.base (.ld sp t6 0x010#12))) (.node 278 (.leaf (.base (.ld gp t6 0x018#12))) (.leaf (.base (.ld tp t6 0x020#12))))))
              (.node 282
                (.node 280 (.leaf (.base (.ld t0 t6 0x028#12))) (.node 281 (.leaf (.base (.ld t1 t6 0x030#12))) (.leaf (.base (.ld t2 t6 0x038#12)))))
                (.node 283 (.leaf (.base (.ld s0 t6 0x040#12))) (.node 284 (.leaf (.base (.ld s1 t6 0x048#12))) (.leaf (.base (.ld a0 t6 0x050#12)))))))))
        (.node 305
          (.node 295
            (.node 290
              (.node 287
                (.node 286 (.leaf (.base (.ld a1 t6 0x058#12))) (.leaf (.base (.ld a2 t6 0x060#12))))
                (.node 288 (.leaf (.base (.ld a3 t6 0x068#12))) (.node 289 (.leaf (.base (.ld a4 t6 0x070#12))) (.leaf (.base (.ld a5 t6 0x078#12))))))
              (.node 292
                (.node 291 (.leaf (.base (.ld a6 t6 0x080#12))) (.leaf (.base (.ld a7 t6 0x088#12))))
                (.node 293 (.leaf (.base (.ld s2 t6 0x090#12))) (.node 294 (.leaf (.base (.ld s3 t6 0x098#12))) (.leaf (.base (.ld s4 t6 0x0A0#12)))))))
            (.node 300
              (.node 297
                (.node 296 (.leaf (.base (.ld s5 t6 0x0A8#12))) (.leaf (.base (.ld s6 t6 0x0B0#12))))
                (.node 298 (.leaf (.base (.ld s7 t6 0x0B8#12))) (.node 299 (.leaf (.base (.ld s8 t6 0x0C0#12))) (.leaf (.base (.ld s9 t6 0x0C8#12))))))
              (.node 302
                (.node 301 (.leaf (.base (.ld s10 t6 0x0D0#12))) (.leaf (.base (.ld s11 t6 0x0D8#12))))
                (.node 303 (.leaf (.base (.ld t3 t6 0x0E0#12))) (.node 304 (.leaf (.base (.ld t4 t6 0x0E8#12))) (.leaf (.base (.ld t5 t6 0x0F0#12))))))))
          (.node 315
            (.node 310
              (.node 307
                (.node 306 (.leaf (.base (.ld t6 t6 0x0F8#12))) (.leaf (.base .mret)))
                (.node 308 (.leaf (.base (.csrrw x0 x0 CSR_MIE))) (.node 309 (.leaf (.base .wfi)) (.leaf (.base (.jal x0 (-4#21)))))))
              (.node 312
                (.node 311 (.leaf (.base (.addi t0 x0 (-1#12)))) (.leaf (.base (.srli t0 t0 3#6))))
                (.node 313 (.leaf (.mul t1 t3 t5)) (.node 314 (.leaf (.mulhu t2 t3 t5)) (.leaf (.base (.slli t2 t2 3#6)))))))
            (.node 320
              (.node 317
                (.node 316 (.leaf (.base (.srli t5 t1 61#6))) (.leaf (.base (.or t2 t2 t5))))
                (.node 318 (.leaf (.base (.and t1 t1 t0))) (.node 319 (.leaf (.base (.add t1 t1 t2))) (.leaf (.base (.add t1 t1 t4))))))
              (.node 323
                (.node 321 (.leaf (.base (.srli t2 t1 61#6))) (.node 322 (.leaf (.base (.and t1 t1 t0))) (.leaf (.base (.add t1 t1 t2)))))
                (.node 324 (.leaf (.base (.bltu t1 t0 8#13))) (.node 325 (.leaf (.base (.sub t1 t1 t0))) (.leaf (.base (.jalr x0 ra 0#12))))))))))))

theorem ftRom_length : bootStage3FixedTurnRom.length = 326 := by decide +kernel

/-- Physical address of instruction `i` in `bootStage3FixedTurnRom`. -/
def ftPcOf (i : Nat) : BitVec 64 := 0x80000000#64 + BitVec.ofNat 64 (4 * i)

def ftRomArr : Array (BitVec 32) := bootStage3FixedTurnRom.toArray
def ftRomWord (i : Nat) : BitVec 32 := ftRomArr.getD i 0#32

def ftRomInstr (i : Nat) : Option Stage3Instr :=
  bif (i / 326).beq 0 then some (ftRomTree.get i) else none

private theorem ftRomInstr_eq_decode : ∀ i : Fin 326, ftRomInstr i.val = some (decodeStage3 (ftRomWord i.val)) := by
  decide +kernel

/-- Bytes belonging to `bootStage3FixedTurnRom` (`0x8000_0000..0x8000_0517`, 1,304 bytes). -/
def inFTRomBytes (a : BitVec 64) : Bool := 0x80000000#64 <= a && a < 0x80000518#64

/-- Fixed-turn scheduler metadata slots (`CUR_DOM`, `EXITED_A`, `EXITED_B`, `SWITCH_COUNT`, `FT_NEXT_WAKE` at `0x8000_1080..10A7`). -/
def inFTSchedMeta (a : BitVec 64) : Bool := 0x80001080#64 <= a && a <= 0x800010A7#64

/-- Context save slot for domain `d` (32 doublewords = 256 bytes: `mepc` + `x1..x31`). -/
def inFTCtx (d : Dom) (a : BitVec 64) : Bool := ftCtxBase d <= a && a < ftCtxBase d + 0x100#64

/-- Combined context save slots (`CTX_A` and `CTX_B`, `0x8000_1100..0x8000_12FF`). -/
def inFTCtxAll (a : BitVec 64) : Bool := 0x80001100#64 <= a && a <= 0x800012FF#64

/-- All DRAM bytes visible to or managed by the fixed-turn kernel. -/
def visibleToFTKernel (a : BitVec 64) : Bool :=
  inFTRomBytes a || inPtPages a || inVaultFixed a || inMailbox a || inFTSchedMeta a || inFTCtxAll a

/-- Unused DRAM: completely unconstrained at reset and never modified by boot or execution. -/
def inUnusedDramFT (a : BitVec 64) : Bool :=
  inDram a && !(Dom.A.own a || Dom.B.own a || visibleToFTKernel a)

/-- Reset-time assumption: ONLY the 1,304 bytes of `bootStage3FixedTurnRom` at `0x8000_0000` are fixed. -/
def FtRomLoaded (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ i, i < 326 → readU32 m (ftPcOf i) = ftRomWord i

/-- Memory with `bootStage3FixedTurnRom` loaded at `0x8000_0000` and arbitrary contents `bg` elsewhere. -/
def ftOverlayRom (bg : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun a =>
    match loadWordListByte MROM_BASE bootStage3FixedTurnRom a with
    | some b => b
    | none => bg a

private theorem loadWordListByte_ftRomWord (i : Nat) (hi : i < 326) (j : Nat) (hj : j < 4) :
    loadWordListByte MROM_BASE bootStage3FixedTurnRom (ftPcOf i + BitVec.ofNat 64 j) =
      some (((ftRomWord i) >>> (8 * j)).extractLsb' 0 8) := by
  have key : ∀ idx : Fin 326, ∀ b : Fin 4,
      loadWordListByte MROM_BASE bootStage3FixedTurnRom (ftPcOf idx.val + BitVec.ofNat 64 b.val) =
        some (((ftRomWord idx.val) >>> (8 * b.val)).extractLsb' 0 8) := by
    decide +kernel
  exact key ⟨i, hi⟩ ⟨j, hj⟩

theorem ftOverlayRom_loaded (bg : BitVec 64 → BitVec 8) : FtRomLoaded (ftOverlayRom bg) := by
  intro i hi
  have h0 := loadWordListByte_ftRomWord i hi 0 (by decide)
  rw [BitVec.add_zero] at h0
  have h1 := loadWordListByte_ftRomWord i hi 1 (by decide)
  have h2 := loadWordListByte_ftRomWord i hi 2 (by decide)
  have h3 := loadWordListByte_ftRomWord i hi 3 (by decide)
  unfold readU32 ftOverlayRom
  rw [h0, h1, h2, h3]
  generalize ftRomWord i = w
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals (try rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-- Memory with all 6 Sv39 PT pages zeroed and all 64 context doublewords zeroed, preserving all else. -/
def ftZeroPtAndCtx (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun a => if inPtPages a || inFTCtxAll a then 0#8 else m a

/-- Exact memory produced by boot immediately before entering `arm_wfi_and_enter` (`FT_NEXT_WAKE = FT_W0`). -/
def ftBootPreArmMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := PhysProofOS.PreemptStrict.bootVaultMem
             (PhysProofOS.PreemptStrict.bootPtBMem
               (PhysProofOS.PreemptStrict.bootPtAMem (ftZeroPtAndCtx m)))
  let m := writeU64 m FT_CUR_DOM_ADDR 0#64
  let m := writeU64 m FT_EXITED_A_ADDR 0#64
  let m := writeU64 m FT_EXITED_B_ADDR 0#64
  let m := writeU64 m FT_SWITCH_COUNT_ADDR 0#64
  let m := writeU64 m FT_NEXT_WAKE_ADDR (BitVec.ofNat 64 FT_W0)
  let m := writeU64 m FT_CTX_A_BASE DOMA_VA_CODE
  writeU64 m FT_CTX_B_BASE DOMB_VA_CODE

/-- Exact memory produced by reset-clean boot upon reaching `wfi` / Turn 0 entry (`FT_NEXT_WAKE = FT_W0 + FT_S`). -/
def ftBootInitMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  writeU64 (ftBootPreArmMem m) FT_NEXT_WAKE_ADDR (BitVec.ofNat 64 (ftTurnWake 1))

theorem inFTRomBytes_iff (a : BitVec 64) :
    inFTRomBytes a = true ↔ 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80000518 := by
  unfold inFTRomBytes; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]

theorem inFTSchedMeta_iff (a : BitVec 64) :
    inFTSchedMeta a = true ↔ 0x80001080 ≤ a.toNat ∧ a.toNat ≤ 0x800010A7 := by
  unfold inFTSchedMeta; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

theorem inFTCtx_iff (d : Dom) (a : BitVec 64) :
    inFTCtx d a = true ↔
      match d with
      | .A => 0x80001100 ≤ a.toNat ∧ a.toNat < 0x80001200
      | .B => 0x80001200 ≤ a.toNat ∧ a.toNat < 0x80001300 := by
  cases d <;>
    simp only [inFTCtx, ftCtxBase, FT_CTX_A_BASE, FT_CTX_B_BASE, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem inFTCtxAll_iff (a : BitVec 64) :
    inFTCtxAll a = true ↔ 0x80001100 ≤ a.toNat ∧ a.toNat ≤ 0x800012FF := by
  unfold inFTCtxAll; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]

theorem ftRomInstr_some {i : Nat} {ins : Stage3Instr} (h : ftRomInstr i = some ins) :
    i < 326 ∧ decodeStage3 (ftRomWord i) = ins := by
  unfold ftRomInstr at h
  cases hlt : (i / 326).beq 0
  · rw [hlt] at h; cases h
  · rw [hlt] at h
    have hi : i < 326 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 326)).mp (Nat.beq_eq.mp hlt)
    have hEq := ftRomInstr_eq_decode ⟨i, hi⟩
    unfold ftRomInstr at hEq; dsimp only at hEq; rw [hlt] at hEq
    simp only [Bool.cond_true, Option.some.injEq] at h hEq
    exact ⟨hi, hEq.symm.trans h⟩

theorem ftPcOf_bounds {i : Nat} (hi : i < 326) (j : Nat) (hj : j < 4) :
    0x80000000 ≤ (ftPcOf i + BitVec.ofNat 64 j).toNat ∧ (ftPcOf i + BitVec.ofNat 64 j).toNat < 0x80000518 := by
  unfold ftPcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ftPcOf_succ (i : Nat) (_hi : i < 326) : ftPcOf i + 4#64 = ftPcOf (i + 1) := by
  unfold ftPcOf; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ftPcOf_aligned (i : Nat) (_hi : i < 326) : jumpMisaligned (ftPcOf i) = false := by
  unfold jumpMisaligned ftPcOf
  rw [bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod (n := 2)]
  omega

end PhysProofOS.FixedTurn
