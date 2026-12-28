import PhysProofISA.Stage3Clint
import PhysProofISA.Stage3Spec
import PhysProofOS.Stage3Sv39Ipc
import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.PreemptStrictRom — reset-clean, strict-MAC, CLINT-preempted Stage-3 kernel ROM

`bootStage3PreemptStrictRom` upgrades the Stage-3 M-mode kernel with three security properties
without modifying any existing ROM or theorem:

1. **Reset-clean Sv39 page tables and registers:** explicitly zeroes all 3,072 doublewords across
   the 6 Sv39 page-table pages (`0x8000_8000..0x8000_DFFF`), initializes the Vault canary, keys,
   and mailbox (`msg = 0`, `tag = 0xFFFF_FFFF_FFFF_FFFF ≥ P61`), and scrubs all 31 GPRs `x1..x31`
   before entering Domain A. No zero-RAM or zero-GPR post-reset assumption is needed.
2. **Strict `< 2^61 - 1` Wegman–Carter MAC checks:** refuses both `SYS_IPC_SEND_MAC` and
   `SYS_IPC_VERIFY_MAC` with `a0 = -1` whenever the candidate message is `≥ P61 = 2^61 - 1`.
3. **CLINT timer preemption and fault containment for Domain A:** arms `mtimecmp := mtime + 4096`
   and enables `MTIE` (`mie = 0x80`, keeping `MEIE = MSIE = 0`) right before entering Domain A.
   Any M-mode timer interrupt or non-`ecall` exception in Domain A jumps to `switch_to_B`, which
   clears `mie`, `mcause`, and `mtval`, switches `satp` to `SATP_DOMB` with `sfence.vma`, scrubs
   all 31 GPRs, and enters Domain B at `VA 0x4000`.
-/

namespace PhysProofOS.PreemptStrict

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint
open PhysProofISA.Stage3Spec
open PhysProofOS.Stage3Sv39Ipc
open PhysProofOS.Isolation (Dom userCauses)

/-! ### Constants & ROM image -/

def P61_BV : BitVec 64 := 0x1FFFFFFFFFFFFFFF#64
def PREEMPT_QUANTUM : BitVec 64 := 4096#64
def SENTINEL_TAG : BitVec 64 := 0xFFFFFFFFFFFFFFFF#64
def TRAP_HANDLER_IDX : Nat := 127
def TRAP_HANDLER_PC : BitVec 64 := 0x800001FC#64
def PREEMPT_BOOT_STEPS : Nat := 9340
def CAUSE_MTI : BitVec 64 := 0x8000000000000007#64

def textIpc : List (BitVec 8) := [0x49#8, 0x50#8, 0x43#8, 0x5F#8]
def textMac : List (BitVec 8) := [0x4D#8, 0x41#8, 0x43#8, 0x5F#8]
def textRej : List (BitVec 8) := [0x52#8, 0x45#8, 0x4A#8, 0x5F#8]
def textMmu : List (BitVec 8) := [0x4D#8, 0x4D#8, 0x55#8, 0x5F#8]
def textOk  : List (BitVec 8) := [0x4F#8, 0x4B#8, 0x0A#8]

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

private def romPart0 : List (BitVec 32) :=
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
  , encAddi  t3 t3 0x8DB#12
  , encSd    t0 t3 16#12
  , encAddi  t3 t3 0x3FC#12
  , encSd    t0 t3 24#12
  , encAdd   t0 t0 t2
  , encAdd   t1 t1 t2
  , encAddi  t1 t1 0x800#12
  , encSd    t0 t1 0#12
  , encAdd   t0 t0 t2
  , encAddi  t1 t1 0x400#12
  , encSd    t0 t1 0#12
  , encAdd   t0 t0 t2
  , encAddi  t3 t3 0x404#12
  , encSd    t0 t3 32#12
  , encAddi  t3 t3 0x3FC#12
  , encSd    t0 t3 40#12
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
  , encAddi  t1 x0 0xFFF#12
  , encSd    t0 t1 0x048#12
  , encAuipc t0 0#20
  , encAddi  t0 t0 312#12
  , encCsrrw x0 t0 CSR_MTVEC
  , encLui   t0 0x20000#20
  , encAddi  t0 t0 0x1FF#12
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
  , encAddi  t0 t0 0xFFF#12
  , encCsrrw x0 t0 CSR_PMPADDR6
  , encCsrrw x0 x0 CSR_PMPADDR7
  , encLui   t0 0x4DCE9#20
  ]

private def romPart1 : List (BitVec 32) :=
  [ encAddi  t0 t0 0xC0C#12
  , encSlli  t0 t0 1#6
  , encCsrrc x0 t0 CSR_MSTATUS
  , encLui   t1 0x0099A#20
  , encAddi  t1 t1 0xB9D#12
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
  , encLui   t0 2#20
  , encCsrrw x0 t0 CSR_MEPC
  , encAddi  ra  x0 0#12
  , encAddi  sp  x0 0#12
  , encAddi  gp  x0 0#12
  , encAddi  tp  x0 0#12
  , encAddi  s0  x0 0#12
  , encAddi  s1  x0 0#12
  , encAddi  a0  x0 0#12
  , encAddi  a1  x0 0#12
  , encAddi  a2  x0 0#12
  , encAddi  a3  x0 0#12
  , encAddi  a4  x0 0#12
  , encAddi  a5  x0 0#12
  , encAddi  a6  x0 0#12
  , encAddi  a7  x0 0#12
  , encAddi  s2  x0 0#12
  , encAddi  s3  x0 0#12
  , encAddi  s4  x0 0#12
  , encAddi  s5  x0 0#12
  , encAddi  s6  x0 0#12
  , encAddi  s7  x0 0#12
  , encAddi  s8  x0 0#12
  , encAddi  s9  x0 0#12
  , encAddi  s10 x0 0#12
  , encAddi  s11 x0 0#12
  , encAddi  t3  x0 0#12
  , encAddi  t4  x0 0#12
  , encAddi  t5  x0 0#12
  , encAddi  t6  x0 0#12
  , encLui   t0 0x02004#20
  , encLui   t1 0x0200C#20
  , encLui   t2 1#20
  , encLd    t1 t1 0xFF8#12
  , encAdd   t1 t1 t2
  , encSd    t0 t1 0#12
  , encAddi  t1 x0 0x080#12
  , encCsrrw x0 t1 CSR_MIE
  , encAddi  t0 x0 0#12
  , encAddi  t1 x0 0#12
  , encAddi  t2 x0 0#12
  , encMret
  , encCsrrs t0 x0 CSR_MCAUSE
  , encBlt   t0 x0 128#13
  , encAddi  t0 t0 0xFF8#12
  , encBne   t0 x0 404#13
  , encCsrrs t2 x0 CSR_MEPC
  , encAddi  t2 t2 4#12
  , encCsrrw x0 t2 CSR_MEPC
  , encAddi  t1 a7 0xFFD#12
  , encCsrrs t2 x0 CSR_SATP
  , encAndi  t2 t2 1#12
  , encBne   t1 t2 368#13
  , encAuipc t0 1#20
  , encAddi  t0 t0 (-552#12)
  ]

private def romPart2 : List (BitVec 32) :=
  [ encLd    t3 t0 0x020#12
  , encLd    t4 t0 0x028#12
  , encBne   t1 x0 216#13
  , encAddi  t5 a0 0#12
  , encAddi  t6 x0 0xFFF#12
  , encSrli  t6 t6 3#6
  , encBltu  t5 t6 8#13
  , encJal   x0 328#21
  , encJal   ra 444#21
  , encSd    t0 a0 0x040#12
  , encSd    t0 t1 0x048#12
  , encLui   t0 0x10000#20
  , encAddi  t1 x0 0x049#12
  , encSb    t0 t1 0#12
  , encAddi  t1 x0 0x050#12
  , encSb    t0 t1 0#12
  , encAddi  t1 x0 0x043#12
  , encSb    t0 t1 0#12
  , encAddi  t1 x0 0x05F#12
  , encSb    t0 t1 0#12
  , encCsrrw x0 x0 CSR_MIE
  , encCsrrw x0 x0 CSR_MCAUSE
  , encCsrrw x0 x0 CSR_MTVAL
  , encLui   t0 0x80002#20
  , encSlli  t0 t0 32#6
  , encLui   t1 0x00080#20
  , encOr    t0 t0 t1
  , encOri   t0 t0 0x00B#12
  , encCsrrw x0 t0 CSR_SATP
  , encSfenceVma x0 x0
  , encLui   t0 4#20
  , encCsrrw x0 t0 CSR_MEPC
  , encAddi  sp  x0 0#12
  , encAddi  gp  x0 0#12
  , encAddi  tp  x0 0#12
  , encAddi  s0  x0 0#12
  , encAddi  s1  x0 0#12
  , encAddi  a0  x0 0#12
  , encAddi  a1  x0 0#12
  , encAddi  a2  x0 0#12
  , encAddi  a3  x0 0#12
  , encAddi  a4  x0 0#12
  , encAddi  a5  x0 0#12
  , encAddi  a6  x0 0#12
  , encAddi  a7  x0 0#12
  , encAddi  s2  x0 0#12
  , encAddi  s3  x0 0#12
  , encAddi  s4  x0 0#12
  , encAddi  s5  x0 0#12
  , encAddi  s6  x0 0#12
  , encAddi  s7  x0 0#12
  , encAddi  s8  x0 0#12
  , encAddi  s9  x0 0#12
  , encAddi  s10 x0 0#12
  , encAddi  s11 x0 0#12
  , encJal   x0 100#21
  , encLd    t5 t0 0x040#12
  , encXor   t5 t5 a0
  , encLd    t0 t0 0x048#12
  , encAddi  t6 x0 0xFFF#12
  , encSrli  t6 t6 3#6
  , encBltu  t5 t6 8#13
  , encJal   x0 108#21
  , encJal   ra 224#21
  , encBne   t1 t0 20#13
  , encAddi  a0 x0 1#12
  , encLui   t2 0x5F434#20
  , encAddi  t2 t2 0x14D#12
  , encJal   x0 16#21
  , encAddi  a0 x0 0#12
  ]

private def romPart3 : List (BitVec 32) :=
  [ encLui   t2 0x5F4A4#20
  , encAddi  t2 t2 0x552#12
  , encLui   t1 0x10000#20
  , encSb    t1 t2 0#12
  , encSrli  t2 t2 8#6
  , encSb    t1 t2 0#12
  , encSrli  t2 t2 8#6
  , encSb    t1 t2 0#12
  , encSrli  t2 t2 8#6
  , encSb    t1 t2 0#12
  , encAddi  t3 x0 0#12
  , encAddi  t4 x0 0#12
  , encAddi  t5 x0 0#12
  , encAddi  t6 x0 0#12
  , encAddi  ra x0 0#12
  , encAddi  t0 x0 0#12
  , encAddi  t1 x0 0#12
  , encAddi  t2 x0 0#12
  , encMret
  , encAddi  a0 x0 0xFFF#12
  , encJal   x0 (-40#21)
  , encCsrrs t2 x0 CSR_SATP
  , encAndi  t2 t2 1#12
  , encBeq   t2 x0 (-292#13)
  , encAddi  t0 t0 0xFFB#12
  , encBne   t0 x0 52#13
  , encCsrrs t0 x0 CSR_MEPC
  , encAddi  t0 t0 4#12
  , encCsrrw x0 t0 CSR_MEPC
  , encLui   t0 0x10000#20
  , encAddi  t1 x0 0x04D#12
  , encSb    t0 t1 0#12
  , encSb    t0 t1 0#12
  , encAddi  t1 x0 0x055#12
  , encSb    t0 t1 0#12
  , encAddi  t1 x0 0x05F#12
  , encSb    t0 t1 0#12
  , encJal   x0 (-92#21)
  , encAddi  t0 t0 8#12
  , encBne   t0 x0 32#13
  , encLui   t1 0x10000#20
  , encAddi  t2 x0 0x04F#12
  , encSb    t1 t2 0#12
  , encAddi  t2 x0 0x04B#12
  , encSb    t1 t2 0#12
  , encAddi  t2 x0 0x00A#12
  , encSb    t1 t2 0#12
  , encWfi
  , encJalBack4
  , encAddi  t6 x0 0xFFF#12
  , encSrli  t6 t6 3#6
  , encMul   t1 t3 t5
  , encMulhu t2 t3 t5
  , encSlli  t2 t2 3#6
  , encSrli  t5 t1 61#6
  , encOr    t2 t2 t5
  , encAnd   t1 t1 t6
  , encAdd   t1 t1 t2
  , encAdd   t1 t1 t4
  , encSrli  t2 t1 61#6
  , encAnd   t1 t1 t6
  , encAdd   t1 t1 t2
  , encBltu  t1 t6 8#13
  , encSub   t1 t1 t6
  , encJalr  x0 ra 0#12
  ]

def bootStage3PreemptStrictRom : List (BitVec 32) := romPart0 ++ romPart1 ++ romPart2 ++ romPart3

private inductive InstrTree where
  | leaf (ins : Stage3Instr)
  | node (mid : Nat) (lo hi : InstrTree)

private def InstrTree.get : InstrTree → Nat → Stage3Instr
  | .leaf ins, _ => ins
  | .node mid lo hi, i => bif (i / mid).beq 0 then lo.get i else hi.get i

private def romTree : InstrTree :=
  .node 137
    (.node 68
      (.node 34
        (.node 17
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf (.base (.auipc t0 8#20))) (.leaf (.base (.lui t2 6#20))))
                (.node 3 (.leaf (.base (.add t1 t0 t2))) (.leaf (.base (.sd t0 x0 0#12)))))
              (.node 6
                (.node 5 (.leaf (.base (.addi t0 t0 8#12))) (.leaf (.base (.bne t0 t1 (-8#13)))))
                (.node 7 (.leaf (.base (.sub t0 t0 t2))) (.leaf (.base (.lui t2 1#20))))))
            (.node 12
              (.node 10
                (.node 9 (.leaf (.base (.lui t1 0x20002#20))) (.leaf (.base (.addi t1 t1 0x401#12))))
                (.node 11 (.leaf (.base (.sd t0 t1 0#12))) (.leaf (.base (.add t0 t0 t2)))))
              (.node 14
                (.node 13 (.leaf (.base (.addi t1 t1 0x400#12))) (.leaf (.base (.sd t0 t1 0#12))))
                (.node 15
                  (.leaf (.base (.add t0 t0 t2)))
                  (.node 16 (.leaf (.base (.lui t3 0x20001#20))) (.leaf (.base (.addi t3 t3 0x8DB#12))))))))
          (.node 25
            (.node 21
              (.node 19
                (.node 18 (.leaf (.base (.sd t0 t3 16#12))) (.leaf (.base (.addi t3 t3 0x3FC#12))))
                (.node 20 (.leaf (.base (.sd t0 t3 24#12))) (.leaf (.base (.add t0 t0 t2)))))
              (.node 23
                (.node 22 (.leaf (.base (.add t1 t1 t2))) (.leaf (.base (.addi t1 t1 0x800#12))))
                (.node 24 (.leaf (.base (.sd t0 t1 0#12))) (.leaf (.base (.add t0 t0 t2))))))
            (.node 29
              (.node 27
                (.node 26 (.leaf (.base (.addi t1 t1 0x400#12))) (.leaf (.base (.sd t0 t1 0#12))))
                (.node 28 (.leaf (.base (.add t0 t0 t2))) (.leaf (.base (.addi t3 t3 0x404#12)))))
              (.node 31
                (.node 30 (.leaf (.base (.sd t0 t3 32#12))) (.leaf (.base (.addi t3 t3 0x3FC#12))))
                (.node 32
                  (.leaf (.base (.sd t0 t3 40#12)))
                  (.node 33 (.leaf (.base (.sub t3 t3 t2))) (.leaf (.base (.sd t0 t3 8#12)))))))))
        (.node 51
          (.node 42
            (.node 38
              (.node 36
                (.node 35 (.leaf (.base (.auipc t0 1#20))) (.leaf (.base (.addi t0 t0 (-136#12)))))
                (.node 37 (.leaf (.base (.addi t1 x0 0x0A5#12))) (.leaf (.base (.sb t0 t1 0#12)))))
              (.node 40
                (.node 39 (.leaf (.base (.lui t1 0x13370#20))) (.leaf (.base (.slli t1 t1 32#6))))
                (.node 41 (.leaf (.base (.ori t1 t1 0x5A5#12))) (.leaf (.base (.sd t0 t1 0x020#12))))))
            (.node 46
              (.node 44
                (.node 43 (.leaf (.base (.lui t1 0x0CAFE#20))) (.leaf (.base (.slli t1 t1 32#6))))
                (.node 45 (.leaf (.base (.ori t1 t1 0x3C3#12))) (.leaf (.base (.sd t0 t1 0x028#12)))))
              (.node 48
                (.node 47 (.leaf (.base (.sd t0 x0 0x040#12))) (.leaf (.base (.addi t1 x0 0xFFF#12))))
                (.node 49
                  (.leaf (.base (.sd t0 t1 0x048#12)))
                  (.node 50 (.leaf (.base (.auipc t0 0#20))) (.leaf (.base (.addi t0 t0 312#12))))))))
          (.node 59
            (.node 55
              (.node 53
                (.node 52 (.leaf (.base (.csrrw x0 t0 CSR_MTVEC))) (.leaf (.base (.lui t0 0x20000#20))))
                (.node 54 (.leaf (.base (.addi t0 t0 0x1FF#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR0)))))
              (.node 57
                (.node 56 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR1))))
                (.node 58 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR2))))))
            (.node 63
              (.node 61
                (.node 60 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR3))))
                (.node 62 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR4)))))
              (.node 65
                (.node 64 (.leaf (.base (.addi t0 t0 0x400#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR5))))
                (.node 66
                  (.leaf (.base (.lui t0 0x20003#20)))
                  (.node 67 (.leaf (.base (.addi t0 t0 0xFFF#12))) (.leaf (.base (.csrrw x0 t0 CSR_PMPADDR6))))))))))
      (.node 102
        (.node 85
          (.node 76
            (.node 72
              (.node 70
                (.node 69 (.leaf (.base (.csrrw x0 x0 CSR_PMPADDR7))) (.leaf (.base (.lui t0 0x4DCE9#20))))
                (.node 71 (.leaf (.base (.addi t0 t0 0xC0C#12))) (.leaf (.base (.slli t0 t0 1#6)))))
              (.node 74
                (.node 73 (.leaf (.base (.csrrc x0 t0 CSR_MSTATUS))) (.leaf (.base (.lui t1 0x0099A#20))))
                (.node 75 (.leaf (.base (.addi t1 t1 0xB9D#12))) (.leaf (.base (.slli t1 t1 32#6))))))
            (.node 80
              (.node 78
                (.node 77 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.csrrw x0 t0 CSR_PMPCFG0))))
                (.node 79 (.leaf (.base (.lui t0 0x80001#20))) (.leaf (.base (.slli t0 t0 32#6)))))
              (.node 82
                (.node 81 (.leaf (.base (.lui t1 0x00080#20))) (.leaf (.base (.or t0 t0 t1))))
                (.node 83
                  (.leaf (.base (.ori t0 t0 8#12)))
                  (.node 84 (.leaf (.base (.csrrw x0 t0 CSR_SATP))) (.leaf (.sfenceVma x0 x0)))))))
          (.node 93
            (.node 89
              (.node 87
                (.node 86 (.leaf (.base (.lui t0 2#20))) (.leaf (.base (.csrrw x0 t0 CSR_MEPC))))
                (.node 88 (.leaf (.base (.addi ra x0 0#12))) (.leaf (.base (.addi sp x0 0#12)))))
              (.node 91
                (.node 90 (.leaf (.base (.addi gp x0 0#12))) (.leaf (.base (.addi tp x0 0#12))))
                (.node 92 (.leaf (.base (.addi s0 x0 0#12))) (.leaf (.base (.addi s1 x0 0#12))))))
            (.node 97
              (.node 95
                (.node 94 (.leaf (.base (.addi a0 x0 0#12))) (.leaf (.base (.addi a1 x0 0#12))))
                (.node 96 (.leaf (.base (.addi a2 x0 0#12))) (.leaf (.base (.addi a3 x0 0#12)))))
              (.node 99
                (.node 98 (.leaf (.base (.addi a4 x0 0#12))) (.leaf (.base (.addi a5 x0 0#12))))
                (.node 100
                  (.leaf (.base (.addi a6 x0 0#12)))
                  (.node 101 (.leaf (.base (.addi a7 x0 0#12))) (.leaf (.base (.addi s2 x0 0#12)))))))))
        (.node 119
          (.node 110
            (.node 106
              (.node 104
                (.node 103 (.leaf (.base (.addi s3 x0 0#12))) (.leaf (.base (.addi s4 x0 0#12))))
                (.node 105 (.leaf (.base (.addi s5 x0 0#12))) (.leaf (.base (.addi s6 x0 0#12)))))
              (.node 108
                (.node 107 (.leaf (.base (.addi s7 x0 0#12))) (.leaf (.base (.addi s8 x0 0#12))))
                (.node 109 (.leaf (.base (.addi s9 x0 0#12))) (.leaf (.base (.addi s10 x0 0#12))))))
            (.node 114
              (.node 112
                (.node 111 (.leaf (.base (.addi s11 x0 0#12))) (.leaf (.base (.addi t3 x0 0#12))))
                (.node 113 (.leaf (.base (.addi t4 x0 0#12))) (.leaf (.base (.addi t5 x0 0#12)))))
              (.node 116
                (.node 115 (.leaf (.base (.addi t6 x0 0#12))) (.leaf (.base (.lui t0 0x02004#20))))
                (.node 117
                  (.leaf (.base (.lui t1 0x0200C#20)))
                  (.node 118 (.leaf (.base (.lui t2 1#20))) (.leaf (.base (.ld t1 t1 0xFF8#12))))))))
          (.node 128
            (.node 123
              (.node 121
                (.node 120 (.leaf (.base (.add t1 t1 t2))) (.leaf (.base (.sd t0 t1 0#12))))
                (.node 122 (.leaf (.base (.addi t1 x0 0x080#12))) (.leaf (.base (.csrrw x0 t1 CSR_MIE)))))
              (.node 125
                (.node 124 (.leaf (.base (.addi t0 x0 0#12))) (.leaf (.base (.addi t1 x0 0#12))))
                (.node 126
                  (.leaf (.base (.addi t2 x0 0#12)))
                  (.node 127 (.leaf (.base .mret)) (.leaf (.base (.csrrs t0 x0 CSR_MCAUSE)))))))
            (.node 132
              (.node 130
                (.node 129 (.leaf (.base (.blt t0 x0 128#13))) (.leaf (.base (.addi t0 t0 0xFF8#12))))
                (.node 131 (.leaf (.base (.bne t0 x0 404#13))) (.leaf (.base (.csrrs t2 x0 CSR_MEPC)))))
              (.node 134
                (.node 133 (.leaf (.base (.addi t2 t2 4#12))) (.leaf (.base (.csrrw x0 t2 CSR_MEPC))))
                (.node 135
                  (.leaf (.base (.addi t1 a7 0xFFD#12)))
                  (.node 136 (.leaf (.base (.csrrs t2 x0 CSR_SATP))) (.leaf (.base (.andi t2 t2 1#12)))))))))))
    (.node 206
      (.node 171
        (.node 154
          (.node 145
            (.node 141
              (.node 139
                (.node 138 (.leaf (.base (.bne t1 t2 368#13))) (.leaf (.base (.auipc t0 1#20))))
                (.node 140 (.leaf (.base (.addi t0 t0 (-552#12)))) (.leaf (.base (.ld t3 t0 0x020#12)))))
              (.node 143
                (.node 142 (.leaf (.base (.ld t4 t0 0x028#12))) (.leaf (.base (.bne t1 x0 216#13))))
                (.node 144 (.leaf (.base (.addi t5 a0 0#12))) (.leaf (.base (.addi t6 x0 0xFFF#12))))))
            (.node 149
              (.node 147
                (.node 146 (.leaf (.base (.srli t6 t6 3#6))) (.leaf (.base (.bltu t5 t6 8#13))))
                (.node 148 (.leaf (.base (.jal x0 328#21))) (.leaf (.base (.jal ra 444#21)))))
              (.node 151
                (.node 150 (.leaf (.base (.sd t0 a0 0x040#12))) (.leaf (.base (.sd t0 t1 0x048#12))))
                (.node 152
                  (.leaf (.base (.lui t0 0x10000#20)))
                  (.node 153 (.leaf (.base (.addi t1 x0 0x049#12))) (.leaf (.base (.sb t0 t1 0#12))))))))
          (.node 162
            (.node 158
              (.node 156
                (.node 155 (.leaf (.base (.addi t1 x0 0x050#12))) (.leaf (.base (.sb t0 t1 0#12))))
                (.node 157 (.leaf (.base (.addi t1 x0 0x043#12))) (.leaf (.base (.sb t0 t1 0#12)))))
              (.node 160
                (.node 159 (.leaf (.base (.addi t1 x0 0x05F#12))) (.leaf (.base (.sb t0 t1 0#12))))
                (.node 161 (.leaf (.base (.csrrw x0 x0 CSR_MIE))) (.leaf (.base (.csrrw x0 x0 CSR_MCAUSE))))))
            (.node 166
              (.node 164
                (.node 163 (.leaf (.base (.csrrw x0 x0 CSR_MTVAL))) (.leaf (.base (.lui t0 0x80002#20))))
                (.node 165 (.leaf (.base (.slli t0 t0 32#6))) (.leaf (.base (.lui t1 0x00080#20)))))
              (.node 168
                (.node 167 (.leaf (.base (.or t0 t0 t1))) (.leaf (.base (.ori t0 t0 0x00B#12))))
                (.node 169
                  (.leaf (.base (.csrrw x0 t0 CSR_SATP)))
                  (.node 170 (.leaf (.sfenceVma x0 x0)) (.leaf (.base (.lui t0 4#20)))))))))
        (.node 188
          (.node 179
            (.node 175
              (.node 173
                (.node 172 (.leaf (.base (.csrrw x0 t0 CSR_MEPC))) (.leaf (.base (.addi sp x0 0#12))))
                (.node 174 (.leaf (.base (.addi gp x0 0#12))) (.leaf (.base (.addi tp x0 0#12)))))
              (.node 177
                (.node 176 (.leaf (.base (.addi s0 x0 0#12))) (.leaf (.base (.addi s1 x0 0#12))))
                (.node 178 (.leaf (.base (.addi a0 x0 0#12))) (.leaf (.base (.addi a1 x0 0#12))))))
            (.node 183
              (.node 181
                (.node 180 (.leaf (.base (.addi a2 x0 0#12))) (.leaf (.base (.addi a3 x0 0#12))))
                (.node 182 (.leaf (.base (.addi a4 x0 0#12))) (.leaf (.base (.addi a5 x0 0#12)))))
              (.node 185
                (.node 184 (.leaf (.base (.addi a6 x0 0#12))) (.leaf (.base (.addi a7 x0 0#12))))
                (.node 186
                  (.leaf (.base (.addi s2 x0 0#12)))
                  (.node 187 (.leaf (.base (.addi s3 x0 0#12))) (.leaf (.base (.addi s4 x0 0#12))))))))
          (.node 197
            (.node 192
              (.node 190
                (.node 189 (.leaf (.base (.addi s5 x0 0#12))) (.leaf (.base (.addi s6 x0 0#12))))
                (.node 191 (.leaf (.base (.addi s7 x0 0#12))) (.leaf (.base (.addi s8 x0 0#12)))))
              (.node 194
                (.node 193 (.leaf (.base (.addi s9 x0 0#12))) (.leaf (.base (.addi s10 x0 0#12))))
                (.node 195
                  (.leaf (.base (.addi s11 x0 0#12)))
                  (.node 196 (.leaf (.base (.jal x0 100#21))) (.leaf (.base (.ld t5 t0 0x040#12)))))))
            (.node 201
              (.node 199
                (.node 198 (.leaf (.base (.xor t5 t5 a0))) (.leaf (.base (.ld t0 t0 0x048#12))))
                (.node 200 (.leaf (.base (.addi t6 x0 0xFFF#12))) (.leaf (.base (.srli t6 t6 3#6)))))
              (.node 203
                (.node 202 (.leaf (.base (.bltu t5 t6 8#13))) (.leaf (.base (.jal x0 108#21))))
                (.node 204
                  (.leaf (.base (.jal ra 224#21)))
                  (.node 205 (.leaf (.base (.bne t1 t0 20#13))) (.leaf (.base (.addi a0 x0 1#12))))))))))
      (.node 240
        (.node 223
          (.node 214
            (.node 210
              (.node 208
                (.node 207 (.leaf (.base (.lui t2 0x5F434#20))) (.leaf (.base (.addi t2 t2 0x14D#12))))
                (.node 209 (.leaf (.base (.jal x0 16#21))) (.leaf (.base (.addi a0 x0 0#12)))))
              (.node 212
                (.node 211 (.leaf (.base (.lui t2 0x5F4A4#20))) (.leaf (.base (.addi t2 t2 0x552#12))))
                (.node 213 (.leaf (.base (.lui t1 0x10000#20))) (.leaf (.base (.sb t1 t2 0#12))))))
            (.node 218
              (.node 216
                (.node 215 (.leaf (.base (.srli t2 t2 8#6))) (.leaf (.base (.sb t1 t2 0#12))))
                (.node 217 (.leaf (.base (.srli t2 t2 8#6))) (.leaf (.base (.sb t1 t2 0#12)))))
              (.node 220
                (.node 219 (.leaf (.base (.srli t2 t2 8#6))) (.leaf (.base (.sb t1 t2 0#12))))
                (.node 221
                  (.leaf (.base (.addi t3 x0 0#12)))
                  (.node 222 (.leaf (.base (.addi t4 x0 0#12))) (.leaf (.base (.addi t5 x0 0#12))))))))
          (.node 231
            (.node 227
              (.node 225
                (.node 224 (.leaf (.base (.addi t6 x0 0#12))) (.leaf (.base (.addi ra x0 0#12))))
                (.node 226 (.leaf (.base (.addi t0 x0 0#12))) (.leaf (.base (.addi t1 x0 0#12)))))
              (.node 229
                (.node 228 (.leaf (.base (.addi t2 x0 0#12))) (.leaf (.base .mret)))
                (.node 230 (.leaf (.base (.addi a0 x0 0xFFF#12))) (.leaf (.base (.jal x0 (-40#21)))))))
            (.node 235
              (.node 233
                (.node 232 (.leaf (.base (.csrrs t2 x0 CSR_SATP))) (.leaf (.base (.andi t2 t2 1#12))))
                (.node 234 (.leaf (.base (.beq t2 x0 (-292#13)))) (.leaf (.base (.addi t0 t0 0xFFB#12)))))
              (.node 237
                (.node 236 (.leaf (.base (.bne t0 x0 52#13))) (.leaf (.base (.csrrs t0 x0 CSR_MEPC))))
                (.node 238
                  (.leaf (.base (.addi t0 t0 4#12)))
                  (.node 239 (.leaf (.base (.csrrw x0 t0 CSR_MEPC))) (.leaf (.base (.lui t0 0x10000#20)))))))))
        (.node 257
          (.node 248
            (.node 244
              (.node 242
                (.node 241 (.leaf (.base (.addi t1 x0 0x04D#12))) (.leaf (.base (.sb t0 t1 0#12))))
                (.node 243 (.leaf (.base (.sb t0 t1 0#12))) (.leaf (.base (.addi t1 x0 0x055#12)))))
              (.node 246
                (.node 245 (.leaf (.base (.sb t0 t1 0#12))) (.leaf (.base (.addi t1 x0 0x05F#12))))
                (.node 247 (.leaf (.base (.sb t0 t1 0#12))) (.leaf (.base (.jal x0 (-92#21)))))))
            (.node 252
              (.node 250
                (.node 249 (.leaf (.base (.addi t0 t0 8#12))) (.leaf (.base (.bne t0 x0 32#13))))
                (.node 251 (.leaf (.base (.lui t1 0x10000#20))) (.leaf (.base (.addi t2 x0 0x04F#12)))))
              (.node 254
                (.node 253 (.leaf (.base (.sb t1 t2 0#12))) (.leaf (.base (.addi t2 x0 0x04B#12))))
                (.node 255
                  (.leaf (.base (.sb t1 t2 0#12)))
                  (.node 256 (.leaf (.base (.addi t2 x0 0x00A#12))) (.leaf (.base (.sb t1 t2 0#12))))))))
          (.node 266
            (.node 261
              (.node 259
                (.node 258 (.leaf (.base .wfi)) (.leaf (.base (.jal x0 (-4#21)))))
                (.node 260 (.leaf (.base (.addi t6 x0 0xFFF#12))) (.leaf (.base (.srli t6 t6 3#6)))))
              (.node 263
                (.node 262 (.leaf (.mul t1 t3 t5)) (.leaf (.mulhu t2 t3 t5)))
                (.node 264
                  (.leaf (.base (.slli t2 t2 3#6)))
                  (.node 265 (.leaf (.base (.srli t5 t1 61#6))) (.leaf (.base (.or t2 t2 t5)))))))
            (.node 270
              (.node 268
                (.node 267 (.leaf (.base (.and t1 t1 t6))) (.leaf (.base (.add t1 t1 t2))))
                (.node 269 (.leaf (.base (.add t1 t1 t4))) (.leaf (.base (.srli t2 t1 61#6)))))
              (.node 272
                (.node 271 (.leaf (.base (.and t1 t1 t6))) (.leaf (.base (.add t1 t1 t2))))
                (.node 273
                  (.leaf (.base (.bltu t1 t6 8#13)))
                  (.node 274 (.leaf (.base (.sub t1 t1 t6))) (.leaf (.base (.jalr x0 ra 0#12)))))))))))

theorem rom_length : bootStage3PreemptStrictRom.length = 275 := by decide +kernel

/-- Physical address of instruction `i` in `bootStage3PreemptStrictRom`. -/
def pcOf (i : Nat) : BitVec 64 := 0x80000000#64 + BitVec.ofNat 64 (4 * i)

def romArr : Array (BitVec 32) := bootStage3PreemptStrictRom.toArray
def romWord (i : Nat) : BitVec 32 := romArr.getD i 0#32

def romInstr (i : Nat) : Option Stage3Instr :=
  bif (i / 275).beq 0 then some (romTree.get i) else none

private theorem romInstr_eq_decode : ∀ i : Fin 275, romInstr i.val = some (decodeStage3 (romWord i.val)) := by
  decide +kernel

private theorem romWord_118 : romWord 118 = encLd t1 t1 0xFF8#12 := by decide +kernel
private theorem romWord_120 : romWord 120 = encSd t0 t1 0#12 := by decide +kernel
private theorem romWord_126 : romWord 126 = encMret := by decide +kernel
private theorem romWord_228 : romWord 228 = encMret := by decide +kernel

/-- The 6 Sv39 page-table pages (`0x8000_8000..0x8000_DFFF`, 3,072 PTEs). -/
def inPtPages (a : BitVec 64) : Bool := 0x80008000#64 <= a && a <= 0x8000DFFF#64

/-- Bytes belonging to `bootStage3PreemptStrictRom` (`0x8000_0000..0x8000_044B`). -/
def inRomBytes (a : BitVec 64) : Bool := 0x80000000#64 <= a && a < 0x8000044C#64

/-- Fixed Vault bytes written by boot: canary (`1000`), `K1` (`1020..1027`), `K2` (`1028..102F`). -/
def inVaultFixed (a : BitVec 64) : Bool :=
  a == STAGE3_VAULT_CANARY_ADDR ||
  (STAGE3_VAULT_K1_ADDR <= a && a < STAGE3_VAULT_K1_ADDR + 8#64) ||
  (STAGE3_VAULT_K2_ADDR <= a && a < STAGE3_VAULT_K2_ADDR + 8#64)

/-- The 16-byte Vault IPC mailbox (`0x8000_1040..0x8000_104F`). -/
def inMailbox (a : BitVec 64) : Bool := 0x80001040#64 <= a && a <= 0x8000104F#64

/-- Reset-time assumption: ONLY the 1,100 bytes of `bootStage3PreemptStrictRom` at `0x8000_0000` are fixed.
    ALL other bytes of DRAM (Vault, Domain A, Domain B, spare pages 6/7/14/15, unused tail of page 0, and
    all 6 Sv39 page-table pages 8..13) are completely arbitrary. -/
def RomLoaded (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ i, i < 275 → readU32 m (pcOf i) = romWord i

/-- Memory with `bootStage3PreemptStrictRom` loaded at `0x8000_0000` and arbitrary contents `bg` elsewhere. -/
def overlayRom (bg : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun a =>
    match loadWordListByte MROM_BASE bootStage3PreemptStrictRom a with
    | some b => b
    | none => bg a

private theorem loadWordListByte_romWord (i : Nat) (hi : i < 275) (j : Nat) (hj : j < 4) :
    loadWordListByte MROM_BASE bootStage3PreemptStrictRom (pcOf i + BitVec.ofNat 64 j) =
      some (((romWord i) >>> (8 * j)).extractLsb' 0 8) := by
  have key : ∀ idx : Fin 275, ∀ b : Fin 4,
      loadWordListByte MROM_BASE bootStage3PreemptStrictRom (pcOf idx.val + BitVec.ofNat 64 b.val) =
        some (((romWord idx.val) >>> (8 * b.val)).extractLsb' 0 8) := by
    decide +kernel
  exact key ⟨i, hi⟩ ⟨j, hj⟩

theorem overlayRom_loaded (bg : BitVec 64 → BitVec 8) : RomLoaded (overlayRom bg) := by
  intro i hi
  have h0 := loadWordListByte_romWord i hi 0 (by decide)
  rw [BitVec.add_zero] at h0
  have h1 := loadWordListByte_romWord i hi 1 (by decide)
  have h2 := loadWordListByte_romWord i hi 2 (by decide)
  have h3 := loadWordListByte_romWord i hi 3 (by decide)
  unfold readU32 overlayRom
  rw [h0, h1, h2, h3]
  generalize romWord i = w
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  repeat' split
  all_goals (try rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

theorem overlayRom_outside (bg : BitVec 64 → BitVec 8) {a : BitVec 64} (ha : inRomBytes a = false) :
    overlayRom bg a = bg a := by
  unfold inRomBytes at ha
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at ha
  have hNone : loadWordListByte MROM_BASE bootStage3PreemptStrictRom a = none := by
    unfold loadWordListByte
    split
    · rfl
    · rename_i hlt
      have hge : 0x80000000 ≤ a.toNat := by
        simp only [BitVec.lt_def] at hlt
        change ¬ a.toNat < 0x80000000 at hlt; omega
      have hsub : (a - MROM_BASE).toNat = a.toNat - 0x80000000 :=
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge)
      dsimp only
      rw [hsub, List.getElem?_eq_none (by rw [rom_length]; omega)]
  unfold overlayRom; rw [hNone]

/-- Memory with all 6 Sv39 page-table pages zeroed and all other bytes preserved from `m`. -/
def zeroPtRange (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  fun a => if inPtPages a then 0#8 else m a

/-- Domain A Sv39 page-table entries (`0x8000_8000..0x8000_A01F`) written onto `m`. -/
def bootPtAMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := writeU64 m 0x80008000#64 PTE_DOMA_L2
  let m := writeU64 m 0x80009000#64 PTE_DOMA_L1
  let m := writeU64 m 0x8000A010#64 PTE_DOMA_CODE
  writeU64 m 0x8000A018#64 PTE_DOMA_DATA

/-- Domain B Sv39 page-table entries (`0x8000_B000..0x8000_D02F`) written onto `m`. -/
def bootPtBMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := writeU64 m DOMB_L2_ADDR PTE_DOMB_L2
  let m := writeU64 m DOMB_L1_ADDR PTE_DOMB_L1
  let m := writeU64 m (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE
  let m := writeU64 m (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA
  writeU64 m (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT

/-- Vault canary, MAC keys `K1`/`K2`, and initial sentinel mailbox `(0, SENTINEL_TAG)` written onto `m`. -/
def bootVaultMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := writeByte m STAGE3_VAULT_CANARY_ADDR 0xA5#8
  let m := writeU64 m STAGE3_VAULT_K1_ADDR STAGE3_WC_K1
  let m := writeU64 m STAGE3_VAULT_K2_ADDR STAGE3_WC_K2
  let m := writeU64 m STAGE3_IPC_MSG_ADDR 0#64
  writeU64 m STAGE3_IPC_TAG_ADDR SENTINEL_TAG

/-- Exact memory produced by the boot sequence on top of arbitrary initial RAM `m`. -/
def bootInitMem (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  bootVaultMem (bootPtBMem (bootPtAMem (zeroPtRange m)))

/-- Canonical page-table memory on `0x8000_8000..0x8000_DFFF` (independent of initial RAM). -/
def cleanPtMem : BitVec 64 → BitVec 8 :=
  let m : BitVec 64 → BitVec 8 := fun _ => 0#8
  let m := writeU64 m 0x80008000#64 PTE_DOMA_L2
  let m := writeU64 m 0x80009000#64 PTE_DOMA_L1
  let m := writeU64 m 0x8000A010#64 PTE_DOMA_CODE
  let m := writeU64 m 0x8000A018#64 PTE_DOMA_DATA
  let m := writeU64 m DOMB_L2_ADDR PTE_DOMB_L2
  let m := writeU64 m DOMB_L1_ADDR PTE_DOMB_L1
  let m := writeU64 m (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE
  let m := writeU64 m (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA
  writeU64 m (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT

/-! ### Flat 31-register overlay (O(1) single-step reduction even with `r`-fvar) -/

/-- Overlay register file: `none` delegates to initial concrete `r0`, `some v` holds an explicit value.
    Using 31 flat fields guarantees every `r.set t0 v` and `r.get? t0` reduces in O(1) steps with zero
    tree-branch blowup, even when `r` is a free variable. -/
structure Regs32 where
  r1  : Option (BitVec 64) := none
  r2  : Option (BitVec 64) := none
  r3  : Option (BitVec 64) := none
  r4  : Option (BitVec 64) := none
  r5  : Option (BitVec 64) := none
  r6  : Option (BitVec 64) := none
  r7  : Option (BitVec 64) := none
  r8  : Option (BitVec 64) := none
  r9  : Option (BitVec 64) := none
  r10 : Option (BitVec 64) := none
  r11 : Option (BitVec 64) := none
  r12 : Option (BitVec 64) := none
  r13 : Option (BitVec 64) := none
  r14 : Option (BitVec 64) := none
  r15 : Option (BitVec 64) := none
  r16 : Option (BitVec 64) := none
  r17 : Option (BitVec 64) := none
  r18 : Option (BitVec 64) := none
  r19 : Option (BitVec 64) := none
  r20 : Option (BitVec 64) := none
  r21 : Option (BitVec 64) := none
  r22 : Option (BitVec 64) := none
  r23 : Option (BitVec 64) := none
  r24 : Option (BitVec 64) := none
  r25 : Option (BitVec 64) := none
  r26 : Option (BitVec 64) := none
  r27 : Option (BitVec 64) := none
  r28 : Option (BitVec 64) := none
  r29 : Option (BitVec 64) := none
  r30 : Option (BitVec 64) := none
  r31 : Option (BitVec 64) := none

def Regs32.empty : Regs32 := {}

/-- Register overlay with `x1..x31` explicitly set to `some 0#64`. -/
def Regs32.allZero : Regs32 :=
  { r1 := some 0#64, r2 := some 0#64, r3 := some 0#64, r4 := some 0#64, r5 := some 0#64,
    r6 := some 0#64, r7 := some 0#64, r8 := some 0#64, r9 := some 0#64, r10 := some 0#64,
    r11 := some 0#64, r12 := some 0#64, r13 := some 0#64, r14 := some 0#64, r15 := some 0#64,
    r16 := some 0#64, r17 := some 0#64, r18 := some 0#64, r19 := some 0#64, r20 := some 0#64,
    r21 := some 0#64, r22 := some 0#64, r23 := some 0#64, r24 := some 0#64, r25 := some 0#64,
    r26 := some 0#64, r27 := some 0#64, r28 := some 0#64, r29 := some 0#64, r30 := some 0#64,
    r31 := some 0#64 }

def Regs32.get? (rf : Regs32) (r : BitVec 5) : Option (BitVec 64) :=
  match rf with
  | ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ =>
    let n := r.toNat
    (bif (n / 16).beq 0 then (bif (n / 8).beq 0 then (bif (n / 4).beq 0 then (bif (n / 2).beq 0 then (bif (n / 1).beq 0 then some 0#64 else r1) else (bif (n / 3).beq 0 then r2 else r3)) else (bif (n / 6).beq 0 then (bif (n / 5).beq 0 then r4 else r5) else (bif (n / 7).beq 0 then r6 else r7))) else (bif (n / 12).beq 0 then (bif (n / 10).beq 0 then (bif (n / 9).beq 0 then r8 else r9) else (bif (n / 11).beq 0 then r10 else r11)) else (bif (n / 14).beq 0 then (bif (n / 13).beq 0 then r12 else r13) else (bif (n / 15).beq 0 then r14 else r15)))) else (bif (n / 24).beq 0 then (bif (n / 20).beq 0 then (bif (n / 18).beq 0 then (bif (n / 17).beq 0 then r16 else r17) else (bif (n / 19).beq 0 then r18 else r19)) else (bif (n / 22).beq 0 then (bif (n / 21).beq 0 then r20 else r21) else (bif (n / 23).beq 0 then r22 else r23))) else (bif (n / 28).beq 0 then (bif (n / 26).beq 0 then (bif (n / 25).beq 0 then r24 else r25) else (bif (n / 27).beq 0 then r26 else r27)) else (bif (n / 30).beq 0 then (bif (n / 29).beq 0 then r28 else r29) else (bif (n / 31).beq 0 then r30 else r31)))))

def Regs32.eval (r0 : BitVec 5 → BitVec 64) (rf : Regs32) (r : BitVec 5) : BitVec 64 :=
  match rf.get? r with
  | some v => v
  | none => r0 r

def Regs32.set (rf : Regs32) (r : BitVec 5) (v : BitVec 64) : Regs32 :=
  match rf with
  | ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31⟩ =>
    let n := r.toNat
    (bif (n / 16).beq 0 then (bif (n / 8).beq 0 then (bif (n / 4).beq 0 then (bif (n / 2).beq 0 then (bif (n / 1).beq 0 then Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31 else (Regs32.mk (some v) r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)) else (bif (n / 3).beq 0 then (Regs32.mk r1 (some v) r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 (some v) r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31))) else (bif (n / 6).beq 0 then (bif (n / 5).beq 0 then (Regs32.mk r1 r2 r3 (some v) r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 (some v) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)) else (bif (n / 7).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 (some v) r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 (some v) r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)))) else (bif (n / 12).beq 0 then (bif (n / 10).beq 0 then (bif (n / 9).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 (some v) r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 (some v) r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)) else (bif (n / 11).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 (some v) r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 (some v) r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31))) else (bif (n / 14).beq 0 then (bif (n / 13).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 (some v) r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 (some v) r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)) else (bif (n / 15).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 (some v) r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 (some v) r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31))))) else (bif (n / 24).beq 0 then (bif (n / 20).beq 0 then (bif (n / 18).beq 0 then (bif (n / 17).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 (some v) r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 (some v) r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)) else (bif (n / 19).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 (some v) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 (some v) r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31))) else (bif (n / 22).beq 0 then (bif (n / 21).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 (some v) r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 (some v) r22 r23 r24 r25 r26 r27 r28 r29 r30 r31)) else (bif (n / 23).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 (some v) r23 r24 r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 (some v) r24 r25 r26 r27 r28 r29 r30 r31)))) else (bif (n / 28).beq 0 then (bif (n / 26).beq 0 then (bif (n / 25).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 (some v) r25 r26 r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 (some v) r26 r27 r28 r29 r30 r31)) else (bif (n / 27).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 (some v) r27 r28 r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 (some v) r28 r29 r30 r31))) else (bif (n / 30).beq 0 then (bif (n / 29).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 (some v) r29 r30 r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 (some v) r30 r31)) else (bif (n / 31).beq 0 then (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 (some v) r31) else (Regs32.mk r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 (some v)))))))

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

theorem Regs32.eval_empty (r0 : BitVec 5 → BitVec 64) (h0 : r0 0#5 = 0#64) (i : BitVec 5) :
    Regs32.empty.eval r0 i = r0 i := by
  rcases bv5_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact h0.symm
  all_goals rfl

theorem Regs32.eval_allZero (r0 : BitVec 5 → BitVec 64) (i : BitVec 5) :
    Regs32.allZero.eval r0 i = 0#64 := by
  rcases bv5_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

theorem Regs32.eval_of_get? (r0 : BitVec 5 → BitVec 64) (rf : Regs32) {i : BitVec 5} {v : BitVec 64}
    (h : rf.get? i = some v) : rf.eval r0 i = v := by
  unfold Regs32.eval; rw [h]

private theorem Regs32.get?_set (rf : Regs32) (rd k : BitVec 5) (v : BitVec 64) :
    (rf.set rd v).get? k = if rd == 0#5 then rf.get? k else if k == rd then some v else rf.get? k := by
  rcases rf
  rcases bv5_cases rd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
  rcases bv5_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

theorem Regs32.eval_set (r0 : BitVec 5 → BitVec 64) (rf : Regs32) (rd k : BitVec 5) (v : BitVec 64) :
    (rf.set rd v).eval r0 k = if rd == 0#5 then rf.eval r0 k else if k == rd then v else rf.eval r0 k := by
  unfold Regs32.eval
  rw [Regs32.get?_set]
  cases h1 : (rd == 0#5) <;> cases h2 : (k == rd) <;> simp_all

def CAUSE_LOAD_ACCESS_FAULT : BitVec 64 := 5#64

/-! ### Recorded memory writes (zero `mem`-fvar reduction) -/

inductive MemWrite where
  | u64 (va val : BitVec 64)
  | byte (va : BitVec 64) (b : BitVec 8)

def applyWrites (base : BitVec 64 → BitVec 8) : List MemWrite → (BitVec 64 → BitVec 8)
  | [] => base
  | .u64 va val :: ws => writeU64 (applyWrites base ws) va val
  | .byte va b :: ws => writeByte (applyWrites base ws) va b

private theorem applyWrites_append (base : BitVec 64 → BitVec 8) (ws1 ws2 : List MemWrite) :
    applyWrites base (ws1 ++ ws2) = applyWrites (applyWrites base ws2) ws1 := by
  induction ws1 with
  | nil => rfl
  | cons w ws ih => cases w <;> simp only [List.cons_append, applyWrites, ih]

private def bootWrites : List MemWrite :=
  [ .u64 STAGE3_IPC_TAG_ADDR SENTINEL_TAG
  , .u64 STAGE3_IPC_MSG_ADDR 0#64
  , .u64 STAGE3_VAULT_K2_ADDR STAGE3_WC_K2
  , .u64 STAGE3_VAULT_K1_ADDR STAGE3_WC_K1
  , .byte STAGE3_VAULT_CANARY_ADDR 0xA5#8
  , .u64 (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT
  , .u64 (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA
  , .u64 (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE
  , .u64 DOMB_L1_ADDR PTE_DOMB_L1
  , .u64 DOMB_L2_ADDR PTE_DOMB_L2
  , .u64 0x8000A018#64 PTE_DOMA_DATA
  , .u64 0x8000A010#64 PTE_DOMA_CODE
  , .u64 0x80009000#64 PTE_DOMA_L1
  , .u64 0x80008000#64 PTE_DOMA_L2 ]

private theorem applyWrites_bootWrites (mem : BitVec 64 → BitVec 8) :
    applyWrites (zeroPtRange mem) bootWrites = bootInitMem mem := rfl

/-! ### Symbolic M-mode state & verified step evaluator -/

structure MSym where
  pcIdx    : Nat
  regs     : Regs32
  writes   : List MemWrite
  uartTx   : List (BitVec 8)
  k1       : Option (BitVec 64)
  k2       : Option (BitVec 64)
  mbMsg    : Option (BitVec 64)
  mbTag    : Option (BitVec 64)
  mstatus  : BitVec 64
  mtvec    : BitVec 64
  mepc     : BitVec 64
  mcause   : BitVec 64
  mtval    : BitVec 64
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

/-- `s.Matches r0 mem0 uart0 m`: concrete `ClintState` `m` is in M-mode and agrees with symbolic
    overlay `s` applied on top of base registers `r0`, base memory `mem0`, and base UART `uart0`. -/
structure MSym.Matches (s : MSym) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
    (uart0 : List (BitVec 8)) (m : ClintState) : Prop where
  priv     : m.irq.base.privMode = PRIV_M
  pc       : m.irq.base.pc = pcOf s.pcIdx
  regs     : ∀ r, m.irq.base.regs r = s.regs.eval r0 r
  mem      : m.irq.base.mem = applyWrites mem0 s.writes
  rom      : RomLoaded (applyWrites mem0 s.writes)
  uart     : m.irq.base.uartTx = uart0 ++ s.uartTx
  k1Ok     : ∀ v, s.k1 = some v → readU64 (applyWrites mem0 s.writes) STAGE3_VAULT_K1_ADDR = v
  k2Ok     : ∀ v, s.k2 = some v → readU64 (applyWrites mem0 s.writes) STAGE3_VAULT_K2_ADDR = v
  mbMsgOk  : ∀ v, s.mbMsg = some v → readU64 (applyWrites mem0 s.writes) STAGE3_IPC_MSG_ADDR = v
  mbTagOk  : ∀ v, s.mbTag = some v → readU64 (applyWrites mem0 s.writes) STAGE3_IPC_TAG_ADDR = v
  mstatus  : m.irq.base.mstatus = s.mstatus
  mieOff   : s.mstatus.getLsbD 3 = false
  mprvOff  : s.mstatus.getLsbD 17 = false
  mtvec    : m.irq.base.mtvec = s.mtvec
  mepc     : m.irq.base.mepc = s.mepc
  mcause   : m.irq.base.mcause = s.mcause
  mtval    : m.irq.base.mtval = s.mtval
  satp     : m.irq.base.satp = s.satp
  pmpcfg0  : m.irq.base.pmpcfg0 = s.pmpcfg0
  pmpaddr0 : m.irq.base.pmpaddr0 = s.pmpaddr0
  pmpaddr1 : m.irq.base.pmpaddr1 = s.pmpaddr1
  pmpaddr2 : m.irq.base.pmpaddr2 = s.pmpaddr2
  pmpaddr3 : m.irq.base.pmpaddr3 = s.pmpaddr3
  pmpaddr4 : m.irq.base.pmpaddr4 = s.pmpaddr4
  pmpaddr5 : m.irq.base.pmpaddr5 = s.pmpaddr5
  pmpaddr6 : m.irq.base.pmpaddr6 = s.pmpaddr6
  pmpaddr7 : m.irq.base.pmpaddr7 = s.pmpaddr7
  pmpOk    : s.pmpcfg0 = 0#64 ∨ stage3PmpActive m.irq.base
  mie      : m.irq.mie = s.mie
  soft     : m.irq.soft = 0#64
  msip     : m.msip = 0#1
  halted   : m.irq.base.halted = s.halted
  trapped  : m.irq.base.trapped = false

private inductive CsrKind
  | mie | mtvec | mepc | mcause | mtval | satp | pmpcfg0
  | pmpaddr (idx : Fin 8)

private def CsrKind.addr : CsrKind → BitVec 12
  | .mie => CSR_MIE
  | .mtvec => CSR_MTVEC
  | .mepc => CSR_MEPC
  | .mcause => CSR_MCAUSE
  | .mtval => CSR_MTVAL
  | .satp => CSR_SATP
  | .pmpcfg0 => CSR_PMPCFG0
  | .pmpaddr ⟨0, _⟩ => CSR_PMPADDR0
  | .pmpaddr ⟨1, _⟩ => CSR_PMPADDR1
  | .pmpaddr ⟨2, _⟩ => CSR_PMPADDR2
  | .pmpaddr ⟨3, _⟩ => CSR_PMPADDR3
  | .pmpaddr ⟨4, _⟩ => CSR_PMPADDR4
  | .pmpaddr ⟨5, _⟩ => CSR_PMPADDR5
  | .pmpaddr ⟨6, _⟩ => CSR_PMPADDR6
  | .pmpaddr ⟨7, _⟩ => CSR_PMPADDR7

private def classifyCsr (csr : BitVec 12) : Option CsrKind :=
  match csr.toNat with
  | 0x304 => some .mie
  | 0x305 => some .mtvec
  | 0x341 => some .mepc
  | 0x342 => some .mcause
  | 0x343 => some .mtval
  | 0x180 => some .satp
  | 0x3A0 => some .pmpcfg0
  | 0x3B0 => some (.pmpaddr 0)
  | 0x3B1 => some (.pmpaddr 1)
  | 0x3B2 => some (.pmpaddr 2)
  | 0x3B3 => some (.pmpaddr 3)
  | 0x3B4 => some (.pmpaddr 4)
  | 0x3B5 => some (.pmpaddr 5)
  | 0x3B6 => some (.pmpaddr 6)
  | 0x3B7 => some (.pmpaddr 7)
  | _ => none

private theorem classifyCsr_eq {csr : BitVec 12} {k : CsrKind} (h : classifyCsr csr = some k) :
    csr = k.addr := by
  unfold classifyCsr at h
  split at h <;> cases h <;> apply BitVec.eq_of_toNat_eq <;> assumption

private def setPmpAddr (s : MSym) (idx : Fin 8) (v : BitVec 64) : MSym :=
  match s with
  | { pcIdx, .. } =>
    match idx with
    | ⟨0, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr0 := v }
    | ⟨1, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr1 := v }
    | ⟨2, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr2 := v }
    | ⟨3, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr3 := v }
    | ⟨4, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr4 := v }
    | ⟨5, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr5 := v }
    | ⟨6, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr6 := v }
    | ⟨7, _⟩ => { s with pcIdx := pcIdx + 1, pmpaddr7 := v }

private def csrrwStep (s : MSym) (rd a : BitVec 5) (csr : BitVec 12) : Option MSym :=
  match s with
  | { pcIdx, regs, mtvec, satp, pmpcfg0, pmpaddr0, pmpaddr1, pmpaddr2, pmpaddr3, pmpaddr4, pmpaddr5, pmpaddr6, pmpaddr7, .. } =>
    if rd != 0#5 then none
    else match regs.get? a with
    | none => none
    | some v =>
      match classifyCsr csr with
      | some .mie => some { s with pcIdx := pcIdx + 1, mie := v &&& MIE_FIELDS }
      | some .mtvec => some { s with pcIdx := pcIdx + 1, mtvec := legalTvec mtvec v }
      | some .mepc => some { s with pcIdx := pcIdx + 1, mepc := legalEpc v }
      | some .mcause => some { s with pcIdx := pcIdx + 1, mcause := v }
      | some .mtval => some { s with pcIdx := pcIdx + 1, mtval := v }
      | some .satp => some { s with pcIdx := pcIdx + 1, satp := legalSatp satp v }
      | some .pmpcfg0 =>
        let ncfg := writePmpCfg0Locked pmpcfg0 v
        if ncfg == STAGE3_PMPCFG0 && pmpaddr0 == STAGE3_PMPADDR0 && pmpaddr1 == STAGE3_PMPADDR1 &&
           pmpaddr2 == STAGE3_PMPADDR2 && pmpaddr3 == STAGE3_PMPADDR3 && pmpaddr4 == STAGE3_PMPADDR4 &&
           pmpaddr5 == STAGE3_PMPADDR5 && pmpaddr6 == STAGE3_PMPADDR6 && pmpaddr7 == STAGE3_PMPADDR7 then
          some { s with pcIdx := pcIdx + 1, pmpcfg0 := ncfg }
        else none
      | some (.pmpaddr idx) =>
        if pmpcfg0 == 0#64 then some (setPmpAddr s idx (v &&& 0x003FFFFFFFFFFFFF#64)) else none
      | none => none

private def jumpTo (s : MSym) (tgt : BitVec 64) (regs' : Regs32) : Option MSym :=
  let n := (tgt - 0x80000000#64).toNat
  bif (n / 1100).beq 0 && (n % 4).beq 0 then
    some { s with pcIdx := n / 4, regs := regs' }
  else none

private theorem sext_eq {w : Nat} (hw : 0 < w) (hw64 : w ≤ 64) (x : BitVec w) :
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
    apply BitVec.eq_of_toNat_eq
    simp only [Bool.cond_true, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  | false =>
    have hx : 2 ^ (w - 1) ≤ x.toNat := Classical.byContradiction fun hlt' => by
      have hd : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
      have : (x.toNat / 2 ^ (w - 1)).beq 0 = true := Nat.beq_eq.mpr hd
      rw [h] at this; cases this
    apply BitVec.eq_of_toNat_eq
    simp only [Bool.cond_false, BitVec.toNat_ofNat]
    have hlt64 : 2 ^ 64 - 2 ^ w + x.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, BitVec.signExtend, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond, ite_eq_right (by omega)]
    have h1 : ((x.toNat : Int) - (2 ^ w : Nat)) % (2 ^ 64 : Nat) = ((2 ^ 64 - 2 ^ w + x.toNat : Nat) : Int) := by
      rw [show ((x.toNat : Int) - (2 ^ w : Nat)) = ((2 ^ 64 - 2 ^ w + x.toNat : Nat) : Int) + (-1) * (2 ^ 64 : Nat) by omega]
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1]; exact (Int.toNat_natCast _).symm

private def sext12 (k : BitVec 12) : BitVec 64 :=
  BitVec.ofNat 64 (bif (k.toNat / 2048).beq 0 then k.toNat else 0xFFFFFFFFFFFFF000 + k.toNat)

private def sext13 (k : BitVec 13) : BitVec 64 :=
  BitVec.ofNat 64 (bif (k.toNat / 4096).beq 0 then k.toNat else 0xFFFFFFFFFFFFE000 + k.toNat)

private def sext21 (k : BitVec 21) : BitVec 64 :=
  BitVec.ofNat 64 (bif (k.toNat / 1048576).beq 0 then k.toNat else 0xFFFFFFFFFFE00000 + k.toNat)

private def sextU20 (imm : BitVec 20) : BitVec 64 :=
  BitVec.ofNat 64 (bif (imm.toNat / 0x80000).beq 0 then imm.toNat * 4096 else 0xFFFFFFFF00000000 + imm.toNat * 4096)

private theorem sext12_eq (k : BitVec 12) : sext12 k = k.signExtend 64 := sext_eq (by decide) (by decide) k
private theorem sext13_eq (k : BitVec 13) : sext13 k = k.signExtend 64 := sext_eq (by decide) (by decide) k
private theorem sext21_eq (k : BitVec 21) : sext21 k = k.signExtend 64 := sext_eq (by decide) (by decide) k
private theorem sextU20_eq (imm : BitVec 20) : sextU20 imm = (imm ++ 0#12).signExtend 64 := by
  have h := sext_eq (w := 32) (by decide) (by decide) (imm ++ 0#12)
  have hNat : (imm ++ 0#12).toNat = imm.toNat * 4096 := by
    rw [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [Nat.zero_mod, Nat.or_zero]
  unfold sextU20; rw [← h, hNat]
  have hlt : (imm.toNat / 0x80000).beq 0 = ((imm.toNat * 4096) / 2 ^ (32 - 1)).beq 0 :=
    Bool.eq_iff_iff.mpr (by simp only [Nat.beq_eq]; omega)
  rw [hlt]

private def evalAlu (pc : BitVec 64) (r : Regs32) : Stage3Instr → Option (BitVec 5 × BitVec 64)
  | .base (.auipc rd imm)  => some (rd, pc + sextU20 imm)
  | .base (.lui rd imm)    => some (rd, sextU20 imm)
  | .base (.addi rd a k)   => match r.get? a with | some va => some (rd, va + sext12 k) | none => none
  | .base (.ori rd a k)    => match r.get? a with | some va => some (rd, va ||| sext12 k) | none => none
  | .base (.andi rd a k)   => match r.get? a with
      | some va => some (rd, bif k == 1#12 then BitVec.ofNat 64 (va.toNat % 2) else va &&& sext12 k)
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

private def mStepActive (pcIdx : Nat) (regs : Regs32) (writes : List MemWrite) (uartTx : List (BitVec 8))
    (k1 k2 mbMsg mbTag : Option (BitVec 64)) (mstatus mepc mcause satp pmpcfg0 : BitVec 64) (s : MSym) : Option MSym :=
  match romInstr pcIdx with
  | none => none
  | some ins =>
    let pc := pcOf pcIdx
    match evalAlu pc regs ins with
    | some (rd, v) => some { s with pcIdx := pcIdx + 1, regs := regs.set rd v }
    | none =>
      match ins with
      | .base (.bne a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if va != vb then jumpTo s (pc + sext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.beq a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if va == vb then jumpTo s (pc + sext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.blt a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if BitVec.slt va vb then jumpTo s (pc + sext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.bltu a b off) =>
        match regs.get? a, regs.get? b with
        | some va, some vb =>
          if BitVec.ult va vb then jumpTo s (pc + sext13 off) regs else some { s with pcIdx := pcIdx + 1 }
        | _, _ => none
      | .base (.jal rd off) =>
        jumpTo s (pc + sext21 off) (regs.set rd (pc + 4#64))
      | .base (.jalr rd a imm) =>
        match regs.get? a with
        | some va => jumpTo s ((va + sext12 imm) &&& ~~~1#64) (regs.set rd (pc + 4#64))
        | none => none
      | .base (.ld rd a imm) =>
        match regs.get? a with
        | none => none
        | some va0 =>
          let va := va0 + sext12 imm
          let val? :=
            if va == STAGE3_VAULT_K1_ADDR then k1
            else if va == STAGE3_VAULT_K2_ADDR then k2
            else if va == STAGE3_IPC_MSG_ADDR then mbMsg
            else if va == STAGE3_IPC_TAG_ADDR then mbTag
            else none
          match val? with
          | none => none
          | some v => some { s with pcIdx := pcIdx + 1, regs := regs.set rd v }
      | .base (.sd a b imm) =>
        match regs.get? a, regs.get? b with
        | some va0, some vb =>
          let va := va0 + sext12 imm
          let isMb := va == STAGE3_IPC_MSG_ADDR || va == STAGE3_IPC_TAG_ADDR
          let isBoot := pmpcfg0 == 0#64 &&
            (va == STAGE3_VAULT_K1_ADDR || va == STAGE3_VAULT_K2_ADDR ||
             (((va - 0x80008000#64) >>> 12).toNat.blt 6 && ((va - 0x80008000#64).toNat % 8).beq 0))
          if isMb || isBoot then
            some { s with pcIdx := pcIdx + 1, writes := .u64 va vb :: writes, k1 := none, k2 := none, mbMsg := none, mbTag := none }
          else none
        | _, _ => none
      | .base (.sb a b imm) =>
        match regs.get? a, regs.get? b with
        | some va0, some vb =>
          let va := va0 + sext12 imm
          let byte := vb.extractLsb' 0 8
          if va == UART0_BASE then
            some { s with pcIdx := pcIdx + 1, uartTx := uartTx ++ [byte] }
          else if pmpcfg0 == 0#64 && va == STAGE3_VAULT_CANARY_ADDR then
            some { s with pcIdx := pcIdx + 1, writes := .byte va byte :: writes, k1 := none, k2 := none, mbMsg := none, mbTag := none }
          else none
        | _, _ => none
      | .base (.csrrw rd a csr) => csrrwStep s rd a csr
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

/-- Single M-mode step for all non-CLINT, non-`mret` instructions of `bootStage3PreemptStrictRom`. -/
def mStep (s : MSym) : Option MSym :=
  match s with | { pcIdx, regs, writes, uartTx, k1, k2, mbMsg, mbTag, mstatus, mepc, mcause, satp, pmpcfg0, halted, .. } => bif halted then none else mStepActive pcIdx regs writes uartTx k1 k2 mbMsg mbTag mstatus mepc mcause satp pmpcfg0 s

def mRun : Nat → MSym → Option MSym
  | 0, s => some s
  | n + 1, s => match mStep s with | some s' => mRun n s' | none => none

private theorem mRun_add : ∀ {a b : Nat} {s s1 s2 : MSym},
    mRun a s = some s1 → mRun b s1 = some s2 → mRun (a + b) s = some s2
  | 0, _, _, _, _, h1, h2 => by cases h1; rw [Nat.zero_add]; exact h2
  | a + 1, b, s, s1, s2, h1, h2 => by
    rw [Nat.succ_add]; unfold mRun at h1 ⊢
    cases hs : mStep s with
    | none => rw [hs] at h1; cases h1
    | some t => rw [hs] at h1; exact mRun_add h1 h2

/-! ### PMP and M-mode fetch helpers -/

private theorem romInstr_some {i : Nat} {ins : Stage3Instr} (h : romInstr i = some ins) :
    i < 275 ∧ decodeStage3 (romWord i) = ins := by
  unfold romInstr at h
  cases hlt : (i / 275).beq 0
  · rw [hlt] at h; cases h
  · rw [hlt] at h
    have hi : i < 275 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 275)).mp (Nat.beq_eq.mp hlt)
    have hEq := romInstr_eq_decode ⟨i, hi⟩
    unfold romInstr at hEq; dsimp only at hEq; rw [hlt] at hEq
    simp only [Bool.cond_true, Option.some.injEq] at h hEq
    exact ⟨hi, hEq.symm.trans h⟩

private theorem pcOf_bounds {i : Nat} (hi : i < 275) (j : Nat) (hj : j < 4) :
    0x80000000 ≤ (pcOf i + BitVec.ofNat 64 j).toNat ∧ (pcOf i + BitVec.ofNat 64 j).toNat < 0x8000044C := by
  unfold pcOf; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem pmp_zero_allow (st : Stage3State) (h0 : st.pmpcfg0 = 0#64) (a : BitVec 64) (mask : BitVec 8) :
    pmpAllow8 st PRIV_M a mask = true := by
  unfold pmpAllow8 pmpAllow8Raw; rw [h0]
  have hz : ∀ k : Nat, (0#64).extractLsb' k 8 = 0#8 := fun k => by apply BitVec.eq_of_toNat_eq; simp
  simp only [hz, pmpEntryMatch, BitVec.zero_ushiftRight, BitVec.zero_and]; rfl

private theorem pmp_zero_range (st : Stage3State) (h0 : st.pmpcfg0 = 0#64) (a : BitVec 64) (w : Nat)
    (hw : w = 1 ∨ w = 4 ∨ w = 8) (mask : BitVec 8) : pmpAllow8Range st PRIV_M a w mask = true := by
  have hn : PmpNapotOnly st.pmpcfg0 := by
    rw [h0]; intro i; left
    have key : ∀ idx : Fin 8, (0#64).extractLsb' (8 * idx.val) 8 >>> 3 &&& 3#8 = 0#8 := by decide
    exact key i
  rcases hw with rfl | rfl | rfl <;>
    simp [pmpAllow8Range, pmp_zero_allow st h0, pmpSplitsDword8_of_napotOnly st hn]

private theorem pmp_active_rom_or_vault (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64}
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

private theorem pmp_active_outside_dram (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64}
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

private theorem pmp_active_range_vault (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 4 ∨ w = 8) (h1 : 0x80000000 ≤ a.toNat) (h2 : a.toNat + w ≤ 0x80002000) (mask : BitVec 8) :
    pmpAllow8Range st PRIV_M a w mask = true := by
  have hb : ∀ j, j < w → 0x80000000 ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < 0x80002000 := by
    intro j hj; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 : 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80002000 := by omega
  have hnap : PmpNapotOnly st.pmpcfg0 := stage3Pmp_napotOnly st hp
  rcases hw with rfl | rfl | rfl
  · exact pmp_active_rom_or_vault st hp h0 mask
  · simp [pmpAllow8Range, pmp_active_rom_or_vault st hp h0, pmp_active_rom_or_vault st hp (hb 1 (by omega)),
          pmp_active_rom_or_vault st hp (hb 2 (by omega)), pmp_active_rom_or_vault st hp (hb 3 (by omega))]
  · simp [pmpAllow8Range, pmpSplitsDword8_of_napotOnly st hnap,
          pmp_active_rom_or_vault st hp h0, pmp_active_rom_or_vault st hp (hb 1 (by omega)),
          pmp_active_rom_or_vault st hp (hb 2 (by omega)), pmp_active_rom_or_vault st hp (hb 3 (by omega)),
          pmp_active_rom_or_vault st hp (hb 4 (by omega)), pmp_active_rom_or_vault st hp (hb 5 (by omega)),
          pmp_active_rom_or_vault st hp (hb 6 (by omega)), pmp_active_rom_or_vault st hp (hb 7 (by omega))]

private theorem pmp_active_range_low (st : Stage3State) (hp : stage3PmpActive st) {a : BitVec 64} {w : Nat}
    (hw : w = 1 ∨ w = 4 ∨ w = 8) (h2 : a.toNat + w ≤ 0x80000000) (mask : BitVec 8) :
    pmpAllow8Range st PRIV_M a w mask = true := by
  have hb : ∀ j, j < w → (a + BitVec.ofNat 64 j).toNat < 0x80000000 := by
    intro j hj; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h0 : a.toNat < 0x80000000 := by omega
  have hnap : PmpNapotOnly st.pmpcfg0 := stage3Pmp_napotOnly st hp
  rcases hw with rfl | rfl | rfl
  · exact pmp_active_outside_dram st hp h0 mask
  · simp [pmpAllow8Range, pmp_active_outside_dram st hp h0, pmp_active_outside_dram st hp (hb 1 (by omega)),
          pmp_active_outside_dram st hp (hb 2 (by omega)), pmp_active_outside_dram st hp (hb 3 (by omega))]
  · simp [pmpAllow8Range, pmpSplitsDword8_of_napotOnly st hnap,
          pmp_active_outside_dram st hp h0, pmp_active_outside_dram st hp (hb 1 (by omega)),
          pmp_active_outside_dram st hp (hb 2 (by omega)), pmp_active_outside_dram st hp (hb 3 (by omega)),
          pmp_active_outside_dram st hp (hb 4 (by omega)), pmp_active_outside_dram st hp (hb 5 (by omega)),
          pmp_active_outside_dram st hp (hb 6 (by omega)), pmp_active_outside_dram st hp (hb 7 (by omega))]

private theorem inDramRange_of_bounds {a : BitVec 64} {w : Nat} (hw : w = 1 ∨ w = 4 ∨ w = 8)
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

private theorem translate_mmode {st : Stage3State} (hM : st.privMode = PRIV_M) {va : BitVec 64} {w : Nat} {acc : MemAccess}
    (hp : pmpAllow8Range st PRIV_M va w (accessToPmpMask acc) = true) : translateStage3 st va w acc = .ok va := by
  cases st; dsimp only at hM hp; subst hM
  change (if pmpAllow8Range _ PRIV_M va w (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault) = .ok va
  rw [hp]; rfl

private theorem taken_none_mmode {m : ClintState} (hM : m.irq.base.privMode = PRIV_M)
    (hMIE : m.irq.base.mstatus.getLsbD 3 = false) (l : BitVec 3) : m.irq.taken l = none := by
  unfold IrqState.taken irqOn; rw [hM, hMIE]; rfl

private theorem pcOf_succ (i : Nat) (_hi : i < 275) : pcOf i + 4#64 = pcOf (i + 1) := by
  unfold pcOf; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem pcOf_aligned (i : Nat) (hi : i < 275) : jumpMisaligned (pcOf i) = false := by
  unfold jumpMisaligned pcOf
  have : ((0x80000000#64 + BitVec.ofNat 64 (4 * i)) &&& 3#64).toNat = 0 := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hlt : 0x80000000 + 4 * i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show 4 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt,
        show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [bne_eq_false_iff_eq]; exact BitVec.eq_of_toNat_eq this

private theorem romLoaded_writeByte {m : BitVec 64 → BitVec 8} (hr : RomLoaded m) {a : BitVec 64}
    (ha : 0x80001000 ≤ a.toNat) (v : BitVec 8) : RomLoaded (writeByte m a v) := by
  intro i hi
  have kb : ∀ j, j < 4 → writeByte m a v (pcOf i + BitVec.ofNat 64 j) = m (pcOf i + BitVec.ofNat 64 j) := by
    intro j hj; have hb := pcOf_bounds hi j hj; unfold writeByte
    have hne : (pcOf i + BitVec.ofNat 64 j == a) = false := beq_false_of_ne fun e => by subst e; omega
    rw [hne]; rfl
  have k0 := kb 0 (by decide); rw [BitVec.add_zero] at k0
  unfold readU32; rw [k0, kb 1 (by decide), kb 2 (by decide), kb 3 (by decide)]; exact hr i hi

private theorem romLoaded_writeU64 {m : BitVec 64 → BitVec 8} (hr : RomLoaded m) {a : BitVec 64}
    (ha : 0x80001000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) (v : BitVec 64) : RomLoaded (writeU64 m a v) := by
  have k : ∀ j, j < 8 → 0x80001000 ≤ (a + BitVec.ofNat 64 j).toNat := by
    intro j hj; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold writeU64
  exact romLoaded_writeByte (romLoaded_writeByte (romLoaded_writeByte (romLoaded_writeByte
    (romLoaded_writeByte (romLoaded_writeByte (romLoaded_writeByte (romLoaded_writeByte hr ha _)
      (k 1 (by decide)) _) (k 2 (by decide)) _) (k 3 (by decide)) _)
      (k 4 (by decide)) _) (k 5 (by decide)) _) (k 6 (by decide)) _) (k 7 (by decide)) _

private theorem pmp_fetch_ok {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hi : s.pcIdx < 275) :
    pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M (pcOf s.pcIdx) 4 PMP_X = true := by
  have hb := pcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
  rcases hm.pmpOk with h0 | hp
  · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 4 (.inr (.inl rfl)) _
  · exact pmp_active_range_vault _ hp (.inr (.inl rfl)) hb.1 (by omega) _

private theorem fetchWord_matches {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hi : s.pcIdx < 275) :
    PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (romWord s.pcIdx) := by
  unfold PhysProofISA.Stage3Irq.fetchWord
  have hbw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } = { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [hm.priv]; rfl
  rw [hbw, hm.pc, translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv (pmp_fetch_ok hm hi)]
  dsimp only
  have hb := pcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
  rw [inDramRange_of_bounds (.inr (.inl rfl)) hb.1 (by omega), hm.mem, hm.rom s.pcIdx hi]
  rfl

private theorem not_clint_of_dram {a : BitVec 64} (ha : 0x80000000 ≤ a.toNat) (w : Nat) : clintAt a w = none := by
  have hne : ∀ x : BitVec 64, x.toNat < 0x80000000 → a ≠ x := fun x hx e => by subst e; omega
  unfold clintAt
  repeat' (first | split | rfl | exact absurd ‹_› (hne _ (by decide)))

private theorem writeU64_outside {m : BitVec 64 → BitVec 8} {va v x : BitVec 64}
    (h : ∀ j, j < 8 → x ≠ va + BitVec.ofNat 64 j) : writeU64 m va v x = m x := by
  have hb : ∀ j, j < 8 → (x == va + BitVec.ofNat 64 j) = false := fun j hj => beq_false_of_ne (h j hj)
  have h0 := hb 0 (by decide); rw [BitVec.add_zero] at h0
  simp only [writeU64, writeByte, h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
             hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide),
             Bool.false_eq_true, ↓reduceIte]

private theorem running_mmode {st : Stage3State} (hM : st.privMode = PRIV_M)
    (hMprv : st.mstatus.getLsbD 17 = false) :
    bumpDataWalk (PhysProofISA.Stage3Clint.running st) = { st with mcycle := st.mcycle + 1 } ∧
    (bumpDataWalk (PhysProofISA.Stage3Clint.running st)).dataView = { st with mcycle := st.mcycle + 1 } := by
  have hRun : PhysProofISA.Stage3Clint.running st = { st with mcycle := st.mcycle + 1 } := by
    unfold PhysProofISA.Stage3Clint.running bumpWalk; dsimp only; rw [hM]; rfl
  have hBd : bumpDataWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpDataWalk; dsimp only; rw [effectivePriv_of_mprv hMprv, hM]; rfl
  have hDv : ({ st with mcycle := st.mcycle + 1 } : Stage3State).dataView = { st with mcycle := st.mcycle + 1 } := by
    unfold Stage3State.dataView; dsimp only; rw [effectivePriv_of_mprv hMprv]
  exact ⟨by rw [hRun, hBd], by rw [hRun, hBd, hDv]⟩

private theorem csr_priv_ok_mmode (ms : BitVec 64) (c : BitVec 12)
    (hc : c = CSR_MTVEC ∨ c = CSR_MEPC ∨ c = CSR_MCAUSE ∨ c = CSR_MTVAL ∨ c = CSR_SATP ∨
          c = CSR_PMPCFG0 ∨ c = CSR_MSTATUS ∨ c = CSR_PMPADDR0 ∨ c = CSR_PMPADDR1 ∨
          c = CSR_PMPADDR2 ∨ c = CSR_PMPADDR3 ∨ c = CSR_PMPADDR4 ∨ c = CSR_PMPADDR5 ∨
          c = CSR_PMPADDR6 ∨ c = CSR_PMPADDR7) :
    (decide (PRIV_M < csrPriv ms c) || csrReadOnly c || !csrExists c) = false := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold csrPriv csrReadOnly csrExists; first | rfl | (split <;> rfl))

private theorem fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr (.inl rfl)
  | 2, _ => exact .inr (.inr (.inl rfl))
  | 3, _ => exact .inr (.inr (.inr (.inl rfl)))
  | 4, _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 5, _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | 6, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | 7, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  | n + 8, h => omega

private theorem csrrwStep_eq (s : MSym) (rd a : BitVec 5) (csr : BitVec 12) :
    csrrwStep s rd a csr =
      (if rd != 0#5 then none
       else match s.regs.get? a with
       | none => none
       | some v =>
         match classifyCsr csr with
         | some .mie => some { s with pcIdx := s.pcIdx + 1, mie := v &&& MIE_FIELDS }
         | some .mtvec => some { s with pcIdx := s.pcIdx + 1, mtvec := legalTvec s.mtvec v }
         | some .mepc => some { s with pcIdx := s.pcIdx + 1, mepc := legalEpc v }
         | some .mcause => some { s with pcIdx := s.pcIdx + 1, mcause := v }
         | some .mtval => some { s with pcIdx := s.pcIdx + 1, mtval := v }
         | some .satp => some { s with pcIdx := s.pcIdx + 1, satp := legalSatp s.satp v }
         | some .pmpcfg0 =>
           let ncfg := writePmpCfg0Locked s.pmpcfg0 v
           if ncfg == STAGE3_PMPCFG0 && s.pmpaddr0 == STAGE3_PMPADDR0 && s.pmpaddr1 == STAGE3_PMPADDR1 &&
              s.pmpaddr2 == STAGE3_PMPADDR2 && s.pmpaddr3 == STAGE3_PMPADDR3 && s.pmpaddr4 == STAGE3_PMPADDR4 &&
              s.pmpaddr5 == STAGE3_PMPADDR5 && s.pmpaddr6 == STAGE3_PMPADDR6 && s.pmpaddr7 == STAGE3_PMPADDR7 then
             some { s with pcIdx := s.pcIdx + 1, pmpcfg0 := ncfg }
           else none
         | some (.pmpaddr idx) =>
           if s.pmpcfg0 == 0#64 then some (setPmpAddr s idx (v &&& 0x003FFFFFFFFFFFFF#64)) else none
         | none => none) := by rcases s; rfl

private theorem setPmpAddr_eq (s : MSym) (idx : Fin 8) (v : BitVec 64) :
    setPmpAddr s idx v =
      (match idx with
       | ⟨0, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr0 := v }
       | ⟨1, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr1 := v }
       | ⟨2, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr2 := v }
       | ⟨3, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr3 := v }
       | ⟨4, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr4 := v }
       | ⟨5, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr5 := v }
       | ⟨6, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr6 := v }
       | ⟨7, _⟩ => { s with pcIdx := s.pcIdx + 1, pmpaddr7 := v }) := by rcases s; rfl

private theorem csrrwStep_sound {s s' : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} {rd a : BitVec 5} {csr : BitVec 12} {i : Sample}
    (hm : s.Matches r0 mem0 uart0 m) (hH : s.halted = false) (hTaken : m.irq.taken (m.lines i) = none)
    (hFw : PhysProofISA.Stage3Irq.fetchWord m.irq.base = some (romWord s.pcIdx))
    (hDec : decodeStage3 (romWord s.pcIdx) = .base (.csrrw rd a csr))
    (hRead : ∀ r, readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } r = s.regs.eval r0 r)
    (hRead0 : ∀ r, readReg3 m.irq.base r = s.regs.eval r0 r)
    (hNextPc : m.irq.base.pc + 4#64 = pcOf (s.pcIdx + 1))
    (hNonClint : clintAccess m.irq.base = none → irqAccess m.irq.base = none →
      stepClint i m = { m with irq := { m.irq with base := (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.csrrw rd a csr))) } })
    (hs : csrrwStep s rd a csr = some s') :
    s'.Matches r0 mem0 uart0 (stepClint i m) ∧
    (∀ x, inPtPages x = false → inVaultFixed x = false → inMailbox x = false →
      (stepClint i m).irq.base.mem x = m.irq.base.mem x) ∧
    (s.pmpcfg0 ≠ 0#64 → ∀ x, inMailbox x = false → (stepClint i m).irq.base.mem x = m.irq.base.mem x) ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
  rw [csrrwStep_eq] at hs
  split at hs; · cases hs
  rename_i hRd0
  have hrd : rd = 0#5 := Classical.byContradiction fun hne => hRd0 (bne_iff_ne.mpr hne)
  subst hrd
  cases hva : s.regs.get? a with
  | none => rw [hva] at hs; cases hs
  | some v =>
    rw [hva] at hs; dsimp only at hs
    have hRa : readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } a = v :=
      (hRead a).trans (Regs32.eval_of_get? r0 s.regs hva)
    have hRa0 : readReg3 m.irq.base a = v :=
      (hRead0 a).trans (Regs32.eval_of_get? r0 s.regs hva)
    have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
    have hWr0 : ∀ st w, writeReg3 st 0#5 w = st := fun _ _ => rfl
    have hNonIrq : ∀ (c : BitVec 12), csr = c → c ≠ CSR_MIE → c ≠ CSR_MIP →
        irqAccess m.irq.base = none := fun c hc h1 h2 => by
      subst hc; unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]
      rw [hm.priv, beq_false_of_ne h1, beq_false_of_ne h2]; rfl
    have hExecCsr : ∀ (c : BitVec 12), csr = c →
        (c = CSR_MTVEC ∨ c = CSR_MEPC ∨ c = CSR_MCAUSE ∨ c = CSR_MTVAL ∨ c = CSR_SATP ∨
         c = CSR_PMPCFG0 ∨ c = CSR_MSTATUS ∨ c = CSR_PMPADDR0 ∨ c = CSR_PMPADDR1 ∨
         c = CSR_PMPADDR2 ∨ c = CSR_PMPADDR3 ∨ c = CSR_PMPADDR4 ∨ c = CSR_PMPADDR5 ∨
         c = CSR_PMPADDR6 ∨ c = CSR_PMPADDR7) → c ≠ CSR_MIE → c ≠ CSR_MIP →
        stepClint i m = { m with irq := { m.irq with base :=
          { writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } c v with pc := pcOf (s.pcIdx + 1) } } } := by
      intro c hc hOkC h1 h2
      have hia := hNonIrq c hc h1 h2
      subst hc
      rw [hNonClint hca hia]
      have hBody : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.csrrw 0#5 a csr)) =
          { writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } csr v with pc := pcOf (s.pcIdx + 1) } := by
        unfold s3ExecBody; dsimp only
        rw [hRa, hm.priv, hNextPc, csr_priv_ok_mmode m.irq.base.mstatus csr hOkC]
        simp only [Bool.false_eq_true, ↓reduceIte, hWr0]
      rw [hBody]
    cases hCk : classifyCsr csr with
    | none => rw [hCk] at hs; cases hs
    | some ck =>
      rw [hCk] at hs
      have hCsr := classifyCsr_eq hCk
      subst hCsr
      cases ck with
      | mie =>
        cases hs
        have hia : irqAccess m.irq.base = some ⟨0#5, CSR_MIE, true, fun _ => v⟩ := by
          unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]
          rw [hm.priv, hRa0]; rfl
        have hSt : stepClint i m = { m with irq := { m.irq with
            base := { m.irq.base with pc := pcOf (s.pcIdx + 1), mcycle := m.irq.base.mcycle + 1 },
            mie := v &&& MIE_FIELDS } } := by
          rw [stepClint_of_none hca]; unfold stepIrq
          rw [hm.halted.trans hH, hTaken, hia]
          unfold IrqState.access; dsimp only
          rw [hWr0, hNextPc]
          simp only [Bool.false_eq_true, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            show (CSR_MIE == CSR_MIP) = false by decide, Bool.and_false]
        rw [hSt]
        exact ⟨{ hm with pc := rfl, mie := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | mtvec =>
        cases hs
        rw [hExecCsr CSR_MTVEC rfl (.inl rfl) (by decide) (by decide)]
        dsimp only [writeCsr3]; rw [hm.mtvec]
        exact ⟨{ hm with pc := rfl, mtvec := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | mepc =>
        cases hs
        rw [hExecCsr CSR_MEPC rfl (.inr (.inl rfl)) (by decide) (by decide)]
        dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mepc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | mcause =>
        cases hs
        rw [hExecCsr CSR_MCAUSE rfl (.inr (.inr (.inl rfl))) (by decide) (by decide)]
        dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mcause := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | mtval =>
        cases hs
        rw [hExecCsr CSR_MTVAL rfl (.inr (.inr (.inr (.inl rfl)))) (by decide) (by decide)]
        dsimp only [writeCsr3]
        exact ⟨{ hm with pc := rfl, mtval := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | satp =>
        cases hs
        rw [hExecCsr CSR_SATP rfl (.inr (.inr (.inr (.inr (.inl rfl))))) (by decide) (by decide)]
        dsimp only [writeCsr3]; rw [hm.satp]
        exact ⟨{ hm with pc := rfl, satp := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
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
          rw [hExecCsr CSR_PMPCFG0 rfl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide) (by decide)]
          dsimp only [writeCsr3]; rw [hm.pmpcfg0]
          refine ⟨{ hm with
              pc := rfl, pmpcfg0 := rfl
              pmpOk := .inr ⟨hcfg, hm.pmpaddr0.trans ha0, hm.pmpaddr1.trans ha1, hm.pmpaddr2.trans ha2, hm.pmpaddr3.trans ha3, hm.pmpaddr4.trans ha4, hm.pmpaddr5.trans ha5, hm.pmpaddr6.trans ha6, hm.pmpaddr7.trans ha7⟩ },
            fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | pmpaddr idx =>
        dsimp only at hs
        cases hCfg0 : (s.pmpcfg0 == 0#64) with
        | false => rw [hCfg0] at hs; cases hs
        | true =>
          rw [hCfg0] at hs; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs
          have h0 := eq_of_beq hCfg0
          have hCfgM : m.irq.base.pmpcfg0 = 0#64 := hm.pmpcfg0.trans h0
          rcases fin8_cases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hExecCsr CSR_PMPADDR0 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR0 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr0 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR1 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR1 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr1 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr1 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR2 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR2 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr2 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr2 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR3 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR3 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr3 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr3 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR4 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR4 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr4 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr4 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR5 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR5 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr5 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr5 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR6 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR6 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr6 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr6 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩
          · rw [hExecCsr CSR_PMPADDR7 rfl (by decide) (by decide) (by decide)]
            have hw : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_PMPADDR7 v =
                { m.irq.base with mcycle := m.irq.base.mcycle + 1, pmpaddr7 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
              unfold writeCsr3; dsimp only; rw [hCfgM]; rfl
            rw [hw]; exact ⟨{ hm with pc := rfl, pmpaddr7 := rfl, pmpOk := .inl h0 }, fun _ _ _ _ => rfl, fun hNe => absurd h0 hNe, rfl, rfl⟩

private theorem csrrwStep_keeps_pmpcfg0 {s s' : MSym} {rd a : BitVec 5} {csr : BitVec 12}
    (hs : csrrwStep s rd a csr = some s') (hNe : s.pmpcfg0 ≠ 0#64) : s'.pmpcfg0 ≠ 0#64 := by
  rw [csrrwStep_eq] at hs
  split at hs; · cases hs
  cases hva : s.regs.get? a with
  | none => rw [hva] at hs; cases hs
  | some v =>
    rw [hva] at hs; dsimp only at hs
    cases hCk : classifyCsr csr with
    | none => rw [hCk] at hs; cases hs
    | some ck =>
      rw [hCk] at hs
      cases ck with
      | mie | mtvec | mepc | mcause | mtval | satp => cases hs; exact hNe
      | pmpcfg0 =>
        dsimp only at hs
        cases hOk : (writePmpCfg0Locked s.pmpcfg0 v == STAGE3_PMPCFG0 &&
            s.pmpaddr0 == STAGE3_PMPADDR0 && s.pmpaddr1 == STAGE3_PMPADDR1 &&
            s.pmpaddr2 == STAGE3_PMPADDR2 && s.pmpaddr3 == STAGE3_PMPADDR3 &&
            s.pmpaddr4 == STAGE3_PMPADDR4 && s.pmpaddr5 == STAGE3_PMPADDR5 &&
            s.pmpaddr6 == STAGE3_PMPADDR6 && s.pmpaddr7 == STAGE3_PMPADDR7) with
        | false => rw [hOk] at hs; cases hs
        | true =>
          rw [hOk] at hs; simp only [↓reduceIte, Option.some.injEq] at hs; subst hs
          simp only [Bool.and_eq_true, beq_iff_eq] at hOk
          dsimp only; rw [hOk.1.1.1.1.1.1.1.1]; decide
      | pmpaddr idx =>
        dsimp only at hs
        cases h0b : (s.pmpcfg0 == 0#64) with
        | false => rw [h0b] at hs; cases hs
        | true => exact absurd (eq_of_beq h0b) hNe

set_option maxRecDepth 32768

/-- Soundness of one symbolic M-mode step: `mStep` agrees with `stepClint i` for every `i : Sample`,
    preserves `mtimecmp` and `offset`, preserves all bytes outside `inPtPages ∪ inVaultFixed ∪ inMailbox`,
    and once `pmpcfg0 ≠ 0` preserves all bytes outside `inMailbox`. -/
theorem mStep_sound {s s' : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hs0 : mStep s = some s')
    (i : Sample) :
    s'.Matches r0 mem0 uart0 (stepClint i m) ∧
    (∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
      (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
    (s.pmpcfg0 ≠ 0#64 → ∀ a, inMailbox a = false → (stepClint i m).irq.base.mem a = m.irq.base.mem a) ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
  have hUnf : (bif s.halted then none else mStepActive s.pcIdx s.regs s.writes s.uartTx s.k1 s.k2 s.mbMsg s.mbTag s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s) = some s' := by rcases s; exact hs0
  have hH : s.halted = false := by cases hh : s.halted with | true => rw [hh] at hUnf; cases hUnf | false => rfl
  have hs : mStepActive s.pcIdx s.regs s.writes s.uartTx s.k1 s.k2 s.mbMsg s.mbTag s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s = some s' := by rw [hH] at hUnf; exact hUnf
  have hTaken : m.irq.taken (m.lines i) = none := taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) _
  unfold mStepActive at hs
  cases hIns : romInstr s.pcIdx with
  | none => rw [hIns] at hs; cases hs
  | some ins =>
    rw [hIns] at hs; dsimp only at hs
    obtain ⟨hi, hDec⟩ := romInstr_some hIns
    have hFw := fetchWord_matches hm hi
    have hRead : ∀ r, readReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } r = s.regs.eval r0 r := fun r => by
      unfold readReg3; split
      · rename_i hr; rw [eq_of_beq hr]; rfl
      · exact hm.regs r
    have hRead0 : ∀ r, readReg3 m.irq.base r = s.regs.eval r0 r := fun r => hRead r
    have hDataView : (bumpDataWalk (PhysProofISA.Stage3Clint.running m.irq.base)).dataView =
        { m.irq.base with mcycle := m.irq.base.mcycle + 1 } :=
      (running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)).2
    have hNextPc : m.irq.base.pc + 4#64 = pcOf (s.pcIdx + 1) := by rw [hm.pc]; exact pcOf_succ s.pcIdx hi
    have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
        { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
      unfold bumpWalk; rw [hm.priv]; rfl
    have hStepS3 : stepStage3 m.irq.base =
        s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) ins := by
      have hb := pcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
      rw [stepStage3_eq_execBody m.irq.base _ (pcOf s.pcIdx) (romWord s.pcIdx) (hm.halted.trans hH) hBw
            (by rw [hm.pc]; exact translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv (pmp_fetch_ok hm hi))
            (inDramRange_of_bounds (.inr (.inl rfl)) hb.1 (by omega))
            (by rw [hm.mem, hm.rom s.pcIdx hi]), hDec]
    have hNonClint : ∀ (hca : clintAccess m.irq.base = none) (hia : irqAccess m.irq.base = none),
        stepClint i m = { m with irq := { m.irq with base := (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) ins) } } := by
      intro hca hia
      rw [stepClint_of_none hca]
      unfold stepIrq; rw [hm.halted.trans hH, hTaken, hia, hStepS3]; rfl
    have hWrReg : ∀ rd v r, (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v).regs r = (s.regs.set rd v).eval r0 r := by
      intro rd v r
      rw [Regs32.eval_set]; unfold writeReg3
      split
      · exact hm.regs r
      · dsimp only; split
        · rfl
        · exact hm.regs r
    have mkRegOk : ∀ (rd : BitVec 5) (v : BitVec 64) (t : Nat),
        ({ s with pcIdx := t, regs := s.regs.set rd v }).Matches r0 mem0 uart0
          { m with irq := { m.irq with base := { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := pcOf t } } } ∧
        (∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
          ({ writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := pcOf t }).mem a = m.irq.base.mem a) ∧
        (s.pmpcfg0 ≠ 0#64 → ∀ a, inMailbox a = false →
          ({ writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := pcOf t }).mem a = m.irq.base.mem a) ∧
        m.mtimecmp = m.mtimecmp ∧ m.offset = m.offset := by
      intro rd v t
      refine ⟨{
        priv := (by unfold writeReg3; split <;> exact hm.priv),
        pc := rfl, regs := fun r => hWrReg rd v r,
        mem := (by unfold writeReg3; split <;> exact hm.mem),
        rom := hm.rom,
        uart := (by unfold writeReg3; split <;> exact hm.uart),
        k1Ok := hm.k1Ok, k2Ok := hm.k2Ok, mbMsgOk := hm.mbMsgOk, mbTagOk := hm.mbTagOk,
        mstatus := (by unfold writeReg3; split <;> exact hm.mstatus),
        mieOff := hm.mieOff, mprvOff := hm.mprvOff,
        mtvec := (by unfold writeReg3; split <;> exact hm.mtvec),
        mepc := (by unfold writeReg3; split <;> exact hm.mepc),
        mcause := (by unfold writeReg3; split <;> exact hm.mcause),
        mtval := (by unfold writeReg3; split <;> exact hm.mtval),
        satp := (by unfold writeReg3; split <;> exact hm.satp),
        pmpcfg0 := (by unfold writeReg3; split <;> exact hm.pmpcfg0),
        pmpaddr0 := (by unfold writeReg3; split <;> exact hm.pmpaddr0),
        pmpaddr1 := (by unfold writeReg3; split <;> exact hm.pmpaddr1),
        pmpaddr2 := (by unfold writeReg3; split <;> exact hm.pmpaddr2),
        pmpaddr3 := (by unfold writeReg3; split <;> exact hm.pmpaddr3),
        pmpaddr4 := (by unfold writeReg3; split <;> exact hm.pmpaddr4),
        pmpaddr5 := (by unfold writeReg3; split <;> exact hm.pmpaddr5),
        pmpaddr6 := (by unfold writeReg3; split <;> exact hm.pmpaddr6),
        pmpaddr7 := (by unfold writeReg3; split <;> exact hm.pmpaddr7),
        pmpOk := hm.pmpOk.imp id (fun hp => by unfold writeReg3; split <;> exact hp),
        mie := hm.mie, soft := hm.soft, msip := hm.msip,
        halted := (by unfold writeReg3; split <;> exact hm.halted),
        trapped := (by unfold writeReg3; split <;> exact hm.trapped) },
        fun _ _ _ _ => by unfold writeReg3; split <;> rfl,
        fun _ _ _ => by unfold writeReg3; split <;> rfl, rfl, rfl⟩
    cases hAlu : evalAlu (pcOf s.pcIdx) s.regs ins with
    | some p =>
      rcases p with ⟨rd, v⟩
      rw [hAlu] at hs; cases hs
      have hca : clintAccess m.irq.base = none := by
        unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; cases ins with
        | base b => cases b <;> first | rfl | cases hAlu
        | _ => rfl
      have hia : irqAccess m.irq.base = none := by
        unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; cases ins with
        | base b => cases b <;> first | rfl | cases hAlu
        | _ => rfl
      rw [hNonClint hca hia]
      have hExec : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) ins =
          { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := pcOf (s.pcIdx + 1) } := by
        cases ins with
        | base b =>
          cases b with
          | auipc _ imm => simp only [evalAlu, Option.some.injEq, Prod.mk.injEq] at hAlu; obtain ⟨rfl, rfl⟩ := hAlu; dsimp only [s3ExecBody]; rw [hNextPc, hm.pc, sextU20_eq]
          | lui _ imm => simp only [evalAlu, Option.some.injEq, Prod.mk.injEq] at hAlu; obtain ⟨rfl, rfl⟩ := hAlu; dsimp only [s3ExecBody]; rw [hNextPc, sextU20_eq]
          | addi _ a k | ori _ a k =>
            dsimp only [evalAlu] at hAlu
            cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va =>
              rw [ha] at hAlu; cases hAlu; dsimp only [s3ExecBody]
              rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hNextPc, sext12_eq]
          | slli _ a _ | srli _ a _ =>
            dsimp only [evalAlu] at hAlu
            cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va =>
              rw [ha] at hAlu; cases hAlu; dsimp only [s3ExecBody]
              rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hNextPc]
          | andi _ a k =>
            dsimp only [evalAlu] at hAlu
            cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va =>
              rw [ha] at hAlu; cases hAlu; dsimp only [s3ExecBody]
              rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hNextPc]
              have hAnd : (bif k == 1#12 then BitVec.ofNat 64 (va.toNat % 2) else va &&& sext12 k) = va &&& k.signExtend 64 := by
                cases hk1 : (k == 1#12) with
                | false => simp only [Bool.cond_false, sext12_eq]
                | true =>
                  rw [eq_of_beq hk1]; simp only [Bool.cond_true]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show ((1#12).signExtend 64).toNat = 1 by decide, Nat.and_one_is_mod]
                  exact Nat.mod_eq_of_lt (by omega)
              rw [hAnd]
          | add _ a b | sub _ a b | or _ a b | and _ a b | xor _ a b =>
            dsimp only [evalAlu] at hAlu
            cases ha : s.regs.get? a with
            | none => rw [ha] at hAlu; cases hAlu
            | some va =>
              cases hb : s.regs.get? b with
              | none => rw [ha, hb] at hAlu; cases hAlu
              | some vb =>
                rw [ha, hb] at hAlu; cases hAlu; dsimp only [s3ExecBody]
                rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
          | _ => cases hAlu
        | mul _ a b | mulhu _ a b =>
          dsimp only [evalAlu] at hAlu
          cases ha : s.regs.get? a with
          | none => rw [ha] at hAlu; cases hAlu
          | some va =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hAlu; cases hAlu
            | some vb =>
              rw [ha, hb] at hAlu; cases hAlu; dsimp only [s3ExecBody]
              rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
        | _ => cases hAlu
      rw [hExec]; exact mkRegOk rd v (s.pcIdx + 1)
    | none =>
      rw [hAlu] at hs; dsimp only at hs
      have hJump : ∀ (tgt : BitVec 64) (rs : Regs32) (s1 : MSym), jumpTo s tgt rs = some s1 →
          ∃ t, t < 275 ∧ tgt = pcOf t ∧ s1 = { s with pcIdx := t, regs := rs } ∧ jumpMisaligned tgt = false := by
        intro tgt rs s1 hj
        unfold jumpTo at hj; dsimp only at hj
        cases hc : (((tgt - 0x80000000#64).toNat / 1100).beq 0 && ((tgt - 0x80000000#64).toNat % 4).beq 0) with
        | false => rw [hc] at hj; cases hj
        | true =>
          rw [hc] at hj; simp only [Bool.cond_true, Option.some.injEq] at hj
          simp only [Bool.and_eq_true, Nat.beq_eq] at hc
          have ht : (tgt - 0x80000000#64).toNat / 4 < 275 := by have h1 := (Nat.div_eq_zero_iff_lt (by decide : 0 < 1100)).mp hc.1; omega
          have hmod : (tgt - 0x80000000#64).toNat % 4 = 0 := hc.2
          have heq : tgt = pcOf ((tgt - 0x80000000#64).toNat / 4) := by
            unfold pcOf; apply BitVec.eq_of_toNat_eq
            have hsub := BitVec.toNat_sub tgt 0x80000000#64
            rw [show (0x80000000#64 : BitVec 64).toNat = 0x80000000 from rfl] at hsub
            have hlt : (tgt - 0x80000000#64).toNat < 1100 := by omega
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            have := tgt.isLt; omega
          exact ⟨_, ht, heq, hj.symm, heq ▸ pcOf_aligned _ ht⟩
      cases ins with
      | sfenceVma a b =>
        cases hs
        have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
        have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
        rw [hNonClint hca hia]
        have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.sfenceVma a b) =
            { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1) } := by
          dsimp only [s3ExecBody]; rw [hm.priv, hNextPc]; rfl
        rw [hEx]
        exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
      | base b =>
        cases b with
        | bne a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hs; cases hs
            | some vb =>
              rw [ha, hb] at hs; dsimp only at hs
              have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              rw [hNonClint hca hia]
              split at hs
              · rename_i hc
                obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.bne a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf t } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                      show m.irq.base.pc + off.signExtend 64 = pcOf t from by rw [hm.pc, ← sext13_eq]; exact ht]
                  simp only [hc, show jumpMisaligned (pcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
              · rename_i hc
                cases hs
                have hcf := Bool.eq_false_iff.mpr hc
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.bne a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1) } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
                  simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
        | beq a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hs; cases hs
            | some vb =>
              rw [ha, hb] at hs; dsimp only at hs
              have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              rw [hNonClint hca hia]
              split at hs
              · rename_i hc
                obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.beq a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf t } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                      show m.irq.base.pc + off.signExtend 64 = pcOf t from by rw [hm.pc, ← sext13_eq]; exact ht]
                  simp only [hc, show jumpMisaligned (pcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
              · rename_i hc
                cases hs
                have hcf := Bool.eq_false_iff.mpr hc
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.beq a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1) } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
                  simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
        | blt a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hs; cases hs
            | some vb =>
              rw [ha, hb] at hs; dsimp only at hs
              have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              rw [hNonClint hca hia]
              split at hs
              · rename_i hc
                obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.blt a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf t } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                      show m.irq.base.pc + off.signExtend 64 = pcOf t from by rw [hm.pc, ← sext13_eq]; exact ht]
                  simp only [hc, show jumpMisaligned (pcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
              · rename_i hc
                cases hs
                have hcf := Bool.eq_false_iff.mpr hc
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.blt a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1) } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
                  simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
        | bltu a b off =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hs; cases hs
            | some vb =>
              rw [ha, hb] at hs; dsimp only at hs
              have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              rw [hNonClint hca hia]
              split at hs
              · rename_i hc
                obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.bltu a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf t } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                      show m.irq.base.pc + off.signExtend 64 = pcOf t from by rw [hm.pc, ← sext13_eq]; exact ht]
                  simp only [hc, show jumpMisaligned (pcOf t) = false from ht ▸ hal, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
              · rename_i hc
                cases hs
                have hcf := Bool.eq_false_iff.mpr hc
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.bltu a b off)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1) } := by
                  dsimp only [s3ExecBody]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb, hNextPc]
                  simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [hEx]
                exact ⟨{ hm with pc := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
        | jal rd off =>
          dsimp only at hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
          have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.jal rd off)) =
              { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (pcOf s.pcIdx + 4#64) with pc := pcOf t } := by
            dsimp only [s3ExecBody]
            rw [show m.irq.base.pc + off.signExtend 64 = pcOf t from by rw [hm.pc, ← sext21_eq]; exact ht,
                show m.irq.base.pc + 4#64 = pcOf s.pcIdx + 4#64 from by rw [hm.pc],
                show jumpMisaligned (pcOf t) = false from ht ▸ hal]
            rfl
          rw [hEx]; exact mkRegOk rd (pcOf s.pcIdx + 4#64) t
        | jalr rd a imm =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va =>
            rw [ha] at hs; dsimp only at hs
            have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
            have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
            rw [hNonClint hca hia]
            obtain ⟨t, _, ht, rfl, hal⟩ := hJump _ _ _ hs
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.jalr rd a imm)) =
                { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd (pcOf s.pcIdx + 4#64) with pc := pcOf t } := by
              dsimp only [s3ExecBody]
              rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, ← sext12_eq, ht,
                  show m.irq.base.pc + 4#64 = pcOf s.pcIdx + 4#64 from by rw [hm.pc],
                  show jumpMisaligned (pcOf t) = false from ht ▸ hal]
              rfl
            rw [hEx]; exact mkRegOk rd (pcOf s.pcIdx + 4#64) t
        | ld rd a imm =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va0 =>
            rw [ha, sext12_eq] at hs; dsimp only at hs
            generalize hva : va0 + imm.signExtend 64 = va at hs
            have hVal : ∃ v, s' = { s with pcIdx := s.pcIdx + 1, regs := s.regs.set rd v } ∧
                (va = STAGE3_VAULT_K1_ADDR ∨ va = STAGE3_VAULT_K2_ADDR ∨ va = STAGE3_IPC_MSG_ADDR ∨ va = STAGE3_IPC_TAG_ADDR) ∧
                readU64 (applyWrites mem0 s.writes) va = v := by
              by_cases h1 : va = STAGE3_VAULT_K1_ADDR
              · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hs
                cases hk : s.k1 with
                | none => rw [hk] at hs; cases hs
                | some v => rw [hk] at hs; cases hs; exact ⟨v, rfl, .inl rfl, hm.k1Ok v hk⟩
              · rw [beq_false_of_ne h1] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                by_cases h2 : va = STAGE3_VAULT_K2_ADDR
                · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at hs
                  cases hk : s.k2 with
                  | none => rw [hk] at hs; cases hs
                  | some v => rw [hk] at hs; cases hs; exact ⟨v, rfl, .inr (.inl rfl), hm.k2Ok v hk⟩
                · rw [beq_false_of_ne h2] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                  by_cases h3 : va = STAGE3_IPC_MSG_ADDR
                  · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at hs
                    cases hk : s.mbMsg with
                    | none => rw [hk] at hs; cases hs
                    | some v => rw [hk] at hs; cases hs; exact ⟨v, rfl, .inr (.inr (.inl rfl)), hm.mbMsgOk v hk⟩
                  · rw [beq_false_of_ne h3] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                    by_cases h4 : va = STAGE3_IPC_TAG_ADDR
                    · subst h4; simp only [beq_self_eq_true, ↓reduceIte] at hs
                      cases hk : s.mbTag with
                      | none => rw [hk] at hs; cases hs
                      | some v => rw [hk] at hs; cases hs; exact ⟨v, rfl, .inr (.inr (.inr rfl)), hm.mbTagOk v hk⟩
                    · rw [beq_false_of_ne h4] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; cases hs
            obtain ⟨v, rfl, hAddr, hRdV⟩ := hVal
            have hBnd : 0x80001000 ≤ va.toNat ∧ va.toNat + 8 ≤ 0x80002000 := by
              rcases hAddr with rfl | rfl | rfl | rfl <;> decide
            have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M va 8 PMP_R = true := by
              rcases hm.pmpOk with h0 | hp
              · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
              · exact pmp_active_range_vault _ hp (.inr (.inr rfl)) (by omega) hBnd.2 _
            have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } va 8 .read = .ok va :=
              translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv hPmp
            have hca : clintAccess m.irq.base = none := by
              unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
              rw [hDataView, hRead0 a, Regs32.eval_of_get? r0 s.regs ha, hva, hTr]; dsimp only; rw [not_clint_of_dram (by omega)]; rfl
            have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
            rw [hNonClint hca hia]
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.ld rd a imm)) =
                { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd v with pc := pcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody, doLoad3]
              have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
                  { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
              have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView =
                  { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
              rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hva, hNextPc, hbd, hdv, hTr]; dsimp only
              rw [inDramRange_of_bounds (.inr (.inr rfl)) (by omega) (by omega), hm.mem, hRdV]; rfl
            rw [hEx]; exact mkRegOk rd v (s.pcIdx + 1)
        | sd a b imm =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va0 =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hs; cases hs
            | some vb =>
              rw [ha, hb, sext12_eq] at hs; dsimp only at hs
              split at hs
              · rename_i hOk; cases hs
                generalize hva : va0 + imm.signExtend 64 = va at hOk ⊢
                simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, beq_iff_eq] at hOk
                have hPtRange : ((va - 0x80008000#64) >>> 12).toNat < 6 → (va - 0x80008000#64).toNat % 8 = 0 →
                    0x80008000 ≤ va.toNat ∧ va.toNat ≤ 0x8000DFF8 := by
                  intro h1 h2
                  have hsh : ((va - 0x80008000#64) >>> 12).toNat = (va - 0x80008000#64).toNat / 4096 := by
                    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                  have hsub := BitVec.toNat_sub va 0x80008000#64
                  rw [show (0x80008000#64 : BitVec 64).toNat = 0x80008000 from rfl] at hsub
                  have := va.isLt; omega
                have hBnd : 0x80001000 ≤ va.toNat ∧ va.toNat + 8 ≤ 0x80010000 := by
                  rcases hOk with (rfl | rfl) | ⟨_, (rfl | rfl) | ⟨h1, h2⟩⟩
                  · decide
                  · decide
                  · decide
                  · decide
                  · have := hPtRange h1 h2; omega
                have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M va 8 PMP_W = true := by
                  rcases hOk with (rfl | rfl) | ⟨h0, _⟩
                  · rcases hm.pmpOk with h0 | hp
                    · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
                    · exact pmp_active_range_vault _ hp (.inr (.inr rfl)) (by decide) (by decide) _
                  · rcases hm.pmpOk with h0 | hp
                    · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
                    · exact pmp_active_range_vault _ hp (.inr (.inr rfl)) (by decide) (by decide) _
                  · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
                have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } va 8 .write = .ok va :=
                  translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv hPmp
                have hca : clintAccess m.irq.base = none := by
                  unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
                  rw [hDataView, hRead0 a, Regs32.eval_of_get? r0 s.regs ha, hva, hTr]; dsimp only; rw [not_clint_of_dram (by omega)]; rfl
                have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
                rw [hNonClint hca hia]
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.sd a b imm)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1), mem := writeU64 (applyWrites mem0 s.writes) va vb } := by
                  dsimp only [s3ExecBody, doStore3]
                  have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
                      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                    unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
                  have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView =
                      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                      hva, hNextPc, hbd, hdv, hTr]; dsimp only
                  rw [inDramRange_of_bounds (.inr (.inr rfl)) (by omega) hBnd.2, hm.mem]; rfl
                rw [hEx]
                refine ⟨{ hm with pc := rfl, mem := rfl, rom := romLoaded_writeU64 hm.rom hBnd.1 hBnd.2 vb, k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun }, ?_, ?_, rfl, rfl⟩
                · intro x hPt hVf hMb
                  dsimp only; rw [hm.mem]
                  refine writeU64_outside fun j hj e => ?_
                  subst e
                  have hxn : (va + BitVec.ofNat 64 j).toNat = va.toNat + j := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  rcases hOk with (rfl | rfl) | ⟨_, (rfl | rfl) | ⟨h1, h2⟩⟩
                  · have : inMailbox (STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j) = true := by
                      unfold inMailbox STAGE3_IPC_MSG_ADDR at hxn ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hxn ⊢; omega
                    rw [this] at hMb; cases hMb
                  · have : inMailbox (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j) = true := by
                      unfold inMailbox STAGE3_IPC_TAG_ADDR at hxn ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hxn ⊢; omega
                    rw [this] at hMb; cases hMb
                  · have : inVaultFixed (STAGE3_VAULT_K1_ADDR + BitVec.ofNat 64 j) = true := by
                      unfold STAGE3_VAULT_K1_ADDR at hxn; unfold inVaultFixed STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at hxn ⊢; omega
                    rw [this] at hVf; cases hVf
                  · have : inVaultFixed (STAGE3_VAULT_K2_ADDR + BitVec.ofNat 64 j) = true := by
                      unfold STAGE3_VAULT_K2_ADDR at hxn; unfold inVaultFixed STAGE3_VAULT_K1_ADDR STAGE3_VAULT_K2_ADDR; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat] at hxn ⊢; omega
                    rw [this] at hVf; cases hVf
                  · have hpr := hPtRange h1 h2
                    have : inPtPages (va + BitVec.ofNat 64 j) = true := by
                      unfold inPtPages; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega
                    rw [this] at hPt; cases hPt
                · intro hNe x hMb
                  dsimp only; rw [hm.mem]
                  refine writeU64_outside fun j hj e => ?_
                  subst e
                  have hxn : (va + BitVec.ofNat 64 j).toNat = va.toNat + j := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  rcases hOk with (rfl | rfl) | ⟨h0, _⟩
                  · have : inMailbox (STAGE3_IPC_MSG_ADDR + BitVec.ofNat 64 j) = true := by
                      unfold inMailbox STAGE3_IPC_MSG_ADDR at hxn ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hxn ⊢; omega
                    rw [this] at hMb; cases hMb
                  · have : inMailbox (STAGE3_IPC_TAG_ADDR + BitVec.ofNat 64 j) = true := by
                      unfold inMailbox STAGE3_IPC_TAG_ADDR at hxn ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hxn ⊢; omega
                    rw [this] at hMb; cases hMb
                  · exact absurd h0 hNe
              · cases hs
        | sb a b imm =>
          dsimp only at hs
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va0 =>
            cases hb : s.regs.get? b with
            | none => rw [ha, hb] at hs; cases hs
            | some vb =>
              rw [ha, hb, sext12_eq] at hs; dsimp only at hs
              generalize hva : va0 + imm.signExtend 64 = va at hs
              have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              split at hs
              · rename_i hUart; cases hs
                have hU := eq_of_beq hUart; subst hU
                have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M UART0_BASE 1 PMP_W = true := by
                  rcases hm.pmpOk with h0 | hp
                  · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 1 (.inl rfl) _
                  · exact pmp_active_range_low _ hp (.inl rfl) (by decide) _
                have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } UART0_BASE 1 .write = .ok UART0_BASE :=
                  translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv hPmp
                rw [hNonClint hca hia]
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.sb a b imm)) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1), uartTx := uart0 ++ (s.uartTx ++ [vb.extractLsb' 0 8]) } := by
                  dsimp only [s3ExecBody, doStore3]
                  have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
                      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                    unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
                  have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView =
                      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                    unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
                  rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                      hva, hNextPc, hbd, hdv, hTr]; dsimp only
                  simp only [storeBytePhys3, beq_self_eq_true, ↓reduceIte, hm.uart, List.append_assoc]
                rw [hEx]
                exact ⟨{ hm with pc := rfl, uart := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
              · split at hs
                · rename_i _ hCan; cases hs
                  simp only [Bool.and_eq_true, beq_iff_eq] at hCan
                  obtain ⟨h0, rfl⟩ := hCan
                  have hPmp := pmp_zero_range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (hm.pmpcfg0.trans h0) STAGE3_VAULT_CANARY_ADDR 1 (.inl rfl) PMP_W
                  have hTr : translateStage3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } STAGE3_VAULT_CANARY_ADDR 1 .write = .ok STAGE3_VAULT_CANARY_ADDR :=
                    translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv hPmp
                  rw [hNonClint hca hia]
                  have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.sb a b imm)) =
                      { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1), mem := writeByte (applyWrites mem0 s.writes) STAGE3_VAULT_CANARY_ADDR (vb.extractLsb' 0 8) } := by
                    dsimp only [s3ExecBody, doStore3]
                    have hbd : bumpDataWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
                        { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                      unfold bumpDataWalk; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff), hm.priv]; rfl
                    have hdv : ({ m.irq.base with mcycle := m.irq.base.mcycle + 1 } : Stage3State).dataView =
                        { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
                      unfold Stage3State.dataView; rw [effectivePriv_of_mprv (hm.mstatus.symm ▸ hm.mprvOff)]
                    rw [hRead a, hRead b, Regs32.eval_of_get? r0 s.regs ha, Regs32.eval_of_get? r0 s.regs hb,
                        hva, hNextPc, hbd, hdv, hTr]; dsimp only
                    simp only [storeBytePhys3, show (STAGE3_VAULT_CANARY_ADDR == UART0_BASE) = false by decide,
                               show (UART0_BASE < STAGE3_VAULT_CANARY_ADDR && STAGE3_VAULT_CANARY_ADDR < UART0_BASE + 8#64) = false by decide,
                               show inDram STAGE3_VAULT_CANARY_ADDR = true by decide, Bool.false_eq_true, ↓reduceIte, hm.mem]
                  rw [hEx]
                  refine ⟨{ hm with pc := rfl, mem := rfl, rom := romLoaded_writeByte hm.rom (by decide) _, k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun }, ?_, fun hNe => absurd h0 hNe, rfl, rfl⟩
                  intro x _ hVf _
                  dsimp only; rw [hm.mem]; unfold writeByte
                  have hne : (x == STAGE3_VAULT_CANARY_ADDR) = false := beq_false_of_ne fun e => by
                    subst e; have hct : inVaultFixed STAGE3_VAULT_CANARY_ADDR = true := by decide
                    rw [hct] at hVf; cases hVf
                  rw [hne]; rfl
                · cases hs
        | csrrw rd a csr =>
          exact csrrwStep_sound hm hH hTaken hFw hDec hRead hRead0 hNextPc hNonClint hs
        | csrrs rd a csr =>
          dsimp only at hs
          split at hs; · cases hs
          rename_i ha0
          have ha : a = 0#5 := Classical.byContradiction fun hne => ha0 (bne_iff_ne.mpr hne)
          subst ha
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hNotIrq : csr ≠ CSR_MIE ∧ csr ≠ CSR_MIP := by
            constructor <;> (intro e; subst e; simp [CSR_MIE, CSR_MIP, CSR_MCAUSE, CSR_MEPC, CSR_SATP] at hs)
          have hia : irqAccess m.irq.base = none := by
            unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]
            rw [hm.priv, beq_false_of_ne hNotIrq.1, beq_false_of_ne hNotIrq.2]; rfl
          rw [hNonClint hca hia]
          have hZeroBne : (0#5 != 0#5) = false := rfl
          split at hs
          · rename_i e; cases hs; have e := eq_of_beq e; subst e
            have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.csrrs rd 0#5 CSR_MCAUSE)) =
                { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd s.mcause with pc := pcOf (s.pcIdx + 1) } := by
              dsimp only [s3ExecBody]

              have hRd : readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_MCAUSE = m.irq.base.mcause := rfl

              have hOk : (decide (PRIV_M < csrPriv m.irq.base.mstatus CSR_MCAUSE) || (0#5 != 0#5 && csrReadOnly CSR_MCAUSE) || !csrExists CSR_MCAUSE) = false := by

                unfold csrPriv csrReadOnly csrExists; rfl

              rw [hRd, hm.priv, hNextPc, hOk, hZeroBne]; simp only [Bool.false_eq_true, ↓reduceIte, hm.mcause]
            rw [hEx]; exact mkRegOk rd s.mcause (s.pcIdx + 1)
          · split at hs
            · rename_i _ e; cases hs; have e := eq_of_beq e; subst e
              have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.csrrs rd 0#5 CSR_MEPC)) =
                  { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd s.mepc with pc := pcOf (s.pcIdx + 1) } := by
                dsimp only [s3ExecBody]

                have hRd : readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_MEPC = m.irq.base.mepc := rfl

                have hOk : (decide (PRIV_M < csrPriv m.irq.base.mstatus CSR_MEPC) || (0#5 != 0#5 && csrReadOnly CSR_MEPC) || !csrExists CSR_MEPC) = false := by

                  unfold csrPriv csrReadOnly csrExists; rfl

                rw [hRd, hm.priv, hNextPc, hOk, hZeroBne]; simp only [Bool.false_eq_true, ↓reduceIte, hm.mepc]
              rw [hEx]; exact mkRegOk rd s.mepc (s.pcIdx + 1)
            · split at hs
              · rename_i _ _ e; cases hs; have e := eq_of_beq e; subst e
                have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.csrrs rd 0#5 CSR_SATP)) =
                    { writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } rd s.satp with pc := pcOf (s.pcIdx + 1) } := by
                  dsimp only [s3ExecBody]

                  have hRd : readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_SATP = m.irq.base.satp := rfl

                  have hOk : (decide (PRIV_M < csrPriv m.irq.base.mstatus CSR_SATP) || (0#5 != 0#5 && csrReadOnly CSR_SATP) || !csrExists CSR_SATP) = false := by

                    unfold csrPriv csrReadOnly csrExists; split <;> rfl

                  rw [hRd, hm.priv, hNextPc, hOk, hZeroBne]; simp only [Bool.false_eq_true, ↓reduceIte, hm.satp]
                rw [hEx]; exact mkRegOk rd s.satp (s.pcIdx + 1)
              · cases hs
        | csrrc rd a csr =>
          dsimp only at hs
          split at hs; · cases hs
          rename_i hCond
          have hcf := Bool.eq_false_iff.mpr hCond
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hcf
          obtain ⟨⟨rfl, haNe⟩, rfl⟩ := hcf
          cases ha : s.regs.get? a with
          | none => rw [ha] at hs; cases hs
          | some va =>
            rw [ha] at hs; dsimp only at hs
            split at hs
            · rename_i hBits; cases hs
              simp only [Bool.and_eq_true, beq_iff_eq] at hBits
              have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
              have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; dsimp only [csrAccessOf]; rw [hm.priv]; rfl
              rw [hNonClint hca hia]
              have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base (.csrrc 0#5 a CSR_MSTATUS)) =
                  { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1), mstatus := legalMstatus s.mstatus (s.mstatus &&& ~~~va) } := by
                dsimp only [s3ExecBody]
                have haB : (a != 0#5) = true := bne_iff_ne.mpr haNe
                have hOk : (decide (PRIV_M < csrPriv m.irq.base.mstatus CSR_MSTATUS) || (a != 0#5 && csrReadOnly CSR_MSTATUS) || !csrExists CSR_MSTATUS) = false := by
                  unfold csrPriv csrReadOnly csrExists; rw [haB]; rfl
                have hRd : readCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_MSTATUS = m.irq.base.mstatus := rfl
                have hWr0 : writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } 0#5 m.irq.base.mstatus =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := rfl
                have hWrC : writeCsr3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } CSR_MSTATUS (m.irq.base.mstatus &&& ~~~va) =
                    { m.irq.base with mcycle := m.irq.base.mcycle + 1, mstatus := legalMstatus m.irq.base.mstatus (m.irq.base.mstatus &&& ~~~va) } := rfl
                rw [hRead a, Regs32.eval_of_get? r0 s.regs ha, hRd, hWr0, hWrC, hm.priv, hNextPc, hOk, haB]
                simp only [Bool.false_eq_true, ↓reduceIte, hm.mstatus]; rw [← hm.priv]
              rw [hEx]
              exact ⟨{ hm with pc := rfl, mstatus := rfl, mieOff := hBits.1, mprvOff := hBits.2 },
                fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
            · cases hs
        | wfi =>
          cases hs
          have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw]; dsimp only; rw [hDec]; rfl
          rw [hNonClint hca hia]
          have hEx : s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } (romWord s.pcIdx) (.base .wfi) =
              { m.irq.base with mcycle := m.irq.base.mcycle + 1, pc := pcOf (s.pcIdx + 1), halted := true } := by
            dsimp only [s3ExecBody]; rw [hm.priv, hNextPc]; rfl
          rw [hEx]
          exact ⟨{ hm with pc := rfl, halted := rfl }, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
        | _ => cases hs
      | _ => cases hs

private theorem mStep_keeps_pmpcfg0 {s s' : MSym} (hs : mStep s = some s') (hNe : s.pmpcfg0 ≠ 0#64) :
    s'.pmpcfg0 ≠ 0#64 := by
  have hJump : ∀ {tgt : BitVec 64} {r' : Regs32}, jumpTo s tgt r' = some s' → s'.pmpcfg0 = s.pmpcfg0 := by
    intro tgt r' hj; unfold jumpTo at hj; dsimp only at hj
    cases h : (((tgt - 0x80000000#64).toNat / 1100).beq 0 && ((tgt - 0x80000000#64).toNat % 4).beq 0) <;> rw [h] at hj <;> cases hj; rfl
  have hs : (bif s.halted then none else mStepActive s.pcIdx s.regs s.writes s.uartTx s.k1 s.k2 s.mbMsg s.mbTag s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s) = some s' := by rcases s; exact hs
  cases hh : s.halted
  · rw [hh] at hs; simp only [Bool.cond_false] at hs
    unfold mStepActive at hs
    cases hi : romInstr s.pcIdx with
    | none => rw [hi] at hs; cases hs
    | some ins =>
      rw [hi] at hs; dsimp only at hs
      cases he : evalAlu (pcOf s.pcIdx) s.regs ins with
      | some v => rw [he] at hs; cases hs; exact hNe
      | none =>
        rw [he] at hs; dsimp only at hs
        cases ins with
        | base b =>
          cases b with
          | bne a b _ | beq a b _ | blt a b _ | bltu a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs
            split at hs
            · rw [hJump hs]; exact hNe
            · cases hs; exact hNe
          | jal _ _ => dsimp only at hs; rw [hJump hs]; exact hNe
          | jalr _ a _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; rw [hJump hs]; exact hNe
          | ld _ a _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; split at hs <;> cases hs; exact hNe
          | sd a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs; split at hs <;> cases hs; exact hNe
          | sb a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs
            split at hs
            · cases hs; exact hNe
            split at hs <;> cases hs; exact hNe
          | csrrw rd a csr => exact csrrwStep_keeps_pmpcfg0 hs hNe
          | csrrs _ _ _ =>
            dsimp only at hs; split at hs
            · cases hs
            split at hs
            · cases hs; exact hNe
            split at hs
            · cases hs; exact hNe
            split at hs <;> cases hs; exact hNe
          | csrrc _ a _ =>
            dsimp only at hs; split at hs
            · cases hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; split at hs <;> cases hs; exact hNe
          | wfi => cases hs; exact hNe
          | _ => cases hs
        | sfenceVma _ _ => cases hs; exact hNe
        | _ => cases hs
  · rw [hh] at hs; cases hs

theorem mRun_sound : ∀ (n : Nat) (s s' : MSym) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
    s.Matches r0 mem0 uart0 m → mRun n s = some s' →
    s'.Matches r0 mem0 uart0 (runClint n smps m) ∧
    (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ n → ∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
      (runClint k smps m).irq.base.mem a = m.irq.base.mem a) ∧
    (s.pmpcfg0 ≠ 0#64 → (runClint n smps m).irq.base.pmpcfg0 = s.pmpcfg0 ∧
      ∀ k, k ≤ n → ∀ a, inMailbox a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a) ∧
    (runClint n smps m).mtimecmp = m.mtimecmp ∧ (runClint n smps m).offset = m.offset
  | 0, s, s', _, _, _, m, _, hm, hr => by
    cases hr
    exact ⟨hm, fun _ h => absurd h (Nat.not_lt_zero _), fun k hk _ _ _ _ => by cases Nat.le_zero.mp hk; rfl,
           fun _ => ⟨hm.pmpcfg0, fun k hk _ _ => by cases Nat.le_zero.mp hk; rfl⟩, rfl, rfl⟩
  | n + 1, s, s', r0, mem0, uart0, m, smps, hm, hr => by
    unfold mRun at hr
    cases hs : mStep s with
    | none => rw [hs] at hr; cases hr
    | some s1 =>
      rw [hs] at hr
      have hH0 : s.halted = false := by
        have hs' : (bif s.halted then none else mStepActive s.pcIdx s.regs s.writes s.uartTx s.k1 s.k2 s.mbMsg s.mbTag s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s) = some s1 := by rcases s; exact hs
        cases hh : s.halted with | true => rw [hh] at hs'; cases hs' | false => rfl
      obtain ⟨hm1, hMem1, hLock1, hCmp1, hOff1⟩ := mStep_sound hm hs (smps 0)
      obtain ⟨hmN, hModeN, hMemN, hLockN, hCmpN, hOffN⟩ :=
        mRun_sound n s1 s' r0 mem0 uart0 (stepClint (smps 0) m) (fun k => smps (k + 1)) hm1 hr
      have hCfgKeep : s.pmpcfg0 ≠ 0#64 → s1.pmpcfg0 = s.pmpcfg0 := fun hNe => by
        have hPmp := hm.pmpOk.resolve_left hNe
        have hS : s.pmpcfg0 = STAGE3_PMPCFG0 := hm.pmpcfg0.symm.trans hPmp.1
        have h1P := hm1.pmpOk.resolve_left (mStep_keeps_pmpcfg0 hs hNe)
        exact (hm1.pmpcfg0.symm.trans h1P.1).trans hS.symm
      refine ⟨hmN, fun k hk => ?_, fun k hk a h1 h2 h3 => ?_, fun hNe => ?_, hCmpN.trans hCmp1, hOffN.trans hOff1⟩
      · cases k with
        | zero => exact ⟨hm.priv, hm.halted.trans hH0⟩
        | succ k => exact hModeN k (Nat.lt_of_succ_lt_succ hk)
      · cases k with
        | zero => rfl
        | succ k => exact (hMemN k (Nat.le_of_succ_le_succ hk) a h1 h2 h3).trans (hMem1 a h1 h2 h3)
      · have h1Ne : s1.pmpcfg0 ≠ 0#64 := by rw [hCfgKeep hNe]; exact hNe
        obtain ⟨hEndCfg, hEndMem⟩ := hLockN h1Ne
        refine ⟨hEndCfg.trans (hCfgKeep hNe), fun k hk a hMb => ?_⟩
        cases k with
        | zero => rfl
        | succ k => exact (hEndMem k (Nat.le_of_succ_le_succ hk) a hMb).trans (hLock1 hNe a hMb)

/-! ### Dedicated single-step lemmas for CLINT `ld mtime`, `sd mtimecmp`, and `mret` -/

theorem mstep_ld_mtime {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hPc : s.pcIdx = 118)
    (hH : s.halted = false) (hT1 : s.regs.get? t1 = some 0x0200C000#64) (i : Sample) :
    ({ s with pcIdx := 119, regs := s.regs.set t1 (m.mtime i) }).Matches r0 mem0 uart0 (stepClint i m) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).mtimecmp = m.mtimecmp ∧ (stepClint i m).offset = m.offset := by
  have hTaken := taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hm.halted.trans hH, hTaken]; rfl
  have hFw := fetchWord_matches hm (by omega)
  have hWord : romWord s.pcIdx = encLd t1 t1 0xFF8#12 := by rw [hPc]; exact romWord_118
  have hDec : decodeStage3 (encLd t1 t1 0xFF8#12) = .base (.ld t1 t1 0xFF8#12) := by decide
  have hRead : readReg3 m.irq.base t1 = 0x0200C000#64 := by
    unfold readReg3; rw [hm.regs t1, Regs32.eval_of_get? r0 s.regs hT1]; rfl
  have hVa : (0x0200C000#64 : BitVec 64) + (0xFF8#12).signExtend 64 = MTIME_ADDR := by decide
  obtain ⟨hRun, hDataView⟩ := running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)
  have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M MTIME_ADDR 8 PMP_R = true := by
    rcases hm.pmpOk with h0 | hp
    · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
    · exact pmp_active_range_low _ hp (.inr (.inr rfl)) (by decide) _
  have hCa : clintAccess m.irq.base = some ({ acc := .read, va := MTIME_ADDR, width := 8, rd := t1 }, .mtime, .whole) := by
    unfold clintAccess; rw [hFw, hWord]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
    rw [hRead, hVa, hDataView, translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv hPmp]; rfl
  have hStep : stepClint i m = m.access i { acc := .read, va := MTIME_ADDR, width := 8, rd := t1 } .mtime .whole := by
    unfold stepClint; simp only [hStarts, ↓reduceIte, hCa]
  rw [hStep]
  unfold ClintState.access; dsimp only [ClintState.read, Part.load]
  rw [hRun, hm.pc, hPc]
  have hWr : ∀ r, (writeReg3 { m.irq.base with mcycle := m.irq.base.mcycle + 1 } t1 (m.mtime i)).regs r =
      (s.regs.set t1 (m.mtime i)).eval r0 r := fun r => by
    rw [Regs32.eval_set]; unfold writeReg3
    have hNe : (t1 == 0#5) = false := rfl
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · exact hm.regs r
  refine ⟨{ hm with pc := (show pcOf 118 + 4#64 = pcOf 119 by decide), regs := hWr }, rfl, rfl, rfl⟩

theorem mstep_sd_mtimecmp {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m) (hPc : s.pcIdx = 120)
    (hH : s.halted = false) (hT0 : s.regs.get? t0 = some MTIMECMP_ADDR) {v1 : BitVec 64}
    (hT1 : s.regs.get? t1 = some v1) (i : Sample) :
    ({ s with pcIdx := 121 }).Matches r0 mem0 uart0 (stepClint i m) ∧
    (stepClint i m).irq.base.mem = m.irq.base.mem ∧
    (stepClint i m).mtimecmp = v1 ∧ (stepClint i m).offset = m.offset := by
  have hTaken := taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) (m.lines i)
  have hStarts : m.starts i = true := by unfold ClintState.starts; rw [hm.halted.trans hH, hTaken]; rfl
  have hFw := fetchWord_matches hm (by omega)
  have hWord : romWord s.pcIdx = encSd t0 t1 0#12 := by rw [hPc]; exact romWord_120
  have hDec : decodeStage3 (encSd t0 t1 0#12) = .base (.sd t0 t1 0#12) := by decide
  have hR0 : readReg3 m.irq.base t0 = MTIMECMP_ADDR := by
    unfold readReg3; rw [hm.regs t0, Regs32.eval_of_get? r0 s.regs hT0]; rfl
  have hR1 : readReg3 m.irq.base t1 = v1 := by
    unfold readReg3; rw [hm.regs t1, Regs32.eval_of_get? r0 s.regs hT1]; rfl
  have hVa : MTIMECMP_ADDR + (0#12).signExtend 64 = MTIMECMP_ADDR := by decide
  obtain ⟨hRun, hDataView⟩ := running_mmode hm.priv (hm.mstatus.symm ▸ hm.mprvOff)
  have hPmp : pmpAllow8Range { m.irq.base with mcycle := m.irq.base.mcycle + 1 } PRIV_M MTIMECMP_ADDR 8 PMP_W = true := by
    rcases hm.pmpOk with h0 | hp
    · exact pmp_zero_range _ (hm.pmpcfg0.trans h0) _ 8 (.inr (.inr rfl)) _
    · exact pmp_active_range_low _ hp (.inr (.inr rfl)) (by decide) _
  have hCa : clintAccess m.irq.base = some ({ acc := .write, va := MTIMECMP_ADDR, width := 8, val := v1 }, .mtimecmp, .whole) := by
    unfold clintAccess; rw [hFw, hWord]; dsimp only; rw [hDec]; dsimp only [dataAccessOf]
    rw [hR0, hR1, hVa, hDataView, translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv hPmp]; rfl
  have hStep : stepClint i m = m.access i { acc := .write, va := MTIMECMP_ADDR, width := 8, val := v1 } .mtimecmp .whole := by
    unfold stepClint; simp only [hStarts, ↓reduceIte, hCa]
  rw [hStep]
  unfold ClintState.access; dsimp only [ClintState.write, Part.store]
  rw [hRun, hm.pc, hPc]
  refine ⟨{ hm with pc := (show pcOf 120 + 4#64 = pcOf 121 by decide) }, rfl, rfl, rfl⟩

theorem mstep_mret {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem0 : BitVec 64 → BitVec 8}
    {uart0 : List (BitVec 8)} {m : ClintState} (hm : s.Matches r0 mem0 uart0 m)
    (hPc : s.pcIdx = 126 ∨ s.pcIdx = 228) (hH : s.halted = false)
    (hMs : s.mstatus = 0x0000000A00000000#64) (i : Sample) :
    let m' := stepClint i m
    m'.irq.base = { m.irq.base with pc := legalEpc s.mepc, privMode := PRIV_U, mstatus := 0x0000000A00000080#64, mcycle := m.irq.base.mcycle + 1 } ∧
    m'.irq.mie = s.mie ∧ m'.irq.soft = 0#64 ∧ m'.msip = 0#1 ∧ m'.mtimecmp = m.mtimecmp ∧ m'.offset = m.offset := by
  have hi : s.pcIdx < 275 := by omega
  have hTaken := taken_none_mmode hm.priv (hm.mstatus.symm ▸ hm.mieOff) (m.lines i)
  have hFw := fetchWord_matches hm hi
  have hWord : romWord s.pcIdx = encMret := by
    rcases hPc with h | h
    · rw [h]; exact romWord_126
    · rw [h]; exact romWord_228
  have hDec : decodeStage3 encMret = .base .mret := by decide
  have hca : clintAccess m.irq.base = none := by unfold clintAccess; rw [hFw, hWord]; dsimp only; rw [hDec]; rfl
  have hia : irqAccess m.irq.base = none := by unfold irqAccess; rw [hFw, hWord]; dsimp only; rw [hDec]; rfl
  have hBw : bumpWalk { m.irq.base with mcycle := m.irq.base.mcycle + 1 } =
      { m.irq.base with mcycle := m.irq.base.mcycle + 1 } := by
    unfold bumpWalk; rw [hm.priv]; rfl
  have hb := pcOf_bounds hi 0 (by decide); rw [BitVec.add_zero] at hb
  have hStepS3 : stepStage3 m.irq.base =
      s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } encMret (.base .mret) := by
    rw [stepStage3_eq_execBody m.irq.base _ (pcOf s.pcIdx) encMret (hm.halted.trans hH) hBw
          (by rw [hm.pc]; exact translate_mmode (st := { m.irq.base with mcycle := m.irq.base.mcycle + 1 }) hm.priv (pmp_fetch_ok hm hi))
          (inDramRange_of_bounds (.inr (.inl rfl)) hb.1 (by omega))
          (by rw [hm.mem, hm.rom s.pcIdx hi, hWord]), hDec]
  have hStep : stepClint i m = { m with irq := { m.irq with base := (s3ExecBody m.irq.base { m.irq.base with mcycle := m.irq.base.mcycle + 1 } encMret (.base .mret)) } } := by
    rw [stepClint_of_none hca]; unfold stepIrq; rw [hm.halted.trans hH, hTaken, hia, hStepS3]; rfl
  rw [hStep]
  dsimp only [s3ExecBody]
  rw [hm.priv, hm.mstatus, hMs, hm.mepc]
  have hmretM : mstatusMret 0x0000000A00000000#64 = 0x0000000A00000080#64 := by decide
  have hmpp : (0x0000000A00000000#64 : BitVec 64).extractLsb' 11 2 = PRIV_U := by decide
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmretM, hmpp]
  exact ⟨trivial, hm.mie, hm.soft, hm.msip, trivial, trivial⟩

/-! ### PT-zeroing loop induction (3,072 doublewords = 24,576 bytes in O(1) proof time) -/

private def zeroPrefix (m : BitVec 64 → BitVec 8) (k : Nat) : BitVec 64 → BitVec 8 :=
  fun a => if 0x80008000 ≤ a.toNat ∧ a.toNat < 0x80008000 + 8 * k then 0#8 else m a

private theorem zeroPrefix_zero (m : BitVec 64 → BitVec 8) : zeroPrefix m 0 = m := by
  funext a; unfold zeroPrefix; split
  · omega
  · rfl

private theorem zeroPrefix_full (m : BitVec 64 → BitVec 8) : zeroPrefix m 3072 = zeroPtRange m := by
  funext a; unfold zeroPrefix zeroPtRange inPtPages
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]
  by_cases h : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000DFFF
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

private theorem writeU64_zeroPrefix (m : BitVec 64 → BitVec 8) {k : Nat} (hk : k < 3072) :
    writeU64 (zeroPrefix m k) (0x80008000#64 + BitVec.ofNat 64 (8 * k)) 0#64 = zeroPrefix m (k + 1) := by
  funext a
  have hBase : (0x80008000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80008000 + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  by_cases hNew : 0x80008000 + 8 * k ≤ a.toNat ∧ a.toNat < 0x80008000 + 8 * (k + 1)
  · unfold zeroPrefix; rw [ite_eq_left (by omega)]
    obtain ⟨j, hj1, rfl⟩ : ∃ j, j < 8 ∧ a = 0x80008000#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j := by
      refine ⟨a.toNat - (0x80008000 + 8 * k), by omega, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_add, hBase, BitVec.toNat_ofNat]; omega
    generalize 0x80008000#64 + BitVec.ofNat 64 (8 * k) = base
    unfold writeU64 writeByte
    match j, hj1 with
    | 0, _ => simp [BitVec.add_zero]
    | 1, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 2, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 3, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 4, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 5, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 6, _ => simp [BitVec.extractLsb'_zero]; repeat (split; · rfl); simp
    | 7, _ => simp [BitVec.extractLsb'_zero]
    | n + 8, h => omega
  · rw [writeU64_outside]
    · unfold zeroPrefix
      by_cases hOld : 0x80008000 ≤ a.toNat ∧ a.toNat < 0x80008000 + 8 * k
      · rw [ite_eq_left hOld, ite_eq_left (by omega)]
      · rw [ite_eq_right hOld, ite_eq_right (by omega)]
    · intro j hj e; subst e
      have : (0x80008000#64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j).toNat = 0x80008000 + 8 * k + j := by
        rw [BitVec.toNat_add, hBase, BitVec.toNat_ofNat]; omega
      omega

private def ptLoopState (k : Nat) : MSym :=
  { pcIdx := 3
    regs := ((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64
    writes := [], uartTx := [], k1 := none, k2 := none, mbMsg := none, mbTag := none
    mstatus := 0x0000000A00001800#64, mtvec := 0#64, mepc := 0#64, mcause := 0#64, mtval := 0#64
    satp := 0#64, pmpcfg0 := 0#64
    pmpaddr0 := 0#64, pmpaddr1 := 0#64, pmpaddr2 := 0#64, pmpaddr3 := 0#64
    pmpaddr4 := 0#64, pmpaddr5 := 0#64, pmpaddr6 := 0#64, pmpaddr7 := 0#64
    mie := 0#64, halted := false }

private theorem pt_zero_step1 {k : Nat} (hk : k < 3072) :
    mStep (ptLoopState k) = some { ptLoopState k with pcIdx := 4, writes := [.u64 (0x80008000#64 + BitVec.ofNat 64 (8 * k)) 0#64] } := by
  have h1 : (0x80008000#64 + BitVec.ofNat 64 (8 * k) + sext12 0#12) = 0x80008000#64 + BitVec.ofNat 64 (8 * k) := by rw [sext12_eq]; simp
  have hSubK : (0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64).toNat = 8 * k := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hBnd : (((0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64) >>> 12).toNat.blt 6 &&
               ((0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64).toNat % 8).beq 0) = true := by
    have hsh : ((0x80008000#64 + BitVec.ofNat 64 (8 * k) - 0x80008000#64) >>> 12).toNat = 8 * k / 4096 := by
      rw [BitVec.toNat_ushiftRight, hSubK, Nat.shiftRight_eq_div_pow]
    rw [hsh, hSubK]; simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]; omega
  have hGet0 : (ptLoopState k).regs.get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * k)) := rfl
  have hGetX0 : (ptLoopState k).regs.get? x0 = some 0#64 := rfl
  unfold mStep mStepActive ptLoopState; dsimp only
  rw [show romInstr 3 = some (.base (.sd t0 x0 0#12)) from rfl]
  dsimp only [Bool.cond_false, evalAlu]
  rw [show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64).get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * k)) from rfl,
      show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64).get? x0 = some 0#64 from rfl]; dsimp only
  rw [h1,
      show (0x80008000#64 + BitVec.ofNat 64 (8 * k) == STAGE3_IPC_MSG_ADDR) = false from beq_false_of_ne fun e => by
        have h1' : (0x80008000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80008000 + 8 * k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have h2' := congrArg BitVec.toNat e; rw [h1', show STAGE3_IPC_MSG_ADDR.toNat = 0x80001040 by decide] at h2'; omega,
      show (0x80008000#64 + BitVec.ofNat 64 (8 * k) == STAGE3_IPC_TAG_ADDR) = false from beq_false_of_ne fun e => by
        have h1' : (0x80008000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80008000 + 8 * k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have h2' := congrArg BitVec.toNat e; rw [h1', show STAGE3_IPC_TAG_ADDR.toNat = 0x80001048 by decide] at h2'; omega,
      show (0x80008000#64 + BitVec.ofNat 64 (8 * k) == STAGE3_VAULT_K1_ADDR) = false from beq_false_of_ne fun e => by
        have h1' : (0x80008000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80008000 + 8 * k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have h2' := congrArg BitVec.toNat e; rw [h1', show STAGE3_VAULT_K1_ADDR.toNat = 0x80001020 by decide] at h2'; omega,
      show (0x80008000#64 + BitVec.ofNat 64 (8 * k) == STAGE3_VAULT_K2_ADDR) = false from beq_false_of_ne fun e => by
        have h1' : (0x80008000#64 + BitVec.ofNat 64 (8 * k)).toNat = 0x80008000 + 8 * k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have h2' := congrArg BitVec.toNat e; rw [h1', show STAGE3_VAULT_K2_ADDR.toNat = 0x80001028 by decide] at h2'; omega,
      hBnd]
  simp only [Bool.false_or, Bool.or_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]

private theorem ptLoop_set_t0 (a b : BitVec 64) :
    (((Regs32.empty.set t0 a).set t2 0x6000#64).set t1 0x8000E000#64).set t0 b =
    ((Regs32.empty.set t0 b).set t2 0x6000#64).set t1 0x8000E000#64 := rfl

private theorem pt_zero_step2 {k : Nat} (_hk : k < 3072) :
    mStep { ptLoopState k with pcIdx := 4 } = some { ptLoopState (k + 1) with pcIdx := 5 } := by
  have hNext : 0x80008000#64 + BitVec.ofNat 64 (8 * k) + sext12 8#12 =
      0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (sext12 8#12).toNat = 8 by decide]; omega
  have hGet0 : (ptLoopState k).regs.get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * k)) := rfl
  unfold mStep mStepActive ptLoopState; dsimp only
  rw [show romInstr 4 = some (.base (.addi t0 t0 8#12)) from rfl]
  dsimp only [Bool.cond_false, evalAlu]
  rw [show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * k))).set t2 0x6000#64).set t1 0x8000E000#64).get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * k)) from rfl]
  dsimp only; rw [hNext, ptLoop_set_t0]

private theorem pt_zero_step3 {k : Nat} (hk : k < 3072) :
    mStep { ptLoopState (k + 1) with pcIdx := 5 } =
      some { ptLoopState (k + 1) with pcIdx := if k + 1 = 3072 then 6 else 3 } := by
  have hEq : (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)) != 0x8000E000#64) = decide (k + 1 ≠ 3072) := by
    by_cases he : k + 1 = 3072
    · have hk3 : k = 3071 := by omega
      subst hk3; decide
    · rw [decide_eq_true he, bne_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  have hGet0 : (ptLoopState (k + 1)).regs.get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1))) := rfl
  have hGet1 : (ptLoopState (k + 1)).regs.get? t1 = some 0x8000E000#64 := rfl
  unfold mStep mStepActive ptLoopState; dsimp only
  rw [show romInstr 5 = some (.base (.bne t0 t1 (-8#13))) from rfl]
  dsimp only [Bool.cond_false, evalAlu]
  rw [show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)))).set t2 0x6000#64).set t1 0x8000E000#64).get? t0 = some (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1))) from rfl,
      show (((Regs32.empty.set t0 (0x80008000#64 + BitVec.ofNat 64 (8 * (k + 1)))).set t2 0x6000#64).set t1 0x8000E000#64).get? t1 = some 0x8000E000#64 from rfl]
  dsimp only; rw [hEq]
  by_cases he : k + 1 = 3072
  · simp only [he, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [he, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    unfold jumpTo; dsimp only
    rw [show (pcOf 5 + sext13 (-8#13) - 0x80000000#64).toNat = 0xC by decide]; rfl

theorem runClint_add (a b : Nat) (smps : Nat → Sample) (m : ClintState) :
    runClint (a + b) smps m = runClint b (fun k => smps (a + k)) (runClint a smps m) := by
  induction a generalizing smps m with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, runClint, ih, runClint]
    congr 1; funext k; congr 1; omega

private theorem pt_zero_loop_runs (r0 : BitVec 5 → BitVec 64) (mem : BitVec 64 → BitVec 8) :
    ∀ (k : Nat), k ≤ 3072 → ∀ (m : ClintState) (smps : Nat → Sample),
      (ptLoopState 0).Matches r0 mem [] m →
      ({ ptLoopState k with pcIdx := if k = 3072 then 6 else 3 }).Matches r0 (zeroPrefix mem k) [] (runClint (3 * k) smps m) ∧
      (∀ j, j < 3 * k → (runClint j smps m).irq.base.privMode = PRIV_M ∧ (runClint j smps m).irq.base.halted = false) ∧
      (∀ j, j ≤ 3 * k → ∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
        (runClint j smps m).irq.base.mem a = m.irq.base.mem a) ∧
      (∀ j, j ≤ 3 * k → (runClint j smps m).irq.base.satp = 0#64) ∧
      (runClint (3 * k) smps m).mtimecmp = m.mtimecmp ∧ (runClint (3 * k) smps m).offset = m.offset := by
  intro k hk
  induction k with
  | zero =>
    intro m smps hm
    rw [zeroPrefix_zero]
    exact ⟨hm, fun _ h => absurd h (Nat.not_lt_zero _), fun j hj _ _ _ _ => by cases Nat.le_zero.mp hj; rfl,
           fun j hj => by cases Nat.le_zero.mp hj; exact hm.satp, rfl, rfl⟩
  | succ k ih =>
    intro m smps hm
    have hklt : k < 3072 := by omega
    obtain ⟨hK, hM1, hMem1, hSatp1, hCmp1, hOff1⟩ := ih (by omega) m smps hm
    rw [ite_eq_right (by omega : k ≠ 3072)] at hK
    let mk := runClint (3 * k) smps m
    have hStepAll : ∀ (mk0 : ClintState),
        (ptLoopState k).Matches r0 (zeroPrefix mem k) [] mk0 →
        ({ ptLoopState (k + 1) with pcIdx := if k + 1 = 3072 then 6 else 3 }).Matches r0 (zeroPrefix mem (k + 1)) []
          (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))) ∧
        ((stepClint (smps (3 * k)) mk0).irq.base.privMode = PRIV_M ∧ (stepClint (smps (3 * k)) mk0).irq.base.halted = false) ∧
        ((stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.privMode = PRIV_M ∧
         (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.halted = false) ∧
        (∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
          (stepClint (smps (3 * k)) mk0).irq.base.mem a = mk0.irq.base.mem a ∧
          (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.mem a = mk0.irq.base.mem a ∧
          (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).irq.base.mem a = mk0.irq.base.mem a) ∧
        ((stepClint (smps (3 * k)) mk0).irq.base.satp = 0#64 ∧
         (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0)).irq.base.satp = 0#64 ∧
         (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).irq.base.satp = 0#64) ∧
        (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).mtimecmp = mk0.mtimecmp ∧
        (stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk0))).offset = mk0.offset := by
      intro mk0 hK0
      obtain ⟨hS1, hMemS1, _, hCmpS1, hOffS1⟩ := mStep_sound hK0 (pt_zero_step1 hklt) (smps (3 * k))
      have hS1m : (stepClint (smps (3 * k)) mk0).irq.base.mem = writeU64 (zeroPrefix mem k) (0x80008000#64 + BitVec.ofNat 64 (8 * k)) 0#64 := by
        have := hS1.mem; dsimp only [applyWrites] at this; exact this
      have hS1' : ({ ptLoopState k with pcIdx := 4 }).Matches r0 (zeroPrefix mem (k + 1)) [] (stepClint (smps (3 * k)) mk0) :=
        { priv := hS1.priv, pc := hS1.pc, regs := hS1.regs, mem := by dsimp only [ptLoopState, applyWrites]; exact hS1m.trans (writeU64_zeroPrefix mem hklt)
          rom := by dsimp only [ptLoopState, applyWrites]; rw [← writeU64_zeroPrefix mem hklt]; exact hS1.rom, uart := hS1.uart, k1Ok := fun _ => nofun, k2Ok := fun _ => nofun, mbMsgOk := fun _ => nofun
          mbTagOk := fun _ => nofun, mstatus := hS1.mstatus, mieOff := hS1.mieOff, mprvOff := hS1.mprvOff
          mtvec := hS1.mtvec, mepc := hS1.mepc, mcause := hS1.mcause, mtval := hS1.mtval, satp := hS1.satp
          pmpcfg0 := hS1.pmpcfg0, pmpaddr0 := hS1.pmpaddr0, pmpaddr1 := hS1.pmpaddr1, pmpaddr2 := hS1.pmpaddr2
          pmpaddr3 := hS1.pmpaddr3, pmpaddr4 := hS1.pmpaddr4, pmpaddr5 := hS1.pmpaddr5, pmpaddr6 := hS1.pmpaddr6
          pmpaddr7 := hS1.pmpaddr7, pmpOk := hS1.pmpOk, mie := hS1.mie, soft := hS1.soft, msip := hS1.msip
          halted := hS1.halted, trapped := hS1.trapped }
      obtain ⟨hS2, hMemS2, _, hCmpS2, hOffS2⟩ := mStep_sound hS1' (pt_zero_step2 hklt) (smps (3 * k + 1))
      obtain ⟨hS3, hMemS3, _, hCmpS3, hOffS3⟩ := mStep_sound hS2 (pt_zero_step3 hklt) (smps (3 * k + 2))
      exact ⟨hS3, ⟨hS1'.priv, hS1'.halted⟩, ⟨hS2.priv, hS2.halted⟩,
        fun a h1 h2 h3 => ⟨hMemS1 a h1 h2 h3, (hMemS2 a h1 h2 h3).trans (hMemS1 a h1 h2 h3),
          (hMemS3 a h1 h2 h3).trans ((hMemS2 a h1 h2 h3).trans (hMemS1 a h1 h2 h3))⟩,
        ⟨hS1'.satp, hS2.satp, hS3.satp⟩, hCmpS3.trans (hCmpS2.trans hCmpS1), hOffS3.trans (hOffS2.trans hOffS1)⟩
    obtain ⟨hS3, hP1, hP2, hMemS, hSatpS, hCmpS, hOffS⟩ := hStepAll mk hK
    have hAdd : 3 * (k + 1) = 3 * k + 3 := by omega
    have hRun3 : runClint 3 (fun j => smps (3 * k + j)) mk =
        stepClint (smps (3 * k + 2)) (stepClint (smps (3 * k + 1)) (stepClint (smps (3 * k)) mk)) := rfl
    refine ⟨by rw [hAdd, runClint_add, hRun3]; exact hS3, fun j hj => ?_, fun j hj a h1 h2 h3 => ?_, fun j hj => ?_,
            by rw [hAdd, runClint_add, hRun3]; exact hCmpS.trans hCmp1,
            by rw [hAdd, runClint_add, hRun3]; exact hOffS.trans hOff1⟩
    · rcases Nat.lt_or_ge j (3 * k) with hlt | hge
      · exact hM1 j hlt
      · have hcases : j = 3 * k ∨ j = 3 * k + 1 ∨ j = 3 * k + 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact ⟨hK.priv, hK.halted⟩
        · rw [runClint_add (3 * k) 1]; exact hP1
        · rw [runClint_add (3 * k) 2]; exact hP2
    · by_cases hle : j ≤ 3 * k
      · exact hMem1 j hle a h1 h2 h3
      · have hcases : j = 3 * k + 1 ∨ j = 3 * k + 2 ∨ j = 3 * k + 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [runClint_add (3 * k) 1]; exact (hMemS a h1 h2 h3).1.trans (hMem1 (3 * k) (Nat.le_refl _) a h1 h2 h3)
        · rw [runClint_add (3 * k) 2]; exact (hMemS a h1 h2 h3).2.1.trans (hMem1 (3 * k) (Nat.le_refl _) a h1 h2 h3)
        · rw [runClint_add (3 * k) 3]; exact (hMemS a h1 h2 h3).2.2.trans (hMem1 (3 * k) (Nat.le_refl _) a h1 h2 h3)
    · by_cases hle : j ≤ 3 * k
      · exact hSatp1 j hle
      · have hcases : j = 3 * k + 1 ∨ j = 3 * k + 2 ∨ j = 3 * k + 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [runClint_add (3 * k) 1]; exact hSatpS.1
        · rw [runClint_add (3 * k) 2]; exact hSatpS.2.1
        · rw [runClint_add (3 * k) 3]; exact hSatpS.2.2

/-- Concrete reset-clean `ClintState` with DRAM `mem`, arbitrary initial GPRs `r0` (with `x0 = 0`),
    and all architectural CSRs / CLINT registers at hardware reset values (`mtimecmp = 2^64 - 1`). -/
def startClint (mem : BitVec 64 → BitVec 8) (r0 : BitVec 5 → BitVec 64) : ClintState :=
  { irq := { base := { mem := mem, regs := fun r => if r == 0#5 then 0#64 else r0 r }
             mie := 0#64, soft := 0#64 }
    mtimecmp := 0xFFFFFFFFFFFFFFFF#64, msip := 0#1, offset := 0#64 }

private def bootStartSym : MSym :=
  { pcIdx := 0, regs := Regs32.empty, writes := [], uartTx := []
    k1 := none, k2 := none, mbMsg := none, mbTag := none
    mstatus := 0x0000000A00001800#64, mtvec := 0#64, mepc := 0#64, mcause := 0#64
    mtval := 0#64, satp := 0#64, pmpcfg0 := 0#64
    pmpaddr0 := 0#64, pmpaddr1 := 0#64, pmpaddr2 := 0#64, pmpaddr3 := 0#64
    pmpaddr4 := 0#64, pmpaddr5 := 0#64, pmpaddr6 := 0#64, pmpaddr7 := 0#64
    mie := 0#64, halted := false }

private def bootPreClintSym (ws : List MemWrite) : MSym :=
  { pcIdx := 118
    regs := (((Regs32.allZero.set t0 MTIMECMP_ADDR).set t1 0x0200C000#64).set t2 PREEMPT_QUANTUM)
    writes := ws, uartTx := [], k1 := none, k2 := none, mbMsg := none, mbTag := none
    mstatus := 0x0000000A00000000#64, mtvec := TRAP_HANDLER_PC, mepc := DOMA_VA_CODE
    mcause := 0#64, mtval := 0#64, satp := SATP_DOMA, pmpcfg0 := STAGE3_PMPCFG0
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1, pmpaddr2 := STAGE3_PMPADDR2
    pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7
    mie := 0#64, halted := false }

private def bootPreMretSym : MSym :=
  { pcIdx := 126, regs := Regs32.allZero, writes := [], uartTx := []
    k1 := none, k2 := none, mbMsg := none, mbTag := none
    mstatus := 0x0000000A00000000#64, mtvec := TRAP_HANDLER_PC, mepc := DOMA_VA_CODE
    mcause := 0#64, mtval := 0#64, satp := SATP_DOMA, pmpcfg0 := STAGE3_PMPCFG0
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1, pmpaddr2 := STAGE3_PMPADDR2
    pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7
    mie := 0x80#64, halted := false }

private def mRunNoSatpB : Nat → MSym → Bool
  | 0, s => s.satp != SATP_DOMB
  | n + 1, s => s.satp != SATP_DOMB && match mStep s with | some s' => mRunNoSatpB n s' | none => false

private theorem mRunNoSatpB_sound : ∀ (n : Nat) (s : MSym) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
    s.Matches r0 mem0 uart0 m → mRunNoSatpB n s = true → ∀ k, k ≤ n → (runClint k smps m).irq.base.satp ≠ SATP_DOMB
  | 0, s, _, _, _, m, _, hm, h, k, hk => by
    cases Nat.le_zero.mp hk; change m.irq.base.satp ≠ SATP_DOMB; rw [hm.satp]; exact bne_iff_ne.mp h
  | n + 1, s, r0, mem0, uart0, m, smps, hm, h, k, hk => by
    unfold mRunNoSatpB at h
    simp only [Bool.and_eq_true] at h
    cases hs : mStep s with
    | none => rw [hs] at h; cases h.2
    | some s1 =>
      rw [hs] at h
      cases k with
      | zero => change m.irq.base.satp ≠ SATP_DOMB; rw [hm.satp]; exact bne_iff_ne.mp h.1
      | succ k =>
        exact mRunNoSatpB_sound n s1 r0 mem0 uart0 (stepClint (smps 0) m) (fun j => smps (j + 1))
          (mStep_sound hm hs (smps 0)).1 h.2 k (Nat.le_of_succ_le_succ hk)

private theorem boot_head_run : mRun 3 bootStartSym = some (ptLoopState 0) := rfl

private theorem boot_mid_run :
    mRun 112 { ptLoopState 3072 with pcIdx := 6 } = some (bootPreClintSym bootWrites) := rfl

private theorem boot_post_add_run (tval : BitVec 64) :
    mRun 1 { bootPreClintSym [] with pcIdx := 119, regs := (bootPreClintSym []).regs.set t1 tval } =
      some { bootPreClintSym [] with pcIdx := 120, regs := (bootPreClintSym []).regs.set t1 (tval + PREEMPT_QUANTUM) } := rfl

private theorem boot_tail_run (cmp : BitVec 64) :
    mRun 5 { bootPreClintSym [] with pcIdx := 121, regs := (bootPreClintSym []).regs.set t1 cmp } =
      some bootPreMretSym := rfl

private theorem boot_head_noSatpB : mRunNoSatpB 3 bootStartSym = true := rfl
private theorem boot_mid_noSatpB : mRunNoSatpB 112 { ptLoopState 3072 with pcIdx := 6 } = true := rfl
private theorem boot_tail_noSatpB (cmp : BitVec 64) :
    mRunNoSatpB 5 { bootPreClintSym [] with pcIdx := 121, regs := (bootPreClintSym []).regs.set t1 cmp } = true := by
  have hS : (SATP_DOMA != SATP_DOMB) = true := by decide
  have key : ∀ n s s', mRun n s = some s' → (∀ j s1, j ≤ n → mRun j s = some s1 → s1.satp = SATP_DOMA) → mRunNoSatpB n s = true := by
    intro n
    induction n with
    | zero => intro s _ _ hall; unfold mRunNoSatpB; rw [hall 0 s (Nat.le_refl _) rfl]; exact hS
    | succ n ih =>
      intro s s' hr hall
      unfold mRun at hr; unfold mRunNoSatpB
      cases hs : mStep s with
      | none => rw [hs] at hr; cases hr
      | some s1 =>
        rw [hs] at hr
        rw [hall 0 s (Nat.zero_le _) rfl, hS, Bool.true_and]
        exact ih s1 s' hr fun j sj hj hrj => hall (j + 1) sj (Nat.succ_le_succ hj) (by unfold mRun; rw [hs]; exact hrj)
  have h5 := boot_tail_run cmp
  refine key 5 _ _ h5 fun j sj hj hrj => ?_
  have h1 : ∃ s1, mStep { bootPreClintSym [] with pcIdx := 121, regs := (bootPreClintSym []).regs.set t1 cmp } = some s1 ∧ s1.satp = SATP_DOMA :=
    ⟨_, rfl, rfl⟩
  match j, hj with
  | 0, _ => cases hrj; rfl
  | 1, _ => unfold mRun at hrj; cases hrj; rfl
  | 2, _ => unfold mRun at hrj; cases hrj; rfl
  | 3, _ => unfold mRun at hrj; cases hrj; rfl
  | 4, _ => unfold mRun at hrj; cases hrj; rfl
  | 5, _ => rw [h5] at hrj; cases hrj; rfl
  | n + 6, h => omega

/-- **Full reset-clean boot theorem.** Starting from reset with `RomLoaded mem`, completely arbitrary
    RAM outside the 1,100-byte ROM, completely arbitrary initial GPRs `r0`, and any sample stream `smps`,
    after `PREEMPT_BOOT_STEPS = 9340` steps:
    - The machine enters Domain A (`PRIV_U`, `pc = 0x2000`, `satp = SATP_DOMA`, `mstatus = 0xA_0000_0080`),
    - All 31 GPRs are 0 (`regs = fun _ => 0#64`),
    - `mtvec = TRAP_HANDLER_PC`, `stage3PmpActive`, `mie = 0x80` (`MTIE` only), `soft = 0`, `msip = 0`,
    - `mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM` (armed 4,096 ticks ahead of step 9,331),
    - Memory equals `bootInitMem mem` (all 6 Sv39 page-table pages zeroed + 9 PTEs written, Vault initialized,
      all other RAM untouched),
    - `uartTx = []`, and throughout all intermediate steps `k < 9340` the machine stayed in M-mode with
      `satp ≠ SATP_DOMB` and never modified any byte outside `inPtPages ∪ inVaultFixed ∪ inMailbox`. -/
theorem preempt_boot_runs (mem : BitVec 64 → BitVec 8) (hRom : RomLoaded mem) (r0 : BitVec 5 → BitVec 64)
    (smps : Nat → Sample) :
    let m0 := startClint mem r0
    let mEnd := runClint PREEMPT_BOOT_STEPS smps m0
    mEnd.irq.base.privMode = PRIV_U ∧
    mEnd.irq.base.pc = DOMA_VA_CODE ∧
    mEnd.irq.base.regs = (fun _ => 0#64) ∧
    mEnd.irq.base.mem = bootInitMem mem ∧
    mEnd.irq.base.uartTx = [] ∧
    mEnd.irq.base.mstatus = 0x0000000A00000080#64 ∧
    mEnd.irq.base.mtvec = TRAP_HANDLER_PC ∧
    mEnd.irq.base.mepc = DOMA_VA_CODE ∧
    mEnd.irq.base.mcause = 0#64 ∧
    mEnd.irq.base.mtval = 0#64 ∧
    mEnd.irq.base.satp = SATP_DOMA ∧
    stage3PmpActive mEnd.irq.base ∧
    mEnd.irq.base.halted = false ∧
    mEnd.irq.base.trapped = false ∧
    mEnd.irq.mie = 0x80#64 ∧
    mEnd.irq.soft = 0#64 ∧
    mEnd.msip = 0#1 ∧
    mEnd.offset = 0#64 ∧
    mEnd.mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM ∧
    (∀ k, k < PREEMPT_BOOT_STEPS → (runClint k smps m0).irq.base.privMode = PRIV_M ∧
      (runClint k smps m0).irq.base.halted = false ∧ (runClint k smps m0).irq.base.satp ≠ SATP_DOMB) ∧
    (∀ k, k ≤ PREEMPT_BOOT_STEPS → ∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
      (runClint k smps m0).irq.base.mem a = mem a) := by
  intro m0 mEnd
  let r0' : BitVec 5 → BitVec 64 := fun k => if k == 0#5 then 0#64 else r0 k
  have hm0 : bootStartSym.Matches r0' mem [] m0 :=
    { priv := rfl, pc := rfl
      regs := fun k => (Regs32.eval_empty r0' rfl k).symm
      mem := rfl, rom := hRom, uart := rfl
      k1Ok := fun _ => nofun, k2Ok := fun _ => nofun
      mbMsgOk := fun _ => nofun, mbTagOk := fun _ => nofun
      mstatus := rfl,
      mieOff := (show (0x0000000A00001800#64 : BitVec 64).getLsbD 3 = false by decide),
      mprvOff := (show (0x0000000A00001800#64 : BitVec 64).getLsbD 17 = false by decide)
      mtvec := rfl, mepc := rfl, mcause := rfl, mtval := rfl, satp := rfl
      pmpcfg0 := rfl, pmpaddr0 := rfl, pmpaddr1 := rfl, pmpaddr2 := rfl, pmpaddr3 := rfl
      pmpaddr4 := rfl, pmpaddr5 := rfl, pmpaddr6 := rfl, pmpaddr7 := rfl, pmpOk := .inl rfl
      mie := rfl, soft := rfl, msip := rfl, halted := rfl, trapped := rfl }
  -- 1. Head (0..3)
  obtain ⟨hH, hHMode, hHMem, _, _, hHOff⟩ := mRun_sound 3 _ _ r0' mem [] m0 smps hm0 boot_head_run
  have hHSatp := mRunNoSatpB_sound 3 _ r0' mem [] m0 smps hm0 boot_head_noSatpB
  -- 2. PT-zeroing loop (3..9219)
  obtain ⟨hL, hLMode, hLMem, hLSatp, _, hLOff⟩ :=
    pt_zero_loop_runs r0' mem 3072 (Nat.le_refl _) (runClint 3 smps m0) (fun k => smps (3 + k)) hH
  rw [ite_eq_left rfl, zeroPrefix_full] at hL
  have hL' : ({ ptLoopState 3072 with pcIdx := 6 }).Matches r0' (zeroPtRange mem) [] (runClint 9219 smps m0) := by
    rw [show (9219 : Nat) = 3 + 3 * 3072 by decide, runClint_add]; exact hL
  have hOff9219 : (runClint 9219 smps m0).offset = 0#64 := by
    rw [show (9219 : Nat) = 3 + 3 * 3072 by decide, runClint_add]; exact hLOff.trans hHOff
  -- 3. Middle boot (9219..9331)
  obtain ⟨hMid, hMidMode, hMidMem, _, _, hMidOff⟩ :=
    mRun_sound 112 _ _ r0' (zeroPtRange mem) [] (runClint 9219 smps m0) (fun k => smps (9219 + k)) hL' boot_mid_run
  have hMidSatp := mRunNoSatpB_sound 112 _ r0' (zeroPtRange mem) [] (runClint 9219 smps m0) (fun k => smps (9219 + k)) hL' boot_mid_noSatpB
  have h9331Raw : (bootPreClintSym bootWrites).Matches r0' (zeroPtRange mem) [] (runClint 9331 smps m0) := by
    rw [show (9331 : Nat) = 9219 + 112 by decide, runClint_add]; exact hMid
  have h9331 : (bootPreClintSym []).Matches r0' (bootInitMem mem) [] (runClint 9331 smps m0) :=
    { h9331Raw with mem := h9331Raw.mem.trans (applyWrites_bootWrites mem), rom := h9331Raw.rom }
  have hOff9331 : (runClint 9331 smps m0).offset = 0#64 := by
    rw [show (9331 : Nat) = 9219 + 112 by decide, runClint_add]; exact hMidOff.trans hOff9219
  -- 4. Step 9331: ld mtime
  obtain ⟨h9332, hMem9332, _, hOff9332⟩ := mstep_ld_mtime h9331 rfl rfl rfl (smps 9331)
  have hMtime : (runClint 9331 smps m0).mtime (smps 9331) = (smps 9331).tick := by
    unfold ClintState.mtime; rw [hOff9331]; exact BitVec.add_zero _
  rw [hMtime] at h9332
  have hEq9332 : runClint 9332 smps m0 = stepClint (smps 9331) (runClint 9331 smps m0) := by
    rw [show (9332 : Nat) = 9331 + 1 by decide, runClint_add]; rfl
  rw [← hEq9332] at h9332 hMem9332 hOff9332
  -- 5. Step 9332: add t1, t1, t2
  obtain ⟨h9333, _, hMem9333, _, _, hOff9333⟩ :=
    mRun_sound 1 _ _ r0' (bootInitMem mem) [] (runClint 9332 smps m0) (fun k => smps (9332 + k)) h9332 (boot_post_add_run _)
  have hEq9333 : runClint 9333 smps m0 = runClint 1 (fun k => smps (9332 + k)) (runClint 9332 smps m0) := by
    rw [show (9333 : Nat) = 9332 + 1 by decide, runClint_add]
  rw [← hEq9333] at h9333 hOff9333
  -- 6. Step 9333: sd mtimecmp
  obtain ⟨h9334, hMem9334, hCmp9334, hOff9334⟩ := mstep_sd_mtimecmp h9333 rfl rfl rfl rfl (smps 9333)
  have hEq9334 : runClint 9334 smps m0 = stepClint (smps 9333) (runClint 9333 smps m0) := by
    rw [show (9334 : Nat) = 9333 + 1 by decide, runClint_add]; rfl
  rw [← hEq9334] at h9334 hMem9334 hCmp9334 hOff9334
  -- 7. Steps 9334..9339: enable MTIE, scrub t0..t2
  obtain ⟨h9339, hTailMode, hTailMem, _, hCmp9339, hOff9339⟩ :=
    mRun_sound 5 _ _ r0' (bootInitMem mem) [] (runClint 9334 smps m0) (fun k => smps (9334 + k))
      h9334 (boot_tail_run ((smps 9331).tick + PREEMPT_QUANTUM))
  have hTailSatp := mRunNoSatpB_sound 5 _ r0' (bootInitMem mem) [] (runClint 9334 smps m0) (fun k => smps (9334 + k))
    h9334 (boot_tail_noSatpB ((smps 9331).tick + PREEMPT_QUANTUM))
  have hEq9339 : runClint 9339 smps m0 = runClint 5 (fun k => smps (9334 + k)) (runClint 9334 smps m0) := by
    rw [show (9339 : Nat) = 9334 + 5 by decide, runClint_add]
  rw [← hEq9339] at h9339 hCmp9339 hOff9339
  -- 8. Step 9339: mret -> Domain A
  obtain ⟨hMretBase, hMretMie, hMretSoft, hMretMsip, hMretCmp, hMretOff⟩ :=
    mstep_mret h9339 (.inl rfl) rfl rfl (smps 9339)
  have hEqEnd : runClint PREEMPT_BOOT_STEPS smps m0 = stepClint (smps 9339) (runClint 9339 smps m0) := by
    rw [show PREEMPT_BOOT_STEPS = 9339 + 1 by decide, runClint_add]; rfl
  rw [← hEqEnd] at hMretBase hMretMie hMretSoft hMretMsip hMretCmp hMretOff
  -- Assemble all postconditions
  have hMem9331 : ∀ k, k ≤ 9331 → ∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
      (runClint k smps m0).irq.base.mem a = mem a := by
    intro k hk a h1 h2 h3
    by_cases h : k ≤ 3
    · exact hHMem k h a h1 h2 h3
    · by_cases h' : k ≤ 9219
      · rw [show k = 3 + (k - 3) by omega, runClint_add]
        exact (hLMem (k - 3) (by omega) a h1 h2 h3).trans (hHMem 3 (Nat.le_refl _) a h1 h2 h3)
      · rw [show k = 9219 + (k - 9219) by omega, runClint_add]
        have h9219 : (runClint 9219 smps m0).irq.base.mem a = mem a := by
          rw [show (9219 : Nat) = 3 + 3 * 3072 by decide, runClint_add]
          exact (hLMem (3 * 3072) (Nat.le_refl _) a h1 h2 h3).trans (hHMem 3 (Nat.le_refl _) a h1 h2 h3)
        exact (hMidMem (k - 9219) (by omega) a h1 h2 h3).trans h9219
  have hMem9334All : ∀ a, inPtPages a = false → inVaultFixed a = false → inMailbox a = false →
      (runClint 9334 smps m0).irq.base.mem a = mem a := by
    intro a h1 h2 h3
    rw [hMem9334, hEq9333]
    exact (hMem9333 1 (Nat.le_refl _) a h1 h2 h3).trans (by rw [hMem9332]; exact hMem9331 9331 (Nat.le_refl _) a h1 h2 h3)
  have hRegsZero : (runClint PREEMPT_BOOT_STEPS smps m0).irq.base.regs = fun _ => 0#64 := by
    funext k; rw [hMretBase]; dsimp only; exact (h9339.regs k).trans (Regs32.eval_allZero r0' k)
  have hPmpEnd : stage3PmpActive (runClint PREEMPT_BOOT_STEPS smps m0).irq.base := by
    rw [hMretBase]; unfold stage3PmpActive; dsimp only
    exact h9339.pmpOk.resolve_left (show STAGE3_PMPCFG0 ≠ 0#64 by decide)
  have hPcEnd : legalEpc DOMA_VA_CODE = DOMA_VA_CODE := by decide
  have hOffEnd : (runClint PREEMPT_BOOT_STEPS smps m0).offset = 0#64 :=
    hMretOff.trans (hOff9339.trans (hOff9334.trans (hOff9333.trans (hOff9332.trans hOff9331))))
  have hCmpEnd : (runClint PREEMPT_BOOT_STEPS smps m0).mtimecmp = (smps 9331).tick + PREEMPT_QUANTUM :=
    hMretCmp.trans (hCmp9339.trans hCmp9334)
  have hm9End : (runClint 9339 smps m0).irq.base.mem = bootInitMem mem := by
    have := h9339.mem; dsimp only [bootPreMretSym, applyWrites] at this; exact this
  dsimp only [mEnd]
  refine ⟨by rw [hMretBase], by rw [hMretBase]; dsimp only; exact hPcEnd, hRegsZero, by rw [hMretBase]; dsimp only; exact hm9End,
    by rw [hMretBase]; dsimp only; exact h9339.uart, by rw [hMretBase], by rw [hMretBase]; dsimp only; exact h9339.mtvec,
    by rw [hMretBase]; dsimp only; exact h9339.mepc, by rw [hMretBase]; dsimp only; exact h9339.mcause, by rw [hMretBase]; dsimp only; exact h9339.mtval,
    by rw [hMretBase]; dsimp only; exact h9339.satp, hPmpEnd, by rw [hMretBase]; dsimp only; exact h9339.halted,
    by rw [hMretBase]; dsimp only; exact h9339.trapped, hMretMie, hMretSoft, hMretMsip, hOffEnd, hCmpEnd, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 3 with h | h
    · exact ⟨(hHMode k h).1, (hHMode k h).2, hHSatp k (Nat.le_of_lt h)⟩
    · rcases Nat.lt_or_ge k 9219 with h1 | h1
      · rw [show k = 3 + (k - 3) by omega, runClint_add]
        have hS := hLSatp (k - 3) (by omega)
        exact ⟨(hLMode (k - 3) (by omega)).1, (hLMode (k - 3) (by omega)).2, by rw [hS]; decide⟩
      · rcases Nat.lt_or_ge k 9331 with h2 | h2
        · rw [show k = 9219 + (k - 9219) by omega, runClint_add]
          exact ⟨(hMidMode (k - 9219) (by omega)).1, (hMidMode (k - 9219) (by omega)).2, hMidSatp (k - 9219) (by omega)⟩
        · rcases Nat.eq_or_lt_of_le h2 with rfl | h3
          · exact ⟨h9331.priv, h9331.halted, by rw [h9331.satp]; dsimp only [bootPreClintSym]; decide⟩
          · rcases Nat.eq_or_lt_of_le (show 9332 ≤ k by omega) with rfl | h4
            · exact ⟨h9332.priv, h9332.halted, by rw [h9332.satp]; dsimp only [bootPreClintSym]; decide⟩
            · rcases Nat.eq_or_lt_of_le (show 9333 ≤ k by omega) with rfl | h5
              · exact ⟨h9333.priv, h9333.halted, by rw [h9333.satp]; dsimp only [bootPreClintSym]; decide⟩
              · rcases Nat.lt_or_ge k 9339 with h6 | h6
                · rw [show k = 9334 + (k - 9334) by omega, runClint_add]
                  exact ⟨(hTailMode (k - 9334) (by omega)).1, (hTailMode (k - 9334) (by omega)).2, hTailSatp (k - 9334) (by omega)⟩
                · have hk9 : k = 9339 := by unfold PREEMPT_BOOT_STEPS at hk; omega
                  subst hk9
                  exact ⟨h9339.priv, h9339.halted, by rw [h9339.satp]; dsimp only [bootPreMretSym]; decide⟩
  · intro k hk a h1 h2 h3
    by_cases h : k ≤ 9331
    · exact hMem9331 k h a h1 h2 h3
    · rcases Nat.eq_or_lt_of_le (show 9332 ≤ k by omega) with rfl | h'
      · rw [hMem9332]; exact hMem9331 9331 (Nat.le_refl _) a h1 h2 h3
      · rcases Nat.eq_or_lt_of_le (show 9333 ≤ k by omega) with rfl | h''
        · rw [hEq9333]; exact (hMem9333 1 (Nat.le_refl _) a h1 h2 h3).trans (by rw [hMem9332]; exact hMem9331 9331 (Nat.le_refl _) a h1 h2 h3)
        · by_cases h3b : k ≤ 9339
          · rw [show k = 9334 + (k - 9334) by omega, runClint_add]
            exact (hTailMem (k - 9334) (by omega) a h1 h2 h3).trans (hMem9334All a h1 h2 h3)
          · have hkEnd : k = PREEMPT_BOOT_STEPS := by unfold PREEMPT_BOOT_STEPS at hk ⊢; omega
            subst hkEnd
            rw [hMretBase, h9339.mem, ← h9339.mem, hEq9339]
            exact (hTailMem 5 (Nat.le_refl _) a h1 h2 h3).trans (hMem9334All a h1 h2 h3)

/-! ### Trap Handler Symbolic Paths -/

def tagOf (msg : BitVec 64) : BitVec 64 := rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 msg

def scrubRetRegs (r : Regs32) : Regs32 :=
  (((((((r.set t3 0#64).set t4 0#64).set t5 0#64).set t6 0#64).set ra 0#64).set t0 0#64).set t1 0#64).set t2 0#64

def scrubShortRegs (r : Regs32) : Regs32 :=
  (((r.set ra 0#64).set t0 0#64).set t1 0#64).set t2 0#64

theorem scrubRetRegs_eval (r0 : BitVec 5 → BitVec 64) (r : Regs32) (k : BitVec 5) :
    (scrubRetRegs r).eval r0 k =
      if k == ra || k == t0 || k == t1 || k == t2 || k == t3 || k == t4 || k == t5 || k == t6 then 0#64 else r.eval r0 k := by
  simp only [scrubRetRegs, Regs32.eval_set, ra, t0, t1, t2, t3, t4, t5, t6,
    show (1#5 == 0#5) = false from rfl, show (5#5 == 0#5) = false from rfl,
    show (6#5 == 0#5) = false from rfl, show (7#5 == 0#5) = false from rfl,
    show (28#5 == 0#5) = false from rfl, show (29#5 == 0#5) = false from rfl,
    show (30#5 == 0#5) = false from rfl, show (31#5 == 0#5) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have key : ∀ (b1 b5 b6 b7 b28 b29 b30 b31 : Bool) (v : BitVec 64),
      (if b7 = true then 0#64 else if b6 = true then 0#64 else if b5 = true then 0#64 else
       if b1 = true then 0#64 else if b31 = true then 0#64 else if b30 = true then 0#64 else
       if b29 = true then 0#64 else if b28 = true then 0#64 else v) =
      (if (b1 || b5 || b6 || b7 || b28 || b29 || b30 || b31) = true then 0#64 else v) := by
    intro b1 b5 b6 b7 b28 b29 b30 b31 v
    cases b1 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases b28 <;> cases b29 <;> cases b30 <;> cases b31 <;> rfl
  exact key (k == 1#5) (k == 5#5) (k == 6#5) (k == 7#5) (k == 28#5) (k == 29#5) (k == 30#5) (k == 31#5) (r.eval r0 k)

theorem scrubShortRegs_eval (r0 : BitVec 5 → BitVec 64) (r : Regs32) (k : BitVec 5) :
    (scrubShortRegs r).eval r0 k =
      if k == ra || k == t0 || k == t1 || k == t2 then 0#64 else r.eval r0 k := by
  simp only [scrubShortRegs, Regs32.eval_set, ra, t0, t1, t2,
    show (1#5 == 0#5) = false from rfl, show (5#5 == 0#5) = false from rfl,
    show (6#5 == 0#5) = false from rfl, show (7#5 == 0#5) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have key : ∀ (b1 b5 b6 b7 : Bool) (v : BitVec 64),
      (if b7 = true then 0#64 else if b6 = true then 0#64 else if b5 = true then 0#64 else
       if b1 = true then 0#64 else v) =
      (if (b1 || b5 || b6 || b7) = true then 0#64 else v) := by
    intro b1 b5 b6 b7 v
    cases b1 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl
  exact key (k == 1#5) (k == 5#5) (k == 6#5) (k == 7#5) (r.eval r0 k)

/-- A locked M-mode symbolic state (post-boot, `stage3PmpActive`, `mtvec = TRAP_HANDLER_PC`, `mstatus = 0xA_0000_0000`). -/
def lockedSym (pcIdx : Nat) (regs : Regs32) (writes : List MemWrite) (uart : List (BitVec 8))
    (k1 k2 mbMsg mbTag : Option (BitVec 64))
    (mepc mcause mtval satp mie : BitVec 64) (halted : Bool := false) : MSym :=
  { pcIdx, regs, writes, uartTx := uart, k1, k2, mbMsg, mbTag
    mstatus := 0x0000000A00000000#64, mtvec := TRAP_HANDLER_PC
    mepc, mcause, mtval, satp, pmpcfg0 := STAGE3_PMPCFG0
    pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1, pmpaddr2 := STAGE3_PMPADDR2
    pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4, pmpaddr5 := STAGE3_PMPADDR5
    pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7, mie, halted }

/-- Canonical handler entry `MSym` for `m : ClintState`: carries only the inputs inspected by the
    handler (`a0`, `a7`, Vault keys `K1`/`K2`, mailbox `(msg, tag)`, and trap CSRs), leaving all
    other GPRs as `none` (delegating to `m.irq.base.regs`) and `writes = []`, `uartTx = []`. -/
def handlerEntrySym (d : Dom) (a0Val a7Val k1Val k2Val msgVal tagVal mepc mcause mtval mie : BitVec 64) : MSym :=
  lockedSym 127 ((Regs32.empty.set a0 a0Val).set a7 a7Val) [] []
    (some k1Val) (some k2Val) (some msgVal) (some tagVal) mepc mcause mtval d.satp mie

theorem handlerEntrySym_matches (d : Dom) {m : ClintState}
    (hPriv : m.irq.base.privMode = PRIV_M) (hPc : m.irq.base.pc = TRAP_HANDLER_PC)
    (hMs : m.irq.base.mstatus = 0x0000000A00000000#64) (hMtvec : m.irq.base.mtvec = TRAP_HANDLER_PC)
    (hSatp : m.irq.base.satp = d.satp) (hPmp : stage3PmpActive m.irq.base)
    (hX0 : m.irq.base.regs 0#5 = 0#64) (hRom : RomLoaded m.irq.base.mem)
    (hH : m.irq.base.halted = false) (hT : m.irq.base.trapped = false)
    (hSoft : m.irq.soft = 0#64) (hMsip : m.msip = 0#1) :
    (handlerEntrySym d (m.irq.base.regs a0) (m.irq.base.regs a7)
      (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR)
      (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
      m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.mie).Matches
        m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m :=
  { priv := hPriv, pc := hPc
    regs := fun k => by
      dsimp only [handlerEntrySym, lockedSym]
      rw [Regs32.eval_set, Regs32.eval_set]
      have h1 : (a7 == 0#5) = false := rfl
      have h2 : (a0 == 0#5) = false := rfl
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i he; rw [eq_of_beq he]
      · split
        · rename_i he; rw [eq_of_beq he]
        · exact (Regs32.eval_empty m.irq.base.regs hX0 k).symm
    mem := rfl, rom := hRom, uart := (List.append_nil _).symm
    k1Ok := fun _ h => by cases h; rfl
    k2Ok := fun _ h => by cases h; rfl
    mbMsgOk := fun _ h => by cases h; rfl
    mbTagOk := fun _ h => by cases h; rfl
    mstatus := hMs
    mieOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 3 = false by decide)
    mprvOff := (show (0x0000000A00000000#64 : BitVec 64).getLsbD 17 = false by decide)
    mtvec := hMtvec, mepc := rfl, mcause := rfl, mtval := rfl, satp := hSatp
    pmpcfg0 := hPmp.1, pmpaddr0 := hPmp.2.1, pmpaddr1 := hPmp.2.2.1, pmpaddr2 := hPmp.2.2.2.1
    pmpaddr3 := hPmp.2.2.2.2.1, pmpaddr4 := hPmp.2.2.2.2.2.1, pmpaddr5 := hPmp.2.2.2.2.2.2.1
    pmpaddr6 := hPmp.2.2.2.2.2.2.2.1, pmpaddr7 := hPmp.2.2.2.2.2.2.2.2, pmpOk := .inr hPmp
    mie := rfl, soft := hSoft, msip := hMsip, halted := hH, trapped := hT }

private def mStepNoMemWrite (s : MSym) : Bool :=
  match s with
  | { pcIdx, regs, .. } =>
    match romInstr pcIdx with
    | some (.base (.sd _ _ _)) => false
    | some (.base (.sb a _ imm)) => (match regs.get? a with | some va0 => va0 + sext12 imm == UART0_BASE | none => false)
    | _ => true

private def mStepNoSatpWrite (s : MSym) : Bool :=
  match s with
  | { pcIdx, .. } =>
    match romInstr pcIdx with
    | some (.base (.csrrw _ _ csr)) => csr != CSR_SATP
    | _ => true

private def mRunNoMem : Nat → MSym → Bool
  | 0, _ => true
  | n + 1, s => mStepNoMemWrite s && match mStep s with | some s' => mRunNoMem n s' | none => false

private def mRunNoSatp : Nat → MSym → Bool
  | 0, _ => true
  | n + 1, s => mStepNoSatpWrite s && match mStep s with | some s' => mRunNoSatp n s' | none => false

private theorem jumpTo_writes_satp {s s' : MSym} {tgt : BitVec 64} {r' : Regs32} (h : jumpTo s tgt r' = some s') :
    s'.writes = s.writes ∧ s'.satp = s.satp := by
  unfold jumpTo at h; dsimp only at h
  cases hc : (((tgt - 0x80000000#64).toNat / 1100).beq 0 && ((tgt - 0x80000000#64).toNat % 4).beq 0) <;> rw [hc] at h <;> cases h; exact ⟨rfl, rfl⟩

private theorem setPmpAddr_fields (s : MSym) (idx : Fin 8) (v : BitVec 64) :
    (setPmpAddr s idx v).writes = s.writes ∧ (setPmpAddr s idx v).satp = s.satp := by
  rw [setPmpAddr_eq]; match idx with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => exact ⟨rfl, rfl⟩

private theorem csrrwStep_keeps_writes {s s' : MSym} {rd a : BitVec 5} {csr : BitVec 12}
    (hs : csrrwStep s rd a csr = some s') : s'.writes = s.writes := by
  rw [csrrwStep_eq] at hs; split at hs; · cases hs
  cases hva : s.regs.get? a with | none => rw [hva] at hs; cases hs | some v =>
  rw [hva] at hs; dsimp only at hs
  cases hCk : classifyCsr csr with | none => rw [hCk] at hs; cases hs | some ck =>
  rw [hCk] at hs
  cases ck with
  | mie | mtvec | mepc | mcause | mtval | satp => cases hs; rfl
  | pmpcfg0 =>
    dsimp only at hs; split at hs
    · cases hs; rfl
    · cases hs
  | pmpaddr idx =>
    dsimp only at hs; split at hs
    · cases hs; exact (setPmpAddr_fields s idx _).1
    · cases hs

private theorem csrrwStep_keeps_satp {s s' : MSym} {rd a : BitVec 5} {csr : BitVec 12}
    (hs : csrrwStep s rd a csr = some s') (hno : (csr != CSR_SATP) = true) : s'.satp = s.satp := by
  rw [csrrwStep_eq] at hs; split at hs; · cases hs
  cases hva : s.regs.get? a with | none => rw [hva] at hs; cases hs | some v =>
  rw [hva] at hs; dsimp only at hs
  cases hCk : classifyCsr csr with | none => rw [hCk] at hs; cases hs | some ck =>
  rw [hCk] at hs
  have hCsr := classifyCsr_eq hCk
  cases ck with
  | mie | mtvec | mepc | mcause | mtval => cases hs; rfl
  | satp => rw [hCsr] at hno; cases hno
  | pmpcfg0 =>
    dsimp only at hs; split at hs
    · cases hs; rfl
    · cases hs
  | pmpaddr idx =>
    dsimp only at hs; split at hs
    · cases hs; exact (setPmpAddr_fields s idx _).2
    · cases hs

private theorem mStep_keeps_writes {s s' : MSym} (hs : mStep s = some s') (hno : mStepNoMemWrite s = true) :
    s'.writes = s.writes := by
  have hs : (bif s.halted then none else mStepActive s.pcIdx s.regs s.writes s.uartTx s.k1 s.k2 s.mbMsg s.mbTag s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s) = some s' := by rcases s; exact hs
  have hno : (match romInstr s.pcIdx with | some (.base (.sd _ _ _)) => false | some (.base (.sb a _ imm)) => (match s.regs.get? a with | some va0 => va0 + sext12 imm == UART0_BASE | none => false) | _ => true) = true := by rcases s; exact hno
  cases hh : s.halted
  · rw [hh] at hs; simp only [Bool.cond_false] at hs
    unfold mStepActive at hs
    cases hi : romInstr s.pcIdx with
    | none => rw [hi] at hs; cases hs
    | some ins =>
      rw [hi] at hs hno; dsimp only at hs hno
      cases he : evalAlu (pcOf s.pcIdx) s.regs ins with
      | some v => rw [he] at hs; cases hs; rfl
      | none =>
        rw [he] at hs; dsimp only at hs
        cases ins with
        | base b =>
          cases b with
          | bne a b _ | beq a b _ | blt a b _ | bltu a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs
            split at hs
            · exact (jumpTo_writes_satp hs).1
            · cases hs; rfl
          | jal _ _ => dsimp only at hs; exact (jumpTo_writes_satp hs).1
          | jalr _ a _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; exact (jumpTo_writes_satp hs).1
          | ld _ a _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; split at hs <;> cases hs; rfl
          | sd _ _ _ => cases hno
          | sb a b imm =>
            dsimp only at hs hno
            cases ha : s.regs.get? a with | none => rw [ha] at hno; cases hno | some va0 =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha] at hno; rw [ha, hb] at hs; dsimp only at hs hno
            rw [hno] at hs; simp only [↓reduceIte] at hs; cases hs; rfl
          | csrrw rd a csr => exact csrrwStep_keeps_writes hs
          | csrrs _ _ _ =>
            dsimp only at hs; split at hs
            · cases hs
            split at hs
            · cases hs; rfl
            split at hs
            · cases hs; rfl
            split at hs <;> cases hs; rfl
          | csrrc _ a _ =>
            dsimp only at hs; split at hs
            · cases hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; split at hs <;> cases hs; rfl
          | wfi => cases hs; rfl
          | _ => cases hs
        | sfenceVma _ _ => cases hs; rfl
        | _ => cases hs
  · rw [hh] at hs; cases hs

private theorem mStep_keeps_satp {s s' : MSym} (hs : mStep s = some s') (hno : mStepNoSatpWrite s = true) :
    s'.satp = s.satp := by
  have hs : (bif s.halted then none else mStepActive s.pcIdx s.regs s.writes s.uartTx s.k1 s.k2 s.mbMsg s.mbTag s.mstatus s.mepc s.mcause s.satp s.pmpcfg0 s) = some s' := by rcases s; exact hs
  have hno : (match romInstr s.pcIdx with | some (.base (.csrrw _ _ csr)) => csr != CSR_SATP | _ => true) = true := by rcases s; exact hno
  cases hh : s.halted
  · rw [hh] at hs; simp only [Bool.cond_false] at hs
    unfold mStepActive at hs
    cases hi : romInstr s.pcIdx with
    | none => rw [hi] at hs; cases hs
    | some ins =>
      rw [hi] at hs hno; dsimp only at hs hno
      cases he : evalAlu (pcOf s.pcIdx) s.regs ins with
      | some v => rw [he] at hs; cases hs; rfl
      | none =>
        rw [he] at hs; dsimp only at hs
        cases ins with
        | base b =>
          cases b with
          | bne a b _ | beq a b _ | blt a b _ | bltu a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs
            split at hs
            · exact (jumpTo_writes_satp hs).2
            · cases hs; rfl
          | jal _ _ => dsimp only at hs; exact (jumpTo_writes_satp hs).2
          | jalr _ a _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; exact (jumpTo_writes_satp hs).2
          | ld _ a _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; split at hs <;> cases hs; rfl
          | sd a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs; split at hs <;> cases hs; rfl
          | sb a b _ =>
            dsimp only at hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            cases hb : s.regs.get? b with | none => rw [ha, hb] at hs; cases hs | some _ =>
            rw [ha, hb] at hs; dsimp only at hs
            split at hs
            · cases hs; rfl
            split at hs <;> cases hs; rfl
          | csrrw rd a csr => exact csrrwStep_keeps_satp hs hno
          | csrrs _ _ _ =>
            dsimp only at hs; split at hs
            · cases hs
            split at hs
            · cases hs; rfl
            split at hs
            · cases hs; rfl
            split at hs <;> cases hs; rfl
          | csrrc _ a _ =>
            dsimp only at hs; split at hs
            · cases hs
            cases ha : s.regs.get? a with | none => rw [ha] at hs; cases hs | some _ =>
            rw [ha] at hs; dsimp only at hs; split at hs <;> cases hs; rfl
          | wfi => cases hs; rfl
          | _ => cases hs
        | sfenceVma _ _ => cases hs; rfl
        | _ => cases hs
  · rw [hh] at hs; cases hs

private theorem mRunNoMem_sound : ∀ (n : Nat) (s : MSym) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
    s.Matches r0 mem0 uart0 m → mRunNoMem n s = true → ∀ k, k ≤ n → (runClint k smps m).irq.base.mem = m.irq.base.mem
  | 0, _, _, _, _, _, _, _, _, k, hk => by cases Nat.le_zero.mp hk; rfl
  | n + 1, s, r0, mem0, uart0, m, smps, hm, h, k, hk => by
    unfold mRunNoMem at h; simp only [Bool.and_eq_true] at h
    cases hs : mStep s with
    | none => rw [hs] at h; cases h.2
    | some s1 =>
      rw [hs] at h
      have h1 := (mStep_sound hm hs (smps 0)).1
      have hEq : (stepClint (smps 0) m).irq.base.mem = m.irq.base.mem := by
        rw [h1.mem, mStep_keeps_writes hs h.1, hm.mem]
      cases k with
      | zero => rfl
      | succ k =>
        exact (mRunNoMem_sound n s1 r0 mem0 uart0 _ (fun j => smps (j + 1)) h1 h.2 k (Nat.le_of_succ_le_succ hk)).trans hEq

private theorem mRunNoSatp_sound : ∀ (n : Nat) (s : MSym) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8)) (m : ClintState) (smps : Nat → Sample),
    s.Matches r0 mem0 uart0 m → mRunNoSatp n s = true → ∀ k, k ≤ n → (runClint k smps m).irq.base.satp = s.satp
  | 0, _, _, _, _, _, _, hm, _, k, hk => by cases Nat.le_zero.mp hk; exact hm.satp
  | n + 1, s, r0, mem0, uart0, m, smps, hm, h, k, hk => by
    unfold mRunNoSatp at h; simp only [Bool.and_eq_true] at h
    cases hs : mStep s with
    | none => rw [hs] at h; cases h.2
    | some s1 =>
      rw [hs] at h
      have h1 := (mStep_sound hm hs (smps 0)).1
      cases k with
      | zero => exact hm.satp
      | succ k =>
        rw [← mStep_keeps_satp hs h.1]
        exact mRunNoSatp_sound n s1 r0 mem0 uart0 _ (fun j => smps (j + 1)) h1 h.2 k (Nat.le_of_succ_le_succ hk)

private theorem mRunNoMem_add : ∀ {a b : Nat} {s s1 : MSym},
    mRun a s = some s1 → mRunNoMem a s = true → mRunNoMem b s1 = true → mRunNoMem (a + b) s = true
  | 0, _, _, _, h1, _, h3 => by cases h1; rw [Nat.zero_add]; exact h3
  | a + 1, b, s, s1, h1, h2, h3 => by
    rw [Nat.succ_add]; unfold mRun at h1; unfold mRunNoMem at h2 ⊢
    simp only [Bool.and_eq_true] at h2 ⊢
    cases hs : mStep s with
    | none => rw [hs] at h1; cases h1
    | some t => rw [hs] at h1 h2; exact ⟨h2.1, mRunNoMem_add h1 h2.2 h3⟩

private theorem mRunNoSatp_add : ∀ {a b : Nat} {s s1 : MSym},
    mRun a s = some s1 → mRunNoSatp a s = true → mRunNoSatp b s1 = true → mRunNoSatp (a + b) s = true
  | 0, _, _, _, h1, _, h3 => by cases h1; rw [Nat.zero_add]; exact h3
  | a + 1, b, s, s1, h1, h2, h3 => by
    rw [Nat.succ_add]; unfold mRun at h1; unfold mRunNoSatp at h2 ⊢
    simp only [Bool.and_eq_true] at h2 ⊢
    cases hs : mStep s with
    | none => rw [hs] at h1; cases h1
    | some t => rw [hs] at h1 h2; exact ⟨h2.1, mRunNoSatp_add h1 h2.2 h3⟩

private theorem mRun_step {n : Nat} {s s1 s2 : MSym} (h1 : mStep s = some s1) (h2 : mRun n s1 = some s2) :
    mRun (n + 1) s = some s2 := by unfold mRun; rw [h1]; exact h2

private theorem mRunNoMem_step {n : Nat} {s s1 : MSym} (hm : mStepNoMemWrite s = true) (h1 : mStep s = some s1)
    (h2 : mRunNoMem n s1 = true) : mRunNoMem (n + 1) s = true := by
  unfold mRunNoMem; rw [hm, h1]; exact h2

private theorem mRunNoSatp_step {n : Nat} {s s1 : MSym} (hs : mStepNoSatpWrite s = true) (h1 : mStep s = some s1)
    (h2 : mRunNoSatp n s1 = true) : mRunNoSatp (n + 1) s = true := by
  unfold mRunNoSatp; rw [hs, h1]; exact h2

private theorem mRun_add_eq (a b c : Nat) (hc : a + b = c) {s s1 s2 : MSym}
    (h1 : mRun a s = some s1) (h2 : mRun b s1 = some s2) : mRun c s = some s2 :=
  hc ▸ mRun_add h1 h2

private theorem mRunNoMem_add_eq (a b c : Nat) (hc : a + b = c) {s s1 : MSym}
    (h1 : mRun a s = some s1) (hm1 : mRunNoMem a s = true) (hm2 : mRunNoMem b s1 = true) :
    mRunNoMem c s = true :=
  hc ▸ mRunNoMem_add h1 hm1 hm2

private theorem mRunNoSatp_add_eq (a b c : Nat) (hc : a + b = c) {s s1 : MSym}
    (h1 : mRun a s = some s1) (hs1 : mRunNoSatp a s = true) (hs2 : mRunNoSatp b s1 = true) :
    mRunNoSatp c s = true :=
  hc ▸ mRunNoSatp_add h1 hs1 hs2

private theorem scrub_ret_mrun_8 (r : Regs32) (ws : List MemWrite) (u : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval satp mie : BitVec 64) :
    mRun 8 (lockedSym 220 r ws u k1o k2o mo to' mepc mcause mtval satp mie) =
    some (lockedSym 228 (scrubRetRegs r) ws u k1o k2o mo to' mepc mcause mtval satp mie) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  exact mRun_add_eq 4 4 8 rfl
    (s1 := lockedSym 224 ((((r.set t3 0#64).set t4 0#64).set t5 0#64).set t6 0#64) ws u k1o k2o mo to' mepc mcause mtval satp mie) rfl rfl

private theorem eperm_mrun_10 (r : Regs32) (k1o k2o mo to' : Option (BitVec 64))
    (mepc mcause mtval satp mie : BitVec 64) :
    mRun 10 (lockedSym 229 r [] [] k1o k2o mo to' mepc mcause mtval satp mie) =
    some (lockedSym 228 (scrubRetRegs (r.set a0 (-1#64))) [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  exact mRun_add_eq 2 8 10 rfl
    (s1 := lockedSym 220 (r.set a0 (-1#64)) [] [] k1o k2o mo to' mepc mcause mtval satp mie) rfl
    (scrub_ret_mrun_8 (r.set a0 (-1#64)) [] [] k1o k2o mo to' mepc mcause mtval satp mie)

private theorem satp_domA_mod2 : BitVec.ofNat 64 (SATP_DOMA.toNat % 2) = 0#64 := by decide
private theorem satp_domB_mod2 : BitVec.ofNat 64 (SATP_DOMB.toNat % 2) = 1#64 := by decide

private def domBitOf : Dom → BitVec 64
  | .A => 0#64
  | .B => 1#64

private theorem mStep_blt_false {s : MSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hI : romInstr s.pcIdx = some (.base (.blt a b off)))
    (hA : s.regs.get? a = some va) (hB : s.regs.get? b = some vb) (hC : BitVec.slt va vb = false) :
    mStep s = some { s with pcIdx := s.pcIdx + 1 } := by
  rcases s; simp only [mStep, mStepActive] at *; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA, hB]; dsimp only; rw [hC]; rfl

private theorem mStep_bne_true {s : MSym} {pcIdx tgtIdx : Nat} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hPc : s.pcIdx = pcIdx) (hI : romInstr pcIdx = some (.base (.bne a b off)))
    (hA : s.regs.get? a = some va) (hB : s.regs.get? b = some vb) (hC : (va != vb) = true)
    (hT : (pcOf pcIdx + sext13 off - 0x80000000#64).toNat = 4 * tgtIdx) (hLt : tgtIdx < 275) :
    mStep s = some { s with pcIdx := tgtIdx } := by
  rcases s; simp only [mStep, mStepActive] at *; subst hPc; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA, hB]; dsimp only
  rw [hC]; simp only [↓reduceIte]; unfold jumpTo; dsimp only; rw [hT]
  have hCond : ((4 * tgtIdx / 1100).beq 0 && (4 * tgtIdx % 4).beq 0) = true := by simp only [Bool.and_eq_true, Nat.beq_eq]; omega
  rw [hCond, show 4 * tgtIdx / 4 = tgtIdx by omega]; rfl

private theorem mStep_bne_false {s : MSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hI : romInstr s.pcIdx = some (.base (.bne a b off)))
    (hA : s.regs.get? a = some va) (hB : s.regs.get? b = some vb) (hC : (va != vb) = false) :
    mStep s = some { s with pcIdx := s.pcIdx + 1 } := by
  rcases s; simp only [mStep, mStepActive] at *; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA, hB]; dsimp only; rw [hC]; rfl

private theorem mStep_beq_true {s : MSym} {pcIdx tgtIdx : Nat} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hPc : s.pcIdx = pcIdx) (hI : romInstr pcIdx = some (.base (.beq a b off)))
    (hA : s.regs.get? a = some va) (hB : s.regs.get? b = some vb) (hC : (va == vb) = true)
    (hT : (pcOf pcIdx + sext13 off - 0x80000000#64).toNat = 4 * tgtIdx) (hLt : tgtIdx < 275) :
    mStep s = some { s with pcIdx := tgtIdx } := by
  rcases s; simp only [mStep, mStepActive] at *; subst hPc; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA, hB]; dsimp only
  rw [hC]; simp only [↓reduceIte]; unfold jumpTo; dsimp only; rw [hT]
  have hCond : ((4 * tgtIdx / 1100).beq 0 && (4 * tgtIdx % 4).beq 0) = true := by simp only [Bool.and_eq_true, Nat.beq_eq]; omega
  rw [hCond, show 4 * tgtIdx / 4 = tgtIdx by omega]; rfl

private theorem mStep_bltu_true {s : MSym} {pcIdx tgtIdx : Nat} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hPc : s.pcIdx = pcIdx) (hI : romInstr pcIdx = some (.base (.bltu a b off)))
    (hA : s.regs.get? a = some va) (hB : s.regs.get? b = some vb) (hC : BitVec.ult va vb = true)
    (hT : (pcOf pcIdx + sext13 off - 0x80000000#64).toNat = 4 * tgtIdx) (hLt : tgtIdx < 275) :
    mStep s = some { s with pcIdx := tgtIdx } := by
  rcases s; simp only [mStep, mStepActive] at *; subst hPc; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA, hB]; dsimp only
  rw [hC]; simp only [↓reduceIte]; unfold jumpTo; dsimp only; rw [hT]
  have hCond : ((4 * tgtIdx / 1100).beq 0 && (4 * tgtIdx % 4).beq 0) = true := by simp only [Bool.and_eq_true, Nat.beq_eq]; omega
  rw [hCond, show 4 * tgtIdx / 4 = tgtIdx by omega]; rfl

private theorem mStep_bltu_false {s : MSym} {a b : BitVec 5} {off : BitVec 13} {va vb : BitVec 64}
    (hH : s.halted = false) (hI : romInstr s.pcIdx = some (.base (.bltu a b off)))
    (hA : s.regs.get? a = some va) (hB : s.regs.get? b = some vb) (hC : BitVec.ult va vb = false) :
    mStep s = some { s with pcIdx := s.pcIdx + 1 } := by
  rcases s; simp only [mStep, mStepActive] at *; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA, hB]; dsimp only; rw [hC]; rfl

private theorem mStep_addi_eq {s : MSym} {rd a : BitVec 5} {k : BitVec 12} {va : BitVec 64} {r' : Regs32}
    (hH : s.halted = false) (hI : romInstr s.pcIdx = some (.base (.addi rd a k)))
    (hA : s.regs.get? a = some va) (hR : s.regs.set rd (va + sext12 k) = r') :
    mStep s = some { s with pcIdx := s.pcIdx + 1, regs := r' } := by
  rcases s; simp only [mStep, mStepActive] at *; rw [hH]; rw [hI]; dsimp only [evalAlu]; rw [hA]; dsimp only; rw [hR]; rfl

private theorem mStep_csrrs_satp_eq {s : MSym} {rd : BitVec 5}
    (hH : s.halted = false) (hI : romInstr s.pcIdx = some (.base (.csrrs rd x0 CSR_SATP))) :
    mStep s = some { s with pcIdx := s.pcIdx + 1, regs := s.regs.set rd s.satp } := by
  rcases s; simp only [mStep, mStepActive] at *; rw [hH]; rw [hI]; rfl

private theorem regs_swap_t0_t2 (x : Regs32) (a b c : BitVec 64) :
    ((x.set t0 a).set t2 b).set t0 c = (x.set t0 c).set t2 b := by rcases x; rfl

private theorem mStep_andi_136 (r : Regs32) (k1o k2o mo to' : Option (BitVec 64))
    (mepc mcause mtval satp mie : BitVec 64) (v : BitVec 64)
    (hMod : BitVec.ofNat 64 (satp.toNat % 2) = v) :
    mStep (lockedSym 136 (r.set t2 satp) [] [] k1o k2o mo to' mepc mcause mtval satp mie) =
    some (lockedSym 137 (r.set t2 v) [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  unfold mStep mStepActive lockedSym; dsimp only
  rw [show romInstr 136 = some (.base (.andi t2 t2 1#12)) from rfl]
  dsimp only [Bool.cond_false, evalAlu]
  rw [show (Regs32.set ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩ t2 satp).get? t2 = some satp from rfl]
  dsimp only; rw [hMod]; rfl

private theorem mStep_andi_232 (r : Regs32) (k1o k2o mo to' : Option (BitVec 64))
    (mepc mcause mtval satp mie : BitVec 64) (v : BitVec 64)
    (hMod : BitVec.ofNat 64 (satp.toNat % 2) = v) :
    mStep (lockedSym 232 (r.set t2 satp) [] [] k1o k2o mo to' mepc mcause mtval satp mie) =
    some (lockedSym 233 (r.set t2 v) [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  unfold mStep mStepActive lockedSym; dsimp only
  rw [show romInstr 232 = some (.base (.andi t2 t2 1#12)) from rfl]
  dsimp only [Bool.cond_false, evalAlu]
  rw [show (Regs32.set ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩ t2 satp).get? t2 = some satp from rfl]
  dsimp only; rw [hMod]; rfl

private theorem ecall_prologue_10 (d : Dom) (a0Val a7Val : BitVec 64)
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mtval mie : BitVec 64) :
    let r := (Regs32.empty.set a0 a0Val).set a7 a7Val
    let domBit : BitVec 64 := domBitOf d
    let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval d.satp mie
    let s10 := lockedSym 137 (((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)).set t2 domBit)
      [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval d.satp mie
    mRun 10 s0 = some s10 ∧ mRunNoMem 10 s0 = true ∧ mRunNoSatp 10 s0 = true := by
  cases d with
  | A =>
    let r := (Regs32.empty.set a0 a0Val).set a7 a7Val
    let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie
    let s4 := lockedSym 131 (r.set t0 0#64) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie
    let s5 := lockedSym 132 ((r.set t0 0#64).set t2 mepc) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie
    let s6 := lockedSym 133 ((r.set t0 0#64).set t2 (mepc + 4#64)) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie
    let s7 := lockedSym 134 ((r.set t0 0#64).set t2 (mepc + 4#64)) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
    let s8 := lockedSym 135 (((r.set t0 0#64).set t2 (mepc + 4#64)).set t1 (a7Val + sext12 0xFFD#12)) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
    let s9 := lockedSym 136 (((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)).set t2 SATP_DOMA) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
    let s10 := lockedSym 137 (((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)).set t2 0#64) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
    have h04 : mRun 4 s0 = some s4 := rfl
    have h45 : mStep s4 = some s5 := rfl
    have h56 : mStep s5 = some s6 := rfl
    have h67 : mStep s6 = some s7 := rfl
    have h78 : mStep s7 = some s8 := rfl
    have h89 : mStep s8 = some s9 := rfl
    have h910 : mStep s9 = some s10 := mStep_andi_136 ((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)) k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie 0#64 satp_domA_mod2
    have h410 : mRun 6 s4 = some s10 :=
      mRun_step h45 (mRun_step h56 (mRun_step h67 (mRun_step h78 (mRun_step h89 (mRun_step h910 rfl)))))
    have h410M : mRunNoMem 6 s4 = true :=
      mRunNoMem_step rfl h45 (mRunNoMem_step rfl h56 (mRunNoMem_step rfl h67 (mRunNoMem_step rfl h78 (mRunNoMem_step rfl h89 (mRunNoMem_step rfl h910 rfl)))))
    have h410S : mRunNoSatp 6 s4 = true :=
      mRunNoSatp_step rfl h45 (mRunNoSatp_step rfl h56 (mRunNoSatp_step rfl h67 (mRunNoSatp_step rfl h78 (mRunNoSatp_step rfl h89 (mRunNoSatp_step rfl h910 rfl)))))
    exact ⟨mRun_add h04 h410, mRunNoMem_add h04 rfl h410M, mRunNoSatp_add h04 rfl h410S⟩
  | B =>
    let r := (Regs32.empty.set a0 a0Val).set a7 a7Val
    let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMB mie
    let s4 := lockedSym 131 (r.set t0 0#64) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMB mie
    let s5 := lockedSym 132 ((r.set t0 0#64).set t2 mepc) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMB mie
    let s6 := lockedSym 133 ((r.set t0 0#64).set t2 (mepc + 4#64)) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval SATP_DOMB mie
    let s7 := lockedSym 134 ((r.set t0 0#64).set t2 (mepc + 4#64)) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    let s8 := lockedSym 135 (((r.set t0 0#64).set t2 (mepc + 4#64)).set t1 (a7Val + sext12 0xFFD#12)) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    let s9 := lockedSym 136 (((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)).set t2 SATP_DOMB) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    let s10 := lockedSym 137 (((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)).set t2 1#64) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    have h04 : mRun 4 s0 = some s4 := rfl
    have h45 : mStep s4 = some s5 := rfl
    have h56 : mStep s5 = some s6 := rfl
    have h67 : mStep s6 = some s7 := rfl
    have h78 : mStep s7 = some s8 := rfl
    have h89 : mStep s8 = some s9 := rfl
    have h910 : mStep s9 = some s10 := mStep_andi_136 ((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)) k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie 1#64 satp_domB_mod2
    have h410 : mRun 6 s4 = some s10 :=
      mRun_step h45 (mRun_step h56 (mRun_step h67 (mRun_step h78 (mRun_step h89 (mRun_step h910 rfl)))))
    have h410M : mRunNoMem 6 s4 = true :=
      mRunNoMem_step rfl h45 (mRunNoMem_step rfl h56 (mRunNoMem_step rfl h67 (mRunNoMem_step rfl h78 (mRunNoMem_step rfl h89 (mRunNoMem_step rfl h910 rfl)))))
    have h410S : mRunNoSatp 6 s4 = true :=
      mRunNoSatp_step rfl h45 (mRunNoSatp_step rfl h56 (mRunNoSatp_step rfl h67 (mRunNoSatp_step rfl h78 (mRunNoSatp_step rfl h89 (mRunNoSatp_step rfl h910 rfl)))))
    exact ⟨mRun_add h04 h410, mRunNoMem_add h04 rfl h410M, mRunNoSatp_add h04 rfl h410S⟩


/-- `wc_mac61` (`[259..274]`): computes `rv64mMersenne61Mac k1 k2 msg` into `t1` and returns to `retIdx`
    in 15 or 16 M-mode instructions without modifying memory, UART, CSRs, or non-scratch registers. -/
theorem wc_mac61_runs {retIdx : Nat} (hRet : retIdx < 275) (r : Regs32) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval satp mie k1 k2 msg : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 259 ((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 msg) [] [] k1o k2o mo to' mepc mcause mtval satp mie).Matches r0 mem0 uart0 m) :
    ∃ n y2 y5, (n = 15 ∨ n = 16) ∧
      mRun n (lockedSym 259 ((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 msg) [] [] k1o k2o mo to' mepc mcause mtval satp mie) =
        some (lockedSym retIdx (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 y5).set t6 P61_BV).set t2 y2).set t1 (rv64mMersenne61Mac k1 k2 msg))
          [] [] k1o k2o mo to' mepc mcause mtval satp mie) ∧
      (lockedSym retIdx (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 y5).set t6 P61_BV).set t2 y2).set t1 (rv64mMersenne61Mac k1 k2 msg))
        [] [] k1o k2o mo to' mepc mcause mtval satp mie).Matches r0 mem0 uart0 (runClint n smps m) ∧
      (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      (∀ k, k ≤ n → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = satp) ∧
      (runClint n smps m).mtimecmp = m.mtimecmp ∧ (runClint n smps m).offset = m.offset := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let lo  : BitVec 64 := k1 * msg
  let hi  : BitVec 64 := BitVec.ofNat 64 ((k1.toNat * msg.toNat) >>> 64)
  let up  : BitVec 64 := (hi <<< 3) ||| (lo >>> 61)
  let s2  : BitVec 64 := (lo &&& P61_BV) + up + k2
  let f   : BitVec 64 := (s2 &&& P61_BV) + (s2 >>> 61)
  let s0  := lockedSym 259 ((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 msg) [] [] k1o k2o mo to' mepc mcause mtval satp mie
  let s13 := lockedSym 272 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f)
    [] [] k1o k2o mo to' mepc mcause mtval satp mie
  have h13 : mRun 13 s0 = some s13 := rfl
  have h13M : mRunNoMem 13 s0 = true := rfl
  have h13S : mRunNoSatp 13 s0 = true := rfl
  have hJumpRet : ∀ res : BitVec 64,
      jumpTo (lockedSym 274 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 res)
          [] [] k1o k2o mo to' mepc mcause mtval satp mie)
        ((pcOf retIdx + sext12 0#12) &&& ~~~1#64)
        ((((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 res).set x0 (pcOf 274 + 4#64)) =
      some (lockedSym retIdx (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 res)
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
    intro res
    have hMask : (pcOf retIdx + sext12 0#12) &&& ~~~1#64 = pcOf retIdx := by
      have h0 : sext12 0#12 = 0#64 := rfl
      rw [h0, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (~~~1#64 : BitVec 64).toNat = 2 ^ 64 - 2 by decide]
      unfold pcOf
      have hpc : (0x80000000#64 + BitVec.ofNat 64 (4 * retIdx)).toNat = 0x80000000 + 4 * retIdx := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hpc]
      have : ∀ n : Nat, n < 2 ^ 64 → n % 2 = 0 → n &&& (2 ^ 64 - 2) = n := by
        intro n hn h2
        have hbv : (BitVec.ofNat 64 n &&& ~~~1#64).toNat = n := by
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
        rwa [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (~~~1#64 : BitVec 64).toNat = 2 ^ 64 - 2 by decide] at hbv
      exact this _ (by omega) (by omega)
    unfold jumpTo; dsimp only; rw [hMask]
    have hpc : (pcOf retIdx - 0x80000000#64).toNat = 4 * retIdx := by
      unfold pcOf; rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [hpc]
    have hCond : ((4 * retIdx / 1100).beq 0 && (4 * retIdx % 4).beq 0) = true := by
      simp only [Bool.and_eq_true, Nat.beq_eq]; omega
    have hSetX0 : ∀ (x : Regs32) (v : BitVec 64), x.set x0 v = x := fun x _ => by rcases x; rfl
    rw [hCond, show 4 * retIdx / 4 = retIdx by omega, hSetX0]; rfl
  have hMacEq : (if BitVec.ult f P61_BV then f else f - P61_BV) = rv64mMersenne61Mac k1 k2 msg := rfl
  have hStep274 : ∀ res : BitVec 64,
      mStep (lockedSym 274 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 res)
          [] [] k1o k2o mo to' mepc mcause mtval satp mie) =
      some (lockedSym retIdx (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 res)
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := fun res => by
    unfold mStep mStepActive lockedSym; dsimp only
    rw [show romInstr 274 = some (.base (.jalr x0 ra 0#12)) from rfl]
    dsimp only [Bool.cond_false, evalAlu]
    rw [show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 res).get? ra = some (pcOf retIdx) from rfl]
    dsimp only; exact hJumpRet res
  cases hUlt : BitVec.ult f P61_BV with
  | true =>
    have hStep272 : mStep s13 = some (lockedSym 274 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f)
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
      unfold mStep mStepActive s13 lockedSym; dsimp only
      rw [show romInstr 272 = some (.base (.bltu t1 t6 8#13)) from rfl]
      dsimp only [Bool.cond_false, evalAlu]
      rw [show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t1 = some f from rfl,
          show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t6 = some P61_BV from rfl]
      dsimp only; rw [hUlt]; simp only [↓reduceIte]; unfold jumpTo; dsimp only; rw [show (pcOf 272 + sext13 8#13 - 0x80000000#64).toNat = 0x448 by decide]; rfl
    have h2 : mRun 2 s13 = some (lockedSym retIdx (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f)
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := mRun_step hStep272 (mRun_step (hStep274 f) rfl)
    have h2M : mRunNoMem 2 s13 = true := mRunNoMem_step rfl hStep272 (mRunNoMem_step rfl (hStep274 f) rfl)
    have h2S : mRunNoSatp 2 s13 = true := mRunNoSatp_step rfl hStep272 (mRunNoSatp_step rfl (hStep274 f) rfl)
    have hRun15 := mRun_add h13 h2
    have hM15 := mRunNoMem_add h13 h13M h2M
    have hS15 := mRunNoSatp_add h13 h13S h2S
    rw [← hMacEq, hUlt]; simp only [↓reduceIte]
    obtain ⟨hEnd, hMode, _, _, hCmp, hOff⟩ := mRun_sound 15 _ _ r0 mem0 uart0 m smps hm hRun15
    exact ⟨15, s2 >>> 61, lo >>> 61, .inl rfl, hRun15, hEnd, hMode,
      fun k hk => ⟨mRunNoMem_sound 15 s0 r0 mem0 uart0 m smps hm hM15 k hk,
                   mRunNoSatp_sound 15 s0 r0 mem0 uart0 m smps hm hS15 k hk⟩, hCmp, hOff⟩
  | false =>
    have hStep272 : mStep s13 = some (lockedSym 273 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f)
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
      unfold mStep mStepActive s13 lockedSym; dsimp only
      rw [show romInstr 272 = some (.base (.bltu t1 t6 8#13)) from rfl]
      dsimp only [Bool.cond_false, evalAlu]
      rw [show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t1 = some f from rfl,
          show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t6 = some P61_BV from rfl]
      dsimp only; rw [hUlt]; rfl
    have hStep273 : mStep (lockedSym 273 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f)
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) =
      some (lockedSym 274 (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 (f - P61_BV))
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := by
      unfold mStep mStepActive lockedSym; dsimp only
      rw [show romInstr 273 = some (.base (.sub t1 t1 t6)) from rfl]
      dsimp only [Bool.cond_false, evalAlu]
      rw [show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t1 = some f from rfl,
          show (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 f).get? t6 = some P61_BV from rfl]
      have hSetT1 : ∀ (x : Regs32) (a b : BitVec 64), (x.set t1 a).set t1 b = x.set t1 b := fun x _ _ => by rcases x; rfl
      dsimp only; rw [hSetT1]
    have h3 : mRun 3 s13 = some (lockedSym retIdx (((((((r.set ra (pcOf retIdx)).set t3 k1).set t4 k2).set t5 (lo >>> 61)).set t6 P61_BV).set t2 (s2 >>> 61)).set t1 (f - P61_BV))
        [] [] k1o k2o mo to' mepc mcause mtval satp mie) := mRun_step hStep272 (mRun_step hStep273 (mRun_step (hStep274 (f - P61_BV)) rfl))
    have h3M : mRunNoMem 3 s13 = true := mRunNoMem_step rfl hStep272 (mRunNoMem_step rfl hStep273 (mRunNoMem_step rfl (hStep274 (f - P61_BV)) rfl))
    have h3S : mRunNoSatp 3 s13 = true := mRunNoSatp_step rfl hStep272 (mRunNoSatp_step rfl hStep273 (mRunNoSatp_step rfl (hStep274 (f - P61_BV)) rfl))
    have hRun16 := mRun_add h13 h3
    have hM16 := mRunNoMem_add h13 h13M h3M
    have hS16 := mRunNoSatp_add h13 h13S h3S
    rw [← hMacEq, hUlt]; simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hEnd, hMode, _, _, hCmp, hOff⟩ := mRun_sound 16 _ _ r0 mem0 uart0 m smps hm hRun16
    exact ⟨16, s2 >>> 61, lo >>> 61, .inr rfl, hRun16, hEnd, hMode,
      fun k hk => ⟨mRunNoMem_sound 16 s0 r0 mem0 uart0 m smps hm hM16 k hk,
                   mRunNoSatp_sound 16 s0 r0 mem0 uart0 m smps hm hS16 k hk⟩, hCmp, hOff⟩

private theorem switch_to_B_allZero (r : Regs32) (ws : List MemWrite) (u : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval satp mie : BitVec 64)
    (_hSlot0 : (0 : Nat) = 0 := rfl) :
    mRun 44 (lockedSym 160 r ws u k1o k2o mo to' mepc mcause mtval satp mie) =
      some (lockedSym 228 Regs32.allZero ws u k1o k2o mo to' DOMB_VA_CODE 0#64 0#64 SATP_DOMB 0#64) ∧
    mRunNoMem 44 (lockedSym 160 r ws u k1o k2o mo to' mepc mcause mtval satp mie) = true := by
  rcases r; exact ⟨rfl, rfl⟩

/-- Shared `switch_to_B` epilogue (`[160..195]`, `[220..228]`): 45 M-mode instructions that clear `mie`,
    `mcause`, `mtval`, switch `satp := SATP_DOMB`, `sfence.vma`, set `mepc := 0x4000`, scrub all 31 GPRs
    to 0, and `mret` into Domain B without modifying memory or UART. -/
theorem switch_to_B_runs (r : Regs32) (_hSlot0 : (0 : Nat) = 0)
    (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (ws : List MemWrite) (u : List (BitVec 8)) (k1o k2o mo to' : Option (BitVec 64))
    (mepc mcause mtval satp mie : BitVec 64) {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 160 r ws u k1o k2o mo to' mepc mcause mtval satp mie).Matches r0 mem0 uart0 m) :
    let mEnd := runClint 45 smps m
    mEnd.irq.base.privMode = PRIV_U ∧
    mEnd.irq.base.pc = DOMB_VA_CODE ∧
    mEnd.irq.base.regs = (fun _ => 0#64) ∧
    mEnd.irq.base.mem = m.irq.base.mem ∧
    mEnd.irq.base.uartTx = uart0 ++ u ∧
    mEnd.irq.base.mstatus = 0x0000000A00000080#64 ∧
    mEnd.irq.base.mtvec = TRAP_HANDLER_PC ∧
    mEnd.irq.base.mepc = DOMB_VA_CODE ∧
    mEnd.irq.base.mcause = 0#64 ∧
    mEnd.irq.base.mtval = 0#64 ∧
    mEnd.irq.base.satp = SATP_DOMB ∧
    stage3PmpActive mEnd.irq.base ∧
    mEnd.irq.base.halted = false ∧
    mEnd.irq.base.trapped = false ∧
    mEnd.irq.mie = 0#64 ∧
    mEnd.irq.soft = 0#64 ∧
    mEnd.msip = 0#1 ∧
    mEnd.mtimecmp = m.mtimecmp ∧
    mEnd.offset = m.offset ∧
    (∀ k, k < 45 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 45 → (runClint k smps m).irq.base.mem = m.irq.base.mem) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 160 r ws u k1o k2o mo to' mepc mcause mtval satp mie
  let s44 := lockedSym 228 Regs32.allZero ws u k1o k2o mo to' DOMB_VA_CODE 0#64 0#64 SATP_DOMB 0#64
  obtain ⟨h44, h44M⟩ := switch_to_B_allZero r ws u k1o k2o mo to' mepc mcause mtval satp mie rfl
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 44 s0 s44 r0 mem0 uart0 m smps hm h44
  have hMidMem := mRunNoMem_sound 44 s0 r0 mem0 uart0 m smps hm h44M
  obtain ⟨hB, hMie, hSoft, hMsip, hCmp, hOff⟩ := mstep_mret hMid (.inr rfl) rfl rfl (smps 44)
  have h45 : runClint 45 smps m = stepClint (smps 44) (runClint 44 smps m) := by
    rw [show (45 : Nat) = 44 + 1 by decide, runClint_add]; rfl
  rw [← h45] at hB hMie hSoft hMsip hCmp hOff
  have hRegsZero : (runClint 45 smps m).irq.base.regs = fun _ => 0#64 := by
    funext k; rw [hB]; exact (hMid.regs k).trans (Regs32.eval_allZero r0 k)
  refine ⟨by rw [hB], by rw [hB]; show legalEpc DOMB_VA_CODE = DOMB_VA_CODE; decide, hRegsZero, by rw [hB]; exact hMidMem _ (Nat.le_refl _),
    by rw [hB]; exact hMid.uart, by rw [hB], by rw [hB]; exact hMid.mtvec,
    by rw [hB]; exact hMid.mepc, by rw [hB]; exact hMid.mcause, by rw [hB]; exact hMid.mtval,
    by rw [hB]; exact hMid.satp, by rw [hB]; exact hMid.pmpOk.resolve_left (show STAGE3_PMPCFG0 ≠ 0#64 by decide),
    by rw [hB]; exact hMid.halted, by rw [hB]; exact hMid.trapped,
    hMie, hSoft, hMsip, hCmp.trans hMidCmp, hOff.trans hMidOff, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 44 with h | h
    · exact hMidMode k h
    · have hk44 : k = 44 := by omega
      subst hk44; exact ⟨hMid.priv, hMid.halted⟩
  · intro k hk
    by_cases h : k ≤ 44
    · exact hMidMem k h
    · have hk45 : k = 45 := by omega
      subst hk45; rw [hB]; exact hMidMem 44 (Nat.le_refl _)

/-- Shared `scrub_ret` epilogue (`[220..228]`): 9 M-mode instructions scrubbing `t0..t6, ra` and executing `mret`. -/
theorem scrub_ret_runs (r : Regs32) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
    (uart0 : List (BitVec 8)) (ws : List MemWrite) (u : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval satp mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 220 r ws u k1o k2o mo to' mepc mcause mtval satp mie).Matches r0 mem0 uart0 m) :
    let mEnd := runClint 9 smps m
    mEnd.irq.base.privMode = PRIV_U ∧
    mEnd.irq.base.pc = legalEpc mepc ∧
    (∀ k, mEnd.irq.base.regs k = (scrubRetRegs r).eval r0 k) ∧
    mEnd.irq.base.mem = m.irq.base.mem ∧
    mEnd.irq.base.uartTx = uart0 ++ u ∧
    mEnd.irq.base.mstatus = 0x0000000A00000080#64 ∧
    mEnd.irq.base.mtvec = TRAP_HANDLER_PC ∧
    mEnd.irq.base.satp = satp ∧
    stage3PmpActive mEnd.irq.base ∧
    mEnd.irq.base.halted = false ∧
    mEnd.irq.base.trapped = false ∧
    mEnd.irq.mie = mie ∧
    mEnd.irq.soft = 0#64 ∧
    mEnd.msip = 0#1 ∧
    mEnd.mtimecmp = m.mtimecmp ∧
    mEnd.offset = m.offset ∧
    (∀ k, k < 9 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 9 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = satp) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 220 r ws u k1o k2o mo to' mepc mcause mtval satp mie
  let s8 := lockedSym 228 (scrubRetRegs r) ws u k1o k2o mo to' mepc mcause mtval satp mie
  have h8 : mRun 8 s0 = some s8 := rfl
  have h8M : mRunNoMem 8 s0 = true := rfl
  have h8S : mRunNoSatp 8 s0 = true := rfl
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 8 s0 s8 r0 mem0 uart0 m smps hm h8
  have hMidMem := mRunNoMem_sound 8 s0 r0 mem0 uart0 m smps hm h8M
  have hMidSatp := mRunNoSatp_sound 8 s0 r0 mem0 uart0 m smps hm h8S
  obtain ⟨hB, hMie, hSoft, hMsip, hCmp, hOff⟩ := mstep_mret hMid (.inr rfl) rfl rfl (smps 8)
  have h9 : runClint 9 smps m = stepClint (smps 8) (runClint 8 smps m) := by
    rw [show (9 : Nat) = 8 + 1 by decide, runClint_add]; rfl
  rw [← h9] at hB hMie hSoft hMsip hCmp hOff
  refine ⟨by rw [hB], by rw [hB]; rfl, fun k => by rw [hB]; exact hMid.regs k, by rw [hB]; exact hMidMem _ (Nat.le_refl _),
    by rw [hB]; exact hMid.uart, by rw [hB], by rw [hB]; exact hMid.mtvec, by rw [hB]; exact hMid.satp,
    by rw [hB]; exact hMid.pmpOk.resolve_left (show STAGE3_PMPCFG0 ≠ 0#64 by decide), by rw [hB]; exact hMid.halted,
    by rw [hB]; exact hMid.trapped, hMie, hSoft, hMsip, hCmp.trans hMidCmp, hOff.trans hMidOff, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 8 with h | h
    · exact hMidMode k h
    · have hk8 : k = 8 := by omega
      subst hk8; exact ⟨hMid.priv, hMid.halted⟩
  · intro k hk
    by_cases h : k ≤ 8
    · exact ⟨hMidMem k h, hMidSatp k h⟩
    · have hk9 : k = 9 := by omega
      subst hk9; exact ⟨by rw [hB]; exact hMidMem _ (Nat.le_refl _), by rw [hB]; exact hMid.satp⟩

/-- Shared `scrub_short` epilogue (`[224..228]`): 5 M-mode instructions scrubbing `ra, t0..t2` and executing `mret`. -/
theorem scrub_short_runs (r : Regs32) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
    (uart0 : List (BitVec 8)) (ws : List MemWrite) (u : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval satp mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 224 r ws u k1o k2o mo to' mepc mcause mtval satp mie).Matches r0 mem0 uart0 m) :
    let mEnd := runClint 5 smps m
    mEnd.irq.base.privMode = PRIV_U ∧
    mEnd.irq.base.pc = legalEpc mepc ∧
    (∀ k, mEnd.irq.base.regs k = (scrubShortRegs r).eval r0 k) ∧
    mEnd.irq.base.mem = m.irq.base.mem ∧
    mEnd.irq.base.uartTx = uart0 ++ u ∧
    mEnd.irq.base.mstatus = 0x0000000A00000080#64 ∧
    mEnd.irq.base.mtvec = TRAP_HANDLER_PC ∧
    mEnd.irq.base.satp = satp ∧
    stage3PmpActive mEnd.irq.base ∧
    mEnd.irq.base.halted = false ∧
    mEnd.irq.base.trapped = false ∧
    mEnd.irq.mie = mie ∧
    mEnd.irq.soft = 0#64 ∧
    mEnd.msip = 0#1 ∧
    mEnd.mtimecmp = m.mtimecmp ∧
    mEnd.offset = m.offset ∧
    (∀ k, k < 5 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 5 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = satp) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 224 r ws u k1o k2o mo to' mepc mcause mtval satp mie
  let s4 := lockedSym 228 (scrubShortRegs r) ws u k1o k2o mo to' mepc mcause mtval satp mie
  have h4 : mRun 4 s0 = some s4 := rfl
  have h4M : mRunNoMem 4 s0 = true := rfl
  have h4S : mRunNoSatp 4 s0 = true := rfl
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 4 s0 s4 r0 mem0 uart0 m smps hm h4
  have hMidMem := mRunNoMem_sound 4 s0 r0 mem0 uart0 m smps hm h4M
  have hMidSatp := mRunNoSatp_sound 4 s0 r0 mem0 uart0 m smps hm h4S
  obtain ⟨hB, hMie, hSoft, hMsip, hCmp, hOff⟩ := mstep_mret hMid (.inr rfl) rfl rfl (smps 4)
  have h5 : runClint 5 smps m = stepClint (smps 4) (runClint 4 smps m) := by
    rw [show (5 : Nat) = 4 + 1 by decide, runClint_add]; rfl
  rw [← h5] at hB hMie hSoft hMsip hCmp hOff
  refine ⟨by rw [hB], by rw [hB]; rfl, fun k => by rw [hB]; exact hMid.regs k, by rw [hB]; exact hMidMem _ (Nat.le_refl _),
    by rw [hB]; exact hMid.uart, by rw [hB], by rw [hB]; exact hMid.mtvec, by rw [hB]; exact hMid.satp,
    by rw [hB]; exact hMid.pmpOk.resolve_left (show STAGE3_PMPCFG0 ≠ 0#64 by decide), by rw [hB]; exact hMid.halted,
    by rw [hB]; exact hMid.trapped, hMie, hSoft, hMsip, hCmp.trans hMidCmp, hOff.trans hMidOff, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 4 with h | h
    · exact hMidMode k h
    · have hk4 : k = 4 := by omega
      subst hk4; exact ⟨hMid.priv, hMid.halted⟩
  · intro k hk
    by_cases h : k ≤ 4
    · exact ⟨hMidMem k h, hMidSatp k h⟩
    · have hk5 : k = 5 := by omega
      subst hk5; exact ⟨by rw [hB]; exact hMidMem _ (Nat.le_refl _), by rw [hB]; exact hMid.satp⟩

/-- Shared `eperm` epilogue (`[229..230]` -> `scrub_ret`): 11 M-mode instructions setting `a0 := -1#64`,
    scrubbing `t0..t6, ra`, and returning to U-mode. -/
theorem eperm_runs (r : Regs32) (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8)
    (uart0 : List (BitVec 8)) (ws : List MemWrite) (u : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval satp mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 229 r ws u k1o k2o mo to' mepc mcause mtval satp mie).Matches r0 mem0 uart0 m) :
    let mEnd := runClint 11 smps m
    mEnd.irq.base.privMode = PRIV_U ∧
    mEnd.irq.base.pc = legalEpc mepc ∧
    (∀ k, mEnd.irq.base.regs k = (scrubRetRegs (r.set a0 (-1#64))).eval r0 k) ∧
    mEnd.irq.base.mem = m.irq.base.mem ∧
    mEnd.irq.base.uartTx = uart0 ++ u ∧
    mEnd.irq.base.mstatus = 0x0000000A00000080#64 ∧
    mEnd.irq.base.mtvec = TRAP_HANDLER_PC ∧
    mEnd.irq.base.satp = satp ∧
    stage3PmpActive mEnd.irq.base ∧
    mEnd.irq.base.halted = false ∧
    mEnd.irq.base.trapped = false ∧
    mEnd.irq.mie = mie ∧
    mEnd.irq.soft = 0#64 ∧
    mEnd.msip = 0#1 ∧
    mEnd.mtimecmp = m.mtimecmp ∧
    mEnd.offset = m.offset ∧
    (∀ k, k < 11 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    (∀ k, k ≤ 11 → (runClint k smps m).irq.base.mem = m.irq.base.mem ∧ (runClint k smps m).irq.base.satp = satp) := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 229 r ws u k1o k2o mo to' mepc mcause mtval satp mie
  let s2 := lockedSym 220 (r.set a0 (-1#64)) ws u k1o k2o mo to' mepc mcause mtval satp mie
  have h2 : mRun 2 s0 = some s2 := rfl
  have h2M : mRunNoMem 2 s0 = true := rfl
  have h2S : mRunNoSatp 2 s0 = true := rfl
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 2 s0 s2 r0 mem0 uart0 m smps hm h2
  have hMidMem := mRunNoMem_sound 2 s0 r0 mem0 uart0 m smps hm h2M
  have hMidSatp := mRunNoSatp_sound 2 s0 r0 mem0 uart0 m smps hm h2S
  have hTail := scrub_ret_runs (r.set a0 (-1#64)) r0 mem0 uart0 ws u k1o k2o mo to' mepc mcause mtval satp mie
    (fun j => smps (2 + j)) hMid
  have h11 : runClint 11 smps m = runClint 9 (fun j => smps (2 + j)) (runClint 2 smps m) := by
    rw [show (11 : Nat) = 2 + 9 by decide, runClint_add]
  rw [h11]
  refine ⟨hTail.1, hTail.2.1, hTail.2.2.1, hTail.2.2.2.1.trans (hMidMem 2 (Nat.le_refl _)),
    hTail.2.2.2.2.1, hTail.2.2.2.2.2.1, hTail.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.1,
    hTail.2.2.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.2.2.2.1,
    hTail.2.2.2.2.2.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.2.2.2.2.2.1, hTail.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hTail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidCmp, hTail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidOff, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hMidMode k h
    · rw [show k = 2 + (k - 2) by omega, runClint_add]; exact hTail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k - 2) (by omega)
  · intro k hk
    by_cases h : k ≤ 2
    · exact ⟨hMidMem k h, hMidSatp k h⟩
    · rw [show k = 2 + (k - 2) by omega, runClint_add]
      have ht := hTail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 2) (by omega)
      exact ⟨ht.1.trans (hMidMem 2 (Nat.le_refl _)), ht.2⟩

/-- Unified handler outcome for `bootStage3PreemptStrictRom` on `stepClint`. -/
inductive OutcomeKind | ret | switchB | haltB

inductive PreemptOutcome (d : Dom) (m : ClintState) (n : Nat) (smps : Nat → Sample) : OutcomeKind → Prop where
  /-- Returns to the same domain `d` with updated PC, scrubbed/updated registers, and unchanged memory. -/
  | ret (pc' : BitVec 64) (regs' : BitVec 5 → BitVec 64) (uart' : List (BitVec 8))
      (hX0 : regs' 0#5 = 0#64)
      (hPriv : (runClint n smps m).irq.base.privMode = PRIV_U)
      (hPc : (runClint n smps m).irq.base.pc = pc')
      (hRegs : ∀ k, (runClint n smps m).irq.base.regs k = regs' k)
      (hMem : ∀ k, k ≤ n → (runClint k smps m).irq.base.mem = m.irq.base.mem)
      (hSatp : ∀ k, k ≤ n → (runClint k smps m).irq.base.satp = d.satp)
      (hUart : (runClint n smps m).irq.base.uartTx = uart')
      (hMs : (runClint n smps m).irq.base.mstatus = 0x0000000A00000080#64)
      (hMtvec : (runClint n smps m).irq.base.mtvec = TRAP_HANDLER_PC)
      (hPmp : stage3PmpActive (runClint n smps m).irq.base)
      (hHalt : (runClint n smps m).irq.base.halted = false)
      (hTrap : (runClint n smps m).irq.base.trapped = false)
      (hMie : (runClint n smps m).irq.mie = m.irq.mie)
      (hSoft : (runClint n smps m).irq.soft = 0#64)
      (hMsip : (runClint n smps m).msip = 0#1)
      (hCmp : (runClint n smps m).mtimecmp = m.mtimecmp)
      (hOff : (runClint n smps m).offset = m.offset) : PreemptOutcome d m n smps .ret
  /-- Domain A switches to Domain B (`sent = some msg` iff valid `SYS_IPC_SEND_MAC` with `msg < P61_BV`). -/
  | switchB (hd : d = .A) (sent : Option (BitVec 64))
      (hSent : match sent with
        | none => (∀ k, k ≤ n → (runClint k smps m).irq.base.mem = m.irq.base.mem) ∧
            (runClint n smps m).irq.base.uartTx = m.irq.base.uartTx
        | some msg => BitVec.ult msg P61_BV = true ∧
            (runClint n smps m).irq.base.mem =
              writeU64 (writeU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR msg) STAGE3_IPC_TAG_ADDR (tagOf msg) ∧
            (∀ k, k ≤ n → ∀ a, inMailbox a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a) ∧
            (runClint n smps m).irq.base.uartTx = m.irq.base.uartTx ++ textIpc)
      (hPriv : (runClint n smps m).irq.base.privMode = PRIV_U)
      (hPc : (runClint n smps m).irq.base.pc = DOMB_VA_CODE)
      (hRegs : (runClint n smps m).irq.base.regs = fun _ => 0#64)
      (hMs : (runClint n smps m).irq.base.mstatus = 0x0000000A00000080#64)
      (hMtvec : (runClint n smps m).irq.base.mtvec = TRAP_HANDLER_PC)
      (hMepc : (runClint n smps m).irq.base.mepc = DOMB_VA_CODE)
      (hMcause : (runClint n smps m).irq.base.mcause = 0#64)
      (hMtval : (runClint n smps m).irq.base.mtval = 0#64)
      (hSatp : (runClint n smps m).irq.base.satp = SATP_DOMB)
      (hPmp : stage3PmpActive (runClint n smps m).irq.base)
      (hHalt : (runClint n smps m).irq.base.halted = false)
      (hTrap : (runClint n smps m).irq.base.trapped = false)
      (hMie : (runClint n smps m).irq.mie = 0#64)
      (hSoft : (runClint n smps m).irq.soft = 0#64)
      (hMsip : (runClint n smps m).msip = 0#1)
      (hCmp : (runClint n smps m).mtimecmp = m.mtimecmp)
      (hOff : (runClint n smps m).offset = m.offset) : PreemptOutcome d m n smps .switchB
  /-- Domain B halts via `wfi` with `mie = 0`, unchanged memory, and `satp = SATP_DOMB`. -/
  | haltB (hd : d = .B) (uart' : List (BitVec 8))
      (hHalt : (runClint n smps m).irq.base.halted = true)
      (hMem : ∀ k, k ≤ n → (runClint k smps m).irq.base.mem = m.irq.base.mem)
      (hSatp : ∀ k, k ≤ n → (runClint k smps m).irq.base.satp = SATP_DOMB)
      (hUart : (runClint n smps m).irq.base.uartTx = uart')
      (hMie : (runClint n smps m).irq.mie = 0#64)
      (hSoft : (runClint n smps m).irq.soft = 0#64)
      (hMsip : (runClint n smps m).msip = 0#1)
      (hCmp : (runClint n smps m).mtimecmp = m.mtimecmp)
      (hOff : (runClint n smps m).offset = m.offset) : PreemptOutcome d m n smps .haltB

private theorem userCauses_nonneg {c : BitVec 64} (hc : c ∈ userCauses) : BitVec.slt c 0#64 = false := by
  have h : userCauses.all (fun x => !BitVec.slt x 0#64) = true := by decide
  have hx := List.all_eq_true.mp h c hc
  simpa using hx

/-! ### Kernel non-interference (`PreemptSame`, `HandlerExec.same`) — zero per-instruction case split! -/

/-- DRAM bytes ever inspected by the kernel or Sv39 MMU: ROM, Sv39 page tables, Vault canary/keys, and mailbox. -/
def visibleToKernel (a : BitVec 64) : Bool :=
  inRomBytes a || inPtPages a || inVaultFixed a || inMailbox a

/-- DRAM bytes hidden from domain `d`: everything outside `d.own` and `visibleToKernel`. -/
def hiddenFor (d : Dom) (a : BitVec 64) : Bool :=
  !(d.own a || visibleToKernel a)

/-- Two `ClintState`s agree on everything outside `hid` and have identical UART suffixes after `u`/`v`.
    `mtimecmp` is omitted so Domain B's confidentiality holds independently of Domain A's runtime. -/
structure PreemptSame (hid : BitVec 64 → Bool) (u v : List (BitVec 8)) (s t : ClintState) : Prop where
  base   : PhysProofOS.Isolation.Same hid u v s.irq.base t.irq.base
  mie    : s.irq.mie = t.irq.mie
  soft   : s.irq.soft = t.irq.soft
  msip   : s.msip = t.msip
  offset : s.offset = t.offset

private theorem writeByte_memSame {hid : BitVec 64 → Bool} {m1 m2 : BitVec 64 → BitVec 8}
    (h : ∀ a, inDram a = true → hid a = false → m1 a = m2 a) (p : BitVec 64) (b : BitVec 8) :
    ∀ a, inDram a = true → hid a = false → writeByte m1 p b a = writeByte m2 p b a := by
  intro a h1 h2; unfold writeByte; split
  · rfl
  · exact h a h1 h2

private theorem writeU64_memSame {hid : BitVec 64 → Bool} {m1 m2 : BitVec 64 → BitVec 8}
    (h : ∀ a, inDram a = true → hid a = false → m1 a = m2 a) (p v : BitVec 64) :
    ∀ a, inDram a = true → hid a = false → writeU64 m1 p v a = writeU64 m2 p v a :=
  writeByte_memSame (writeByte_memSame (writeByte_memSame (writeByte_memSame
    (writeByte_memSame (writeByte_memSame (writeByte_memSame (writeByte_memSame h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

private theorem applyWrites_memSame {hid : BitVec 64 → Bool} {m1 m2 : BitVec 64 → BitVec 8}
    (h : ∀ a, inDram a = true → hid a = false → m1 a = m2 a) (ws : List MemWrite) :
    ∀ a, inDram a = true → hid a = false → applyWrites m1 ws a = applyWrites m2 ws a := by
  induction ws with
  | nil => exact h
  | cons w ws ih =>
    cases w with
    | u64 p v => exact writeU64_memSame ih p v
    | byte p b => exact writeByte_memSame ih p b

theorem readU64_eq_of_visible {hid : BitVec 64 → Bool} {m1 m2 : BitVec 64 → BitVec 8}
    (hHid : ∀ a, visibleToKernel a = true → hid a = false)
    (hMem : ∀ a, inDram a = true → hid a = false → m1 a = m2 a)
    {va : BitVec 64} (hAddr : va = STAGE3_VAULT_K1_ADDR ∨ va = STAGE3_VAULT_K2_ADDR ∨
      va = STAGE3_IPC_MSG_ADDR ∨ va = STAGE3_IPC_TAG_ADDR) :
    readU64 m1 va = readU64 m2 va := by
  have hb : ∀ j : Fin 8, m1 (va + BitVec.ofNat 64 j.val) = m2 (va + BitVec.ofNat 64 j.val) := fun j => by
    apply hMem
    · rcases hAddr with rfl | rfl | rfl | rfl <;> (revert j; decide)
    · apply hHid; rcases hAddr with rfl | rfl | rfl | rfl <;> (revert j; decide)
  have h0 := hb ⟨0, by decide⟩; rw [BitVec.add_zero] at h0
  unfold readU64
  rw [h0, hb ⟨1, by decide⟩, hb ⟨2, by decide⟩, hb ⟨3, by decide⟩,
      hb ⟨4, by decide⟩, hb ⟨5, by decide⟩, hb ⟨6, by decide⟩, hb ⟨7, by decide⟩]

private theorem matches_preemptSame {hid : BitVec 64 → Bool} {u v : List (BitVec 8)}
    {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem1 mem2 : BitVec 64 → BitVec 8}
    {m1 m2 : ClintState} (hm1 : s.Matches r0 mem1 u m1) (hm2 : s.Matches r0 mem2 v m2)
    (hMem : ∀ a, inDram a = true → hid a = false → mem1 a = mem2 a)
    (hOff : m1.offset = m2.offset) : PreemptSame hid u v m1 m2 :=
  { base := {
      pc := hm1.pc.trans hm2.pc.symm
      regs := by funext r; rw [hm1.regs, hm2.regs]
      mem := fun a h1 h2 => by rw [hm1.mem, hm2.mem]; exact applyWrites_memSame hMem s.writes a h1 h2
      pmpcfg0 := hm1.pmpcfg0.trans hm2.pmpcfg0.symm
      pmpaddr0 := hm1.pmpaddr0.trans hm2.pmpaddr0.symm
      pmpaddr1 := hm1.pmpaddr1.trans hm2.pmpaddr1.symm
      pmpaddr2 := hm1.pmpaddr2.trans hm2.pmpaddr2.symm
      pmpaddr3 := hm1.pmpaddr3.trans hm2.pmpaddr3.symm
      pmpaddr4 := hm1.pmpaddr4.trans hm2.pmpaddr4.symm
      pmpaddr5 := hm1.pmpaddr5.trans hm2.pmpaddr5.symm
      pmpaddr6 := hm1.pmpaddr6.trans hm2.pmpaddr6.symm
      pmpaddr7 := hm1.pmpaddr7.trans hm2.pmpaddr7.symm
      mstatus := hm1.mstatus.trans hm2.mstatus.symm
      mtvec := hm1.mtvec.trans hm2.mtvec.symm
      mepc := hm1.mepc.trans hm2.mepc.symm
      mcause := hm1.mcause.trans hm2.mcause.symm
      mtval := hm1.mtval.trans hm2.mtval.symm
      satp := hm1.satp.trans hm2.satp.symm
      priv := hm1.priv.trans hm2.priv.symm
      halted := hm1.halted.trans hm2.halted.symm
      trapped := hm1.trapped.trans hm2.trapped.symm
      uart := ⟨s.uartTx, hm1.uart, hm2.uart⟩ }
    mie := hm1.mie.trans hm2.mie.symm
    soft := hm1.soft.trans hm2.soft.symm
    msip := hm1.msip.trans hm2.msip.symm
    offset := hOff }

private theorem mRun_same : ∀ (n : Nat) {hid : BitVec 64 → Bool} {u v : List (BitVec 8)}
    {s s' : MSym} {r0 : BitVec 5 → BitVec 64} {mem1 mem2 : BitVec 64 → BitVec 8}
    {m1 m2 : ClintState} (smps1 smps2 : Nat → Sample),
    mRun n s = some s' → s.Matches r0 mem1 u m1 → s.Matches r0 mem2 v m2 →
    (∀ a, inDram a = true → hid a = false → mem1 a = mem2 a) →
    m1.offset = m2.offset →
    s'.Matches r0 mem1 u (runClint n smps1 m1) ∧ s'.Matches r0 mem2 v (runClint n smps2 m2) ∧
    (runClint n smps1 m1).offset = (runClint n smps2 m2).offset ∧
    ∀ k, k ≤ n → PreemptSame hid u v (runClint k smps1 m1) (runClint k smps2 m2)
  | 0, _, _, _, s, s', _, _, _, m1, m2, _, _, hRun, hm1, hm2, hMem, hOff => by
    cases hRun
    exact ⟨hm1, hm2, hOff, fun k hk => by cases Nat.le_zero.mp hk; exact matches_preemptSame hm1 hm2 hMem hOff⟩
  | n + 1, hid, u, v, s, s', r0, mem1, mem2, m1, m2, smps1, smps2, hRun, hm1, hm2, hMem, hOff => by
    unfold mRun at hRun
    cases hs : mStep s with
    | none => rw [hs] at hRun; cases hRun
    | some s1 =>
      rw [hs] at hRun
      obtain ⟨hm1', _, _, _, hOff1⟩ := mStep_sound hm1 hs (smps1 0)
      obtain ⟨hm2', _, _, _, hOff2⟩ := mStep_sound hm2 hs (smps2 0)
      have hOff' : (stepClint (smps1 0) m1).offset = (stepClint (smps2 0) m2).offset :=
        hOff1.trans (hOff.trans hOff2.symm)
      obtain ⟨he1, he2, hOffE, hPre⟩ :=
        mRun_same n (fun j => smps1 (j + 1)) (fun j => smps2 (j + 1)) hRun hm1' hm2' hMem hOff'
      refine ⟨he1, he2, hOffE, fun k hk => ?_⟩
      cases k with
      | zero => exact matches_preemptSame hm1 hm2 hMem hOff
      | succ k => exact hPre k (Nat.le_of_succ_le_succ hk)

/-- A trap-handler execution trace: either `n` `mStep`s (ending at `wfi`) or `k` `mStep`s followed by `mret` at `228`. -/
inductive HandlerExec (s : MSym) : Nat → Prop where
  | run (n : Nat) (s' : MSym) (h : mRun n s = some s') : HandlerExec s n
  | runMret (k : Nat) (s' : MSym) (h : mRun k s = some s')
      (hPc : s'.pcIdx = 228) (hH : s'.halted = false) (hMs : s'.mstatus = 0x0000000A00000000#64) :
      HandlerExec s (k + 1)

theorem HandlerExec.same {hid : BitVec 64 → Bool} {u v : List (BitVec 8)}
    {s : MSym} {r0 : BitVec 5 → BitVec 64} {mem1 mem2 : BitVec 64 → BitVec 8}
    {m1 m2 : ClintState} {n : Nat}
    (smps1 smps2 : Nat → Sample)
    (hExec : HandlerExec s n) (hm1 : s.Matches r0 mem1 u m1) (hm2 : s.Matches r0 mem2 v m2)
    (hMem : ∀ a, inDram a = true → hid a = false → mem1 a = mem2 a)
    (hOff : m1.offset = m2.offset) :
    ∀ k, k ≤ n → PreemptSame hid u v (runClint k smps1 m1) (runClint k smps2 m2) := by
  cases hExec with
  | run n s' hRun =>
    exact (mRun_same n smps1 smps2 hRun hm1 hm2 hMem hOff).2.2.2
  | runMret k0 s' hRun hPc hH hMs =>
    obtain ⟨he1, he2, hOffE, hPre⟩ := mRun_same k0 smps1 smps2 hRun hm1 hm2 hMem hOff
    intro k hk
    by_cases hle : k ≤ k0
    · exact hPre k hle
    · have hkEnd : k = k0 + 1 := by omega
      subst hkEnd
      rw [runClint_add k0 1, runClint_add k0 1]
      dsimp only [runClint, Nat.add_zero]
      obtain ⟨hb1, hmie1, hsoft1, hmsip1, _, hoff1⟩ := mstep_mret he1 (.inr hPc) hH hMs (smps1 k0)
      obtain ⟨hb2, hmie2, hsoft2, hmsip2, _, hoff2⟩ := mstep_mret he2 (.inr hPc) hH hMs (smps2 k0)
      have hSameK0 := hPre k0 (Nat.le_refl _)
      refine {
        base := {
          pc := by rw [hb1, hb2]
          regs := by rw [hb1, hb2]; exact hSameK0.base.regs
          mem := fun a h1 h2 => by rw [hb1, hb2]; exact hSameK0.base.mem a h1 h2
          pmpcfg0 := by rw [hb1, hb2]; exact hSameK0.base.pmpcfg0
          pmpaddr0 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr0
          pmpaddr1 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr1
          pmpaddr2 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr2
          pmpaddr3 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr3
          pmpaddr4 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr4
          pmpaddr5 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr5
          pmpaddr6 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr6
          pmpaddr7 := by rw [hb1, hb2]; exact hSameK0.base.pmpaddr7
          mstatus := by rw [hb1, hb2]
          mtvec := by rw [hb1, hb2]; exact hSameK0.base.mtvec
          mepc := by rw [hb1, hb2]; exact hSameK0.base.mepc
          mcause := by rw [hb1, hb2]; exact hSameK0.base.mcause
          mtval := by rw [hb1, hb2]; exact hSameK0.base.mtval
          satp := by rw [hb1, hb2]; exact hSameK0.base.satp
          priv := by rw [hb1, hb2]
          halted := by rw [hb1, hb2]; exact hSameK0.base.halted
          trapped := by rw [hb1, hb2]; exact hSameK0.base.trapped
          uart := by rw [hb1, hb2]; exact hSameK0.base.uart }
        mie := hmie1.trans hmie2.symm
        soft := hsoft1.trans hsoft2.symm
        msip := hmsip1.trans hmsip2.symm
        offset := hoff1.trans (hOffE.trans hoff2.symm) }

/-- Path 1: M-mode timer interrupt (`CAUSE_MTI`) in Domain A switches cleanly to Domain B in 47 steps. -/
theorem handler_mti_runs (r : Regs32) (_hSlot0 : (0 : Nat) = 0)
    (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mtval mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_MTI mtval SATP_DOMA mie).Matches r0 mem0 uart0 m) :
    PreemptOutcome .A m 47 smps .switchB ∧
    (runClint 47 smps m).irq.base.mem = m.irq.base.mem ∧
    (runClint 47 smps m).irq.base.uartTx = m.irq.base.uartTx ∧
    (∀ k, k < 47 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_MTI mtval SATP_DOMA mie) 47 := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_MTI mtval SATP_DOMA mie
  let s2 := lockedSym 160 (r.set t0 CAUSE_MTI) [] [] k1o k2o mo to' mepc CAUSE_MTI mtval SATP_DOMA mie
  have h2 : mRun 2 s0 = some s2 := rfl
  have h2M : mRunNoMem 2 s0 = true := rfl
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 2 s0 s2 r0 mem0 uart0 m smps hm h2
  have hMidMem := mRunNoMem_sound 2 s0 r0 mem0 uart0 m smps hm h2M
  have hSlot0' : (0 : Nat) = 0 := rfl
  have hB := switch_to_B_runs (r.set t0 CAUSE_MTI) hSlot0' r0 mem0 uart0 [] [] k1o k2o mo to'
    mepc CAUSE_MTI mtval SATP_DOMA mie (fun j => smps (2 + j)) hMid
  have h47 : runClint 47 smps m = runClint 45 (fun j => smps (2 + j)) (runClint 2 smps m) := by
    rw [show (47 : Nat) = 2 + 45 by decide, runClint_add]
  have hMemAll : ∀ k, k ≤ 47 → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h : k ≤ 2
    · exact hMidMem k h
    · rw [show k = 2 + (k - 2) by omega, runClint_add]
      exact (hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 2) (by omega)).trans (hMidMem 2 (Nat.le_refl _))
  obtain ⟨h44, _⟩ := switch_to_B_allZero (r.set t0 CAUSE_MTI) [] [] k1o k2o mo to' mepc CAUSE_MTI mtval SATP_DOMA mie hSlot0'
  refine ⟨PreemptOutcome.switchB rfl none ⟨hMemAll, by rw [h47, hB.2.2.2.2.1, List.append_nil]; exact (hm.uart.trans (List.append_nil _)).symm⟩
    (by rw [h47]; exact hB.1) (by rw [h47]; exact hB.2.1) (by rw [h47]; exact hB.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.1) (by rw [h47]; exact hB.2.2.2.2.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.1) (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.1) (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidCmp)
    (by rw [h47]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidOff), hMemAll 47 (Nat.le_refl _), by rw [h47, hB.2.2.2.2.1, List.append_nil]; exact (hm.uart.trans (List.append_nil _)).symm, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 2 with h | h
    · exact hMidMode k h
    · rw [show k = 2 + (k - 2) by omega, runClint_add]
      exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k - 2) (by omega)
  · exact HandlerExec.runMret 46 _ (mRun_add h2 h44) rfl rfl rfl

/-- Path 2: Any non-ecall synchronous exception in Domain A switches cleanly to Domain B in 52 steps. -/
theorem handler_domA_fault_runs (r : Regs32) (_hSlot0 : (0 : Nat) = 0)
    (r0 : BitVec 5 → BitVec 64) (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval mie : BitVec 64)
    (hNonNeg : BitVec.slt mcause 0#64 = false) (hNeEcall : mcause ≠ CAUSE_ECALL_U)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 r [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie).Matches r0 mem0 uart0 m) :
    PreemptOutcome .A m 52 smps .switchB ∧
    (runClint 52 smps m).irq.base.mem = m.irq.base.mem ∧
    (runClint 52 smps m).irq.base.uartTx = m.irq.base.uartTx ∧
    (∀ k, k < 52 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 r [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie) 52 := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  let s1 := lockedSym 128 (r.set t0 mcause) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  let c8 := mcause + sext12 0xFF8#12
  let s3 := lockedSym 130 (r.set t0 c8) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  let s4 := lockedSym 231 (r.set t0 c8) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  let s7 := lockedSym 160 ((r.set t0 c8).set t2 0#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  have h01 : mStep s0 = some s1 := rfl
  have h12 : mStep s1 = some (lockedSym 129 (r.set t0 mcause) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie) :=
    mStep_blt_false rfl (show romInstr 128 = some (.base (.blt t0 x0 128#13)) from rfl) rfl rfl hNonNeg
  have h23 : mStep (lockedSym 129 (r.set t0 mcause) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie) = some s3 := rfl
  have hNe0 : (c8 != 0#64) = true := by
    rw [bne_iff_ne]; intro e; apply hNeEcall
    have h8 : sext12 0xFF8#12 = -8#64 := by decide
    have hc : c8 = mcause + (-8#64) := by unfold c8; rw [h8]
    rw [hc] at e
    have : mcause = mcause + (-8#64) + 8#64 := by
      rw [BitVec.add_assoc, show (-8#64 : BitVec 64) + 8#64 = 0#64 by decide, BitVec.add_zero]
    rw [this, e]; decide
  have h34 : mStep s3 = some s4 :=
    mStep_bne_true (pcIdx := 130) rfl rfl (show romInstr 130 = some (.base (.bne t0 x0 404#13)) from rfl) rfl rfl hNe0 (by decide) (by decide)
  let s5 := lockedSym 232 ((r.set t0 c8).set t2 SATP_DOMA) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  let s6 := lockedSym 233 ((r.set t0 c8).set t2 0#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie
  have h45 : mStep s4 = some s5 :=
    mStep_csrrs_satp_eq rfl (show romInstr 231 = some (.base (.csrrs t2 x0 CSR_SATP)) from rfl)
  have h56 : mStep s5 = some s6 := mStep_andi_232 (r.set t0 c8) k1o k2o mo to' mepc mcause mtval SATP_DOMA mie 0#64 satp_domA_mod2
  have h67 : mStep s6 = some s7 :=
    mStep_beq_true (pcIdx := 233) rfl rfl (show romInstr 233 = some (.base (.beq t2 x0 (-292#13))) from rfl) rfl rfl rfl (by decide) (by decide)
  have h47 : mRun 3 s4 = some s7 := mRun_step h45 (mRun_step h56 (mRun_step h67 rfl))
  have h04 : mRun 4 s0 = some s4 := mRun_step h01 (mRun_step h12 (mRun_step h23 (mRun_step h34 rfl)))
  have h04M : mRunNoMem 4 s0 = true := mRunNoMem_step rfl h01 (mRunNoMem_step rfl h12 (mRunNoMem_step rfl h23 (mRunNoMem_step rfl h34 rfl)))
  have h47M : mRunNoMem 3 s4 = true := mRunNoMem_step rfl h45 (mRunNoMem_step rfl h56 (mRunNoMem_step rfl h67 rfl))
  have h7 : mRun 7 s0 = some s7 := mRun_add_eq 4 3 7 rfl h04 h47
  have h7M : mRunNoMem 7 s0 = true := mRunNoMem_add_eq 4 3 7 rfl h04 h04M h47M
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 7 s0 s7 r0 mem0 uart0 m smps hm h7
  have hMidMem := mRunNoMem_sound 7 s0 r0 mem0 uart0 m smps hm h7M
  have hSlot0' : (0 : Nat) = 0 := rfl
  have hB := switch_to_B_runs ((r.set t0 c8).set t2 0#64) hSlot0' r0 mem0 uart0 [] [] k1o k2o mo to'
    mepc mcause mtval SATP_DOMA mie (fun j => smps (7 + j)) hMid
  have h52 : runClint 52 smps m = runClint 45 (fun j => smps (7 + j)) (runClint 7 smps m) := by
    rw [show (52 : Nat) = 7 + 45 by decide, runClint_add]
  have hMemAll : ∀ k, k ≤ 52 → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h : k ≤ 7
    · exact hMidMem k h
    · rw [show k = 7 + (k - 7) by omega, runClint_add]
      exact (hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 7) (by omega)).trans (hMidMem 7 (Nat.le_refl _))
  obtain ⟨h44, _⟩ := switch_to_B_allZero ((r.set t0 c8).set t2 0#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMA mie hSlot0'
  refine ⟨PreemptOutcome.switchB rfl none ⟨hMemAll, by rw [h52, hB.2.2.2.2.1, List.append_nil]; exact (hm.uart.trans (List.append_nil _)).symm⟩
    (by rw [h52]; exact hB.1) (by rw [h52]; exact hB.2.1) (by rw [h52]; exact hB.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.1) (by rw [h52]; exact hB.2.2.2.2.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.1) (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.1) (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidCmp)
    (by rw [h52]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidOff), hMemAll 52 (Nat.le_refl _), by rw [h52, hB.2.2.2.2.1, List.append_nil]; exact (hm.uart.trans (List.append_nil _)).symm, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 7 with h | h
    · exact hMidMode k h
    · rw [show k = 7 + (k - 7) by omega, runClint_add]
      exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k - 7) (by omega)
  · exact HandlerExec.runMret 51 _ (mRun_add_eq 7 44 51 rfl h7 h44) rfl rfl rfl

/-- Expected syscall number for each domain: `3` (`SYS_IPC_SEND_MAC`) for A, `4` (`SYS_IPC_VERIFY_MAC`) for B. -/
def expectedSyscall : Dom → BitVec 64
  | .A => 3#64
  | .B => 4#64

/-- Path 3: `ECALL_U` with wrong/unknown syscall number `a7 ≠ expectedSyscall d` returns `-1` in 22 steps. -/
theorem handler_eperm_runs (d : Dom) (a0Val a7Val : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mtval mie : BitVec 64)
    (hBad : a7Val ≠ expectedSyscall d) {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 a0Val).set a7 a7Val) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval d.satp mie).Matches r0 mem0 uart0 m) :
    PreemptOutcome d m 22 smps .ret ∧
    (runClint 22 smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
    (∀ k, (runClint 22 smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 a0Val).set a7 a7Val).set a0 (-1#64))).eval r0 k) ∧
    (runClint 22 smps m).irq.base.uartTx = uart0 ∧
    (∀ k, k < 22 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 ((Regs32.empty.set a0 a0Val).set a7 a7Val) [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval d.satp mie) 22 := by
  let r := (Regs32.empty.set a0 a0Val).set a7 a7Val
  let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_ECALL_U mtval d.satp mie
  let domBit : BitVec 64 := domBitOf d
  let r10 := ((r.set t0 0#64).set t1 (a7Val + sext12 0xFFD#12)).set t2 domBit
  let s10 := lockedSym 137 r10 [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval d.satp mie
  let s11 := lockedSym 229 r10 [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval d.satp mie
  obtain ⟨h10, h10M, h10S⟩ := ecall_prologue_10 d a0Val a7Val k1o k2o mo to' mepc mtval mie
  have hNe : (a7Val + sext12 0xFFD#12 != domBit) = true := by
    rw [bne_iff_ne]; intro e; apply hBad
    have h3 : sext12 0xFFD#12 = -3#64 := by decide
    rw [h3] at e
    have hEq : a7Val = a7Val + (-3#64) + 3#64 := by
      rw [BitVec.add_assoc, show (-3#64 : BitVec 64) + 3#64 = 0#64 by decide, BitVec.add_zero]
    rw [hEq, e]; cases d <;> (dsimp only [domBit, domBitOf, expectedSyscall]; decide)
  have h10_11 : mStep s10 = some s11 :=
    mStep_bne_true (pcIdx := 137) rfl rfl (show romInstr 137 = some (.base (.bne t1 t2 368#13)) from rfl) rfl rfl hNe (by decide) (by decide)
  have h11 : mRun 11 s0 = some s11 := mRun_add_eq 10 1 11 rfl h10 (mRun_step h10_11 rfl)
  have h11M : mRunNoMem 11 s0 = true := mRunNoMem_add_eq 10 1 11 rfl h10 h10M (mRunNoMem_step rfl h10_11 rfl)
  have h11S : mRunNoSatp 11 s0 = true := mRunNoSatp_add_eq 10 1 11 rfl h10 h10S (mRunNoSatp_step rfl h10_11 rfl)
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 11 s0 s11 r0 mem0 uart0 m smps hm h11
  have hMidMem := mRunNoMem_sound 11 s0 r0 mem0 uart0 m smps hm h11M
  have hMidSatp := mRunNoSatp_sound 11 s0 r0 mem0 uart0 m smps hm h11S
  have hE := eperm_runs r10 r0 mem0 uart0 [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval d.satp mie
    (fun j => smps (11 + j)) hMid
  have h22 : runClint 22 smps m = runClint 11 (fun j => smps (11 + j)) (runClint 11 smps m) := by
    rw [show (22 : Nat) = 11 + 11 by decide, runClint_add]
  have hScrub : scrubRetRegs (r10.set a0 (-1#64)) = scrubRetRegs (r.set a0 (-1#64)) := rfl
  rw [hScrub] at hE
  have hMemAll : ∀ k, k ≤ 22 → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h : k ≤ 11
    · exact hMidMem k h
    · rw [show k = 11 + (k - 11) by omega, runClint_add]
      exact (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 11) (by omega)).1.trans (hMidMem 11 (Nat.le_refl _))
  have hSatpAll : ∀ k, k ≤ 22 → (runClint k smps m).irq.base.satp = d.satp := by
    intro k hk; by_cases h : k ≤ 11
    · exact hMidSatp k h
    · rw [show k = 11 + (k - 11) by omega, runClint_add]
      exact (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 11) (by omega)).2
  have hUartEnd : (runClint 22 smps m).irq.base.uartTx = uart0 := by
    rw [h22, hE.2.2.2.2.1, List.append_nil]
  refine ⟨PreemptOutcome.ret (legalEpc (legalEpc (mepc + 4#64))) (fun k => (scrubRetRegs (r.set a0 (-1#64))).eval r0 k) uart0 rfl
    (by rw [h22]; exact hE.1) (by rw [h22]; exact hE.2.1) (fun k => by rw [h22]; exact hE.2.2.1 k)
    hMemAll hSatpAll hUartEnd (by rw [h22]; exact hE.2.2.2.2.2.1)
    (by rw [h22]; exact hE.2.2.2.2.2.2.1) (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.1)
    (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.2.1) (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h22, hE.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm.mie.symm) (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidCmp)
    (by rw [h22]; exact hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidOff),
    by rw [h22]; exact hE.2.1, fun k => by rw [h22]; exact hE.2.2.1 k, hUartEnd, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 11 with h | h
    · exact hMidMode k h
    · rw [show k = 11 + (k - 11) by omega, runClint_add]
      exact hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k - 11) (by omega)
  · exact HandlerExec.runMret 21 _ (mRun_add_eq 11 10 21 rfl h11 (eperm_mrun_10 r10 k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval d.satp mie)) rfl rfl rfl

private theorem send_mac_post_11 (msg tag y2 y5 : BitVec 64) (mo to' : Option (BitVec 64))
    (mepc mtval mie : BitVec 64) :
    let rAfterMac : Regs32 := { Regs32.empty with r1 := some (pcOf 149), r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some tag, r7 := some y2, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some y5, r31 := some P61_BV }
    let ws' : List MemWrite := [.u64 STAGE3_IPC_TAG_ADDR tag, .u64 STAGE3_IPC_MSG_ADDR msg]
    let sPost := lockedSym 160 { rAfterMac with r5 := some UART0_BASE, r6 := some 0x5F#64 } ws' textIpc none none none none
      (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
    mRun 11 (lockedSym 149 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to'
      (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) = some sPost := by
  intro rAfterMac ws' sPost
  let sPost2 := lockedSym 151 rAfterMac ws' [] none none none none (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  let sPost7 := lockedSym 156 { rAfterMac with r5 := some UART0_BASE, r6 := some 0x50#64 } ws' [0x49#8, 0x50#8] none none none none (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  have hP02 : mRun 2 (lockedSym 149 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to'
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) = some sPost2 := rfl
  have hP27 : mRun 5 sPost2 = some sPost7 := rfl
  have hP711 : mRun 4 sPost7 = some sPost := rfl
  exact mRun_add_eq 2 9 11 rfl hP02 (mRun_add_eq 5 4 9 rfl hP27 hP711)

private theorem verify_mac_ok_12 (mask msg stored tag y2 y5 : BitVec 64) (mepc mtval mie : BitVec 64) :
    let rAfterMac : Regs32 := { Regs32.empty with r1 := some (pcOf 204), r5 := some stored, r6 := some tag, r7 := some y2, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some y5, r31 := some P61_BV }
    let rPreScrub : Regs32 := { rAfterMac with r6 := some UART0_BASE, r7 := some 0x000000000000005F#64, r10 := some 1#64 }
    let sStart := lockedSym 205 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    let sEnd := lockedSym 220 rPreScrub [] textMac (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    mRun 12 sStart = some sEnd ∧ mRunNoMem 12 sStart = true ∧ mRunNoSatp 12 sStart = true := by
  intro rAfterMac rPreScrub sStart sEnd
  let s212 := lockedSym 212 { rAfterMac with r7 := some 0x000000005F43414D#64, r10 := some 1#64 } [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  let s216 := lockedSym 216 { rAfterMac with r6 := some UART0_BASE, r7 := some 0x00000000005F4341#64, r10 := some 1#64 } [] [0x4D#8, 0x41#8] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have hV04 : mRun 4 sStart = some s212 := rfl
  have hV48 : mRun 4 s212 = some s216 := rfl
  have hV812 : mRun 4 s216 = some sEnd := rfl
  exact ⟨mRun_add_eq 4 8 12 rfl hV04 (mRun_add_eq 4 4 8 rfl hV48 hV812),
    mRunNoMem_add_eq 4 8 12 rfl hV04 rfl (mRunNoMem_add_eq 4 4 8 rfl hV48 rfl rfl),
    mRunNoSatp_add_eq 4 8 12 rfl hV04 rfl (mRunNoSatp_add_eq 4 4 8 rfl hV48 rfl rfl)⟩

private theorem verify_mac_rej_11 (mask msg stored tag y2 y5 : BitVec 64) (mepc mtval mie : BitVec 64) :
    let rAfterMac : Regs32 := { Regs32.empty with r1 := some (pcOf 204), r5 := some stored, r6 := some tag, r7 := some y2, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some y5, r31 := some P61_BV }
    let rPreScrub : Regs32 := { rAfterMac with r6 := some UART0_BASE, r7 := some 0x000000000000005F#64, r10 := some 0#64 }
    let sStart := lockedSym 209 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    let sEnd := lockedSym 220 rPreScrub [] textRej (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    mRun 11 sStart = some sEnd ∧ mRunNoMem 11 sStart = true ∧ mRunNoSatp 11 sStart = true := by
  intro rAfterMac rPreScrub sStart sEnd
  let s212 := lockedSym 212 { rAfterMac with r7 := some 0x000000005F4A4552#64, r10 := some 0#64 } [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  let s216 := lockedSym 216 { rAfterMac with r6 := some UART0_BASE, r7 := some 0x00000000005F4A45#64, r10 := some 0#64 } [] [0x52#8, 0x45#8] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have hV03 : mRun 3 sStart = some s212 := rfl
  have hV37 : mRun 4 s212 = some s216 := rfl
  have hV711 : mRun 4 s216 = some sEnd := rfl
  exact ⟨mRun_add_eq 3 8 11 rfl hV03 (mRun_add_eq 4 4 8 rfl hV37 hV711),
    mRunNoMem_add_eq 3 8 11 rfl hV03 rfl (mRunNoMem_add_eq 4 4 8 rfl hV37 rfl rfl),
    mRunNoSatp_add_eq 3 8 11 rfl hV03 rfl (mRunNoSatp_add_eq 4 4 8 rfl hV37 rfl rfl)⟩

private theorem handler_send_mac_ge (msg : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mo to' : Option (BitVec 64)) (mepc mtval mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie).Matches r0 mem0 uart0 m)
    (hGe : BitVec.ult msg P61_BV = false) :
    PreemptOutcome .A m 32 smps .ret ∧
    (runClint 32 smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
    (∀ k, (runClint 32 smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 msg).set a7 3#64).set a0 (-1#64))).eval r0 k) ∧
    (runClint 32 smps m).irq.base.uartTx = uart0 ∧
    (∀ k, k < 32 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie) 32 := by
  let r : Regs32 := { Regs32.empty with r10 := some msg, r17 := some 3#64 }
  let s0 := lockedSym 127 r [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie
  let r19 : Regs32 := { Regs32.empty with r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some (msg + sext12 0#12), r31 := some P61_BV }
  have hMsg0 : msg + sext12 0#12 = msg := by rw [sext12_eq]; simp
  let s10 := lockedSym 137 { Regs32.empty with r5 := some 0#64, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64 } [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  let s19 := lockedSym 146 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  obtain ⟨h010, h010M, h010S⟩ := ecall_prologue_10 .A msg 3#64 (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc mtval mie
  let s15 := lockedSym 142 { Regs32.empty with r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2 }
    [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  have h1015 : mRun 5 s10 = some s15 := rfl
  have h1519 : mRun 4 s15 = some s19 := rfl
  have h1019 : mRun 9 s10 = some s19 := mRun_add_eq 5 4 9 rfl h1015 h1519
  have h19 : mRun 19 s0 = some s19 := mRun_add_eq 10 9 19 rfl h010 h1019
  have h19M : mRunNoMem 19 s0 = true := mRunNoMem_add_eq 10 9 19 rfl h010 h010M (mRunNoMem_add_eq 5 4 9 rfl h1015 rfl rfl)
  have h19S : mRunNoSatp 19 s0 = true := mRunNoSatp_add_eq 10 9 19 rfl h010 h010S (mRunNoSatp_add_eq 5 4 9 rfl h1015 rfl rfl)
  let s21 := lockedSym 229 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  have h19_20 : mStep s19 = some (lockedSym 147 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) :=
    mStep_bltu_false rfl (show romInstr 146 = some (.base (.bltu t5 t6 8#13)) from rfl) rfl rfl (by rw [hMsg0]; exact hGe)
  have h20_21 : mStep (lockedSym 147 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) = some s21 := rfl
  have h21 : mRun 21 s0 = some s21 := mRun_add_eq 19 2 21 rfl h19 (mRun_step h19_20 (mRun_step h20_21 rfl))
  have h21M : mRunNoMem 21 s0 = true := mRunNoMem_add_eq 19 2 21 rfl h19 h19M (mRunNoMem_step rfl h19_20 (mRunNoMem_step rfl h20_21 rfl))
  have h21S : mRunNoSatp 21 s0 = true := mRunNoSatp_add_eq 19 2 21 rfl h19 h19S (mRunNoSatp_step rfl h19_20 (mRunNoSatp_step rfl h20_21 rfl))
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 21 s0 s21 r0 mem0 uart0 m smps hm h21
  have hMidMem := mRunNoMem_sound 21 s0 r0 mem0 uart0 m smps hm h21M
  have hMidSatp := mRunNoSatp_sound 21 s0 r0 mem0 uart0 m smps hm h21S
  have hE := eperm_runs r19 r0 mem0 uart0 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to'
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie (fun j => smps (21 + j)) hMid
  have h32 : runClint 32 smps m = runClint 11 (fun j => smps (21 + j)) (runClint 21 smps m) := by
    rw [show (32 : Nat) = 21 + 11 by decide, runClint_add]
  have hScrub : scrubRetRegs (r19.set a0 (-1#64)) = scrubRetRegs (r.set a0 (-1#64)) := rfl
  rw [hScrub] at hE
  have hMemAll : ∀ k, k ≤ 32 → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h : k ≤ 21
    · exact hMidMem k h
    · rw [show k = 21 + (k - 21) by omega, runClint_add]
      exact (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 21) (by omega)).1.trans (hMidMem 21 (Nat.le_refl _))
  have hSatpAll : ∀ k, k ≤ 32 → (runClint k smps m).irq.base.satp = SATP_DOMA := by
    intro k hk; by_cases h : k ≤ 21
    · exact hMidSatp k h
    · rw [show k = 21 + (k - 21) by omega, runClint_add]
      exact (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 21) (by omega)).2
  rcases hE with ⟨ePriv, ePc, eRegs, _, eUart, eMstatus, eMtvec, _, ePmp, eHalted, eTrapped, eMie, eSoft, eMsip, eCmp, eOff, eMode, _⟩
  rw [← h32] at ePriv ePc eRegs eUart eMstatus eMtvec ePmp eHalted eTrapped eMie eSoft eMsip eCmp eOff
  rw [List.append_nil] at eUart
  refine ⟨PreemptOutcome.ret (legalEpc (legalEpc (mepc + 4#64))) (fun k => (scrubRetRegs (r.set a0 (-1#64))).eval r0 k) uart0 rfl
    ePriv ePc eRegs hMemAll hSatpAll eUart eMstatus eMtvec ePmp eHalted eTrapped
    (eMie.trans hm.mie.symm) eSoft eMsip (eCmp.trans hMidCmp) (eOff.trans hMidOff),
    ePc, eRegs, eUart, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 21 with h | h
    · exact hMidMode k h
    · rw [show k = 21 + (k - 21) by omega, runClint_add]
      exact eMode (k - 21) (by omega)
  · exact HandlerExec.runMret 31 _ (mRun_add_eq 21 10 31 rfl h21 (eperm_mrun_10 r19 (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie)) rfl rfl rfl

private theorem handler_send_mac_lt (msg : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mo to' : Option (BitVec 64)) (mepc mtval mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie).Matches r0 mem0 uart0 m)
    (hLt : BitVec.ult msg P61_BV = true) :
    ∃ n, (n = 92 ∨ n = 93) ∧
      PreemptOutcome .A m n smps .switchB ∧
      (runClint n smps m).irq.base.mem =
        writeU64 (writeU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR msg) STAGE3_IPC_TAG_ADDR (tagOf msg) ∧
      (runClint n smps m).irq.base.uartTx = uart0 ++ textIpc ∧
      (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      HandlerExec (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie) n := by
  let r : Regs32 := { Regs32.empty with r10 := some msg, r17 := some 3#64 }
  let s0 := lockedSym 127 r [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie
  let r19 : Regs32 := { Regs32.empty with r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some (msg + sext12 0#12), r31 := some P61_BV }
  have hMsg0 : msg + sext12 0#12 = msg := by rw [sext12_eq]; simp
  let s10 := lockedSym 137 { Regs32.empty with r5 := some 0#64, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64 } [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  let s19 := lockedSym 146 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  obtain ⟨h010, h010M, h010S⟩ := ecall_prologue_10 .A msg 3#64 (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc mtval mie
  let s15 := lockedSym 142 { Regs32.empty with r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2 }
    [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  have h1015 : mRun 5 s10 = some s15 := rfl
  have h1519 : mRun 4 s15 = some s19 := rfl
  have h1019 : mRun 9 s10 = some s19 := mRun_add_eq 5 4 9 rfl h1015 h1519
  have h19 : mRun 19 s0 = some s19 := mRun_add_eq 10 9 19 rfl h010 h1019
  have h19M : mRunNoMem 19 s0 = true := mRunNoMem_add_eq 10 9 19 rfl h010 h010M (mRunNoMem_add_eq 5 4 9 rfl h1015 rfl rfl)
  have h19S : mRunNoSatp 19 s0 = true := mRunNoSatp_add_eq 10 9 19 rfl h010 h010S (mRunNoSatp_add_eq 5 4 9 rfl h1015 rfl rfl)
  let rBase : Regs32 := { Regs32.empty with r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64, r31 := some P61_BV }
  let s21 := lockedSym 259 { Regs32.empty with r1 := some (pcOf 149), r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 0#64, r7 := some 0#64, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some msg, r31 := some P61_BV }
    [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  have h19_20 : mStep s19 = some (lockedSym 148 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) :=
    mStep_bltu_true (pcIdx := 146) rfl rfl (show romInstr 146 = some (.base (.bltu t5 t6 8#13)) from rfl) rfl rfl (by rw [hMsg0]; exact hLt) (by decide) (by decide)
  have h20_21 : mStep (lockedSym 148 r19 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) = some s21 := by
    unfold s21 r19; rw [hMsg0]; rfl
  have h21 : mRun 21 s0 = some s21 := mRun_add_eq 19 2 21 rfl h19 (mRun_step h19_20 (mRun_step h20_21 rfl))
  have h21M : mRunNoMem 21 s0 = true := mRunNoMem_add_eq 19 2 21 rfl h19 h19M (mRunNoMem_step rfl h19_20 (mRunNoMem_step rfl h20_21 rfl))
  obtain ⟨hM21, hMode21, _, _, hCmp21, hOff21⟩ := mRun_sound 21 s0 s21 r0 mem0 uart0 m smps hm h21
  have hMem21 := mRunNoMem_sound 21 s0 r0 mem0 uart0 m smps hm h21M
  obtain ⟨nm, y2, y5, hNm, hMacRun, hMacEnd, hMacMode, hMacMem, hMacCmp, hMacOff⟩ :=
    wc_mac61_runs (by decide : 149 < 275) rBase r0 mem0 uart0 (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to'
      (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie STAGE3_WC_K1 STAGE3_WC_K2 msg
      (fun j => smps (21 + j)) hM21
  let rAfterMac : Regs32 := { Regs32.empty with r1 := some (pcOf 149), r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some (tagOf msg), r7 := some y2, r10 := some msg, r17 := some 3#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some y5, r31 := some P61_BV }
  let ws' : List MemWrite := [.u64 STAGE3_IPC_TAG_ADDR (tagOf msg), .u64 STAGE3_IPC_MSG_ADDR msg]
  let sPost := lockedSym 160 { rAfterMac with r5 := some UART0_BASE, r6 := some 0x5F#64 } ws' textIpc none none none none
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
  have hEqMac : (((((((rBase.set ra (pcOf 149)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 y5).set t6 P61_BV).set t2 y2).set t1 (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 msg)) = rAfterMac := rfl
  rw [hEqMac] at hMacRun hMacEnd
  have h11Post : mRun 11 (lockedSym 149 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to'
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie) = some sPost :=
    send_mac_post_11 msg (tagOf msg) y2 y5 mo to' mepc mtval mie
  obtain ⟨hMPost, hModePost, _, hLockPost, hCmpPost, hOffPost⟩ :=
    mRun_sound 11 _ sPost r0 mem0 uart0 (runClint nm (fun j => smps (21 + j)) (runClint 21 smps m))
      (fun j => smps (21 + nm + j)) hMacEnd h11Post
  have hLockMem := (hLockPost (by dsimp only [lockedSym]; decide)).2
  have hSlot0Post : (0 : Nat) = 0 := rfl
  have hB := switch_to_B_runs { rAfterMac with r5 := some UART0_BASE, r6 := some 0x5F#64 } hSlot0Post r0 mem0 uart0 ws' textIpc
    none none none none (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie
    (fun j => smps (21 + nm + 11 + j)) hMPost
  let N := 21 + nm + 11 + 45
  have hN : N = 92 ∨ N = 93 := by
    rcases hNm with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  have hRunN : runClint N smps m = runClint 45 (fun j => smps (21 + nm + 11 + j))
      (runClint 11 (fun j => smps (21 + nm + j)) (runClint nm (fun j => smps (21 + j)) (runClint 21 smps m))) := by
    show runClint (21 + nm + 11 + 45) smps m = _
    rw [runClint_add (21 + nm + 11) 45, runClint_add (21 + nm) 11, runClint_add 21 nm]
  rcases hB with ⟨bPriv, bPc, bRegs, bMem, bUart, bMstatus, bMtvec, bMepc, bMcause, bMtval, bSatp, bPmp, bHalted, bTrapped, bMie, bSoft, bMsip, bCmp, bOff, bMode, bMemAll⟩
  rw [← hRunN] at bPriv bPc bRegs bMem bUart bMstatus bMtvec bMepc bMcause bMtval bSatp bPmp bHalted bTrapped bMie bSoft bMsip bCmp bOff
  have hMemEnd : (runClint N smps m).irq.base.mem =
      writeU64 (writeU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR msg) STAGE3_IPC_TAG_ADDR (tagOf msg) := by
    rw [bMem, hMPost.mem, hm.mem]; rfl
  have hMemOut : ∀ k, k ≤ N → ∀ a, inMailbox a = false → (runClint k smps m).irq.base.mem a = m.irq.base.mem a := by
    intro k hk a ha
    by_cases h1 : k ≤ 21
    · rw [hMem21 k h1]
    · by_cases h2 : k ≤ 21 + nm
      · rw [show k = 21 + (k - 21) by omega, runClint_add, (hMacMem (k - 21) (by omega)).1, hMem21 21 (Nat.le_refl _)]
      · by_cases h3 : k ≤ 21 + nm + 11
        · rw [show k = (21 + nm) + (k - (21 + nm)) by omega, runClint_add, runClint_add 21 nm]
          exact (hLockMem (k - (21 + nm)) (by omega) a ha).trans
            (by rw [(hMacMem nm (Nat.le_refl _)).1, hMem21 21 (Nat.le_refl _)])
        · rw [show k = (21 + nm + 11) + (k - (21 + nm + 11)) by omega, runClint_add,
              runClint_add (21 + nm) 11, runClint_add 21 nm]
          rw [bMemAll (k - (21 + nm + 11)) (by omega)]
          exact (hLockMem 11 (Nat.le_refl _) a ha).trans
            (by rw [(hMacMem nm (Nat.le_refl _)).1, hMem21 21 (Nat.le_refl _)])
  obtain ⟨h44, _⟩ := switch_to_B_allZero { rAfterMac with r5 := some UART0_BASE, r6 := some 0x5F#64 } ws' textIpc
    none none none none (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMA mie hSlot0Post
  refine ⟨N, hN, PreemptOutcome.switchB rfl (some msg)
    ⟨hLt, hMemEnd, hMemOut, by rw [bUart, hm.uart]; dsimp only [lockedSym]; rw [List.append_nil]⟩
    bPriv bPc bRegs bMstatus bMtvec bMepc bMcause bMtval bSatp bPmp bHalted bTrapped
    bMie bSoft bMsip (bCmp.trans (hCmpPost.trans (hMacCmp.trans hCmp21)))
    (bOff.trans (hOffPost.trans (hMacOff.trans hOff21))),
    hMemEnd, bUart, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_or_ge k 21 with h1 | h1
    · exact hMode21 k h1
    · rcases Nat.lt_or_ge k (21 + nm) with h2 | h2
      · rw [show k = 21 + (k - 21) by omega, runClint_add]; exact hMacMode (k - 21) (by omega)
      · rcases Nat.lt_or_ge k (21 + nm + 11) with h3 | h3
        · rw [show k = (21 + nm) + (k - (21 + nm)) by omega, runClint_add, runClint_add 21 nm]
          exact hModePost (k - (21 + nm)) (by omega)
        · rw [show k = (21 + nm + 11) + (k - (21 + nm + 11)) by omega, runClint_add,
              runClint_add (21 + nm) 11, runClint_add 21 nm]
          exact bMode (k - (21 + nm + 11)) (by omega)
  · exact HandlerExec.runMret (21 + nm + 11 + 44) _ (mRun_add (mRun_add (mRun_add h21 hMacRun) h11Post) h44) rfl rfl rfl


/-- Path 4 & 5: `SYS_IPC_SEND_MAC` (`a7 = 3`) in Domain A.
    - If `a0 ≥ P61_BV`: refuses with `a0 = -1#64` in 32 steps, returns to A with unchanged memory & UART.
    - If `a0 < P61_BV`: writes `(a0, tagOf a0)` to mailbox, emits `"IPC_"`, and switches to B in 92 or 93 steps. -/
theorem handler_send_mac_runs (msg : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mo to' : Option (BitVec 64)) (mepc mtval mie : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie).Matches r0 mem0 uart0 m) :
    (BitVec.ult msg P61_BV = false →
      PreemptOutcome .A m 32 smps .ret ∧
      (runClint 32 smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
      (∀ k, (runClint 32 smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 msg).set a7 3#64).set a0 (-1#64))).eval r0 k) ∧
      (runClint 32 smps m).irq.base.uartTx = uart0 ∧
      (∀ k, k < 32 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      HandlerExec (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie) 32) ∧
    (BitVec.ult msg P61_BV = true →
      ∃ n, (n = 92 ∨ n = 93) ∧
        PreemptOutcome .A m n smps .switchB ∧
        (runClint n smps m).irq.base.mem =
          writeU64 (writeU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR msg) STAGE3_IPC_TAG_ADDR (tagOf msg) ∧
        (runClint n smps m).irq.base.uartTx = uart0 ++ textIpc ∧
        (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
        HandlerExec (lockedSym 127 ((Regs32.empty.set a0 msg).set a7 3#64) [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) mo to' mepc CAUSE_ECALL_U mtval SATP_DOMA mie) n) :=
  ⟨handler_send_mac_ge msg r0 mem0 uart0 mo to' mepc mtval mie smps hm,
   handler_send_mac_lt msg r0 mem0 uart0 mo to' mepc mtval mie smps hm⟩

private theorem verify_mac_pre_21 (mask msg stored : BitVec 64) (mepc mtval mie : BitVec 64) :
    let r : Regs32 := { Regs32.empty with r10 := some mask, r17 := some 4#64 }
    let s0 := lockedSym 127 r [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) mepc CAUSE_ECALL_U mtval SATP_DOMB mie
    let cand := msg ^^^ mask
    let r21 : Regs32 := { Regs32.empty with r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some cand, r31 := some P61_BV }
    let s21 := lockedSym 201 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
    mRun 21 s0 = some s21 ∧ mRunNoMem 21 s0 = true ∧ mRunNoSatp 21 s0 = true := by
  intro r s0 cand r21 s21
  let s10 := lockedSym 137 { Regs32.empty with r5 := some 0#64, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64 } [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  obtain ⟨h010, h010M, h010S⟩ := ecall_prologue_10 .B mask 4#64 (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) mepc mtval mie
  let s15 := lockedSym 142 { Regs32.empty with r5 := some STAGE3_VAULT_CANARY_ADDR, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2 }
    [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have h1015 : mRun 5 s10 = some s15 := rfl
  have h1521 : mRun 6 s15 = some s21 := rfl
  have h1021 : mRun 11 s10 = some s21 := mRun_add_eq 5 6 11 rfl h1015 h1521
  exact ⟨mRun_add_eq 10 11 21 rfl h010 h1021,
    mRunNoMem_add_eq 10 11 21 rfl h010 h010M (mRunNoMem_add_eq 5 6 11 rfl h1015 rfl rfl),
    mRunNoSatp_add_eq 10 11 21 rfl h010 h010S (mRunNoSatp_add_eq 5 6 11 rfl h1015 rfl rfl)⟩

private theorem handler_verify_mac_ge (mask msg stored : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mepc mtval mie : BitVec 64) {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      mepc CAUSE_ECALL_U mtval SATP_DOMB mie).Matches r0 mem0 uart0 m)
    (hGe : BitVec.ult (msg ^^^ mask) P61_BV = false) :
    PreemptOutcome .B m 34 smps .ret ∧
    (runClint 34 smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
    (∀ k, (runClint 34 smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 mask).set a7 4#64).set a0 (-1#64))).eval r0 k) ∧
    (runClint 34 smps m).irq.base.uartTx = uart0 ∧
    (∀ k, k < 34 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      mepc CAUSE_ECALL_U mtval SATP_DOMB mie) 34 := by
  let r : Regs32 := { Regs32.empty with r10 := some mask, r17 := some 4#64 }
  let s0 := lockedSym 127 r [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) mepc CAUSE_ECALL_U mtval SATP_DOMB mie
  let cand := msg ^^^ mask
  let r21 : Regs32 := { Regs32.empty with r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some cand, r31 := some P61_BV }
  let s21 := lockedSym 201 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  obtain ⟨h21, h21M, h21S⟩ := verify_mac_pre_21 mask msg stored mepc mtval mie
  let s23 := lockedSym 229 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have h21_22 : mStep s21 = some (lockedSym 202 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) :=
    mStep_bltu_false rfl (show romInstr 201 = some (.base (.bltu t5 t6 8#13)) from rfl) rfl rfl hGe
  have h22_23 : mStep (lockedSym 202 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) = some s23 := rfl
  have h23 : mRun 23 s0 = some s23 := mRun_add_eq 21 2 23 rfl h21 (mRun_step h21_22 (mRun_step h22_23 rfl))
  have h23M : mRunNoMem 23 s0 = true := mRunNoMem_add_eq 21 2 23 rfl h21 h21M (mRunNoMem_step rfl h21_22 (mRunNoMem_step rfl h22_23 rfl))
  have h23S : mRunNoSatp 23 s0 = true := mRunNoSatp_add_eq 21 2 23 rfl h21 h21S (mRunNoSatp_step rfl h21_22 (mRunNoSatp_step rfl h22_23 rfl))
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 23 s0 s23 r0 mem0 uart0 m smps hm h23
  have hMidMem := mRunNoMem_sound 23 s0 r0 mem0 uart0 m smps hm h23M
  have hMidSatp := mRunNoSatp_sound 23 s0 r0 mem0 uart0 m smps hm h23S
  have hE := eperm_runs r21 r0 mem0 uart0 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie (fun j => smps (23 + j)) hMid
  have h34 : runClint 34 smps m = runClint 11 (fun j => smps (23 + j)) (runClint 23 smps m) := by
    rw [show (34 : Nat) = 23 + 11 by decide, runClint_add]
  have hScrub : scrubRetRegs (r21.set a0 (-1#64)) = scrubRetRegs (r.set a0 (-1#64)) := rfl
  rw [hScrub] at hE
  have hMemAll : ∀ k, k ≤ 34 → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h : k ≤ 23
    · exact hMidMem k h
    · rw [show k = 23 + (k - 23) by omega, runClint_add]
      exact (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 23) (by omega)).1.trans (hMidMem 23 (Nat.le_refl _))
  have hSatpAll : ∀ k, k ≤ 34 → (runClint k smps m).irq.base.satp = SATP_DOMB := by
    intro k hk; by_cases h : k ≤ 23
    · exact hMidSatp k h
    · rw [show k = 23 + (k - 23) by omega, runClint_add]
      exact (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 23) (by omega)).2
  rcases hE with ⟨ePriv, ePc, eRegs, _, eUart, eMstatus, eMtvec, _, ePmp, eHalted, eTrapped, eMie, eSoft, eMsip, eCmp, eOff, eMode, _⟩
  rw [← h34] at ePriv ePc eRegs eUart eMstatus eMtvec ePmp eHalted eTrapped eMie eSoft eMsip eCmp eOff
  rw [List.append_nil] at eUart
  refine ⟨PreemptOutcome.ret (legalEpc (legalEpc (mepc + 4#64))) (fun k => (scrubRetRegs (r.set a0 (-1#64))).eval r0 k) uart0 rfl
    ePriv ePc eRegs hMemAll hSatpAll eUart eMstatus eMtvec ePmp eHalted eTrapped
    (eMie.trans hm.mie.symm) eSoft eMsip (eCmp.trans hMidCmp) (eOff.trans hMidOff),
    ePc, eRegs, eUart, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 23 with h | h
    · exact hMidMode k h
    · rw [show k = 23 + (k - 23) by omega, runClint_add]
      exact eMode (k - 23) (by omega)
  · exact HandlerExec.runMret 33 _ (mRun_add_eq 23 10 33 rfl h23 (eperm_mrun_10 r21 (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie)) rfl rfl rfl

private theorem handler_verify_mac_ok (mask msg stored : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mepc mtval mie : BitVec 64) {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      mepc CAUSE_ECALL_U mtval SATP_DOMB mie).Matches r0 mem0 uart0 m)
    (hLt : BitVec.ult (msg ^^^ mask) P61_BV = true)
    (hEq : (tagOf (msg ^^^ mask) == stored) = true) :
    ∃ n, 59 ≤ n ∧ n ≤ 61 ∧
      PreemptOutcome .B m n smps .ret ∧
      (runClint n smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
      (∀ k, (runClint n smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 mask).set a7 4#64).set a0 1#64)).eval r0 k) ∧
      (runClint n smps m).irq.base.uartTx = uart0 ++ textMac ∧
      (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      HandlerExec (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
        mepc CAUSE_ECALL_U mtval SATP_DOMB mie) n := by
  let r : Regs32 := { Regs32.empty with r10 := some mask, r17 := some 4#64 }
  let s0 := lockedSym 127 r [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) mepc CAUSE_ECALL_U mtval SATP_DOMB mie
  let cand := msg ^^^ mask
  let r21 : Regs32 := { Regs32.empty with r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some cand, r31 := some P61_BV }
  let s21 := lockedSym 201 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  obtain ⟨h21, h21M, h21S⟩ := verify_mac_pre_21 mask msg stored mepc mtval mie
  let rBase : Regs32 := { Regs32.empty with r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r31 := some P61_BV }
  let s23 := lockedSym 259 { Regs32.empty with r1 := some (pcOf 204), r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some cand, r31 := some P61_BV }
    [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have h21_22 : mStep s21 = some (lockedSym 203 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) :=
    mStep_bltu_true (pcIdx := 201) rfl rfl (show romInstr 201 = some (.base (.bltu t5 t6 8#13)) from rfl) rfl rfl hLt (by decide) (by decide)
  have h22_23 : mStep (lockedSym 203 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) = some s23 := rfl
  have h23 : mRun 23 s0 = some s23 := mRun_add_eq 21 2 23 rfl h21 (mRun_step h21_22 (mRun_step h22_23 rfl))
  have h23M : mRunNoMem 23 s0 = true := mRunNoMem_add_eq 21 2 23 rfl h21 h21M (mRunNoMem_step rfl h21_22 (mRunNoMem_step rfl h22_23 rfl))
  have h23S : mRunNoSatp 23 s0 = true := mRunNoSatp_add_eq 21 2 23 rfl h21 h21S (mRunNoSatp_step rfl h21_22 (mRunNoSatp_step rfl h22_23 rfl))
  obtain ⟨hM23, hMode23, _, _, hCmp23, hOff23⟩ := mRun_sound 23 s0 s23 r0 mem0 uart0 m smps hm h23
  have hMem23 := mRunNoMem_sound 23 s0 r0 mem0 uart0 m smps hm h23M
  have hSatp23 := mRunNoSatp_sound 23 s0 r0 mem0 uart0 m smps hm h23S
  obtain ⟨nm, y2, y5, hNm, hMacRun, hMacEnd, hMacMode, hMacMem, hMacCmp, hMacOff⟩ :=
    wc_mac61_runs (by decide : 204 < 275) rBase r0 mem0 uart0 (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie STAGE3_WC_K1 STAGE3_WC_K2 cand
      (fun j => smps (23 + j)) hM23
  let rAfterMac : Regs32 := { Regs32.empty with r1 := some (pcOf 204), r5 := some stored, r6 := some (tagOf cand), r7 := some y2, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some y5, r31 := some P61_BV }
  let sMac := lockedSym 204 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have hBne : (tagOf cand != stored) = false := by simp only [bne, cand, hEq]; rfl
  have hStep204 : mStep sMac = some (lockedSym 205 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) :=
    mStep_bne_false rfl (show romInstr 204 = some (.base (.bne t1 t0 20#13)) from rfl) rfl rfl hBne
  let rPreScrub : Regs32 := { rAfterMac with r6 := some UART0_BASE, r7 := some 0x000000000000005F#64, r10 := some 1#64 }
  have hEqMac : (((((((rBase.set ra (pcOf 204)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 y5).set t6 P61_BV).set t2 y2).set t1 (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 cand)) = rAfterMac := rfl
  rw [hEqMac] at hMacRun hMacEnd
  obtain ⟨h12, h12M, h12S⟩ := verify_mac_ok_12 mask msg stored (tagOf cand) y2 y5 mepc mtval mie
  have h13 : mRun 13 sMac = some (lockedSym 220 rPreScrub [] textMac (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) := mRun_step hStep204 h12
  have h13M : mRunNoMem 13 sMac = true := mRunNoMem_step rfl hStep204 h12M
  have h13S : mRunNoSatp 13 sMac = true := mRunNoSatp_step rfl hStep204 h12S
  obtain ⟨hM13, hMode13, _, _, hCmp13, hOff13⟩ := mRun_sound 13 sMac _ r0 mem0 uart0 _ (fun j => smps (23 + nm + j)) hMacEnd h13
  have hMem13 := mRunNoMem_sound 13 sMac r0 mem0 uart0 _ (fun j => smps (23 + nm + j)) hMacEnd h13M
  have hSatp13 := mRunNoSatp_sound 13 sMac r0 mem0 uart0 _ (fun j => smps (23 + nm + j)) hMacEnd h13S
  have hSc := scrub_ret_runs rPreScrub r0 mem0 uart0 [] textMac (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie (fun j => smps (23 + nm + 13 + j)) hM13
  have hScEq : scrubRetRegs rPreScrub = scrubRetRegs (r.set a0 1#64) := rfl
  rw [hScEq] at hSc
  let N := 23 + nm + 13 + 9
  have hRunN : runClint N smps m = runClint 9 (fun j => smps (23 + nm + 13 + j))
      (runClint 13 (fun j => smps (23 + nm + j)) (runClint nm (fun j => smps (23 + j)) (runClint 23 smps m))) := by
    show runClint (23 + nm + 13 + 9) smps m = _
    rw [runClint_add (23 + nm + 13) 9, runClint_add (23 + nm) 13, runClint_add 23 nm]
  rcases hSc with ⟨sPriv, sPc, sRegs, _, sUart, sMstatus, sMtvec, _, sPmp, sHalted, sTrapped, sMie, sSoft, sMsip, sCmp, sOff, sMode, sMS⟩
  rw [← hRunN] at sPriv sPc sRegs sUart sMtvec sPmp sHalted sTrapped sMstatus sMie sSoft sMsip sCmp sOff
  have hMemAll : ∀ k, k ≤ N → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h1 : k ≤ 23
    · exact hMem23 k h1
    · by_cases h2 : k ≤ 23 + nm
      · rw [show k = 23 + (k - 23) by omega, runClint_add]; exact (hMacMem (k - 23) (by omega)).1.trans (hMem23 23 (Nat.le_refl _))
      · by_cases h3 : k ≤ 23 + nm + 13
        · rw [show k = (23 + nm) + (k - (23 + nm)) by omega, runClint_add, runClint_add 23 nm]
          exact (hMem13 (k - (23 + nm)) (by omega)).trans ((hMacMem nm (Nat.le_refl _)).1.trans (hMem23 23 (Nat.le_refl _)))
        · rw [show k = (23 + nm + 13) + (k - (23 + nm + 13)) by omega, runClint_add, runClint_add (23 + nm) 13, runClint_add 23 nm]
          exact (sMS (k - (23 + nm + 13)) (by omega)).1.trans
            ((hMem13 13 (Nat.le_refl _)).trans ((hMacMem nm (Nat.le_refl _)).1.trans (hMem23 23 (Nat.le_refl _))))
  have hSatpAll : ∀ k, k ≤ N → (runClint k smps m).irq.base.satp = SATP_DOMB := by
    intro k hk; by_cases h1 : k ≤ 23
    · exact hSatp23 k h1
    · by_cases h2 : k ≤ 23 + nm
      · rw [show k = 23 + (k - 23) by omega, runClint_add]; exact (hMacMem (k - 23) (by omega)).2
      · by_cases h3 : k ≤ 23 + nm + 13
        · rw [show k = (23 + nm) + (k - (23 + nm)) by omega, runClint_add, runClint_add 23 nm]
          exact hSatp13 (k - (23 + nm)) (by omega)
        · rw [show k = (23 + nm + 13) + (k - (23 + nm + 13)) by omega, runClint_add, runClint_add (23 + nm) 13, runClint_add 23 nm]
          exact (sMS (k - (23 + nm + 13)) (by omega)).2
  refine ⟨N, by rcases hNm with rfl | rfl <;> omega, by rcases hNm with rfl | rfl <;> omega, ?_⟩
  refine ⟨PreemptOutcome.ret (legalEpc (legalEpc (mepc + 4#64))) (fun k => (scrubRetRegs (r.set a0 1#64)).eval r0 k) (uart0 ++ textMac) rfl
    sPriv sPc sRegs hMemAll hSatpAll sUart sMstatus sMtvec sPmp sHalted sTrapped
    (sMie.trans hm.mie.symm) sSoft sMsip (sCmp.trans (hCmp13.trans (hMacCmp.trans hCmp23)))
    (sOff.trans (hOff13.trans (hMacOff.trans hOff23))),
    sPc, sRegs, sUart, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 23 with h1 | h1
    · exact hMode23 k h1
    · rcases Nat.lt_or_ge k (23 + nm) with h2 | h2
      · rw [show k = 23 + (k - 23) by omega, runClint_add]; exact hMacMode (k - 23) (by omega)
      · rcases Nat.lt_or_ge k (23 + nm + 13) with h3 | h3
        · rw [show k = (23 + nm) + (k - (23 + nm)) by omega, runClint_add, runClint_add 23 nm]
          exact hMode13 (k - (23 + nm)) (by omega)
        · rw [show k = (23 + nm + 13) + (k - (23 + nm + 13)) by omega, runClint_add, runClint_add (23 + nm) 13, runClint_add 23 nm]
          exact sMode (k - (23 + nm + 13)) (by omega)
  · exact HandlerExec.runMret (23 + nm + 13 + 8) _
      (mRun_add (mRun_add (mRun_add h23 hMacRun) h13)
        (scrub_ret_mrun_8 rPreScrub [] textMac (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie))
      rfl rfl rfl

private theorem handler_verify_mac_rej (mask msg stored : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mepc mtval mie : BitVec 64) {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      mepc CAUSE_ECALL_U mtval SATP_DOMB mie).Matches r0 mem0 uart0 m)
    (hLt : BitVec.ult (msg ^^^ mask) P61_BV = true)
    (hEq : (tagOf (msg ^^^ mask) == stored) = false) :
    ∃ n, 59 ≤ n ∧ n ≤ 61 ∧
      PreemptOutcome .B m n smps .ret ∧
      (runClint n smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
      (∀ k, (runClint n smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 mask).set a7 4#64).set a0 0#64)).eval r0 k) ∧
      (runClint n smps m).irq.base.uartTx = uart0 ++ textRej ∧
      (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      HandlerExec (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
        mepc CAUSE_ECALL_U mtval SATP_DOMB mie) n := by
  let r : Regs32 := { Regs32.empty with r10 := some mask, r17 := some 4#64 }
  let s0 := lockedSym 127 r [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) mepc CAUSE_ECALL_U mtval SATP_DOMB mie
  let cand := msg ^^^ mask
  let r21 : Regs32 := { Regs32.empty with r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some cand, r31 := some P61_BV }
  let s21 := lockedSym 201 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  obtain ⟨h21, h21M, h21S⟩ := verify_mac_pre_21 mask msg stored mepc mtval mie
  let rBase : Regs32 := { Regs32.empty with r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r31 := some P61_BV }
  let s23 := lockedSym 259 { Regs32.empty with r1 := some (pcOf 204), r5 := some stored, r6 := some 1#64, r7 := some 1#64, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some cand, r31 := some P61_BV }
    [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have h21_22 : mStep s21 = some (lockedSym 203 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) :=
    mStep_bltu_true (pcIdx := 201) rfl rfl (show romInstr 201 = some (.base (.bltu t5 t6 8#13)) from rfl) rfl rfl hLt (by decide) (by decide)
  have h22_23 : mStep (lockedSym 203 r21 [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) = some s23 := rfl
  have h23 : mRun 23 s0 = some s23 := mRun_add_eq 21 2 23 rfl h21 (mRun_step h21_22 (mRun_step h22_23 rfl))
  have h23M : mRunNoMem 23 s0 = true := mRunNoMem_add_eq 21 2 23 rfl h21 h21M (mRunNoMem_step rfl h21_22 (mRunNoMem_step rfl h22_23 rfl))
  have h23S : mRunNoSatp 23 s0 = true := mRunNoSatp_add_eq 21 2 23 rfl h21 h21S (mRunNoSatp_step rfl h21_22 (mRunNoSatp_step rfl h22_23 rfl))
  obtain ⟨hM23, hMode23, _, _, hCmp23, hOff23⟩ := mRun_sound 23 s0 s23 r0 mem0 uart0 m smps hm h23
  have hMem23 := mRunNoMem_sound 23 s0 r0 mem0 uart0 m smps hm h23M
  have hSatp23 := mRunNoSatp_sound 23 s0 r0 mem0 uart0 m smps hm h23S
  obtain ⟨nm, y2, y5, hNm, hMacRun, hMacEnd, hMacMode, hMacMem, hMacCmp, hMacOff⟩ :=
    wc_mac61_runs (by decide : 204 < 275) rBase r0 mem0 uart0 (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie STAGE3_WC_K1 STAGE3_WC_K2 cand
      (fun j => smps (23 + j)) hM23
  let rAfterMac : Regs32 := { Regs32.empty with r1 := some (pcOf 204), r5 := some stored, r6 := some (tagOf cand), r7 := some y2, r10 := some mask, r17 := some 4#64, r28 := some STAGE3_WC_K1, r29 := some STAGE3_WC_K2, r30 := some y5, r31 := some P61_BV }
  let sMac := lockedSym 204 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie
  have hBne : (tagOf cand != stored) = true := by simp only [bne, cand, hEq]; rfl
  have hStep204 : mStep sMac = some (lockedSym 209 rAfterMac [] [] (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) :=
    mStep_bne_true (pcIdx := 204) rfl rfl (show romInstr 204 = some (.base (.bne t1 t0 20#13)) from rfl) rfl rfl hBne (by decide) (by decide)
  let rPreScrub : Regs32 := { rAfterMac with r6 := some UART0_BASE, r7 := some 0x000000000000005F#64, r10 := some 0#64 }
  have hEqMac : (((((((rBase.set ra (pcOf 204)).set t3 STAGE3_WC_K1).set t4 STAGE3_WC_K2).set t5 y5).set t6 P61_BV).set t2 y2).set t1 (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 cand)) = rAfterMac := rfl
  rw [hEqMac] at hMacRun hMacEnd
  obtain ⟨h11, h11M, h11S⟩ := verify_mac_rej_11 mask msg stored (tagOf cand) y2 y5 mepc mtval mie
  have h12 : mRun 12 sMac = some (lockedSym 220 rPreScrub [] textRej (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie) := mRun_step hStep204 h11
  have h12M : mRunNoMem 12 sMac = true := mRunNoMem_step rfl hStep204 h11M
  have h12S : mRunNoSatp 12 sMac = true := mRunNoSatp_step rfl hStep204 h11S
  obtain ⟨hM12, hMode12, _, _, hCmp12, hOff12⟩ := mRun_sound 12 sMac _ r0 mem0 uart0 _ (fun j => smps (23 + nm + j)) hMacEnd h12
  have hMem12 := mRunNoMem_sound 12 sMac r0 mem0 uart0 _ (fun j => smps (23 + nm + j)) hMacEnd h12M
  have hSatp12 := mRunNoSatp_sound 12 sMac r0 mem0 uart0 _ (fun j => smps (23 + nm + j)) hMacEnd h12S
  have hSc := scrub_ret_runs rPreScrub r0 mem0 uart0 [] textRej (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
    (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie (fun j => smps (23 + nm + 12 + j)) hM12
  have hScEq : scrubRetRegs rPreScrub = scrubRetRegs (r.set a0 0#64) := rfl
  rw [hScEq] at hSc
  let N := 23 + nm + 12 + 9
  have hRunN : runClint N smps m = runClint 9 (fun j => smps (23 + nm + 12 + j))
      (runClint 12 (fun j => smps (23 + nm + j)) (runClint nm (fun j => smps (23 + j)) (runClint 23 smps m))) := by
    show runClint (23 + nm + 12 + 9) smps m = _
    rw [runClint_add (23 + nm + 12) 9, runClint_add (23 + nm) 12, runClint_add 23 nm]
  rcases hSc with ⟨sPriv, sPc, sRegs, _, sUart, sMstatus, sMtvec, _, sPmp, sHalted, sTrapped, sMie, sSoft, sMsip, sCmp, sOff, sMode, sMS⟩
  rw [← hRunN] at sPriv sPc sRegs sUart sMtvec sPmp sHalted sTrapped sMstatus sMie sSoft sMsip sCmp sOff
  have hMemAll : ∀ k, k ≤ N → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h1 : k ≤ 23
    · exact hMem23 k h1
    · by_cases h2 : k ≤ 23 + nm
      · rw [show k = 23 + (k - 23) by omega, runClint_add]; exact (hMacMem (k - 23) (by omega)).1.trans (hMem23 23 (Nat.le_refl _))
      · by_cases h3 : k ≤ 23 + nm + 12
        · rw [show k = (23 + nm) + (k - (23 + nm)) by omega, runClint_add, runClint_add 23 nm]
          exact (hMem12 (k - (23 + nm)) (by omega)).trans ((hMacMem nm (Nat.le_refl _)).1.trans (hMem23 23 (Nat.le_refl _)))
        · rw [show k = (23 + nm + 12) + (k - (23 + nm + 12)) by omega, runClint_add, runClint_add (23 + nm) 12, runClint_add 23 nm]
          exact (sMS (k - (23 + nm + 12)) (by omega)).1.trans
            ((hMem12 12 (Nat.le_refl _)).trans ((hMacMem nm (Nat.le_refl _)).1.trans (hMem23 23 (Nat.le_refl _))))
  have hSatpAll : ∀ k, k ≤ N → (runClint k smps m).irq.base.satp = SATP_DOMB := by
    intro k hk; by_cases h1 : k ≤ 23
    · exact hSatp23 k h1
    · by_cases h2 : k ≤ 23 + nm
      · rw [show k = 23 + (k - 23) by omega, runClint_add]; exact (hMacMem (k - 23) (by omega)).2
      · by_cases h3 : k ≤ 23 + nm + 12
        · rw [show k = (23 + nm) + (k - (23 + nm)) by omega, runClint_add, runClint_add 23 nm]
          exact hSatp12 (k - (23 + nm)) (by omega)
        · rw [show k = (23 + nm + 12) + (k - (23 + nm + 12)) by omega, runClint_add, runClint_add (23 + nm) 12, runClint_add 23 nm]
          exact (sMS (k - (23 + nm + 12)) (by omega)).2
  refine ⟨N, by rcases hNm with rfl | rfl <;> omega, by rcases hNm with rfl | rfl <;> omega, ?_⟩
  refine ⟨PreemptOutcome.ret (legalEpc (legalEpc (mepc + 4#64))) (fun k => (scrubRetRegs (r.set a0 0#64)).eval r0 k) (uart0 ++ textRej) rfl
    sPriv sPc sRegs hMemAll hSatpAll sUart sMstatus sMtvec sPmp sHalted sTrapped
    (sMie.trans hm.mie.symm) sSoft sMsip (sCmp.trans (hCmp12.trans (hMacCmp.trans hCmp23)))
    (sOff.trans (hOff12.trans (hMacOff.trans hOff23))),
    sPc, sRegs, sUart, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 23 with h1 | h1
    · exact hMode23 k h1
    · rcases Nat.lt_or_ge k (23 + nm) with h2 | h2
      · rw [show k = 23 + (k - 23) by omega, runClint_add]; exact hMacMode (k - 23) (by omega)
      · rcases Nat.lt_or_ge k (23 + nm + 12) with h3 | h3
        · rw [show k = (23 + nm) + (k - (23 + nm)) by omega, runClint_add, runClint_add 23 nm]
          exact hMode12 (k - (23 + nm)) (by omega)
        · rw [show k = (23 + nm + 12) + (k - (23 + nm + 12)) by omega, runClint_add, runClint_add (23 + nm) 12, runClint_add 23 nm]
          exact sMode (k - (23 + nm + 12)) (by omega)
  · exact HandlerExec.runMret (23 + nm + 12 + 8) _
      (mRun_add (mRun_add (mRun_add h23 hMacRun) h12)
        (scrub_ret_mrun_8 rPreScrub [] textRej (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored) (legalEpc (mepc + 4#64)) CAUSE_ECALL_U mtval SATP_DOMB mie))
      rfl rfl rfl


/-- Path 6 & 7: `SYS_IPC_VERIFY_MAC` (`a7 = 4`) in Domain B.
    - If `(msg ^^^ a0) ≥ P61_BV`: refuses with `a0 = -1#64` in 34 steps, unchanged memory & UART.
    - If `(msg ^^^ a0) < P61_BV`: returns `a0 = 1` + `"MAC_"` iff `tagOf (msg ^^^ a0) = storedTag`,
      else `a0 = 0` + `"REJ_"`, in 59..61 steps, unchanged memory. -/
theorem handler_verify_mac_runs (mask msg stored : BitVec 64) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (mepc mtval mie : BitVec 64) {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
      (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
      mepc CAUSE_ECALL_U mtval SATP_DOMB mie).Matches r0 mem0 uart0 m) :
    let cand := msg ^^^ mask
    (BitVec.ult cand P61_BV = false →
      PreemptOutcome .B m 34 smps .ret ∧
      (runClint 34 smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
      (∀ k, (runClint 34 smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 mask).set a7 4#64).set a0 (-1#64))).eval r0 k) ∧
      (runClint 34 smps m).irq.base.uartTx = uart0 ∧
      (∀ k, k < 34 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      HandlerExec (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
        (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
        mepc CAUSE_ECALL_U mtval SATP_DOMB mie) 34) ∧
    (BitVec.ult cand P61_BV = true →
      ∃ n, 59 ≤ n ∧ n ≤ 61 ∧
        let ok := tagOf cand == stored
        let a0' : BitVec 64 := if ok then 1#64 else 0#64
        let txt := if ok then textMac else textRej
        PreemptOutcome .B m n smps .ret ∧
        (runClint n smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
        (∀ k, (runClint n smps m).irq.base.regs k = (scrubRetRegs (((Regs32.empty.set a0 mask).set a7 4#64).set a0 a0')).eval r0 k) ∧
        (runClint n smps m).irq.base.uartTx = uart0 ++ txt ∧
        (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
        HandlerExec (lockedSym 127 ((Regs32.empty.set a0 mask).set a7 4#64) [] []
          (some STAGE3_WC_K1) (some STAGE3_WC_K2) (some msg) (some stored)
          mepc CAUSE_ECALL_U mtval SATP_DOMB mie) n) := by
  refine ⟨handler_verify_mac_ge mask msg stored r0 mem0 uart0 mepc mtval mie smps hm, fun hLt => ?_⟩
  cases hEq : (tagOf (msg ^^^ mask) == stored) with
  | true =>
    simpa [hEq] using handler_verify_mac_ok mask msg stored r0 mem0 uart0 mepc mtval mie smps hm hLt hEq
  | false =>
    simpa [hEq] using handler_verify_mac_rej mask msg stored r0 mem0 uart0 mepc mtval mie smps hm hLt hEq

/-- Path 8: `LOAD_PAGE_FAULT (13)` in Domain B advances `mepc += 4`, prints `"MMU_"`, scrubs `ra, t0..t2`,
    and returns to Domain B in 26 steps. -/
theorem handler_domB_pf_runs (r : Regs32) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mtval : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64).Matches r0 mem0 uart0 m) :
    PreemptOutcome .B m 26 smps .ret ∧
    (runClint 26 smps m).irq.base.pc = legalEpc (legalEpc (mepc + 4#64)) ∧
    (∀ k, (runClint 26 smps m).irq.base.regs k = (scrubShortRegs r).eval r0 k) ∧
    (runClint 26 smps m).irq.base.uartTx = uart0 ++ textMmu ∧
    (∀ k, k < 26 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64) 26 := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let s4 := lockedSym 231 (r.set t0 5#64) [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let s9 := lockedSym 236 ((r.set t0 0#64).set t2 1#64) [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let r21 := ((r.set t0 UART0_BASE).set t1 0x5F#64).set t2 1#64
  let s21 := lockedSym 224 r21 [] textMmu k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let s10 := lockedSym 237 ((r.set t0 mepc).set t2 1#64) [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let s11 := lockedSym 238 ((r.set t0 (mepc + 4#64)).set t2 1#64) [] [] k1o k2o mo to' mepc CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let s12 := lockedSym 239 ((r.set t0 (mepc + 4#64)).set t2 1#64) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  have h04 : mRun 4 s0 = some s4 := rfl
  have h49 : mRun 5 s4 = some s9 := rfl
  have h910 : mStep s9 = some s10 := rfl
  have h1011 : mStep s10 = some s11 := rfl
  have h1112 : mStep s11 = some s12 := rfl
  let s13 := lockedSym 240 ((r.set t0 UART0_BASE).set t2 1#64) [] [] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  let s17 := lockedSym 244 (((r.set t0 UART0_BASE).set t1 0x55#64).set t2 1#64) [] [0x4D#8, 0x4D#8] k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64
  have h1213 : mStep s12 = some s13 := rfl
  have h1317 : mRun 4 s13 = some s17 := rfl
  have h1721 : mRun 4 s17 = some s21 := rfl
  have h1221 : mRun 9 s12 = some s21 := mRun_step h1213 (mRun_add h1317 h1721)
  have h921 : mRun 12 s9 = some s21 := mRun_step h910 (mRun_step h1011 (mRun_step h1112 h1221))
  have h1221M : mRunNoMem 9 s12 = true := mRunNoMem_step rfl h1213 (mRunNoMem_add h1317 rfl (b := 4) rfl)
  have h1221S : mRunNoSatp 9 s12 = true := mRunNoSatp_step rfl h1213 (mRunNoSatp_add h1317 rfl (b := 4) rfl)
  have h921M : mRunNoMem 12 s9 = true := mRunNoMem_step rfl h910 (mRunNoMem_step rfl h1011 (mRunNoMem_step rfl h1112 h1221M))
  have h921S : mRunNoSatp 12 s9 = true := mRunNoSatp_step rfl h910 (mRunNoSatp_step rfl h1011 (mRunNoSatp_step rfl h1112 h1221S))
  have h09 : mRun 9 s0 = some s9 := mRun_add h04 h49
  have h21 : mRun 21 s0 = some s21 := mRun_add h09 h921
  have h21M : mRunNoMem 21 s0 = true := mRunNoMem_add h09 (mRunNoMem_add h04 rfl (b := 5) rfl) h921M
  have h21S : mRunNoSatp 21 s0 = true := mRunNoSatp_add h09 (mRunNoSatp_add h04 rfl (b := 5) rfl) h921S
  obtain ⟨hMid, hMidMode, _, _, hMidCmp, hMidOff⟩ := mRun_sound 21 s0 s21 r0 mem0 uart0 m smps hm h21
  have hMidMem := mRunNoMem_sound 21 s0 r0 mem0 uart0 m smps hm h21M
  have hMidSatp := mRunNoSatp_sound 21 s0 r0 mem0 uart0 m smps hm h21S
  have hSc := scrub_short_runs r21 r0 mem0 uart0 [] textMmu k1o k2o mo to' (legalEpc (mepc + 4#64))
    CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64 (fun j => smps (21 + j)) hMid
  have hScEq : scrubShortRegs r21 = scrubShortRegs r := rfl
  rw [hScEq] at hSc
  have h26 : runClint 26 smps m = runClint 5 (fun j => smps (21 + j)) (runClint 21 smps m) := by
    rw [show (26 : Nat) = 21 + 5 by decide, runClint_add]
  have hMemAll : ∀ k, k ≤ 26 → (runClint k smps m).irq.base.mem = m.irq.base.mem := by
    intro k hk; by_cases h : k ≤ 21
    · exact hMidMem k h
    · rw [show k = 21 + (k - 21) by omega, runClint_add]
      exact (hSc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 21) (by omega)).1.trans (hMidMem 21 (Nat.le_refl _))
  have hSatpAll : ∀ k, k ≤ 26 → (runClint k smps m).irq.base.satp = SATP_DOMB := by
    intro k hk; by_cases h : k ≤ 21
    · exact hMidSatp k h
    · rw [show k = 21 + (k - 21) by omega, runClint_add]
      exact (hSc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k - 21) (by omega)).2
  refine ⟨PreemptOutcome.ret (legalEpc (legalEpc (mepc + 4#64))) (fun k => (scrubShortRegs r).eval r0 k) (uart0 ++ textMmu) rfl
    (by rw [h26]; exact hSc.1) (by rw [h26]; exact hSc.2.1) (fun k => by rw [h26]; exact hSc.2.2.1 k)
    hMemAll hSatpAll (by rw [h26]; exact hSc.2.2.2.2.1) (by rw [h26]; exact hSc.2.2.2.2.2.1)
    (by rw [h26]; exact hSc.2.2.2.2.2.2.1) (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.1)
    (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.2.1) (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h26, hSc.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm.mie.symm) (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidCmp)
    (by rw [h26]; exact hSc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hMidOff),
    by rw [h26]; exact hSc.2.1, fun k => by rw [h26]; exact hSc.2.2.1 k, by rw [h26]; exact hSc.2.2.2.2.1, ?_, ?_⟩
  · intro k hk; rcases Nat.lt_or_ge k 21 with h | h
    · exact hMidMode k h
    · rw [show k = 21 + (k - 21) by omega, runClint_add]
      exact hSc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (k - 21) (by omega)
  · exact HandlerExec.runMret 25 _ (mRun_add h21 (show mRun 4 s21 = some (lockedSym 228 (scrubShortRegs r21) [] textMmu k1o k2o mo to' (legalEpc (mepc + 4#64)) CAUSE_LOAD_PAGE_FAULT mtval SATP_DOMB 0#64) from rfl)) rfl rfl rfl

/-- Path 9: `LOAD_ACCESS_FAULT (5)` in Domain B prints `"OK\n"` and halts (`wfi`) in 19 steps. -/
theorem handler_domB_af_runs (r : Regs32) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mtval : BitVec 64)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_LOAD_ACCESS_FAULT mtval SATP_DOMB 0#64).Matches r0 mem0 uart0 m) :
    PreemptOutcome .B m 19 smps .haltB ∧
    (runClint 19 smps m).irq.base.uartTx = uart0 ++ textOk ∧
    (∀ k, k < 19 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_LOAD_ACCESS_FAULT mtval SATP_DOMB 0#64) 19 := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc CAUSE_LOAD_ACCESS_FAULT mtval SATP_DOMB 0#64
  let r19 := ((r.set t0 0#64).set t1 UART0_BASE).set t2 0x0A#64
  let s4 := lockedSym 231 (r.set t0 (-3#64)) [] [] k1o k2o mo to' mepc CAUSE_LOAD_ACCESS_FAULT mtval SATP_DOMB 0#64
  let s9 := lockedSym 248 ((r.set t0 (-8#64)).set t2 1#64) [] [] k1o k2o mo to' mepc CAUSE_LOAD_ACCESS_FAULT mtval SATP_DOMB 0#64
  let s19 := lockedSym 258 r19 [] textOk k1o k2o mo to' mepc CAUSE_LOAD_ACCESS_FAULT mtval SATP_DOMB 0#64 true
  have h04 : mRun 4 s0 = some s4 := rfl
  have h49 : mRun 5 s4 = some s9 := rfl
  have h919 : mRun 10 s9 = some s19 := rfl
  have h19 : mRun 19 s0 = some s19 := mRun_add (mRun_add h04 h49) h919
  have h19M : mRunNoMem 19 s0 = true := mRunNoMem_add (mRun_add h04 h49) (mRunNoMem_add h04 rfl (b := 5) rfl) (b := 10) rfl
  have h19S : mRunNoSatp 19 s0 = true := mRunNoSatp_add (mRun_add h04 h49) (mRunNoSatp_add h04 rfl (b := 5) rfl) (b := 10) rfl
  obtain ⟨hEnd, hMode, _, _, hCmp, hOff⟩ := mRun_sound 19 s0 s19 r0 mem0 uart0 m smps hm h19
  have hMem := mRunNoMem_sound 19 s0 r0 mem0 uart0 m smps hm h19M
  have hSatp := mRunNoSatp_sound 19 s0 r0 mem0 uart0 m smps hm h19S
  exact ⟨PreemptOutcome.haltB rfl (uart0 ++ textOk) hEnd.halted hMem hSatp hEnd.uart hEnd.mie hEnd.soft hEnd.msip
    hCmp hOff, hEnd.uart, hMode, HandlerExec.run 19 s19 h19⟩

/-- Path 10: Any other synchronous exception in Domain B halts (`wfi`) in 12 steps with unchanged memory & UART. -/
theorem handler_domB_other_runs (r : Regs32) (r0 : BitVec 5 → BitVec 64)
    (mem0 : BitVec 64 → BitVec 8) (uart0 : List (BitVec 8))
    (k1o k2o mo to' : Option (BitVec 64)) (mepc mcause mtval : BitVec 64)
    (hNonNeg : BitVec.slt mcause 0#64 = false)
    (hNe8 : mcause ≠ CAUSE_ECALL_U) (hNe13 : mcause ≠ CAUSE_LOAD_PAGE_FAULT) (hNe5 : mcause ≠ CAUSE_LOAD_ACCESS_FAULT)
    {m : ClintState} (smps : Nat → Sample)
    (hm : (lockedSym 127 r [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64).Matches r0 mem0 uart0 m) :
    PreemptOutcome .B m 12 smps .haltB ∧
    (runClint 12 smps m).irq.base.uartTx = uart0 ∧
    (∀ k, k < 12 → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
    HandlerExec (lockedSym 127 r [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64) 12 := by
  rcases r with ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩; let r : Regs32 := ⟨_r1, _r2, _r3, _r4, _r5, _r6, _r7, _r8, _r9, _r10, _r11, _r12, _r13, _r14, _r15, _r16, _r17, _r18, _r19, _r20, _r21, _r22, _r23, _r24, _r25, _r26, _r27, _r28, _r29, _r30, _r31⟩
  let s0 := lockedSym 127 r [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let c8 := mcause + sext12 0xFF8#12
  let c13 := c8 + sext12 0xFFB#12
  let c5 := c13 + sext12 8#12
  have hNe8b : (c8 != 0#64) = true := by
    rw [bne_iff_ne]; intro e; apply hNe8
    have h8 : sext12 0xFF8#12 = -8#64 := by decide
    have : mcause = mcause + (-8#64) + 8#64 := by
      rw [BitVec.add_assoc, show (-8#64 : BitVec 64) + 8#64 = 0#64 by decide, BitVec.add_zero]
    unfold c8 at e; rw [this, ← h8, e]; decide
  have hNe13b : (c13 != 0#64) = true := by
    rw [bne_iff_ne]; intro e; apply hNe13
    have h8 : sext12 0xFF8#12 = -8#64 := by decide
    have h5 : sext12 0xFFB#12 = -5#64 := by decide
    have : mcause = mcause + (-8#64) + (-5#64) + 13#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc, show (-8#64 : BitVec 64) + ((-5#64) + 13#64) = 0#64 by decide, BitVec.add_zero]
    unfold c13 c8 at e; rw [this, ← h8, ← h5, e]; decide
  have hNe5b : (c5 != 0#64) = true := by
    rw [bne_iff_ne]; intro e; apply hNe5
    have h8 : sext12 0xFF8#12 = -8#64 := by decide
    have h5 : sext12 0xFFB#12 = -5#64 := by decide
    have h8p : sext12 8#12 = 8#64 := by decide
    have : mcause = mcause + (-8#64) + (-5#64) + 8#64 + 5#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
          show (-8#64 : BitVec 64) + ((-5#64) + (8#64 + 5#64)) = 0#64 by decide, BitVec.add_zero]
    unfold c5 c13 c8 at e; rw [this, ← h8, ← h5, ← h8p, e]; decide
  let s1 := lockedSym 128 (r.set t0 mcause) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s3 := lockedSym 130 (r.set t0 c8) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s4 := lockedSym 231 (r.set t0 c8) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s8 := lockedSym 235 ((r.set t0 c13).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s9 := lockedSym 248 ((r.set t0 c13).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s10 := lockedSym 249 ((r.set t0 c5).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s11 := lockedSym 257 ((r.set t0 c5).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s12 := lockedSym 258 ((r.set t0 c5).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64 true
  have h01 : mStep s0 = some s1 := rfl
  have h12 : mStep s1 = some (lockedSym 129 (r.set t0 mcause) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64) :=
    mStep_blt_false rfl (show romInstr 128 = some (.base (.blt t0 x0 128#13)) from rfl) rfl rfl hNonNeg
  have h23 : mStep (lockedSym 129 (r.set t0 mcause) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64) = some s3 := rfl
  have h34 : mStep s3 = some s4 :=
    mStep_bne_true (pcIdx := 130) rfl rfl (show romInstr 130 = some (.base (.bne t0 x0 404#13)) from rfl) rfl rfl hNe8b (by decide) (by decide)
  let s5 := lockedSym 232 ((r.set t0 c8).set t2 SATP_DOMB) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s6 := lockedSym 233 ((r.set t0 c8).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  let s7 := lockedSym 234 ((r.set t0 c8).set t2 1#64) [] [] k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64
  have h45 : mStep s4 = some s5 :=
    mStep_csrrs_satp_eq rfl (show romInstr 231 = some (.base (.csrrs t2 x0 CSR_SATP)) from rfl)
  have h56 : mStep s5 = some s6 := mStep_andi_232 (r.set t0 c8) k1o k2o mo to' mepc mcause mtval SATP_DOMB 0#64 1#64 satp_domB_mod2
  have h67 : mStep s6 = some s7 := rfl
  have h78 : mStep s7 = some s8 :=
    mStep_addi_eq rfl (show romInstr 234 = some (.base (.addi t0 t0 0xFFB#12)) from rfl) rfl (regs_swap_t0_t2 r c8 1#64 c13)
  have h48 : mRun 4 s4 = some s8 := mRun_step h45 (mRun_step h56 (mRun_step h67 (mRun_step h78 rfl)))
  have h48M : mRunNoMem 4 s4 = true := mRunNoMem_step rfl h45 (mRunNoMem_step rfl h56 (mRunNoMem_step rfl h67 (mRunNoMem_step rfl h78 rfl)))
  have h48S : mRunNoSatp 4 s4 = true := mRunNoSatp_step rfl h45 (mRunNoSatp_step rfl h56 (mRunNoSatp_step rfl h67 (mRunNoSatp_step rfl h78 rfl)))
  have h89 : mStep s8 = some s9 :=
    mStep_bne_true (pcIdx := 235) rfl rfl (show romInstr 235 = some (.base (.bne t0 x0 52#13)) from rfl) rfl rfl hNe13b (by decide) (by decide)
  have h910 : mStep s9 = some s10 :=
    mStep_addi_eq rfl (show romInstr 248 = some (.base (.addi t0 t0 8#12)) from rfl) rfl (regs_swap_t0_t2 r c13 1#64 c5)
  have h1011 : mStep s10 = some s11 :=
    mStep_bne_true (pcIdx := 249) rfl rfl (show romInstr 249 = some (.base (.bne t0 x0 32#13)) from rfl) rfl rfl hNe5b (by decide) (by decide)
  have h1112 : mStep s11 = some s12 := rfl
  have h04 : mRun 4 s0 = some s4 := mRun_step h01 (mRun_step h12 (mRun_step h23 (mRun_step h34 rfl)))
  have h04M : mRunNoMem 4 s0 = true := mRunNoMem_step rfl h01 (mRunNoMem_step rfl h12 (mRunNoMem_step rfl h23 (mRunNoMem_step rfl h34 rfl)))
  have h04S : mRunNoSatp 4 s0 = true := mRunNoSatp_step rfl h01 (mRunNoSatp_step rfl h12 (mRunNoSatp_step rfl h23 (mRunNoSatp_step rfl h34 rfl)))
  have h812 : mRun 4 s8 = some s12 := mRun_step h89 (mRun_step h910 (mRun_step h1011 (mRun_step h1112 rfl)))
  have h812M : mRunNoMem 4 s8 = true := mRunNoMem_step rfl h89 (mRunNoMem_step rfl h910 (mRunNoMem_step rfl h1011 (mRunNoMem_step rfl h1112 rfl)))
  have h812S : mRunNoSatp 4 s8 = true := mRunNoSatp_step rfl h89 (mRunNoSatp_step rfl h910 (mRunNoSatp_step rfl h1011 (mRunNoSatp_step rfl h1112 rfl)))
  have h08 : mRun 8 s0 = some s8 := mRun_add_eq 4 4 8 rfl h04 h48
  have h12Run : mRun 12 s0 = some s12 := mRun_add_eq 8 4 12 rfl h08 h812
  have h12M : mRunNoMem 12 s0 = true := mRunNoMem_add_eq 8 4 12 rfl h08 (mRunNoMem_add_eq 4 4 8 rfl h04 h04M h48M) h812M
  have h12S : mRunNoSatp 12 s0 = true := mRunNoSatp_add_eq 8 4 12 rfl h08 (mRunNoSatp_add_eq 4 4 8 rfl h04 h04S h48S) h812S
  obtain ⟨hEnd, hMode, _, _, hCmp, hOff⟩ := mRun_sound 12 s0 s12 r0 mem0 uart0 m smps hm h12Run
  have hMem := mRunNoMem_sound 12 s0 r0 mem0 uart0 m smps hm h12M
  have hSatp := mRunNoSatp_sound 12 s0 r0 mem0 uart0 m smps hm h12S
  have hUart : (runClint 12 smps m).irq.base.uartTx = uart0 := hEnd.uart.trans (List.append_nil _)
  exact ⟨PreemptOutcome.haltB rfl uart0 hEnd.halted hMem hSatp hUart hEnd.mie hEnd.soft hEnd.msip
    hCmp hOff, hUart, hMode, HandlerExec.run 12 s12 h12Run⟩

/-- Unified trap-handler dispatch covering EVERY reachable trap in Domain A (including `CAUSE_MTI`)
    and Domain B (`userCauses`), with explicit step bounds (`n ≤ 93`, and `n ≤ 32` whenever returning
    to Domain A) and a `HandlerExec` witness for non-interference. -/
theorem preempt_handler_runs (d : Dom) {m : ClintState} (smps : Nat → Sample)
    (hPriv : m.irq.base.privMode = PRIV_M)
    (hPc : m.irq.base.pc = TRAP_HANDLER_PC)
    (hMs : m.irq.base.mstatus = 0x0000000A00000000#64)
    (hMtvec : m.irq.base.mtvec = TRAP_HANDLER_PC)
    (hSatp : m.irq.base.satp = d.satp)
    (hPmp : stage3PmpActive m.irq.base)
    (hX0 : m.irq.base.regs 0#5 = 0#64)
    (hRom : RomLoaded m.irq.base.mem)
    (hK1 : readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (hK2 : readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (hH : m.irq.base.halted = false)
    (hT : m.irq.base.trapped = false)
    (hMie : m.irq.mie = if d = .A then 0x80#64 else 0#64)
    (hSoft : m.irq.soft = 0#64)
    (hMsip : m.msip = 0#1)
    (hCause : (d = .A ∧ m.irq.base.mcause = CAUSE_MTI) ∨ m.irq.base.mcause ∈ userCauses) :
    ∃ n, 0 < n ∧ n ≤ 93 ∧
      (∃ kind, PreemptOutcome d m n smps kind) ∧
      (∀ k, k < n → (runClint k smps m).irq.base.privMode = PRIV_M ∧ (runClint k smps m).irq.base.halted = false) ∧
      ((runClint n smps m).irq.base.satp = SATP_DOMA → n ≤ 32) ∧
      HandlerExec (handlerEntrySym d (m.irq.base.regs a0) (m.irq.base.regs a7)
        (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR) (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR)
        (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
        m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval m.irq.mie) n := by
  have hm := handlerEntrySym_matches d hPriv hPc hMs hMtvec hSatp hPmp hX0 hRom hH hT hSoft hMsip
  have hSlot0 : (0 : Nat) = 0 := rfl
  have hNeBA : SATP_DOMB ≠ SATP_DOMA := by decide
  cases d with
  | A =>
    rcases hCause with ⟨_, hMti⟩ | hUc
    · have hm' := hMti ▸ hm
      obtain ⟨hOut, _, _, hMode, hEx⟩ := handler_mti_runs _ hSlot0 _ _ _ _ _ _ _ _ _ _ smps hm'
      have hSatpB : (runClint 47 smps m).irq.base.satp = SATP_DOMB := by cases hOut; assumption
      exact ⟨47, by decide, by decide, ⟨_, hOut⟩, hMode, fun h => absurd (hSatpB.symm.trans h) hNeBA, by rw [hMti]; exact hEx⟩
    · by_cases hEc : m.irq.base.mcause = CAUSE_ECALL_U
      · have hm' := hEc ▸ hm
        by_cases hA7 : m.irq.base.regs a7 = 3#64
        · have hm'' : (lockedSym 127 ((Regs32.empty.set a0 (m.irq.base.regs a0)).set a7 3#64) [] []
              (some STAGE3_WC_K1) (some STAGE3_WC_K2)
              (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)) (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR))
              m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval SATP_DOMA m.irq.mie).Matches
              m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m := by
            rw [← hA7, ← hK1, ← hK2]; exact hm'
          obtain ⟨hGe, hLt⟩ := handler_send_mac_runs (m.irq.base.regs a0) _ _ _ _ _ _ _ _ smps hm''
          cases hUlt : BitVec.ult (m.irq.base.regs a0) P61_BV with
          | false =>
            obtain ⟨hOut, _, _, _, hMode, hEx⟩ := hGe hUlt
            exact ⟨32, by decide, by decide, ⟨_, hOut⟩, hMode, fun _ => by decide,
              by unfold handlerEntrySym; rw [hEc, hA7, hK1, hK2]; exact hEx⟩
          | true =>
            obtain ⟨n, hN, hOut, _, _, hMode, hEx⟩ := hLt hUlt
            have hSatpB : (runClint n smps m).irq.base.satp = SATP_DOMB := by cases hOut; assumption
            exact ⟨n, by rcases hN with rfl | rfl <;> decide, by rcases hN with rfl | rfl <;> decide,
              ⟨_, hOut⟩, hMode, fun h => absurd (hSatpB.symm.trans h) hNeBA,
              by unfold handlerEntrySym; rw [hEc, hA7, hK1, hK2]; exact hEx⟩
        · obtain ⟨hOut, _, _, _, hMode, hEx⟩ := handler_eperm_runs .A (m.irq.base.regs a0) (m.irq.base.regs a7)
            _ _ _ _ _ _ _ _ _ _ hA7 smps hm'
          exact ⟨22, by decide, by decide, ⟨_, hOut⟩, hMode, fun _ => by decide,
            by unfold handlerEntrySym; rw [hEc]; exact hEx⟩
      · obtain ⟨hOut, _, _, hMode, hEx⟩ := handler_domA_fault_runs _ hSlot0 _ _ _ _ _ _ _ _ _ _ _
          (userCauses_nonneg hUc) hEc smps hm
        have hSatpB : (runClint 52 smps m).irq.base.satp = SATP_DOMB := by cases hOut; assumption
        exact ⟨52, by decide, by decide, ⟨_, hOut⟩, hMode, fun h => absurd (hSatpB.symm.trans h) hNeBA, hEx⟩
  | B =>
    have hUc : m.irq.base.mcause ∈ userCauses := by
      rcases hCause with ⟨h, _⟩ | h
      · cases h
      · exact h
    have hMie0 : m.irq.mie = 0#64 := hMie
    by_cases hEc : m.irq.base.mcause = CAUSE_ECALL_U
    · have hm' := hEc ▸ hm
      by_cases hA7 : m.irq.base.regs a7 = 4#64
      · have hm'' : (lockedSym 127 ((Regs32.empty.set a0 (m.irq.base.regs a0)).set a7 4#64) [] []
            (some STAGE3_WC_K1) (some STAGE3_WC_K2)
            (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)) (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR))
            m.irq.base.mepc CAUSE_ECALL_U m.irq.base.mtval SATP_DOMB m.irq.mie).Matches
            m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m := by
          rw [← hA7, ← hK1, ← hK2]; exact hm'
        obtain ⟨hGe, hLt⟩ := handler_verify_mac_runs (m.irq.base.regs a0)
          (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR) (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR)
          _ _ _ _ _ _ smps hm''
        cases hUlt : BitVec.ult (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR ^^^ m.irq.base.regs a0) P61_BV with
        | false =>
          obtain ⟨hOut, _, _, _, hMode, hEx⟩ := hGe hUlt
          have hSatpB : (runClint 34 smps m).irq.base.satp = SATP_DOMB := by cases hOut with | ret _ _ _ _ _ _ _ _ hs => exact hs 34 (Nat.le_refl _)
          exact ⟨34, by decide, by decide, ⟨_, hOut⟩, hMode, fun h => absurd (hSatpB.symm.trans h) hNeBA,
            by unfold handlerEntrySym; rw [hEc, hA7, hK1, hK2]; exact hEx⟩
        | true =>
          obtain ⟨n, hLo, hHi, hOut, _, _, _, hMode, hEx⟩ := hLt hUlt
          have hSatpB : (runClint n smps m).irq.base.satp = SATP_DOMB := by cases hOut with | ret _ _ _ _ _ _ _ _ hs => exact hs n (Nat.le_refl _)
          exact ⟨n, by omega, by omega, ⟨_, hOut⟩, hMode, fun h => absurd (hSatpB.symm.trans h) hNeBA,
            by unfold handlerEntrySym; rw [hEc, hA7, hK1, hK2]; exact hEx⟩
      · obtain ⟨hOut, _, _, _, hMode, hEx⟩ := handler_eperm_runs .B (m.irq.base.regs a0) (m.irq.base.regs a7)
          _ _ _ _ _ _ _ _ _ _ hA7 smps hm'
        exact ⟨22, by decide, by decide, ⟨_, hOut⟩, hMode, fun _ => by decide,
          by unfold handlerEntrySym; rw [hEc]; exact hEx⟩
    · by_cases hPf : m.irq.base.mcause = CAUSE_LOAD_PAGE_FAULT
      · have hm' : (lockedSym 127 ((Regs32.empty.set a0 (m.irq.base.regs a0)).set a7 (m.irq.base.regs a7)) [] []
            (some (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR)) (some (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR))
            (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)) (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR))
            m.irq.base.mepc CAUSE_LOAD_PAGE_FAULT m.irq.base.mtval SATP_DOMB 0#64).Matches
            m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m := by rw [← hPf, ← hMie0]; exact hm
        obtain ⟨hOut, _, _, _, hMode, hEx⟩ := handler_domB_pf_runs _ _ _ _ _ _ _ _ _ _ smps hm'
        exact ⟨26, by decide, by decide, ⟨_, hOut⟩, hMode, fun _ => by decide,
          by unfold handlerEntrySym; rw [hPf, hMie0]; exact hEx⟩
      · by_cases hAf : m.irq.base.mcause = CAUSE_LOAD_ACCESS_FAULT
        · have hm' : (lockedSym 127 ((Regs32.empty.set a0 (m.irq.base.regs a0)).set a7 (m.irq.base.regs a7)) [] []
              (some (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR)) (some (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR))
              (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)) (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR))
              m.irq.base.mepc CAUSE_LOAD_ACCESS_FAULT m.irq.base.mtval SATP_DOMB 0#64).Matches
              m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m := by rw [← hAf, ← hMie0]; exact hm
          obtain ⟨hOut, _, hMode, hEx⟩ := handler_domB_af_runs _ _ _ _ _ _ _ _ _ _ smps hm'
          exact ⟨19, by decide, by decide, ⟨_, hOut⟩, hMode, fun _ => by decide,
            by unfold handlerEntrySym; rw [hAf, hMie0]; exact hEx⟩
        · have hm' : (lockedSym 127 ((Regs32.empty.set a0 (m.irq.base.regs a0)).set a7 (m.irq.base.regs a7)) [] []
              (some (readU64 m.irq.base.mem STAGE3_VAULT_K1_ADDR)) (some (readU64 m.irq.base.mem STAGE3_VAULT_K2_ADDR))
              (some (readU64 m.irq.base.mem STAGE3_IPC_MSG_ADDR)) (some (readU64 m.irq.base.mem STAGE3_IPC_TAG_ADDR))
              m.irq.base.mepc m.irq.base.mcause m.irq.base.mtval SATP_DOMB 0#64).Matches
              m.irq.base.regs m.irq.base.mem m.irq.base.uartTx m := by rw [← hMie0]; exact hm
          obtain ⟨hOut, _, hMode, hEx⟩ := handler_domB_other_runs _ _ _ _ _ _ _ _ _ _ _
            (userCauses_nonneg hUc) hEc hPf hAf smps hm'
          exact ⟨12, by decide, by decide, ⟨_, hOut⟩, hMode, fun _ => by decide,
            by unfold handlerEntrySym; rw [hMie0]; exact hEx⟩

end PhysProofOS.PreemptStrict
