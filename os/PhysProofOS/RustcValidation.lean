import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofOS.Microkernel
import PhysProofISA.Stage3Isa

/-!
# PhysProofOS.RustcValidation — Real `rustc` RV64GC Machine-Code Translation Validation

Closes the final Trusted Computing Base (TCB) link between verified `#![no_std]` Rust firmware
(`firmware/src/lib.rs`) and bare-metal RISC-V RV64GC hardware execution (`PhysProofISA.Stage3Isa.stepStage3`):

1. `firmware/rv64-bin/src/lib.rs` exports 10 `#[no_mangle] pub extern "C"` wrappers calling the
   real `lean_os_firmware` functions directly (zero re-implementation), compiled with live
   `rustc --target riscv64gc-unknown-none-elf` (`RUSTFLAGS="-C target-feature=-c,-zca"`,
   `opt-level = 2`, `lto = false`, `panic = "abort"`, `codegen-units = 1`).
2. `scripts/extract_rustc_rv64.py --verify-against PhysProofOS/RustcValidation.lean` compiles live
   with `rustc`, parses the ELF64 / `ar` object using pure Python stdlib, asserts 0 relocations
   and 100% uncompressed 32-bit RV64GC words, and checks 100% byte-for-byte parity with all 10
   `rv64_*_words` lists embedded below (90 instructions, 360 bytes total).
3. Every public theorem below is **universally quantified** over ALL possible bit-vector inputs
   (and ALL arbitrary initial register banks `regs : BitVec 5 → BitVec 64` respecting the RV64GC
   LP64 C calling convention) and verified strictly in the pure Lean 4 kernel:
   **0 `sorryAx`**, **0 `Lean.ofReduceBool` / `bv_decide` / `native_decide`**, **0 custom axioms**
   (strictly `⊆ [propext, Classical.choice, Quot.sound]`).
-/

namespace PhysProofOS.RustcValidation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofOS.Microkernel
open PhysProofISA.Stage3Isa

/-! ### Section 1: Exact `rustc --target riscv64gc-unknown-none-elf` Machine Words (90 insns / 360 B) -/

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_encode_pmp_cfg` (10 insns, 40 bytes, 0 relocations). -/
def rv64_encode_pmp_cfg_words : List (BitVec 32) := [
  0x00159593#32,  -- +00: slli a1, a1, 1
  0x00B56533#32,  -- +04: or a0, a0, a1
  0x00261613#32,  -- +08: slli a2, a2, 2
  0x40D005B3#32,  -- +0c: sub a1, zero, a3
  0x0185F593#32,  -- +10: andi a1, a1, 24
  0x00771713#32,  -- +14: slli a4, a4, 7
  0x00C56533#32,  -- +18: or a0, a0, a2
  0x00E5E5B3#32,  -- +1c: or a1, a1, a4
  0x00B56533#32,  -- +20: or a0, a0, a1
  0x00008067#32   -- +24: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_encode_pmp_napot_4k` (6 insns, 24 bytes, 0 relocations). -/
def rv64_encode_pmp_napot_4k_words : List (BitVec 32) := [
  0xFFF005B7#32,  -- +00: lui a1, 0xfff00
  0x00255513#32,  -- +04: srli a0, a0, 2
  0x00A5D593#32,  -- +08: srli a1, a1, 10
  0x00B57533#32,  -- +0c: and a0, a0, a1
  0x1FF50513#32,  -- +10: addi a0, a0, 511
  0x00008067#32   -- +14: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_is_wx_safe` (4 insns, 16 bytes, 0 relocations). -/
def rv64_is_wx_safe_words : List (BitVec 32) := [
  0x00657513#32,  -- +00: andi a0, a0, 6
  0xFFA50513#32,  -- +04: addi a0, a0, -6
  0x00A03533#32,  -- +08: sltu a0, zero, a0
  0x00008067#32   -- +0c: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_stage1_pmpcfg0` (4 insns, 16 bytes, 0 relocations). -/
def rv64_stage1_pmpcfg0_words : List (BitVec 32) := [
  0x4DCE9537#32,  -- +00: lui a0, 0x4dce9
  0x00151513#32,  -- +04: slli a0, a0, 1
  0x81850513#32,  -- +08: addi a0, a0, -2024
  0x00008067#32   -- +0c: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_stage1_pmpcfg0_is_wx_locked` (25 insns, 100 bytes, 0 relocations). -/
def rv64_stage1_pmpcfg0_is_wx_locked_words : List (BitVec 32) := [
  0x000605B7#32,  -- +00: lui a1, 0x60
  0x00657613#32,  -- +04: andi a2, a0, 6
  0x60057693#32,  -- +08: andi a3, a0, 1536
  0xFFA60613#32,  -- +0c: addi a2, a2, -6
  0xA0068693#32,  -- +10: addi a3, a3, -1536
  0x00C03633#32,  -- +14: sltu a2, zero, a2
  0x00D036B3#32,  -- +18: sltu a3, zero, a3
  0x00B57733#32,  -- +1c: and a4, a0, a1
  0x00D67633#32,  -- +20: and a2, a2, a3
  0x00B745B3#32,  -- +24: xor a1, a4, a1
  0x060006B7#32,  -- +28: lui a3, 0x6000
  0x00B035B3#32,  -- +2c: sltu a1, zero, a1
  0x00D57733#32,  -- +30: and a4, a0, a3
  0x00D746B3#32,  -- +34: xor a3, a4, a3
  0x70757713#32,  -- +38: andi a4, a0, 1799
  0x00D036B3#32,  -- +3c: sltu a3, zero, a3
  0x00173713#32,  -- +40: sltiu a4, a4, 1
  0x00C5F5B3#32,  -- +44: and a1, a1, a2
  0x00D776B3#32,  -- +48: and a3, a4, a3
  0x01F55613#32,  -- +4c: srli a2, a0, 31
  0x01755513#32,  -- +50: srli a0, a0, 23
  0x00B6F5B3#32,  -- +54: and a1, a3, a1
  0x00C57533#32,  -- +58: and a0, a0, a2
  0x00B57533#32,  -- +5c: and a0, a0, a1
  0x00008067#32   -- +60: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_cap_allows` (4 insns, 16 bytes, 0 relocations). -/
def rv64_cap_allows_words : List (BitVec 32) := [
  0x00A5F533#32,  -- +00: and a0, a1, a0
  0x00B54533#32,  -- +04: xor a0, a0, a1
  0x00153513#32,  -- +08: sltiu a0, a0, 1
  0x00008067#32   -- +0c: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_syscall_required_cap` (9 insns, 36 bytes, 0 relocations). -/
def rv64_syscall_required_cap_words : List (BitVec 32) := [
  0x040205B7#32,  -- +00: lui a1, 0x4020
  0x00453613#32,  -- +04: sltiu a2, a0, 4
  0x00351513#32,  -- +08: slli a0, a0, 3
  0x1FF58593#32,  -- +0c: addi a1, a1, 511
  0x00A5D53B#32,  -- +10: srlw a0, a1, a0
  0xFFF60613#32,  -- +14: addi a2, a2, -1
  0x00A66533#32,  -- +18: or a0, a2, a0
  0x0FF57513#32,  -- +1c: andi a0, a0, 255
  0x00008067#32   -- +20: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_syscall_authorized` (12 insns, 48 bytes, 0 relocations). -/
def rv64_syscall_authorized_words : List (BitVec 32) := [
  0xFFF58593#32,  -- +00: addi a1, a1, -1
  0x00FC0637#32,  -- +04: lui a2, 0xfc0
  0x00359693#32,  -- +08: slli a3, a1, 3
  0xDFE60613#32,  -- +0c: addi a2, a2, -514
  0x00D65633#32,  -- +10: srl a2, a2, a3
  0x0FF67613#32,  -- +14: andi a2, a2, 255
  0x00C56533#32,  -- +18: or a0, a0, a2
  0xF0150513#32,  -- +1c: addi a0, a0, -255
  0x0035B593#32,  -- +20: sltiu a1, a1, 3
  0x00153513#32,  -- +24: sltiu a0, a0, 1
  0x00A5F533#32,  -- +28: and a0, a1, a0
  0x00008067#32   -- +2c: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_sv39_pte_is_valid_leaf` (12 insns, 48 bytes, 0 relocations). -/
def rv64_sv39_pte_is_valid_leaf_words : List (BitVec 32) := [
  0x00157593#32,  -- +00: andi a1, a0, 1
  0x00059663#32,  -- +04: bne a1, zero, +12
  0x00000513#32,  -- +08: addi a0, zero, 0
  0x00008067#32,  -- +0c: ret
  0x00457593#32,  -- +10: andi a1, a0, 4
  0x00059863#32,  -- +14: bne a1, zero, +16
  0x00A57513#32,  -- +18: andi a0, a0, 10
  0x00A03533#32,  -- +1c: sltu a0, zero, a0
  0x00008067#32,  -- +20: ret
  0x00257513#32,  -- +24: andi a0, a0, 2
  0x00A03533#32,  -- +28: sltu a0, zero, a0
  0x00008067#32   -- +2c: ret
]

/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `rv64_sv39_pte_is_wx_safe` (4 insns, 16 bytes, 0 relocations). -/
def rv64_sv39_pte_is_wx_safe_words : List (BitVec 32) := [
  0x00C57513#32,  -- +00: andi a0, a0, 12
  0xFF450513#32,  -- +04: addi a0, a0, -12
  0x00A03533#32,  -- +08: sltu a0, zero, a0
  0x00008067#32   -- +0c: ret
]

/-! ### Section 2: RV64GC Function Execution Harness & Specification Definitions -/

/-- Canonical return address placed in `ra` (`x1`) when invoking a verified function at `0x8000_0000`. -/
def RET_ADDR : BitVec 64 := 0x80000F00#64

/-- RISC-V LP64 C-ABI encoding of `bool` in a 64-bit register (`false ↦ 0`, `true ↦ 1`). -/
def boolToBv64 (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

/-- Construct initial bare-metal M-mode `Stage3State` with `words` loaded at `0x8000_0000`
    and caller register bank `regs`. -/
def mkRv64CallState (words : List (BitVec 32)) (regs : BitVec 5 → BitVec 64) : Stage3State :=
  { mem := initStage3Mem words [] [], pc := MROM_BASE, regs := regs }

/-- Execute a bare-metal RV64GC function in `Stage3State` via real hardware `stepStage3`
    from `pc = 0x8000_0000` until `pc = RET_ADDR` (`0x8000_0F00`) or `fuel` cycles elapse. -/
def execRv64Func : Nat → Stage3State → Stage3State
  | 0, st => st
  | n + 1, st =>
    if st.pc == RET_ADDR then st
    else execRv64Func n (stepStage3 st)

/-- Pure Lean specification of `encode_pmp_cfg(r, w, x, napot, lock)`. -/
def encodePmpCfgSpec (r w x napot lock : Bool) : BitVec 8 :=
  (if r then PMP_R else 0#8) |||
  (if w then PMP_W else 0#8) |||
  (if x then PMP_X else 0#8) |||
  (if napot then PMP_A_NAPOT else 0#8) |||
  (if lock then PMP_L else 0#8)

/-- Pure Lean specification of `stage1_pmpcfg0_is_wx_locked(pmpcfg0)`. -/
def stage1Pmpcfg0IsWxLockedSpec (pmpcfg0 : BitVec 64) : Bool :=
  let cfg0 := pmpcfg0.extractLsb' 0 8
  let cfg1 := pmpcfg0.extractLsb' 8 8
  let cfg2 := pmpcfg0.extractLsb' 16 8
  let cfg3 := pmpcfg0.extractLsb' 24 8
  ((cfg0 &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) &&
  ((cfg1 &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) &&
  ((cfg2 &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) &&
  ((cfg3 &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) &&
  ((cfg0 &&& (PMP_R ||| PMP_W ||| PMP_X)) == 0#8) &&
  ((cfg1 &&& (PMP_R ||| PMP_W ||| PMP_X)) == 0#8) &&
  ((cfg2 &&& PMP_L) != 0#8) &&
  ((cfg3 &&& PMP_L) != 0#8)

/-- Pure Lean specification of `syscall_required_cap(syscall_id)`. -/
def syscallRequiredCapSpec (sid : BitVec 64) : BitVec 8 :=
  if sid == SYS_UART_PUTC then CAP_UART_PUTC
  else if sid == SYS_OTP_SEAL then CAP_OTP_SEAL
  else if sid == SYS_IPC_SEND then CAP_IPC_SEND
  else 0xFF#8

/-- Pure Lean specification of `syscall_authorized(caps, syscall_id)`. -/
def syscallAuthorizedSpec (caps : BitVec 8) (sid : BitVec 64) : Bool :=
  let req := syscallRequiredCapSpec sid
  if req == 0xFF#8 then false
  else (caps &&& req) == req

/-! ### Section 3: Flat ABI Register-File & Fast Symbolic Stepping Lemmas -/

def withAbiRegs (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  fun r =>
    if r == 1#5 then ra
    else if r == 10#5 then a0
    else if r == 11#5 then a1
    else if r == 12#5 then a2
    else if r == 13#5 then a3
    else if r == 14#5 then a4
    else base r

theorem regs_eq_withAbiRegs (regs : BitVec 5 → BitVec 64) :
    regs = withAbiRegs regs (regs 1#5) (regs 10#5) (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
  funext r
  unfold withAbiRegs
  by_cases h1 : r = 1#5
  · subst h1; rfl
  · by_cases h10 : r = 10#5
    · subst h10; rfl
    · by_cases h11 : r = 11#5
      · subst h11; rfl
      · by_cases h12 : r = 12#5
        · subst h12; rfl
        · by_cases h13 : r = 13#5
          · subst h13; rfl
          · by_cases h14 : r = 14#5
            · subst h14; rfl
            · simp [beq_false_of_ne h1, beq_false_of_ne h10, beq_false_of_ne h11,
                    beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h14]

private theorem withAbiRegs_upd_a0 (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) :
    (fun k => if k == 10#5 then v else withAbiRegs base ra a0 a1 a2 a3 a4 k) =
      withAbiRegs base ra v a1 a2 a3 a4 := by
  funext k; unfold withAbiRegs
  by_cases h1 : k = 1#5
  · subst h1; rfl
  · by_cases h10 : k = 10#5
    · subst h10; rfl
    · simp [beq_false_of_ne h1, beq_false_of_ne h10]

private theorem withAbiRegs_upd_a1 (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) :
    (fun k => if k == 11#5 then v else withAbiRegs base ra a0 a1 a2 a3 a4 k) =
      withAbiRegs base ra a0 v a2 a3 a4 := by
  funext k; unfold withAbiRegs
  by_cases h1 : k = 1#5
  · subst h1; rfl
  · by_cases h10 : k = 10#5
    · subst h10; rfl
    · by_cases h11 : k = 11#5
      · subst h11; rfl
      · simp [beq_false_of_ne h1, beq_false_of_ne h10, beq_false_of_ne h11]

private theorem withAbiRegs_upd_a2 (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) :
    (fun k => if k == 12#5 then v else withAbiRegs base ra a0 a1 a2 a3 a4 k) =
      withAbiRegs base ra a0 a1 v a3 a4 := by
  funext k; unfold withAbiRegs
  by_cases h1 : k = 1#5
  · subst h1; rfl
  · by_cases h10 : k = 10#5
    · subst h10; rfl
    · by_cases h11 : k = 11#5
      · subst h11; rfl
      · by_cases h12 : k = 12#5
        · subst h12; rfl
        · simp [beq_false_of_ne h1, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12]

private theorem withAbiRegs_upd_a3 (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) :
    (fun k => if k == 13#5 then v else withAbiRegs base ra a0 a1 a2 a3 a4 k) =
      withAbiRegs base ra a0 a1 a2 v a4 := by
  funext k; unfold withAbiRegs
  by_cases h1 : k = 1#5
  · subst h1; rfl
  · by_cases h10 : k = 10#5
    · subst h10; rfl
    · by_cases h11 : k = 11#5
      · subst h11; rfl
      · by_cases h12 : k = 12#5
        · subst h12; rfl
        · by_cases h13 : k = 13#5
          · subst h13; rfl
          · simp [beq_false_of_ne h1, beq_false_of_ne h10, beq_false_of_ne h11,
                  beq_false_of_ne h12, beq_false_of_ne h13]

private theorem withAbiRegs_upd_a4 (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) :
    (fun k => if k == 14#5 then v else withAbiRegs base ra a0 a1 a2 a3 a4 k) =
      withAbiRegs base ra a0 a1 a2 a3 v := by
  funext k; unfold withAbiRegs
  by_cases h1 : k = 1#5
  · subst h1; rfl
  · by_cases h10 : k = 10#5
    · subst h10; rfl
    · by_cases h11 : k = 11#5
      · subst h11; rfl
      · by_cases h12 : k = 12#5
        · subst h12; rfl
        · by_cases h13 : k = 13#5
          · subst h13; rfl
          · by_cases h14 : k = 14#5
            · subst h14; rfl
            · simp [beq_false_of_ne h1, beq_false_of_ne h10, beq_false_of_ne h11,
                    beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h14]

theorem readReg3_0_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (r : BitVec 5 → BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := r, mcycle := c } 0#5 = 0#64 := rfl

theorem readReg3_1_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 1#5 = ra := by
  simp [readReg3, withAbiRegs]

theorem readReg3_10_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 10#5 = a0 := by
  simp [readReg3, withAbiRegs]

theorem readReg3_11_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 11#5 = a1 := by
  simp [readReg3, withAbiRegs]

theorem readReg3_12_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 12#5 = a2 := by
  simp [readReg3, withAbiRegs]

theorem readReg3_13_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 13#5 = a3 := by
  simp [readReg3, withAbiRegs]

theorem readReg3_14_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 : BitVec 64) (c : Nat) :
    readReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 14#5 = a4 := by
  simp [readReg3, withAbiRegs]

theorem writeReg3_10_bare (m : BitVec 64 → BitVec 8) (p p' : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) (c : Nat) :
    { writeReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 10#5 v with pc := p' } =
      { mem := m, pc := p', regs := withAbiRegs base ra v a1 a2 a3 a4, mcycle := c } := by
  have hne : (10#5 == 0#5) = false := by decide
  simp only [writeReg3, hne, Bool.false_eq_true, ↓reduceIte, withAbiRegs_upd_a0]

theorem writeReg3_11_bare (m : BitVec 64 → BitVec 8) (p p' : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) (c : Nat) :
    { writeReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 11#5 v with pc := p' } =
      { mem := m, pc := p', regs := withAbiRegs base ra a0 v a2 a3 a4, mcycle := c } := by
  have hne : (11#5 == 0#5) = false := by decide
  simp only [writeReg3, hne, Bool.false_eq_true, ↓reduceIte, withAbiRegs_upd_a1]

theorem writeReg3_12_bare (m : BitVec 64 → BitVec 8) (p p' : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) (c : Nat) :
    { writeReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 12#5 v with pc := p' } =
      { mem := m, pc := p', regs := withAbiRegs base ra a0 a1 v a3 a4, mcycle := c } := by
  have hne : (12#5 == 0#5) = false := by decide
  simp only [writeReg3, hne, Bool.false_eq_true, ↓reduceIte, withAbiRegs_upd_a2]

theorem writeReg3_13_bare (m : BitVec 64 → BitVec 8) (p p' : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) (c : Nat) :
    { writeReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 13#5 v with pc := p' } =
      { mem := m, pc := p', regs := withAbiRegs base ra a0 a1 a2 v a4, mcycle := c } := by
  have hne : (13#5 == 0#5) = false := by decide
  simp only [writeReg3, hne, Bool.false_eq_true, ↓reduceIte, withAbiRegs_upd_a3]

theorem writeReg3_14_bare (m : BitVec 64 → BitVec 8) (p p' : BitVec 64)
    (base : BitVec 5 → BitVec 64) (ra a0 a1 a2 a3 a4 v : BitVec 64) (c : Nat) :
    { writeReg3 { mem := m, pc := p, regs := withAbiRegs base ra a0 a1 a2 a3 a4, mcycle := c } 14#5 v with pc := p' } =
      { mem := m, pc := p', regs := withAbiRegs base ra a0 a1 a2 a3 v, mcycle := c } := by
  have hne : (14#5 == 0#5) = false := by decide
  simp only [writeReg3, hne, Bool.false_eq_true, ↓reduceIte, withAbiRegs_upd_a4]

theorem execRv64Func_at_ret (n : Nat) (st : Stage3State) (h : st.pc = RET_ADDR) :
    execRv64Func n st = st := by
  induction n with
  | zero => rfl
  | succ k _ => simp [execRv64Func, h]

theorem execRv64Func_bare_step {n : Nat} {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (hne : (p == RET_ADDR) = false) :
    execRv64Func (n + 1) { mem := m, pc := p, regs := r, mcycle := c } =
      execRv64Func n (stepStage3 { mem := m, pc := p, regs := r, mcycle := c }) := by
  simp only [execRv64Func, hne, Bool.false_eq_true, ↓reduceIte]

private theorem pmpEntryMatch_zero (prevAddr pmpaddr paddr : BitVec 64) :
    pmpEntryMatch 0#8 prevAddr pmpaddr paddr = false := rfl

private theorem pmpAllow8Raw_privM_zero (a0 a1 a2 a3 a4 a5 a6 a7 paddr : BitVec 64)
    (accessMask : BitVec 8) :
    pmpAllow8Raw PRIV_M 0#64 a0 a1 a2 a3 a4 a5 a6 a7 paddr accessMask = true := by
  unfold pmpAllow8Raw
  have h0 : (0#64).extractLsb' 0 8 = 0#8 := by decide
  have h1 : (0#64).extractLsb' 8 8 = 0#8 := by decide
  have h2 : (0#64).extractLsb' 16 8 = 0#8 := by decide
  have h3 : (0#64).extractLsb' 24 8 = 0#8 := by decide
  have h4 : (0#64).extractLsb' 32 8 = 0#8 := by decide
  have h5 : (0#64).extractLsb' 40 8 = 0#8 := by decide
  have h6 : (0#64).extractLsb' 48 8 = 0#8 := by decide
  have h7 : (0#64).extractLsb' 56 8 = 0#8 := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, pmpEntryMatch_zero, Bool.false_eq_true, ↓reduceIte]
  decide

private theorem pmpAllow8Range_bare_exec (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (r : BitVec 5 → BitVec 64) (c : Nat) :
    pmpAllow8Range { mem := m, pc := p, regs := r, mcycle := c } PRIV_M p 4 PMP_X = true := by
  simp only [pmpAllow8Range, pmpAllow8, pmpAllow8Raw_privM_zero, Bool.and_self]

/-- Bare-mode fetch reduction: in default M-mode `Stage3State` (`pmpcfg0 = 0`, `privMode = PRIV_M`),
    `translateStage3` succeeds directly without page or PMP faults and `bumpWalk` is a no-op. -/
private theorem translateStage3_bare_exec (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (r : BitVec 5 → BitVec 64) (c : Nat) :
    translateStage3 { mem := m, pc := p, regs := r, mcycle := c } p 4 .exec = .ok p := by
  change (if pmpAllow8Range { mem := m, pc := p, regs := r, mcycle := c } PRIV_M p 4 PMP_X
          then TransResult.ok p else TransResult.accessFault) = TransResult.ok p
  rw [pmpAllow8Range_bare_exec]
  rfl

private theorem bumpWalk_bare (m : BitVec 64 → BitVec 8) (p : BitVec 64)
    (r : BitVec 5 → BitVec 64) (c : Nat) :
    bumpWalk { mem := m, pc := p, regs := r, mcycle := c } =
      { mem := m, pc := p, regs := r, mcycle := c } := by
  unfold bumpWalk
  simp [PRIV_M]

theorem stepStage3_bare_lui {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd : BitVec 5) (imm20 : BitVec 20)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.lui rd imm20)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd ((imm20 ++ 0#12).signExtend 64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_addi {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.addi rd rs1 imm12)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 + imm12.signExtend 64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_sltiu {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.sltiu rd rs1 imm12)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (if BitVec.ult (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1) (imm12.signExtend 64)
           then 1#64 else 0#64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_xori {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.xori rd rs1 imm12)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 ^^^ imm12.signExtend 64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_ori {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.ori rd rs1 imm12)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 ||| imm12.signExtend 64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_andi {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (imm12 : BitVec 12)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.andi rd rs1 imm12)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 &&& imm12.signExtend 64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_slli {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.slli rd rs1 shamt)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 <<< shamt.toNat) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_srli {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 : BitVec 5) (shamt : BitVec 6)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.srli rd rs1 shamt)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 >>> shamt.toNat) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_sll {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.sll rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 <<<
           ((readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2).extractLsb' 0 6).toNat) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_sub {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.sub rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 -
           readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_sltu {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.sltu rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (if BitVec.ult
                (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1)
                (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2)
           then 1#64 else 0#64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_xor {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.xor rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 ^^^
           readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_srl {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.srl rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 >>>
           ((readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2).extractLsb' 0 6).toNat) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_or {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.or rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 |||
           readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_and {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.and rd rs1 rs2)) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 &&&
           readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_srlw {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rd rs1 rs2 : BitVec 5)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .srlw rd rs1 rs2) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { writeReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rd
          (((readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1).extractLsb' 0 32 >>>
            ((readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2).extractLsb' 0 5).toNat).signExtend 64) with
        pc := p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec]

theorem stepStage3_bare_bne {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat} (w : BitVec 32) (rs1 rs2 : BitVec 5) (off : BitVec 13)
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = w)
    (hDec : decodeStage3 w = .base (.bne rs1 rs2 off))
    (hAl : jumpMisaligned (p + off.signExtend 64) = false) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { mem := m, regs := r, mcycle := c + 1,
        pc := if (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs1 !=
                  readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } rs2)
              then p + off.signExtend 64 else p + 4#64 } := by
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec, hAl, Bool.and_false]

theorem stepStage3_bare_ret {m : BitVec 64 → BitVec 8} {p : BitVec 64}
    {r : BitVec 5 → BitVec 64} {c : Nat}
    (hDram : inDramRange p 4 = true) (hFetch : readU32 m p = 0x00008067#32)
    (hAl : jumpMisaligned
      ((readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } 1#5 + 0#64) &&& ~~~1#64) = false) :
    stepStage3 { mem := m, pc := p, regs := r, mcycle := c } =
      { mem := m, regs := r, mcycle := c + 1,
        pc := (readReg3 { mem := m, pc := p, regs := r, mcycle := c + 1 } 1#5 + 0#64) &&& ~~~1#64 } := by
  have hDec : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := rfl
  have h0 : (0#12).signExtend 64 = 0#64 := by decide
  unfold stepStage3 Stage3State.stopped
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, bumpWalk_bare,
             translateStage3_bare_exec, hDram, Bool.not_true, hFetch, hDec, h0, hAl, writeReg3]
  rfl

theorem readReg3_withAbiRegs_preserved (base : BitVec 5 → BitVec 64)
    (a0 a1 a2 a3 a4 : BitVec 64) (hRa : base 1#5 = RET_ADDR)
    (r : BitVec 5) (hr : r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5) :
    (if r == 0#5 then 0#64 else withAbiRegs base RET_ADDR a0 a1 a2 a3 a4 r) =
    (if r == 0#5 then 0#64 else base r) := by
  by_cases h0 : r = 0#5
  · subst h0; rfl
  · have h0f : (r == 0#5) = false := beq_false_of_ne h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte, withAbiRegs]
    by_cases h1 : r = 1#5
    · subst h1; simp [hRa]
    · simp only [beq_false_of_ne h1, beq_false_of_ne hr.1, beq_false_of_ne hr.2.1,
                 beq_false_of_ne hr.2.2.1, beq_false_of_ne hr.2.2.2.1, beq_false_of_ne hr.2.2.2.2,
                 Bool.false_eq_true, ↓reduceIte]

local macro "rv_step" t:term : tactic => `(tactic| (
  rw [execRv64Func_bare_step]
  all_goals first | (with_reducible (refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  rw [$t:term]
  all_goals first | (with_reducible (refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  simp only [readReg3_0_bare, readReg3_1_bare, readReg3_10_bare, readReg3_11_bare,
             readReg3_12_bare, readReg3_13_bare, readReg3_14_bare,
             writeReg3_10_bare, writeReg3_11_bare, writeReg3_12_bare,
             writeReg3_13_bare, writeReg3_14_bare]
))

local macro "rv_ret" : tactic => `(tactic| (
  rw [execRv64Func_bare_step]
  all_goals first | (with_reducible (refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | skip
  rw [stepStage3_bare_ret]
  all_goals first | (with_reducible (refine (?_ : decodeStage3 _ = _)); exact rfl) | decide | (rw [readReg3_1_bare]; decide) | skip
  rw [readReg3_1_bare]
  have hpc_ret : (RET_ADDR + 0#64) &&& ~~~1#64 = RET_ADDR := by decide
  rw [hpc_ret, execRv64Func_at_ret _ _ rfl]
))

/-! ### Section 4: Pure Kernel Bit-Vector Algebra Lemmas (Zero `bv_decide`, Zero `ofReduceBool`) -/

private theorem bv64_ult_zero_eq_bne (x : BitVec 64) :
    BitVec.ult 0#64 x = (x != 0#64) := by
  unfold BitVec.ult
  cases h : (x == 0#64)
  · simp only [bne, h, Bool.not_false, decide_eq_true_eq]
    have hne : x ≠ 0#64 := beq_eq_false_iff_ne.mp h
    have hnz : x.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    change 0 < x.toNat
    omega
  · simp only [bne, h, Bool.not_true, decide_eq_false_iff_not]
    have heq : x = 0#64 := beq_iff_eq.mp h
    subst heq
    decide

private theorem bv64_ult_one_eq_beq (x : BitVec 64) :
    BitVec.ult x 1#64 = (x == 0#64) := by
  unfold BitVec.ult
  cases h : (x == 0#64)
  · simp only [decide_eq_false_iff_not]
    have hne : x ≠ 0#64 := beq_eq_false_iff_ne.mp h
    have hnz : x.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    change ¬ (x.toNat < 1)
    omega
  · have heq : x = 0#64 := beq_iff_eq.mp h
    subst heq
    decide

private theorem bv64_snez_eq_boolToBv64 (x : BitVec 64) :
    (if BitVec.ult 0#64 x then 1#64 else 0#64) = boolToBv64 (x != 0#64) := by
  rw [bv64_ult_zero_eq_bne]; rfl

private theorem bv64_seqz_eq_boolToBv64 (x : BitVec 64) :
    (if BitVec.ult x 1#64 then 1#64 else 0#64) = boolToBv64 (x == 0#64) := by
  rw [bv64_ult_one_eq_beq]; rfl

private theorem bv64_add_neg_bne_zero (x c : BitVec 64) :
    (x + (-c) != 0#64) = (x != c) := by
  have hiff : x + (-c) = 0#64 ↔ x = c := by
    have hsub : x + (-c) = x - c := (BitVec.sub_eq_add_neg x c).symm
    rw [hsub]
    constructor
    · intro h
      have ht : (x - c).toNat = 0 := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub] at ht
      have hx : x.toNat < 2 ^ 64 := x.isLt
      have hc : c.toNat < 2 ^ 64 := c.isLt
      exact BitVec.eq_of_toNat_eq (by omega)
    · intro h
      subst h
      exact BitVec.sub_self x
  cases h1 : (x == c)
  · have hne : x ≠ c := beq_eq_false_iff_ne.mp h1
    have hne' : x + (-c) ≠ 0#64 := fun hz => hne (hiff.mp hz)
    simp [bne, h1, beq_false_of_ne hne']
  · have heq : x = c := beq_iff_eq.mp h1
    have hz : x + (-c) = 0#64 := hiff.mpr heq
    simp [bne, h1, hz]

private theorem bv64_add_neg_beq_zero (x c : BitVec 64) :
    (x + (-c) == 0#64) = (x == c) := by
  have h := bv64_add_neg_bne_zero x c
  simp only [bne] at h
  cases h1 : (x + (-c) == 0#64) <;> cases h2 : (x == c) <;> simp_all

private theorem bv64_xor_bne_zero (x c : BitVec 64) :
    (x ^^^ c != 0#64) = (x != c) := by
  cases h1 : (x == c)
  · have hne : x ≠ c := beq_eq_false_iff_ne.mp h1
    have hne' : x ^^^ c ≠ 0#64 := fun hz => hne (BitVec.xor_eq_zero_iff.mp hz)
    simp [bne, h1, beq_false_of_ne hne']
  · have heq : x = c := beq_iff_eq.mp h1
    subst heq
    simp [bne, BitVec.xor_self]

private theorem bv64_xor_beq_zero (x c : BitVec 64) :
    (x ^^^ c == 0#64) = (x == c) := by
  have h := bv64_xor_bne_zero x c
  simp only [bne] at h
  cases h1 : (x ^^^ c == 0#64) <;> cases h2 : (x == c) <;> simp_all

private theorem boolToBv64_and (a b : Bool) :
    boolToBv64 a &&& boolToBv64 b = boolToBv64 (a && b) := by
  cases a <;> cases b <;> decide

private theorem bv64_mask_getLsbD_small (m : BitVec 64) (bound : Nat) (hBound : m.toNat < 2 ^ bound)
    (i : Nat) (hi : i < 64) (hge : bound ≤ i) : m.getLsbD i = false := by
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
  have hpow : 2 ^ bound ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
  exact Nat.testBit_lt_two_pow (by omega)

private theorem bv64_and_mask_low_bits_zero (x : BitVec 64) :
    ((x >>> 2) &&& 0x003FFFFFFFFFFC00#64) = ((x.extractLsb' 12 44).zeroExtend 64) <<< 10 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
             hi, decide_true, Bool.true_and]
  by_cases hlt10 : i < 10
  · have hm : (0x003FFFFFFFFFFC00#64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hge : ¬ (10 ≤ i) := by omega
    simp [hm, hge]
  · by_cases hlt54 : i < 54
    · have hm : (0x003FFFFFFFFFFC00#64).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            Nat.testBit_eq_decide_div_mod_eq]
        have hval : (0x003FFFFFFFFFFC00#64).toNat = (2 ^ 44 - 1) * 2 ^ 10 := by decide
        rw [hval]
        have hpow : 2 ^ i = 2 ^ 10 * 2 ^ (i - 10) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hpow, Nat.mul_comm (2 ^ 44 - 1) (2 ^ 10), Nat.mul_div_mul_left _ _ (by decide)]
        rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hsub : i - 10 < 44 := by omega
      have hsub64 : i - 10 < 64 := by omega
      have hidx : 12 + (i - 10) = 2 + i := by omega
      simp [hm, hlt10, hsub, hsub64, hidx]
    · have hm : (0x003FFFFFFFFFFC00#64).getLsbD i = false :=
        bv64_mask_getLsbD_small 0x003FFFFFFFFFFC00#64 54 (by decide) i hi (by omega)
      have hnot44 : ¬ (i - 10 < 44) := by omega
      simp [hm, hnot44]

private theorem bv64_napot_4k_equiv (base : BitVec 64) :
    ((base >>> 2) &&& 0x003FFFFFFFFFFC00#64) + 0x01FF#64 =
      (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 := by
  have hy := bv64_and_mask_low_bits_zero base
  let k : Nat := (base.extractLsb' 12 44).toNat
  have hk : k < 2 ^ 44 := (base.extractLsb' 12 44).isLt
  have hy_toNat : ((base >>> 2) &&& 0x003FFFFFFFFFFC00#64).toNat = k * 1024 := by
    rw [hy]
    simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have hmod1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd_toNat : (((base >>> 2) &&& 0x003FFFFFFFFFFC00#64) + 0x01FF#64).toNat = k * 1024 + 511 := by
    rw [BitVec.toNat_add, hy_toNat]
    have h511 : (0x01FF#64).toNat = 511 := by decide
    rw [h511]
    exact Nat.mod_eq_of_lt (by omega)
  have hadd_eq_or :
      ((base >>> 2) &&& 0x003FFFFFFFFFFC00#64) + 0x01FF#64 =
      ((base >>> 2) &&& 0x003FFFFFFFFFFC00#64) ||| 0x01FF#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hadd_toNat]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hy_toNat]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    have h511 : (0x01FF#64).toNat = 511 := by decide
    rw [h511]
    by_cases hlt10 : i < 10
    · have hpow : 1024 = 2 ^ i * 2 ^ (10 - i) := by
        have h10 : 2 ^ 10 = 2 ^ i * 2 ^ (10 - i) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        exact h10
      have hdiv1 : (k * 1024 + 511) / 2 ^ i = k * 2 ^ (10 - i) + 511 / 2 ^ i := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm k (2 ^ i), Nat.mul_assoc,
            Nat.mul_add_div (Nat.pow_pos (by omega))]
      have hdiv2 : (k * 1024) / 2 ^ i = k * 2 ^ (10 - i) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm k (2 ^ i), Nat.mul_assoc,
            Nat.mul_div_right _ (Nat.pow_pos (by omega))]
      have heven : 2 ∣ 2 ^ (10 - i) := by
        have : 10 - i = (9 - i) + 1 := by omega
        rw [this, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rcases heven with ⟨q, hq⟩
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv1, hdiv2, hq]
      have h2m : k * (2 * q) = 2 * (k * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
      rw [h2m]
      have hmod0 : (2 * (k * q)) % 2 = 0 := by omega
      have hmod1 : (2 * (k * q) + 511 / 2 ^ i) % 2 = (511 / 2 ^ i) % 2 := by omega
      simp [hmod0, hmod1]
    · have hge10 : 10 ≤ i := by omega
      have hpow : 2 ^ i = 1024 * 2 ^ (i - 10) := by
        have h10 : 2 ^ i = 2 ^ 10 * 2 ^ (i - 10) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        exact h10
      have hdiv_eq : (k * 1024 + 511) / 2 ^ i = (k * 1024) / 2 ^ i := by
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : (k * 1024 + 511) / 1024 = k := by omega
        have h2 : (k * 1024) / 1024 = k := Nat.mul_div_cancel k (by decide)
        rw [h1, h2]
      have h511_zero : Nat.testBit 511 i = false := by
        have hpow_ge : 1024 ≤ 2 ^ i := by
          have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge10
          omega
        exact Nat.testBit_lt_two_pow (by omega)
      simp only [Nat.testBit_eq_decide_div_mod_eq] at h511_zero ⊢
      rw [hdiv_eq, h511_zero, Bool.or_false]
  rw [hadd_eq_or]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_not]
  by_cases hlt9 : i < 9
  · have h511 : (0x01FF#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have : (0x01FF#64).toNat = 2 ^ 9 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt9
    have hm54 : (0x003FFFFFFFFFFFFF#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have : (0x003FFFFFFFFFFFFF#64).toNat = 2 ^ 54 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    rw [h511, hm54]; simp
  · by_cases hi9 : i = 9
    · subst hi9
      have hc1 : (0x003FFFFFFFFFFC00#64).getLsbD 9 = false := by decide
      have hc2 : (0x01FF#64).getLsbD 9 = false := by decide
      have hc3 : (0x0FFF#64).getLsbD (2 + 9) = true := by decide
      rw [hc1, hc2, hc3]; simp
    · by_cases hlt54 : i < 54
      · have h511 : (0x01FF#64).getLsbD i = false :=
          bv64_mask_getLsbD_small 0x01FF#64 9 (by decide) i hi (by omega)
        have hm54 : (0x003FFFFFFFFFFFFF#64).getLsbD i = true := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          have : (0x003FFFFFFFFFFFFF#64).toNat = 2 ^ 54 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt54
        have hmC00 : (0x003FFFFFFFFFFC00#64).getLsbD i = true := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
              Nat.testBit_eq_decide_div_mod_eq]
          have hval : (0x003FFFFFFFFFFC00#64).toNat = (2 ^ 44 - 1) * 2 ^ 10 := by decide
          rw [hval]
          have hpow : 2 ^ i = 2 ^ 10 * 2 ^ (i - 10) := by
            rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
          rw [hpow, Nat.mul_comm (2 ^ 44 - 1) (2 ^ 10), Nat.mul_div_mul_left _ _ (by decide)]
          rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        have hlt64 : 2 + i < 64 := by omega
        have hFFF : (0x0FFF#64).getLsbD (2 + i) = false :=
          bv64_mask_getLsbD_small 0x0FFF#64 12 (by decide) (2 + i) hlt64 (by omega)
        rw [h511, hm54, hmC00, hFFF]
        simp [hlt64]
      · have hm54 : (0x003FFFFFFFFFFFFF#64).getLsbD i = false :=
          bv64_mask_getLsbD_small 0x003FFFFFFFFFFFFF#64 54 (by decide) i hi (by omega)
        have hmC00 : (0x003FFFFFFFFFFC00#64).getLsbD i = false :=
          bv64_mask_getLsbD_small 0x003FFFFFFFFFFC00#64 54 (by decide) i hi (by omega)
        have h511 : (0x01FF#64).getLsbD i = false :=
          bv64_mask_getLsbD_small 0x01FF#64 9 (by decide) i hi (by omega)
        rw [hm54, hmC00, h511]; simp

/-- Helper: checking `(x &&& mask) == mask` when `mask` has exactly 2 bits `{k1, k2}` reduces to
    `x.getLsbD k1 && x.getLsbD k2`. -/
private theorem bv64_and_mask2_eq_iff (x mask : BitVec 64) (k1 k2 : Nat)
    (hk1 : k1 < 64) (hk2 : k2 < 64)
    (hm : ∀ i, i < 64 → mask.getLsbD i = decide (i = k1 ∨ i = k2)) :
    ((x &&& mask) == mask) = (x.getLsbD k1 && x.getLsbD k2) := by
  cases h : (x.getLsbD k1 && x.getLsbD k2)
  · rw [beq_eq_false_iff_ne]
    intro heq
    have hb1 : (x &&& mask).getLsbD k1 = mask.getLsbD k1 := congrArg (fun v => v.getLsbD k1) heq
    have hb2 : (x &&& mask).getLsbD k2 = mask.getLsbD k2 := congrArg (fun v => v.getLsbD k2) heq
    rw [BitVec.getLsbD_and, hm k1 hk1] at hb1
    rw [BitVec.getLsbD_and, hm k2 hk2] at hb2
    simp only [true_or, or_true, decide_true, Bool.and_true] at hb1 hb2
    simp [hb1, hb2] at h
  · rw [beq_iff_eq]
    have hBoth := (Bool.and_eq_true _ _).mp h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm i hi]
    by_cases h1 : i = k1
    · subst h1; simp [hBoth.1]
    · by_cases h2 : i = k2
      · subst h2; simp [hBoth.2]
      · simp [h1, h2]

private theorem bv8_and_6_eq_iff (b : BitVec 8) :
    ((b &&& 6#8) == 6#8) = (b.getLsbD 1 && b.getLsbD 2) := by
  have hm : ∀ i, i < 8 → (6#8).getLsbD i = decide (i = 1 ∨ i = 2) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  cases h : (b.getLsbD 1 && b.getLsbD 2)
  · rw [beq_eq_false_iff_ne]
    intro heq
    have hb1 : (b &&& 6#8).getLsbD 1 = (6#8).getLsbD 1 := congrArg (fun v => v.getLsbD 1) heq
    have hb2 : (b &&& 6#8).getLsbD 2 = (6#8).getLsbD 2 := congrArg (fun v => v.getLsbD 2) heq
    rw [BitVec.getLsbD_and, hm 1 (by omega)] at hb1
    rw [BitVec.getLsbD_and, hm 2 (by omega)] at hb2
    simp only [true_or, or_true, decide_true, Bool.and_true] at hb1 hb2
    rw [hb1, hb2] at h; exact Bool.noConfusion h
  · rw [beq_iff_eq]
    have hBoth := (Bool.and_eq_true _ _).mp h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm i hi]
    by_cases h1 : i = 1
    · subst h1; rw [hBoth.1]; rfl
    · by_cases h2 : i = 2
      · subst h2; rw [hBoth.2]; rfl
      · simp [h1, h2]

private theorem bv8_and_7_zero_iff (b : BitVec 8) :
    ((b &&& 7#8) == 0#8) = (!b.getLsbD 0 && !b.getLsbD 1 && !b.getLsbD 2) := by
  have hm : ∀ i, i < 8 → (7#8).getLsbD i = decide (i = 0 ∨ i = 1 ∨ i = 2) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  cases h0 : b.getLsbD 0 <;> cases h1 : b.getLsbD 1 <;> cases h2 : b.getLsbD 2
  · simp only [Bool.not_false, Bool.and_self, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_zero]
    by_cases c0 : i = 0
    · subst c0; rw [h0]; rfl
    · by_cases c1 : i = 1
      · subst c1; rw [h1]; rfl
      · by_cases c2 : i = 2
        · subst c2; rw [h2]; rfl
        · simp [c0, c1, c2]
  all_goals
    simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, beq_eq_false_iff_ne]
    intro heq
    try (have h := congrArg (fun v => v.getLsbD 0) heq; rw [BitVec.getLsbD_and, hm 0 (by omega), h0, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 1) heq; rw [BitVec.getLsbD_and, hm 1 (by omega), h1, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 2) heq; rw [BitVec.getLsbD_and, hm 2 (by omega), h2, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)

private theorem bv8_and_80_bne_iff (b : BitVec 8) :
    ((b &&& 0x80#8) != 0#8) = b.getLsbD 7 := by
  have hm : ∀ i, i < 8 → (0x80#8).getLsbD i = decide (i = 7) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  cases h7 : b.getLsbD 7
  · simp only [bne, Bool.not_eq_false', beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_zero]
    by_cases c7 : i = 7
    · subst c7; rw [h7]; rfl
    · simp [c7]
  · simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have h := congrArg (fun v => v.getLsbD 7) heq
    rw [BitVec.getLsbD_and, hm 7 (by omega), h7, BitVec.getLsbD_zero] at h
    exact Bool.noConfusion h

private theorem bv64_and_mask6_eq (p : BitVec 64) :
    ((p &&& 6#64) != 6#64) = ((p.extractLsb' 0 8 &&& 6#8) != 6#8) := by
  have hm : ∀ i, i < 64 → (6#64).getLsbD i = decide (i = 1 ∨ i = 2) := by
    intro i hi
    by_cases hlt : i < 4
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hf := bv64_mask_getLsbD_small 6#64 4 (by decide) i hi (by omega)
      rw [hf]; symm; rw [decide_eq_false_iff_not]; omega
  simp only [bne, bv64_and_mask2_eq_iff p 6#64 1 2 (by omega) (by omega) hm, bv8_and_6_eq_iff,
             BitVec.getLsbD_extractLsb']
  rfl

private theorem bv64_and_mask600_eq (p : BitVec 64) :
    ((p &&& 0x600#64) != 0x600#64) = ((p.extractLsb' 8 8 &&& 6#8) != 6#8) := by
  have hm : ∀ i, i < 64 → (0x600#64).getLsbD i = decide (i = 9 ∨ i = 10) := by
    intro i hi
    by_cases hlt : i < 12
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hf := bv64_mask_getLsbD_small 0x600#64 12 (by decide) i hi (by omega)
      rw [hf]; symm; rw [decide_eq_false_iff_not]; omega
  simp only [bne, bv64_and_mask2_eq_iff p 0x600#64 9 10 (by omega) (by omega) hm, bv8_and_6_eq_iff,
             BitVec.getLsbD_extractLsb']
  rfl

private theorem bv64_and_mask60000_eq (p : BitVec 64) :
    ((p &&& 0x60000#64) != 0x60000#64) = ((p.extractLsb' 16 8 &&& 6#8) != 6#8) := by
  have hm : ∀ i, i < 64 → (0x60000#64).getLsbD i = decide (i = 17 ∨ i = 18) := by
    intro i hi
    by_cases hlt : i < 20
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
             i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl <;> decide
    · have hf := bv64_mask_getLsbD_small 0x60000#64 20 (by decide) i hi (by omega)
      rw [hf]; symm; rw [decide_eq_false_iff_not]; omega
  simp only [bne, bv64_and_mask2_eq_iff p 0x60000#64 17 18 (by omega) (by omega) hm, bv8_and_6_eq_iff,
             BitVec.getLsbD_extractLsb']
  rfl

private theorem bv64_and_mask6000000_eq (p : BitVec 64) :
    ((p &&& 0x6000000#64) != 0x6000000#64) = ((p.extractLsb' 24 8 &&& 6#8) != 6#8) := by
  have hm : ∀ i, i < 64 → (0x6000000#64).getLsbD i = decide (i = 25 ∨ i = 26) := by
    intro i hi
    by_cases hlt : i < 28
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
             i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
             i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
             i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl <;> decide
    · have hf := bv64_mask_getLsbD_small 0x6000000#64 28 (by decide) i hi (by omega)
      rw [hf]; symm; rw [decide_eq_false_iff_not]; omega
  simp only [bne, bv64_and_mask2_eq_iff p 0x6000000#64 25 26 (by omega) (by omega) hm, bv8_and_6_eq_iff,
             BitVec.getLsbD_extractLsb']
  rfl

private theorem bv64_and_mask707_zero_eq (p : BitVec 64) :
    ((p &&& 0x707#64) == 0#64) =
      ((p.extractLsb' 0 8 &&& 7#8 == 0#8) && (p.extractLsb' 8 8 &&& 7#8 == 0#8)) := by
  have hm : ∀ i, i < 64 → (0x707#64).getLsbD i =
      decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 8 ∨ i = 9 ∨ i = 10) := by
    intro i hi
    by_cases hlt : i < 12
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
             i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [bv64_mask_getLsbD_small 0x707#64 12 (by decide) i hi (by omega)]
      symm; rw [decide_eq_false_iff_not]; omega
  rw [bv8_and_7_zero_iff, bv8_and_7_zero_iff]
  simp only [BitVec.getLsbD_extractLsb', show 0 < 8 by decide, show 1 < 8 by decide,
             show 2 < 8 by decide, decide_true, Bool.true_and, Nat.zero_add]
  cases h0 : p.getLsbD 0 <;> cases h1 : p.getLsbD 1 <;> cases h2 : p.getLsbD 2 <;>
  cases h8 : p.getLsbD 8 <;> cases h9 : p.getLsbD 9 <;> cases h10 : p.getLsbD 10
  · simp only [Bool.not_false, Bool.and_self, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_zero]
    by_cases c0 : i = 0
    · subst c0; rw [h0]; rfl
    · by_cases c1 : i = 1
      · subst c1; rw [h1]; rfl
      · by_cases c2 : i = 2
        · subst c2; rw [h2]; rfl
        · by_cases c8 : i = 8
          · subst c8; rw [h8]; rfl
          · by_cases c9 : i = 9
            · subst c9; rw [h9]; rfl
            · by_cases c10 : i = 10
              · subst c10; rw [h10]; rfl
              · simp [c0, c1, c2, c8, c9, c10]
  all_goals
    simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, beq_eq_false_iff_ne]
    intro heq
    try (have h := congrArg (fun v => v.getLsbD 0) heq; rw [BitVec.getLsbD_and, hm 0 (by omega), h0, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 1) heq; rw [BitVec.getLsbD_and, hm 1 (by omega), h1, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 2) heq; rw [BitVec.getLsbD_and, hm 2 (by omega), h2, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 8) heq; rw [BitVec.getLsbD_and, hm 8 (by omega), h8, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 9) heq; rw [BitVec.getLsbD_and, hm 9 (by omega), h9, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 10) heq; rw [BitVec.getLsbD_and, hm 10 (by omega), h10, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)

private theorem bv64_srli_and_boolToBv64 (p : BitVec 64) (b : Bool) :
    ((p >>> 23) &&& (p >>> 31)) &&& boolToBv64 b =
      boolToBv64 (p.getLsbD 23 && p.getLsbD 31 && b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, boolToBv64]
    cases b <;> cases p.getLsbD 23 <;> cases p.getLsbD 31 <;> decide
  · have hb_zero : ∀ c : Bool, (boolToBv64 c).getLsbD i = false := by
      intro c; cases c
      · exact BitVec.getLsbD_zero
      · exact bv64_mask_getLsbD_small 1#64 1 (by decide) i hi (by omega)
    simp only [BitVec.getLsbD_and, hb_zero, Bool.and_false]

private theorem bv64_and_zeroExtend8_eq (x y : BitVec 8) :
    ((y.zeroExtend 64 &&& x.zeroExtend 64) == y.zeroExtend 64) = ((x &&& y) == y) := by
  have hiff : y.zeroExtend 64 &&& x.zeroExtend 64 = y.zeroExtend 64 ↔ x &&& y = y := by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
                 show i < 64 by omega, decide_true, Bool.true_and] at h' ⊢
      rw [Bool.and_comm]
      exact h'
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
                 hi, decide_true, Bool.true_and]
      by_cases hlt : i < 8
      · have h' := congrArg (fun v => v.getLsbD i) h
        rw [BitVec.getLsbD_and, Bool.and_comm] at h'
        exact h'
      · rw [BitVec.getLsbD_of_ge y i (by omega), BitVec.getLsbD_of_ge x i (by omega)]
        rfl
  cases h1 : (x &&& y == y)
  · have hne : x &&& y ≠ y := beq_eq_false_iff_ne.mp h1
    exact beq_false_of_ne (fun h => hne (hiff.mp h))
  · exact beq_iff_eq.mpr (hiff.mpr (beq_iff_eq.mp h1))

private theorem bv64_or_not_bit_eq_ff (caps : BitVec 8) (k : Nat) (hk : k < 8)
    (mask : BitVec 64) (bit8 : BitVec 8)
    (hmask : ∀ i, i < 64 → mask.getLsbD i = decide (i < 8 ∧ i ≠ k))
    (hbit : ∀ i, i < 8 → bit8.getLsbD i = decide (i = k)) :
    ((caps.zeroExtend 64 ||| mask) == 0xFF#64) = ((caps &&& bit8) == bit8) := by
  have hiff : caps.zeroExtend 64 ||| mask = 0xFF#64 ↔ caps &&& bit8 = bit8 := by
    constructor
    · intro h
      have hck : caps.getLsbD k = true := by
        have hk64 := congrArg (fun v => v.getLsbD k) h
        rw [BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hmask k (by omega)] at hk64
        have hff : (0xFF#64).getLsbD k = true := by
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
          have : (0xFF#64).toNat = 2 ^ 8 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
        simp only [show k < 64 by omega, decide_true, Bool.true_and, ne_eq, not_true_eq_false,
                   and_false, decide_false, Bool.or_false, hff] at hk64
        exact hk64
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, hbit i hi]
      by_cases hik : i = k
      · subst hik; simp [hck]
      · simp [hik]
    · intro h
      have hck : caps.getLsbD k = true := by
        have hk8 := congrArg (fun v => v.getLsbD k) h
        rw [BitVec.getLsbD_and, hbit k hk] at hk8
        simpa using hk8
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_or, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hmask i hi]
      by_cases hi8 : i < 8
      · have hff : (0xFF#64).getLsbD i = true := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
          have : (0xFF#64).toNat = 2 ^ 8 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi8
        rw [hff]
        by_cases hik : i = k
        · subst hik; simp [hi, hck]
        · simp [hi, hi8, hik]
      · have hff : (0xFF#64).getLsbD i = false :=
          bv64_mask_getLsbD_small 0xFF#64 8 (by decide) i hi (by omega)
        rw [hff, BitVec.getLsbD_of_ge _ _ (by omega)]
        simp [hi8]
  cases h1 : (caps &&& bit8 == bit8)
  · have hne : caps &&& bit8 ≠ bit8 := beq_eq_false_iff_ne.mp h1
    exact beq_false_of_ne (fun h => hne (hiff.mp h))
  · exact beq_iff_eq.mpr (hiff.mpr (beq_iff_eq.mp h1))

private theorem bv64_and_bit_bne_zero (x : BitVec 64) (k : Nat) (hk : k < 64)
    (mask : BitVec 64) (hm : ∀ i, i < 64 → mask.getLsbD i = decide (i = k)) :
    ((x &&& mask) != 0#64) = x.getLsbD k := by
  cases hxk : x.getLsbD k
  · simp only [bne, Bool.not_eq_false', beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_zero]
    by_cases hik : i = k
    · subst hik; simp [hxk]
    · simp [hik]
  · simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    have h := congrArg (fun v => v.getLsbD k) heq
    rw [BitVec.getLsbD_and, hm k hk, hxk, BitVec.getLsbD_zero] at h
    simp at h

private theorem bv64_and_maskA_bne_zero (x : BitVec 64) :
    ((x &&& 10#64) != 0#64) = (x.getLsbD 1 || x.getLsbD 3) := by
  have hm : ∀ i, i < 64 → (10#64).getLsbD i = decide (i = 1 ∨ i = 3) := by
    intro i hi
    by_cases hlt : i < 4
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hf := bv64_mask_getLsbD_small 10#64 4 (by decide) i hi (by omega)
      rw [hf]; symm; rw [decide_eq_false_iff_not]; omega
  cases h1 : x.getLsbD 1 <;> cases h3 : x.getLsbD 3
  · simp only [Bool.or_self, bne, Bool.not_eq_false', beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_zero]
    by_cases hi1 : i = 1
    · subst hi1; rw [h1]; rfl
    · by_cases hi3 : i = 3
      · subst hi3; rw [h3]; rfl
      · simp [hi1, hi3]
  all_goals
    simp only [Bool.or_true, Bool.true_or, bne, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro heq
    try (have h := congrArg (fun v => v.getLsbD 1) heq; rw [BitVec.getLsbD_and, hm 1 (by omega), h1, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)
    try (have h := congrArg (fun v => v.getLsbD 3) heq; rw [BitVec.getLsbD_and, hm 3 (by omega), h3, BitVec.getLsbD_zero] at h; exact Bool.noConfusion h)

private theorem pteR_eq_getLsbD1 (pte : BitVec 64) : pteR pte = pte.getLsbD 1 := by
  unfold pteR PTE_R
  apply bv64_and_bit_bne_zero pte 1 (by omega) 0x02#64
  intro i hi
  by_cases hlt : i < 2
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · rw [bv64_mask_getLsbD_small 0x02#64 2 (by decide) i hi (by omega)]
    symm; rw [decide_eq_false_iff_not]; omega

private theorem pteW_eq_getLsbD2 (pte : BitVec 64) : pteW pte = pte.getLsbD 2 := by
  unfold pteW PTE_W
  apply bv64_and_bit_bne_zero pte 2 (by omega) 0x04#64
  intro i hi
  by_cases hlt : i < 3
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · rw [bv64_mask_getLsbD_small 0x04#64 3 (by decide) i hi (by omega)]
    symm; rw [decide_eq_false_iff_not]; omega

private theorem pteX_eq_getLsbD3 (pte : BitVec 64) : pteX pte = pte.getLsbD 3 := by
  unfold pteX PTE_X
  apply bv64_and_bit_bne_zero pte 3 (by omega) 0x08#64
  intro i hi
  by_cases hlt : i < 4
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · rw [bv64_mask_getLsbD_small 0x08#64 4 (by decide) i hi (by omega)]
    symm; rw [decide_eq_false_iff_not]; omega

/-! ### Section 5: Universally Quantified Translation-Validation Theorems (All 10 `rustc` Functions) -/

/-- **Theorem 1 (`rustc_stage1_pmpcfg0_valid`):**
    Executing the real `rustc`-compiled `rv64_stage1_pmpcfg0` machine words (4 insns) in
    `Stage3Isa.stepStage3` from ANY caller register bank with `ra = RET_ADDR` returns cleanly
    with `a0 = STAGE1_PMPCFG0 = 0x0000_0000_9B9D_1818`. -/
theorem rustc_stage1_pmpcfg0_valid (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) :
    let st' := execRv64Func 8 (mkRv64CallState rv64_stage1_pmpcfg0_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = STAGE1_PMPCFG0 := by
  dsimp only [mkRv64CallState]
  rw [regs_eq_withAbiRegs regs, hRa]
  rv_step stepStage3_bare_lui 0x4DCE9537#32 10#5 0x4DCE9#20
  rv_step stepStage3_bare_slli 0x00151513#32 10#5 10#5 1#6
  rv_step stepStage3_bare_addi 0x81850513#32 10#5 10#5 0x818#12
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [readReg3_10_bare]
  decide

/-- **Theorem 2 (`rustc_encode_pmp_napot_4k_valid`):**
    For ALL `base : BitVec 64` (all $2^{64}$ physical addresses) and ALL caller register banks,
    executing the real `rustc`-compiled `rv64_encode_pmp_napot_4k` machine words (6 insns,
    including LLVM's non-trivial `lui + srli + srli + and + addi` synthesis) returns cleanly
    with `a0 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64`
    while preserving data memory and all registers outside `{a0..a4}`. -/
theorem rustc_encode_pmp_napot_4k_valid_frame (regs : BitVec 5 → BitVec 64) (base : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = base) :
    let init := mkRv64CallState rv64_encode_pmp_napot_4k_words regs
    let st' := execRv64Func 12 init
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RET_ADDR base (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem rv64_encode_pmp_napot_4k_words [] [] }
      let st' := execRv64Func 12 initW
      st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 ∧
      st'.mem = initStage3Mem rv64_encode_pmp_napot_4k_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RET_ADDR base (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 12 { pc := MROM_BASE, regs := regs, mem := initStage3Mem rv64_encode_pmp_napot_4k_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  rv_step stepStage3_bare_lui 0xFFF005B7#32 11#5 0xFFF00#20
  rv_step stepStage3_bare_srli 0x00255513#32 10#5 10#5 2#6
  rv_step stepStage3_bare_srli 0x00A5D593#32 11#5 11#5 10#6
  rv_step stepStage3_bare_and 0x00B57533#32 10#5 10#5 11#5
  rv_step stepStage3_bare_addi 0x1FF50513#32 10#5 10#5 0x1FF#12
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  have hm1 : ((0xFFF00#20 ++ 0#12).signExtend 64 >>> (10#6).toNat) = 0x003FFFFFFFFFFC00#64 := by decide
  have hm2 : (0x1FF#12).signExtend 64 = 0x01FF#64 := by decide
  rw [hm1, hm2]
  exact bv64_napot_4k_equiv base

theorem rustc_encode_pmp_napot_4k_valid (regs : BitVec 5 → BitVec 64) (base : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = base) :
    let st' := execRv64Func 12 (mkRv64CallState rv64_encode_pmp_napot_4k_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = (((base &&& ~~~0x0FFF#64) >>> 2) ||| 0x01FF#64) &&& 0x003FFFFFFFFFFFFF#64 :=
  let h := rustc_encode_pmp_napot_4k_valid_frame regs base hRa hA0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Theorem 3 (`rustc_is_wx_safe_valid`):**
    For ALL `cfg : BitVec 8` and ALL caller register banks, executing the real `rustc`-compiled
    `rv64_is_wx_safe` machine words (4 insns) returns cleanly with `a0 = 1#64` iff
    `(cfg &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)`. -/
theorem rustc_is_wx_safe_valid (regs : BitVec 5 → BitVec 64) (cfg : BitVec 8)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = cfg.zeroExtend 64) :
    let st' := execRv64Func 8 (mkRv64CallState rv64_is_wx_safe_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 ((cfg &&& (PMP_W ||| PMP_X)) != (PMP_W ||| PMP_X)) := by
  dsimp only [mkRv64CallState]
  rw [regs_eq_withAbiRegs regs, hRa, hA0]
  rv_step stepStage3_bare_andi 0x00657513#32 10#5 10#5 0x006#12
  rv_step stepStage3_bare_addi 0xFFA50513#32 10#5 10#5 0xFFA#12
  rv_step stepStage3_bare_sltu 0x00A03533#32 10#5 0#5 10#5
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [readReg3_10_bare]
  have hc1 : (0x006#12).signExtend 64 = 6#64 := by decide
  have hc2 : (0xFFA#12).signExtend 64 = -6#64 := by decide
  rw [hc1, hc2, bv64_snez_eq_boolToBv64, bv64_add_neg_bne_zero, bv64_and_mask6_eq]
  have hext : (cfg.zeroExtend 64).extractLsb' 0 8 = cfg := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.zeroExtend, hi, show i < 64 by omega]
  rw [hext]
  rfl

/-- **Theorem 4 (`rustc_encode_pmp_cfg_valid`):**
    For ALL `r w x napot lock : Bool` and ALL caller register banks, executing the real
    `rustc`-compiled `rv64_encode_pmp_cfg` machine words (10 insns, including branchless
    `neg + andi 24` for `PMP_A_NAPOT`) returns cleanly with `a0 = (encodePmpCfgSpec r w x napot lock).zeroExtend 64`. -/
theorem rustc_encode_pmp_cfg_valid (regs : BitVec 5 → BitVec 64) (r w x napot lock : Bool)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = boolToBv64 r) (hA1 : regs 11#5 = boolToBv64 w)
    (hA2 : regs 12#5 = boolToBv64 x) (hA3 : regs 13#5 = boolToBv64 napot)
    (hA4 : regs 14#5 = boolToBv64 lock) :
    let st' := execRv64Func 16 (mkRv64CallState rv64_encode_pmp_cfg_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = (encodePmpCfgSpec r w x napot lock).zeroExtend 64 := by
  dsimp only [mkRv64CallState]
  rw [regs_eq_withAbiRegs regs, hRa, hA0, hA1, hA2, hA3, hA4]
  rv_step stepStage3_bare_slli 0x00159593#32 11#5 11#5 1#6
  rv_step stepStage3_bare_or 0x00B56533#32 10#5 10#5 11#5
  rv_step stepStage3_bare_slli 0x00261613#32 12#5 12#5 2#6
  rv_step stepStage3_bare_sub 0x40D005B3#32 11#5 0#5 13#5
  rv_step stepStage3_bare_andi 0x0185F593#32 11#5 11#5 0x018#12
  rv_step stepStage3_bare_slli 0x00771713#32 14#5 14#5 7#6
  rv_step stepStage3_bare_or 0x00C56533#32 10#5 10#5 12#5
  rv_step stepStage3_bare_or 0x00E5E5B3#32 11#5 11#5 14#5
  rv_step stepStage3_bare_or 0x00B56533#32 10#5 10#5 11#5
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [readReg3_10_bare]
  cases r <;> cases w <;> cases x <;> cases napot <;> cases lock <;> decide

/-- **Theorem 5 (`rustc_stage1_pmpcfg0_is_wx_locked_valid`):**
    For ALL `pmpcfg0 : BitVec 64` (all $2^{64}$ CSR words!) and ALL caller register banks,
    executing the real `rustc`-compiled 25-instruction branchless `rv64_stage1_pmpcfg0_is_wx_locked`
    returns cleanly with `a0 = 1#64` iff `stage1Pmpcfg0IsWxLockedSpec pmpcfg0 = true`
    (all 4 regions W^X, PMP0/PMP1 M-mode-only, PMP2/PMP3 hardware-locked `L=1`),
    while preserving data memory and all registers outside `{a0..a4}`. -/
theorem rustc_stage1_pmpcfg0_is_wx_locked_valid_frame (regs : BitVec 5 → BitVec 64) (p : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = p) :
    let init := mkRv64CallState rv64_stage1_pmpcfg0_is_wx_locked_words regs
    let st' := execRv64Func 32 init
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RET_ADDR p (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem rv64_stage1_pmpcfg0_is_wx_locked_words [] [] }
      let st' := execRv64Func 32 initW
      st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) ∧
      st'.mem = initStage3Mem rv64_stage1_pmpcfg0_is_wx_locked_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RET_ADDR p (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 32 { pc := MROM_BASE, regs := regs, mem := initStage3Mem rv64_stage1_pmpcfg0_is_wx_locked_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  -- +00..+10: mask/offset setup
  rv_step stepStage3_bare_lui 0x000605B7#32 11#5 0x00060#20
  have hk_60 : (0x00060#20 ++ 0#12).signExtend 64 = 0x60000#64 := by decide
  rw [hk_60]
  rv_step stepStage3_bare_andi 0x00657613#32 12#5 10#5 0x006#12
  have hk_6 : (0x006#12).signExtend 64 = 6#64 := by decide
  rw [hk_6]
  rv_step stepStage3_bare_andi 0x60057693#32 13#5 10#5 0x600#12
  have hk_600 : (0x600#12).signExtend 64 = 0x600#64 := by decide
  rw [hk_600]
  rv_step stepStage3_bare_addi 0xFFA60613#32 12#5 12#5 0xFFA#12
  have hk_m6 : (0xFFA#12).signExtend 64 = -6#64 := by decide
  rw [hk_m6]
  rv_step stepStage3_bare_addi 0xA0068693#32 13#5 13#5 0xA00#12
  have hk_m600 : (0xA00#12).signExtend 64 = -0x600#64 := by decide
  rw [hk_m600]
  -- +14..+24: W^X checks for cfg0, cfg1 and cfg2 pre-xor
  rv_step stepStage3_bare_sltu 0x00C03633#32 12#5 0#5 12#5
  rw [bv64_snez_eq_boolToBv64, bv64_add_neg_bne_zero, bv64_and_mask6_eq]
  rv_step stepStage3_bare_sltu 0x00D036B3#32 13#5 0#5 13#5
  rw [bv64_snez_eq_boolToBv64, bv64_add_neg_bne_zero, bv64_and_mask600_eq]
  rv_step stepStage3_bare_and 0x00B57733#32 14#5 10#5 11#5
  rv_step stepStage3_bare_and 0x00D67633#32 12#5 12#5 13#5
  rw [boolToBv64_and]
  rv_step stepStage3_bare_xor 0x00B745B3#32 11#5 14#5 11#5
  -- +28..+40: W^X checks for cfg2, cfg3 and M-only check for cfg0/cfg1
  rv_step stepStage3_bare_lui 0x060006B7#32 13#5 0x06000#20
  have hk_6000 : (0x06000#20 ++ 0#12).signExtend 64 = 0x6000000#64 := by decide
  rw [hk_6000]
  rv_step stepStage3_bare_sltu 0x00B035B3#32 11#5 0#5 11#5
  rw [bv64_snez_eq_boolToBv64, bv64_xor_bne_zero, bv64_and_mask60000_eq]
  rv_step stepStage3_bare_and 0x00D57733#32 14#5 10#5 13#5
  rv_step stepStage3_bare_xor 0x00D746B3#32 13#5 14#5 13#5
  rv_step stepStage3_bare_andi 0x70757713#32 14#5 10#5 0x707#12
  have hk_707 : (0x707#12).signExtend 64 = 0x707#64 := by decide
  rw [hk_707]
  rv_step stepStage3_bare_sltu 0x00D036B3#32 13#5 0#5 13#5
  rw [bv64_snez_eq_boolToBv64, bv64_xor_bne_zero, bv64_and_mask6000000_eq]
  rv_step stepStage3_bare_sltiu 0x00173713#32 14#5 14#5 1#12
  have hk_1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [hk_1, bv64_seqz_eq_boolToBv64, bv64_and_mask707_zero_eq]
  -- +44..+60: combine all predicates + L=1 lock bits 23 & 31, then return
  rv_step stepStage3_bare_and 0x00C5F5B3#32 11#5 11#5 12#5
  rw [boolToBv64_and]
  rv_step stepStage3_bare_and 0x00D776B3#32 13#5 14#5 13#5
  rw [boolToBv64_and]
  rv_step stepStage3_bare_srli 0x01F55613#32 12#5 10#5 31#6
  rv_step stepStage3_bare_srli 0x01755513#32 10#5 10#5 23#6
  rv_step stepStage3_bare_and 0x00B6F5B3#32 11#5 13#5 11#5
  rw [boolToBv64_and]
  rv_step stepStage3_bare_and 0x00C57533#32 10#5 10#5 12#5
  rv_step stepStage3_bare_and 0x00B57533#32 10#5 10#5 11#5
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  have hs23 : (23#6).toNat = 23 := by decide
  have hs31 : (31#6).toNat = 31 := by decide
  rw [hs23, hs31, bv64_srli_and_boolToBv64]
  congr 1
  unfold stage1Pmpcfg0IsWxLockedSpec
  dsimp only
  have h23 : p.getLsbD 23 = ((p.extractLsb' 16 8 &&& PMP_L) != 0#8) := by
    rw [PMP_L, bv8_and_80_bne_iff, BitVec.getLsbD_extractLsb']; rfl
  have h31 : p.getLsbD 31 = ((p.extractLsb' 24 8 &&& PMP_L) != 0#8) := by
    rw [PMP_L, bv8_and_80_bne_iff, BitVec.getLsbD_extractLsb']; rfl
  rw [h23, h31]
  have hwx : (PMP_W ||| PMP_X) = 6#8 := by decide
  have hrwx : (PMP_R ||| PMP_W ||| PMP_X) = 7#8 := by decide
  rw [hwx, hrwx]
  generalize ((p.extractLsb' 0 8 &&& 6#8) != 6#8) = b0
  generalize ((p.extractLsb' 8 8 &&& 6#8) != 6#8) = b1
  generalize ((p.extractLsb' 16 8 &&& 6#8) != 6#8) = b2
  generalize ((p.extractLsb' 24 8 &&& 6#8) != 6#8) = b3
  generalize ((p.extractLsb' 0 8 &&& 7#8) == 0#8) = m0
  generalize ((p.extractLsb' 8 8 &&& 7#8) == 0#8) = m1
  generalize ((p.extractLsb' 16 8 &&& PMP_L) != 0#8) = l2
  generalize ((p.extractLsb' 24 8 &&& PMP_L) != 0#8) = l3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  cases m0 <;> cases m1 <;> cases l2 <;> cases l3 <;> rfl

theorem rustc_stage1_pmpcfg0_is_wx_locked_valid (regs : BitVec 5 → BitVec 64) (p : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = p) :
    let st' := execRv64Func 32 (mkRv64CallState rv64_stage1_pmpcfg0_is_wx_locked_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (stage1Pmpcfg0IsWxLockedSpec p) :=
  let h := rustc_stage1_pmpcfg0_is_wx_locked_valid_frame regs p hRa hA0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Theorem 6 (`rustc_cap_allows_valid`):**
    For ALL `caps req : BitVec 8` and ALL caller register banks, executing the real
    `rustc`-compiled `rv64_cap_allows` machine words (4 insns) returns cleanly with
    `a0 = 1#64` iff `(caps &&& req) == req`. -/
theorem rustc_cap_allows_valid (regs : BitVec 5 → BitVec 64) (caps req : BitVec 8)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = caps.zeroExtend 64)
    (hA1 : regs 11#5 = req.zeroExtend 64) :
    let st' := execRv64Func 8 (mkRv64CallState rv64_cap_allows_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 ((caps &&& req) == req) := by
  dsimp only [mkRv64CallState]
  rw [regs_eq_withAbiRegs regs, hRa, hA0, hA1]
  rv_step stepStage3_bare_and 0x00A5F533#32 10#5 11#5 10#5
  rv_step stepStage3_bare_xor 0x00B54533#32 10#5 10#5 11#5
  rv_step stepStage3_bare_sltiu 0x00153513#32 10#5 10#5 1#12
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [readReg3_10_bare]
  have hk1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [hk1, bv64_seqz_eq_boolToBv64, bv64_xor_beq_zero, bv64_and_zeroExtend8_eq]

/-- **Theorem 7 (`rustc_syscall_required_cap_valid`):**
    For ALL `sid : BitVec 64` (all $2^{64}$ syscall numbers!) and ALL caller register banks,
    executing the real `rustc`-compiled `rv64_syscall_required_cap` machine words (9 insns,
    exercising LLVM's packed lookup table + RV64W `srlw`!) returns cleanly with
    `a0 = (syscallRequiredCapSpec sid).zeroExtend 64`,
    while preserving data memory and all registers outside `{a0..a4}`. -/
theorem rustc_syscall_required_cap_valid_frame (regs : BitVec 5 → BitVec 64) (sid : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = sid) :
    let init := mkRv64CallState rv64_syscall_required_cap_words regs
    let st' := execRv64Func 16 init
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RET_ADDR sid (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem rv64_syscall_required_cap_words [] [] }
      let st' := execRv64Func 16 initW
      st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 ∧
      st'.mem = initStage3Mem rv64_syscall_required_cap_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RET_ADDR sid (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 16 { pc := MROM_BASE, regs := regs, mem := initStage3Mem rv64_syscall_required_cap_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  rv_step stepStage3_bare_lui 0x040205B7#32 11#5 0x04020#20
  rv_step stepStage3_bare_sltiu 0x00453613#32 12#5 10#5 4#12
  rv_step stepStage3_bare_slli 0x00351513#32 10#5 10#5 3#6
  rv_step stepStage3_bare_addi 0x1FF58593#32 11#5 11#5 0x1FF#12
  rv_step stepStage3_bare_srlw 0x00A5D53B#32 10#5 11#5 10#5
  rv_step stepStage3_bare_addi 0xFFF60613#32 12#5 12#5 0xFFF#12
  rv_step stepStage3_bare_or 0x00A66533#32 10#5 12#5 10#5
  rv_step stepStage3_bare_andi 0x0FF57513#32 10#5 10#5 0x0FF#12
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  by_cases hlt : sid.toNat < 4
  · have hcases : sid = 0#64 ∨ sid = 1#64 ∨ sid = 2#64 ∨ sid = 3#64 := by
      have : sid.toNat = 0 ∨ sid.toNat = 1 ∨ sid.toNat = 2 ∨ sid.toNat = 3 := by omega
      rcases this with h | h | h | h
      · left; exact BitVec.eq_of_toNat_eq h
      · right; left; exact BitVec.eq_of_toNat_eq h
      · right; right; left; exact BitVec.eq_of_toNat_eq h
      · right; right; right; exact BitVec.eq_of_toNat_eq h
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  · have hult : BitVec.ult sid ((4#12).signExtend 64) = false := by
      unfold BitVec.ult
      have h4 : ((4#12).signExtend 64).toNat = 4 := by decide
      rw [h4, decide_eq_false_iff_not]; omega
    have hne1 : (sid == SYS_UART_PUTC) = false :=
      beq_false_of_ne (fun h => by subst h; simp [SYS_UART_PUTC] at hlt)
    have hne2 : (sid == SYS_OTP_SEAL) = false :=
      beq_false_of_ne (fun h => by subst h; simp [SYS_OTP_SEAL] at hlt)
    have hne3 : (sid == SYS_IPC_SEND) = false :=
      beq_false_of_ne (fun h => by subst h; simp [SYS_IPC_SEND] at hlt)
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte, syscallRequiredCapSpec, hne1, hne2, hne3]
    have hm1 : (0#64 + (0xFFF#12).signExtend 64) = 0xFFFFFFFFFFFFFFFF#64 := by decide
    have hm2 : (0x0FF#12).signExtend 64 = 0xFF#64 := by decide
    have hm3 : (0xFF#8).zeroExtend 64 = 0xFF#64 := by decide
    rw [hm1, hm2, hm3]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have hall : (0xFFFFFFFFFFFFFFFF#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have : (0xFFFFFFFFFFFFFFFF#64).toNat = 2 ^ 64 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
    simp [hall]

theorem rustc_syscall_required_cap_valid (regs : BitVec 5 → BitVec 64) (sid : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = sid) :
    let st' := execRv64Func 16 (mkRv64CallState rv64_syscall_required_cap_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = (syscallRequiredCapSpec sid).zeroExtend 64 :=
  let h := rustc_syscall_required_cap_valid_frame regs sid hRa hA0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Frame-preserving version of `rustc_syscall_authorized_valid`. -/
theorem rustc_syscall_authorized_valid_frame (regs : BitVec 5 → BitVec 64)
    (caps : BitVec 8) (sid : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = caps.zeroExtend 64)
    (hA1 : regs 11#5 = sid) :
    let init := mkRv64CallState rv64_syscall_authorized_words regs
    let st' := execRv64Func 16 init
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RET_ADDR (caps.zeroExtend 64) sid (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem rv64_syscall_authorized_words [] [] }
      let st' := execRv64Func 16 initW
      st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) ∧
      st'.mem = initStage3Mem rv64_syscall_authorized_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RET_ADDR (caps.zeroExtend 64) sid (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0, ← hA1]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 16 { pc := MROM_BASE, regs := regs, mem := initStage3Mem rv64_syscall_authorized_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  rv_step stepStage3_bare_addi 0xFFF58593#32 11#5 11#5 0xFFF#12
  rv_step stepStage3_bare_lui 0x00FC0637#32 12#5 0x00FC0#20
  rv_step stepStage3_bare_slli 0x00359693#32 13#5 11#5 3#6
  rv_step stepStage3_bare_addi 0xDFE60613#32 12#5 12#5 0xDFE#12
  rv_step stepStage3_bare_srl 0x00D65633#32 12#5 12#5 13#5
  rv_step stepStage3_bare_andi 0x0FF67613#32 12#5 12#5 0x0FF#12
  rv_step stepStage3_bare_or 0x00C56533#32 10#5 10#5 12#5
  rv_step stepStage3_bare_addi 0xF0150513#32 10#5 10#5 0xF01#12
  rv_step stepStage3_bare_sltiu 0x0035B593#32 11#5 11#5 3#12
  rv_step stepStage3_bare_sltiu 0x00153513#32 10#5 10#5 1#12
  rv_step stepStage3_bare_and 0x00A5F533#32 10#5 11#5 10#5
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
  rw [readReg3_10_bare]
  by_cases h1 : sid = 1#64
  · subst h1
    have hlt : BitVec.ult (1#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
    have htbl : ((((0x00FC0#20 ++ 0#12).signExtend 64 + (0xDFE#12).signExtend 64) >>>
                  (((1#64 + (0xFFF#12).signExtend 64) <<< (3#6).toNat).extractLsb' 0 6).toNat) &&&
                 (0x0FF#12).signExtend 64) = 0xFE#64 := by decide
    have hm255 : (0xF01#12).signExtend 64 = -0xFF#64 := by decide
    have hm1 : (1#12).signExtend 64 = 1#64 := by decide
    rw [hlt, htbl, hm255, hm1]
    simp only [↓reduceIte, bv64_seqz_eq_boolToBv64, bv64_add_neg_beq_zero]
    have h1and : ∀ b : Bool, (1#64 &&& boolToBv64 b) = boolToBv64 b := fun b => by cases b <;> decide
    rw [h1and]
    have hspec : syscallAuthorizedSpec caps 1#64 = ((caps &&& 0x01#8) == 0x01#8) := by
      simp [syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, CAP_UART_PUTC]
    rw [hspec]
    congr 1
    apply bv64_or_not_bit_eq_ff caps 0 (by omega) 0xFE#64 0x01#8
    · intro i hi
      by_cases hi8 : i < 8
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [bv64_mask_getLsbD_small 0xFE#64 8 (by decide) i hi (by omega)]
        symm; rw [decide_eq_false_iff_not]; omega
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · by_cases h2 : sid = 2#64
    · subst h2
      have hlt : BitVec.ult (2#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
      have htbl : ((((0x00FC0#20 ++ 0#12).signExtend 64 + (0xDFE#12).signExtend 64) >>>
                    (((2#64 + (0xFFF#12).signExtend 64) <<< (3#6).toNat).extractLsb' 0 6).toNat) &&&
                   (0x0FF#12).signExtend 64) = 0xFD#64 := by decide
      have hm255 : (0xF01#12).signExtend 64 = -0xFF#64 := by decide
      have hm1 : (1#12).signExtend 64 = 1#64 := by decide
      rw [hlt, htbl, hm255, hm1]
      simp only [↓reduceIte, bv64_seqz_eq_boolToBv64, bv64_add_neg_beq_zero]
      have h1and : ∀ b : Bool, (1#64 &&& boolToBv64 b) = boolToBv64 b := fun b => by cases b <;> decide
      rw [h1and]
      have hspec : syscallAuthorizedSpec caps 2#64 = ((caps &&& 0x02#8) == 0x02#8) := by
        simp [syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, SYS_OTP_SEAL, CAP_OTP_SEAL]
      rw [hspec]
      congr 1
      apply bv64_or_not_bit_eq_ff caps 1 (by omega) 0xFD#64 0x02#8
      · intro i hi
        by_cases hi8 : i < 8
        · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [bv64_mask_getLsbD_small 0xFD#64 8 (by decide) i hi (by omega)]
          symm; rw [decide_eq_false_iff_not]; omega
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · by_cases h3 : sid = 3#64
      · subst h3
        have hlt : BitVec.ult (3#64 + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = true := by decide
        have htbl : ((((0x00FC0#20 ++ 0#12).signExtend 64 + (0xDFE#12).signExtend 64) >>>
                      (((3#64 + (0xFFF#12).signExtend 64) <<< (3#6).toNat).extractLsb' 0 6).toNat) &&&
                     (0x0FF#12).signExtend 64) = 0xFB#64 := by decide
        have hm255 : (0xF01#12).signExtend 64 = -0xFF#64 := by decide
        have hm1 : (1#12).signExtend 64 = 1#64 := by decide
        rw [hlt, htbl, hm255, hm1]
        simp only [↓reduceIte, bv64_seqz_eq_boolToBv64, bv64_add_neg_beq_zero]
        have h1and : ∀ b : Bool, (1#64 &&& boolToBv64 b) = boolToBv64 b := fun b => by cases b <;> decide
        rw [h1and]
        have hspec : syscallAuthorizedSpec caps 3#64 = ((caps &&& 0x04#8) == 0x04#8) := by
          simp [syscallAuthorizedSpec, syscallRequiredCapSpec, SYS_UART_PUTC, SYS_OTP_SEAL,
                SYS_IPC_SEND, CAP_IPC_SEND]
        rw [hspec]
        congr 1
        apply bv64_or_not_bit_eq_ff caps 2 (by omega) 0xFB#64 0x04#8
        · intro i hi
          by_cases hi8 : i < 8
          · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · rw [bv64_mask_getLsbD_small 0xFB#64 8 (by decide) i hi (by omega)]
            symm; rw [decide_eq_false_iff_not]; omega
        · intro i hi
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have hne1 : (sid == SYS_UART_PUTC) = false := beq_false_of_ne h1
        have hne2 : (sid == SYS_OTP_SEAL) = false := beq_false_of_ne h2
        have hne3 : (sid == SYS_IPC_SEND) = false := beq_false_of_ne h3
        have hult : BitVec.ult (sid + (0xFFF#12).signExtend 64) ((3#12).signExtend 64) = false := by
          unfold BitVec.ult
          have h3v : ((3#12).signExtend 64).toNat = 3 := by decide
          have hm1 : ((0xFFF#12).signExtend 64).toNat = 2 ^ 64 - 1 := by decide
          rw [h3v, BitVec.toNat_add, hm1, decide_eq_false_iff_not]
          have hlt64 : sid.toNat < 2 ^ 64 := sid.isLt
          have hn1 : sid.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
          have hn2 : sid.toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
          have hn3 : sid.toNat ≠ 3 := fun h => h3 (BitVec.eq_of_toNat_eq h)
          omega
        rw [hult]
        simp only [Bool.false_eq_true, ↓reduceIte, syscallAuthorizedSpec, syscallRequiredCapSpec,
                   hne1, hne2, hne3, beq_self_eq_true, boolToBv64]
        exact BitVec.zero_and

theorem rustc_syscall_authorized_valid (regs : BitVec 5 → BitVec 64)
    (caps : BitVec 8) (sid : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = caps.zeroExtend 64)
    (hA1 : regs 11#5 = sid) :
    let st' := execRv64Func 16 (mkRv64CallState rv64_syscall_authorized_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (syscallAuthorizedSpec caps sid) :=
  let h := rustc_syscall_authorized_valid_frame regs caps sid hRa hA0 hA1
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Frame-preserving version of `rustc_sv39_pte_is_valid_leaf_valid`: additionally proves exact
    memory invariance (`st'.mem = init.mem`) and register preservation for all registers outside
    `{a0..a4}` (covering `ra, sp, s0..s11`). -/
theorem rustc_sv39_pte_is_valid_leaf_valid_frame (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = pte) :
    let init := mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs
    let st' := execRv64Func 16 init
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte) ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      readReg3 st' r = readReg3 init r) := by
  dsimp only [mkRv64CallState]
  have hFr : ∀ a0 a1 a2 a3 a4 (r : BitVec 5),
      r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      (if r == 0#5 then 0#64 else withAbiRegs regs RET_ADDR a0 a1 a2 a3 a4 r) =
      (if r == 0#5 then 0#64 else regs r) :=
    fun a0 a1 a2 a3 a4 r h10 h11 h12 h13 h14 =>
      readReg3_withAbiRegs_preserved regs a0 a1 a2 a3 a4 hRa r ⟨h10, h11, h12, h13, h14⟩
  suffices hExec :
      let initW : Stage3State :=
        { pc := MROM_BASE,
          regs := withAbiRegs regs RET_ADDR pte (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5),
          mem := initStage3Mem rv64_sv39_pte_is_valid_leaf_words [] [] }
      let st' := execRv64Func 16 initW
      st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
      readReg3 st' 10#5 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte) ∧
      st'.mem = initStage3Mem rv64_sv39_pte_is_valid_leaf_words [] [] ∧
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        readReg3 st' r = (if r == 0#5 then 0#64 else regs r)) by
    have hEqR : regs = withAbiRegs regs RET_ADDR pte (regs 11#5) (regs 12#5) (regs 13#5) (regs 14#5) := by
      rw [← hRa, ← hA0]; exact regs_eq_withAbiRegs regs
    dsimp only at hExec ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEqR]; exact hExec.1
    · rw [hEqR]; exact hExec.2.1
    · rw [hEqR]; exact hExec.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.1
    · rw [hEqR]; exact hExec.2.2.2.2.1
    · intro r h10 h11 h12 h13 h14
      change readReg3 (execRv64Func 16 { pc := MROM_BASE, regs := regs, mem := initStage3Mem rv64_sv39_pte_is_valid_leaf_words [] [] }) r =
             (if r == 0#5 then 0#64 else regs r)
      conv => lhs; rw [hEqR]
      exact hExec.2.2.2.2.2 r h10 h11 h12 h13 h14
  dsimp only
  -- +00: andi a1, a0, 1
  rv_step stepStage3_bare_andi 0x00157593#32 11#5 10#5 1#12
  have hk1 : (1#12).signExtend 64 = 1#64 := by decide
  rw [hk1]
  -- +04: bne a1, zero, +12
  rv_step stepStage3_bare_bne 0x00059663#32 11#5 0#5 12#13
  have hv_eq : ((pte &&& 1#64) != 0#64) = pteValid pte := rfl
  rw [hv_eq]
  cases hV : pteValid pte
  · -- Path 1 (V = false): +08 (`li a0, 0`), +0c (`ret`)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    rv_step stepStage3_bare_addi 0x00000513#32 10#5 0#5 0#12
    rv_ret
    refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
    rw [readReg3_10_bare]
    decide
  · -- V = true: branch taken to +10
    simp only [↓reduceIte, Bool.true_and]
    have hpc10 : MROM_BASE + 4#64 + (12#13).signExtend 64 = 0x80000010#64 := by decide
    rw [hpc10]
    -- +10: andi a1, a0, 4
    rv_step stepStage3_bare_andi 0x00457593#32 11#5 10#5 4#12
    have hk4 : (4#12).signExtend 64 = 4#64 := by decide
    rw [hk4]
    -- +14: bne a1, zero, +16
    rv_step stepStage3_bare_bne 0x00059863#32 11#5 0#5 16#13
    have hw_eq : ((pte &&& 4#64) != 0#64) = pteW pte := rfl
    rw [hw_eq]
    cases hW : pteW pte
    · -- Path 2 (V = true, W = false): +18 (`andi a0, 10`), +1c (`snez`), +20 (`ret`)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rv_step stepStage3_bare_andi 0x00A57513#32 10#5 10#5 10#12
      rv_step stepStage3_bare_sltu 0x00A03533#32 10#5 0#5 10#5
      rv_ret
      refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
      rw [readReg3_10_bare]
      have hk10 : (10#12).signExtend 64 = 10#64 := by decide
      rw [hk10, bv64_snez_eq_boolToBv64, bv64_and_maskA_bne_zero]
      unfold pteIsLeaf pteReservedRW
      rw [hW, pteR_eq_getLsbD1, pteX_eq_getLsbD3]
      simp
    · -- Path 3 (V = true, W = true): +24 (`andi a0, 2`), +28 (`snez`), +2c (`ret`)
      simp only [↓reduceIte]
      have hpc24 : (0x80000010#64 + 4#64) + (16#13).signExtend 64 = 0x80000024#64 := by decide
      rw [hpc24]
      rv_step stepStage3_bare_andi 0x00257513#32 10#5 10#5 2#12
      rv_step stepStage3_bare_sltu 0x00A03533#32 10#5 0#5 10#5
      rv_ret
      refine ⟨rfl, rfl, rfl, ?_, rfl, hFr _ _ _ _ _⟩
      rw [readReg3_10_bare]
      have hk2 : (2#12).signExtend 64 = 2#64 := by decide
      rw [hk2, bv64_snez_eq_boolToBv64]
      have hr_eq : ((pte &&& 2#64) != 0#64) = pteR pte := rfl
      rw [hr_eq]
      unfold pteIsLeaf pteReservedRW
      rw [hW]
      cases pteR pte <;> cases pteX pte <;> rfl

/-- **Theorem 9 (`rustc_sv39_pte_is_valid_leaf_valid`):**
    For ALL `pte : BitVec 64` (all $2^{64}$ page-table entries!) and ALL caller register banks,
    executing the real `rustc`-compiled branching `rv64_sv39_pte_is_valid_leaf` machine words
    (12 insns, 2 conditional branches, 3 return paths) returns cleanly with `a0 = 1#64` iff
    `pteValid pte && !pteReservedRW pte && pteIsLeaf pte = true`. The page-table walk of
    `PhysProofISA.Sv39Mmu` is stricter: it also refuses an entry with one of the bits `[63:54]` set
    (`pteReserved`), which this routine does not look at. -/
theorem rustc_sv39_pte_is_valid_leaf_valid (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = pte) :
    let st' := execRv64Func 16 (mkRv64CallState rv64_sv39_pte_is_valid_leaf_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (pteValid pte && !pteReservedRW pte && pteIsLeaf pte) :=
  let h := rustc_sv39_pte_is_valid_leaf_valid_frame regs pte hRa hA0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **Theorem 10 (`rustc_sv39_pte_is_wx_safe_valid`):**
    For ALL `pte : BitVec 64` (all $2^{64}$ page-table entries!) and ALL caller register banks,
    executing the real `rustc`-compiled `rv64_sv39_pte_is_wx_safe` machine words (4 insns)
    returns cleanly with `a0 = 1#64` iff `pteWxSafe pte = true` (matching `PhysProofISA.Sv39Mmu.pteWxSafe`!). -/
theorem rustc_sv39_pte_is_wx_safe_valid (regs : BitVec 5 → BitVec 64) (pte : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) (hA0 : regs 10#5 = pte) :
    let st' := execRv64Func 8 (mkRv64CallState rv64_sv39_pte_is_wx_safe_words regs)
    st'.pc = RET_ADDR ∧
    st'.trapped = false ∧
    st'.halted = false ∧
    readReg3 st' 10#5 = boolToBv64 (pteWxSafe pte) := by
  dsimp only [mkRv64CallState]
  rw [regs_eq_withAbiRegs regs, hRa, hA0]
  rv_step stepStage3_bare_andi 0x00C57513#32 10#5 10#5 12#12
  rv_step stepStage3_bare_addi 0xFF450513#32 10#5 10#5 0xFF4#12
  rv_step stepStage3_bare_sltu 0x00A03533#32 10#5 0#5 10#5
  rv_ret
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [readReg3_10_bare]
  have hc1 : (12#12).signExtend 64 = 12#64 := by decide
  have hc2 : (0xFF4#12).signExtend 64 = -12#64 := by decide
  rw [hc1, hc2, bv64_snez_eq_boolToBv64, bv64_add_neg_bne_zero]
  have hm : ∀ i, i < 64 → (12#64).getLsbD i = decide (i = 2 ∨ i = 3) := by
    intro i hi
    by_cases hlt : i < 4
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · rw [bv64_mask_getLsbD_small 12#64 4 (by decide) i hi (by omega)]
      symm; rw [decide_eq_false_iff_not]; omega
  unfold pteWxSafe
  rw [pteW_eq_getLsbD2, pteX_eq_getLsbD3]
  simp only [bne, bv64_and_mask2_eq_iff pte 12#64 2 3 (by omega) (by omega) hm]

/-! ### Section 6: End-to-End Stage-1 Hardware Contract Composition Corollary -/

/-- **End-to-End Hardware Contract Composition (`rustc_stage1_contract_end_to_end`):**
    Executing the live `rustc`-compiled Stage-1 constructors and validators on bare-metal RV64GC
    (`Stage3Isa.stepStage3`) synthesizes the exact locked PMP hardware contract
    (`STAGE1_PMPCFG0`, `STAGE1_PMPADDR0..3`) and certifies it W^X + hardware-locked (`= 1#64`). -/
theorem rustc_stage1_contract_end_to_end (regs : BitVec 5 → BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) :
    let cfgOut := readReg3 (execRv64Func 8 (mkRv64CallState rv64_stage1_pmpcfg0_words regs)) 10#5
    let chkRegs : BitVec 5 → BitVec 64 := fun r => if r == 10#5 then cfgOut else regs r
    let a0Regs  : BitVec 5 → BitVec 64 := fun r => if r == 10#5 then MROM_BASE else regs r
    let a1Regs  : BitVec 5 → BitVec 64 := fun r => if r == 10#5 then VAULT_BASE else regs r
    let a2Regs  : BitVec 5 → BitVec 64 := fun r => if r == 10#5 then UCODE_BASE else regs r
    let a3Regs  : BitVec 5 → BitVec 64 := fun r => if r == 10#5 then UDATA_BASE else regs r
    cfgOut = STAGE1_PMPCFG0 ∧
    readReg3 (execRv64Func 32 (mkRv64CallState rv64_stage1_pmpcfg0_is_wx_locked_words chkRegs)) 10#5 = 1#64 ∧
    readReg3 (execRv64Func 12 (mkRv64CallState rv64_encode_pmp_napot_4k_words a0Regs)) 10#5 = STAGE1_PMPADDR0 ∧
    readReg3 (execRv64Func 12 (mkRv64CallState rv64_encode_pmp_napot_4k_words a1Regs)) 10#5 = STAGE1_PMPADDR1 ∧
    readReg3 (execRv64Func 12 (mkRv64CallState rv64_encode_pmp_napot_4k_words a2Regs)) 10#5 = STAGE1_PMPADDR2 ∧
    readReg3 (execRv64Func 12 (mkRv64CallState rv64_encode_pmp_napot_4k_words a3Regs)) 10#5 = STAGE1_PMPADDR3 := by
  dsimp only
  have hCfg := (rustc_stage1_pmpcfg0_valid regs hRa).2.2.2
  have hChk := (rustc_stage1_pmpcfg0_is_wx_locked_valid
    (fun r => if r == 10#5 then readReg3 (execRv64Func 8 (mkRv64CallState rv64_stage1_pmpcfg0_words regs)) 10#5 else regs r)
    STAGE1_PMPCFG0 (by simp [hRa]) (by simp [hCfg])).2.2.2
  have hA0 := (rustc_encode_pmp_napot_4k_valid
    (fun r => if r == 10#5 then MROM_BASE else regs r) MROM_BASE (by simp [hRa]) (by simp)).2.2.2
  have hA1 := (rustc_encode_pmp_napot_4k_valid
    (fun r => if r == 10#5 then VAULT_BASE else regs r) VAULT_BASE (by simp [hRa]) (by simp)).2.2.2
  have hA2 := (rustc_encode_pmp_napot_4k_valid
    (fun r => if r == 10#5 then UCODE_BASE else regs r) UCODE_BASE (by simp [hRa]) (by simp)).2.2.2
  have hA3 := (rustc_encode_pmp_napot_4k_valid
    (fun r => if r == 10#5 then UDATA_BASE else regs r) UDATA_BASE (by simp [hRa]) (by simp)).2.2.2
  refine ⟨hCfg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hChk]; decide
  · rw [hA0]; decide
  · rw [hA1]; decide
  · rw [hA2]; decide
  · rw [hA3]; decide

end PhysProofOS.RustcValidation
