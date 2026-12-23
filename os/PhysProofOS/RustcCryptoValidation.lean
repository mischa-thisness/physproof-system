import PhysProofISA.Rv64Isa
import PhysProofISA.Stage3Isa
import PhysProofISA.ExecView
import PhysProofISA.ItsCrypto

/-!
# PhysProofOS.RustcCryptoValidation — Real `rustc 1.100.0` RV64GC Crypto Translation Validation

Additive, zero-drift translation validation for the two information-theoretic cryptography
functions in `firmware/src/lib.rs` (unmodified; `os-aeneas/PhysProofOS/FirmwareRefinement.lean`
untouched), compiled live with `rustc 1.100.0 --target riscv64gc-unknown-none-elf`
(`RUSTFLAGS="-C target-feature=-c,-zca"`, `opt-level = 2`, `lto = false`, `panic = "abort"`,
`codegen-units = 1`):

1. **`rv64_vault_otp_seal_byte`** (2 insns, 8 bytes, 0 relocations, 0 branches, 0 memory ops):
   C-ABI wrapper packing `(sealed_byte, zeroized_key_slot)` into `u16` (`sealed` in bits `[7:0]`,
   `zeroized_key = 0` in bits `[15:8]`). Universally proved for ALL `(msg, key : BitVec 8)` and
   ALL caller register banks.
   *Caller-side security invariant:* Because the C-ABI passes `key_byte` by value in register `a1`
   (`x11`), `rv64_vault_otp_seal_byte` leaves `a1` unchanged; the M-mode caller (`SYS_OTP_SEAL` in
   `Microkernel.lean` / `Stage3Sv39Ipc.lean`) MUST scrub `a1` and zeroize the backing Vault slot
   after return.
2. **`rv64_wc_mac_block`** (48 insns, 192 bytes, 0 relocations, 0 branches, 0 `divu`/`remu`,
   0 memory ops):
   Direct wrapper over unmodified `lean_os_firmware::wc_mac_block` (single-block Wegman–Carter
   affine MAC over $\mathbb{F}_{2^{61}-1}$). LLVM lowers all four `u128 % (2^61 - 1)` reductions
   via branchless Granlund–Montgomery constant-divisor multiplication (`mulhu` by `9` and
   `2^63 + 5`), verified universally for ALL `(k1, k2, msg : BitVec 64)` — all $2^{192}$ inputs!

Verified strictly in the pure Lean 4 kernel: **0 `sorryAx`**, **0 `Lean.ofReduceBool` /
`bv_decide` / `native_decide`**, **0 custom axioms** (`⊆ [propext, Classical.choice, Quot.sound]`).
Kept separate from `PhysProofOS.RustcValidation` (10 core functions) with per-instruction
deduplicated decode lemmas and 4-block symbolic decomposition to stay comfortably within the
single-threaded in-browser `nanoda_lib 0.4.33` Wasm verification budget.
-/

namespace PhysProofOS.RustcCryptoValidation

open PhysProofISA.Rv64
open PhysProofISA.Stage3Isa
open PhysProofISA.ItsCrypto

/-! ### Section 1: Exact `rustc 1.100.0` RV64GC Crypto Machine Words (50 insns / 200 B) -/

/-- Canonical return address placed in `ra` (`x1`) when invoking a verified function at `0x8000_0000`. -/
def RET_ADDR : BitVec 64 := 0x80000F00#64

/-- Construct initial bare-metal M-mode `Stage3State` with `words` loaded at `0x8000_0000`
    and caller register bank `regs`. -/
def mkCryptoCallState (words : List (BitVec 32)) (regs : BitVec 5 → BitVec 64) : Stage3State :=
  { mem := initStage3Mem words [] [], pc := MROM_BASE, regs := regs }

/-- Execute a bare-metal RV64GC function via `stepStage3` until `pc = RET_ADDR` or `fuel` elapses. -/
def execCryptoFunc : Nat → Stage3State → Stage3State
  | 0, st => st
  | n + 1, st =>
    if st.pc == RET_ADDR then st
    else execCryptoFunc n (stepStage3 st)

/-- Live `rustc 1.100.0 --target riscv64gc-unknown-none-elf` machine code for
    `rv64_vault_otp_seal_byte` (2 insns, 8 bytes, 0 relocations, branchless). -/
def rv64_vault_otp_seal_byte_words : List (BitVec 32) := [
  0x00A5C533#32,  -- +00: xor a0, a1, a0
  0x00008067#32   -- +04: ret
]

/-- Live `rustc 1.100.0 --target riscv64gc-unknown-none-elf` machine code for
    `rv64_wc_mac_block` (48 insns, 192 bytes, 0 relocations, branchless RV64I+M). -/
def rv64_wc_mac_block_words : List (BitVec 32) := [
  0x00900693#32,  -- +00: addi a3, zero, 9
  0x02D53733#32,  -- +04: mulhu a4, a0, a3
  0x02D637B3#32,  -- +08: mulhu a5, a2, a3
  0x02D5B6B3#32,  -- +0c: mulhu a3, a1, a3
  0x40E50833#32,  -- +10: sub a6, a0, a4
  0x40F608B3#32,  -- +14: sub a7, a2, a5
  0x00185813#32,  -- +18: srli a6, a6, 1
  0x0018D893#32,  -- +1c: srli a7, a7, 1
  0x00E80733#32,  -- +20: add a4, a6, a4
  0x00F887B3#32,  -- +24: add a5, a7, a5
  0x03C75713#32,  -- +28: srli a4, a4, 60
  0x03C7D793#32,  -- +2c: srli a5, a5, 60
  0x00E50533#32,  -- +30: add a0, a0, a4
  0x03D71713#32,  -- +34: slli a4, a4, 61
  0x00F60633#32,  -- +38: add a2, a2, a5
  0x03D79793#32,  -- +3c: slli a5, a5, 61
  0x40E50533#32,  -- +40: sub a0, a0, a4
  0x40F60633#32,  -- +44: sub a2, a2, a5
  0x40D58733#32,  -- +48: sub a4, a1, a3
  0x02A607B3#32,  -- +4c: mul a5, a2, a0
  0x00175713#32,  -- +50: srli a4, a4, 1
  0x00D706B3#32,  -- +54: add a3, a4, a3
  0x02A63533#32,  -- +58: mulhu a0, a2, a0
  0x03C6D693#32,  -- +5c: srli a3, a3, 60
  0x03D69613#32,  -- +60: slli a2, a3, 61
  0x00D585B3#32,  -- +64: add a1, a1, a3
  0x40C585B3#32,  -- +68: sub a1, a1, a2
  0x00B785B3#32,  -- +6c: add a1, a5, a1
  0xFFF00613#32,  -- +70: addi a2, zero, -1
  0x00F5B6B3#32,  -- +74: sltu a3, a1, a5
  0x00365713#32,  -- +78: srli a4, a2, 3
  0x00D50533#32,  -- +7c: add a0, a0, a3
  0x03D5D693#32,  -- +80: srli a3, a1, 61
  0x00351793#32,  -- +84: slli a5, a0, 3
  0x00E5F5B3#32,  -- +88: and a1, a1, a4
  0x00F6E6B3#32,  -- +8c: or a3, a3, a5
  0x03A55513#32,  -- +90: srli a0, a0, 58
  0x00E6F6B3#32,  -- +94: and a3, a3, a4
  0x00A58533#32,  -- +98: add a0, a1, a0
  0x03F61613#32,  -- +9c: slli a2, a2, 63
  0x00D50533#32,  -- +a0: add a0, a0, a3
  0x00560613#32,  -- +a4: addi a2, a2, 5
  0x02C535B3#32,  -- +a8: mulhu a1, a0, a2
  0x03C5D593#32,  -- +ac: srli a1, a1, 60
  0x03D59613#32,  -- +b0: slli a2, a1, 61
  0x40C585B3#32,  -- +b4: sub a1, a1, a2
  0x00B50533#32,  -- +b8: add a0, a0, a1
  0x00008067#32   -- +bc: ret
]

private def wcMacBlk1 : List (BitVec 32) := [
  0x00900693#32, 0x02D53733#32, 0x02D637B3#32, 0x02D5B6B3#32,
  0x40E50833#32, 0x40F608B3#32, 0x00185813#32, 0x0018D893#32,
  0x00E80733#32, 0x00F887B3#32, 0x03C75713#32, 0x03C7D793#32,
  0x00E50533#32, 0x03D71713#32, 0x00F60633#32, 0x03D79793#32,
  0x40E50533#32, 0x40F60633#32
]

private def wcMacBlk2 : List (BitVec 32) := [
  0x40D58733#32, 0x02A607B3#32, 0x00175713#32, 0x00D706B3#32,
  0x02A63533#32, 0x03C6D693#32, 0x03D69613#32, 0x00D585B3#32,
  0x40C585B3#32, 0x00B785B3#32
]

private def wcMacBlk3 : List (BitVec 32) := [
  0xFFF00613#32, 0x00F5B6B3#32, 0x00365713#32, 0x00D50533#32,
  0x03D5D693#32, 0x00351793#32, 0x00E5F5B3#32, 0x00F6E6B3#32,
  0x03A55513#32, 0x00E6F6B3#32, 0x00A58533#32
]

private def wcMacBlk4 : List (BitVec 32) := [
  0x03F61613#32, 0x00D50533#32, 0x00560613#32, 0x02C535B3#32,
  0x03C5D593#32, 0x03D59613#32, 0x40C585B3#32, 0x00B50533#32
]

/-- 47-instruction branchless ALU body of `rv64_wc_mac_block` (without trailing `ret`). -/
def rv64_wc_mac_block_body : List (BitVec 32) :=
  wcMacBlk1 ++ wcMacBlk2 ++ wcMacBlk3 ++ wcMacBlk4

private theorem rv64_wc_mac_block_words_eq :
    rv64_wc_mac_block_words = rv64_wc_mac_block_body ++ [0x00008067#32] := rfl

private theorem rv64_vault_otp_seal_byte_words_eq :
    rv64_vault_otp_seal_byte_words = [0x00A5C533#32] ++ [0x00008067#32] := rfl

/-! ### Section 2: Lightweight Self-Contained ROM Loading & Straight-Line ALU Stepper -/

private def romLoadedAt (mem : BitVec 64 → BitVec 8) (base : BitVec 64) (words : List (BitVec 32)) : Prop :=
  ∀ (i : Nat) (w : BitVec 32), words[i]? = some w →
    readU32 mem (base + BitVec.ofNat 64 (4 * i)) = w

private theorem byte_pack32 (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp_all
  · split
    · have : k - 8 < 8 := by omega
      simp_all [show 8 + (k - 8) = k by omega]
    · split
      · have : k - 8 - 8 < 8 := by omega
        simp_all [show 16 + (k - 8 - 8) = k by omega]
      · have : k - 8 - 8 - 8 < 8 := by omega
        simp_all [show 24 + (k - 8 - 8 - 8) = k by omega]

private theorem romLoadedAt_initStage3Mem (mRom : List (BitVec 32)) (hlen : 4 * mRom.length ≤ 0x1000) :
    romLoadedAt (initStage3Mem mRom [] []) MROM_BASE mRom := by
  intro i w hw
  have hi_lt : i < mRom.length := by
    cases h : mRom[i]? with
    | none => rw [h] at hw; cases hw
    | some _ =>
      exact Nat.lt_of_not_le fun hge => by
        rw [List.getElem?_eq_none hge] at h; cases h
  have hbyte : ∀ k : Nat, k < 4 →
      initStage3Mem mRom [] []
        (MROM_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k) =
      w.extractLsb' (k * 8) 8 := by
    intro k hk
    let addr : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k
    have haddr_toNat : addr.toNat = 0x80000000 + 4 * i + k := by
      show (MROM_BASE + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 k).toNat = _
      simp only [MROM_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hnotlt : ¬ (addr < MROM_BASE) := by
      simp only [BitVec.lt_def, MROM_BASE, BitVec.toNat_ofNat]
      omega
    have hdelta : (addr - MROM_BASE).toNat = 4 * i + k := by
      rw [BitVec.toNat_sub, haddr_toNat]
      simp only [MROM_BASE, BitVec.toNat_ofNat]
      have h1 : 2 ^ 64 - 0x80000000 % 2 ^ 64 + (0x80000000 + 4 * i + k) =
                (4 * i + k) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (4 * i + k) / 4 = i := by omega
    have hmod : (4 * i + k) % 4 = k := by omega
    show initStage3Mem mRom [] [] addr = w.extractLsb' (k * 8) 8
    unfold initStage3Mem loadWordListByte
    simp only [hnotlt, ↓reduceIte, hdelta, hdiv, hmod, hw]
  unfold readU32
  have hb0 := hbyte 0 (by omega)
  have hb1 := hbyte 1 (by omega)
  have hb2 := hbyte 2 (by omega)
  have hb3 := hbyte 3 (by omega)
  simp only [BitVec.add_zero] at hb0
  rw [hb0, hb1, hb2, hb3]
  exact byte_pack32 w

private def regGet (regs : BitVec 5 → BitVec 64) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else regs r

private def regSet (regs : BitVec 5 → BitVec 64) (rd : BitVec 5) (v : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  if rd == 0#5 then regs else fun k => if k == rd then v else regs k

private def stepAlu (w : BitVec 32) (regs : BitVec 5 → BitVec 64) : Option (BitVec 5 → BitVec 64) :=
  match decodeStage3 w with
  | .mul rd rs1 rs2 => some (regSet regs rd (regGet regs rs1 * regGet regs rs2))
  | .mulhu rd rs1 rs2 => some (regSet regs rd (BitVec.ofNat 64 (((regGet regs rs1).toNat * (regGet regs rs2).toNat) >>> 64)))
  | .base (.addi rd rs1 imm12) => some (regSet regs rd (regGet regs rs1 + imm12.signExtend 64))
  | .base (.slli rd rs1 shamt) => some (regSet regs rd (regGet regs rs1 <<< shamt.toNat))
  | .base (.srli rd rs1 shamt) => some (regSet regs rd (regGet regs rs1 >>> shamt.toNat))
  | .base (.add rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 + regGet regs rs2))
  | .base (.sub rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 - regGet regs rs2))
  | .base (.sltu rd rs1 rs2) => some (regSet regs rd (if BitVec.ult (regGet regs rs1) (regGet regs rs2) then 1#64 else 0#64))
  | .base (.xor rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 ^^^ regGet regs rs2))
  | .base (.or rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 ||| regGet regs rs2))
  | .base (.and rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 &&& regGet regs rs2))
  | _ => none

private def runAlu : List (BitVec 32) → (BitVec 5 → BitVec 64) → Option (BitVec 5 → BitVec 64)
  | [], regs => some regs
  | w :: ws, regs => match stepAlu w regs with | none => none | some regs' => runAlu ws regs'

private structure Reg8 where
  a0 : BitVec 64
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64
  a5 : BitVec 64
  a6 : BitVec 64
  a7 : BitVec 64

private def Reg8.get (r : Reg8) (idx : BitVec 5) : BitVec 64 :=
  if idx == 10#5 then r.a0
  else if idx == 11#5 then r.a1
  else if idx == 12#5 then r.a2
  else if idx == 13#5 then r.a3
  else if idx == 14#5 then r.a4
  else if idx == 15#5 then r.a5
  else if idx == 16#5 then r.a6
  else if idx == 17#5 then r.a7
  else 0#64

private def Reg8.set (r : Reg8) (idx : BitVec 5) (v : BitVec 64) : Reg8 :=
  if idx == 10#5 then { r with a0 := v }
  else if idx == 11#5 then { r with a1 := v }
  else if idx == 12#5 then { r with a2 := v }
  else if idx == 13#5 then { r with a3 := v }
  else if idx == 14#5 then { r with a4 := v }
  else if idx == 15#5 then { r with a5 := v }
  else if idx == 16#5 then { r with a6 := v }
  else if idx == 17#5 then { r with a7 := v }
  else r

private def isAreg (r : BitVec 5) : Bool :=
  r == 10#5 || r == 11#5 || r == 12#5 || r == 13#5 || r == 14#5 || r == 15#5 || r == 16#5 || r == 17#5

private def isAregOrZero (r : BitVec 5) : Bool := r == 0#5 || isAreg r

private def stepDec (ins : Stage3Instr) (r : Reg8) : Option Reg8 :=
  match ins with
  | .mul rd rs1 rs2 => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (r.get rs1 * r.get rs2)) else none
  | .mulhu rd rs1 rs2 => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (BitVec.ofNat 64 (((r.get rs1).toNat * (r.get rs2).toNat) >>> 64))) else none
  | .base (.addi rd rs1 imm12) => if isAreg rd && isAregOrZero rs1 then some (r.set rd (r.get rs1 + imm12.signExtend 64)) else none
  | .base (.slli rd rs1 shamt) => if isAreg rd && isAregOrZero rs1 then some (r.set rd (r.get rs1 <<< shamt.toNat)) else none
  | .base (.srli rd rs1 shamt) => if isAreg rd && isAregOrZero rs1 then some (r.set rd (r.get rs1 >>> shamt.toNat)) else none
  | .base (.add rd rs1 rs2) => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (r.get rs1 + r.get rs2)) else none
  | .base (.sub rd rs1 rs2) => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (r.get rs1 - r.get rs2)) else none
  | .base (.sltu rd rs1 rs2) => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (if BitVec.ult (r.get rs1) (r.get rs2) then 1#64 else 0#64)) else none
  | .base (.xor rd rs1 rs2) => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (r.get rs1 ^^^ r.get rs2)) else none
  | .base (.or rd rs1 rs2) => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (r.get rs1 ||| r.get rs2)) else none
  | .base (.and rd rs1 rs2) => if isAreg rd && isAregOrZero rs1 && isAregOrZero rs2 then some (r.set rd (r.get rs1 &&& r.get rs2)) else none
  | _ => none

private def stepReg8 (w : BitVec 32) (r : Reg8) : Option Reg8 :=
  stepDec (decodeStage3 w) r

private def runReg8 : List (BitVec 32) → Reg8 → Option Reg8
  | [], r => some r
  | w :: ws, r => match stepReg8 w r with | none => none | some r' => runReg8 ws r'

private theorem stepReg8_of_decode {w : BitVec 32} {ins : Stage3Instr} {r r' : Reg8}
    (hd : decodeStage3 w = ins) (hs : stepDec ins r = some r') :
    stepReg8 w r = some r' := by
  unfold stepReg8; rw [hd]; exact hs

private theorem runReg8_cons {w : BitVec 32} {ws : List (BitVec 32)} {r0 r1 r2 : Reg8}
    (h1 : stepReg8 w r0 = some r1) (h2 : runReg8 ws r1 = some r2) :
    runReg8 (w :: ws) r0 = some r2 := by
  simp only [runReg8, h1]; exact h2

private theorem runReg8_append {xs ys : List (BitVec 32)} {r0 r1 r2 : Reg8}
    (hx : runReg8 xs r0 = some r1) (hy : runReg8 ys r1 = some r2) :
    runReg8 (xs ++ ys) r0 = some r2 := by
  induction xs generalizing r0 with
  | nil =>
    simp only [runReg8, Option.some.injEq] at hx
    subst hx; exact hy
  | cons w ws ih =>
    simp only [runReg8] at hx
    cases hs : stepReg8 w r0 with
    | none => rw [hs] at hx; cases hx
    | some rm =>
      rw [hs] at hx
      simp only [List.cons_append, runReg8, hs]
      exact ih hx

private def Reg8Agrees (r : Reg8) (regs : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, isAreg k = true → r.get k = regGet regs k

private theorem reg8_get_eq {r : Reg8} {regs : BitVec 5 → BitVec 64} (h : Reg8Agrees r regs)
    (k : BitVec 5) (hk : isAregOrZero k = true) : r.get k = regGet regs k := by
  unfold isAregOrZero at hk
  simp only [Bool.or_eq_true] at hk
  rcases hk with h0 | ha
  · have hkz : k = 0#5 := beq_iff_eq.mp h0
    subst hkz; rfl
  · exact h k ha

private theorem reg8_set_agrees {r : Reg8} {regs : BitVec 5 → BitVec 64} (h : Reg8Agrees r regs)
    (rd : BitVec 5) (hrd : isAreg rd = true) (v : BitVec 64) :
    Reg8Agrees (r.set rd v) (regSet regs rd v) := by
  intro k hk
  have hrd0 : (rd == 0#5) = false := by
    unfold isAreg at hrd
    simp only [Bool.or_eq_true, beq_iff_eq] at hrd
    rcases hrd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  have hk0 : (k == 0#5) = false := by
    unfold isAreg at hk
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
  have hgetSet : (r.set rd v).get k = if k == rd then v else r.get k := by
    unfold isAreg at hrd hk
    simp only [Bool.or_eq_true, beq_iff_eq] at hrd hk
    rcases hrd with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
    rfl
  rw [hgetSet]
  unfold regGet regSet
  simp only [hrd0, hk0, Bool.false_eq_true, ↓reduceIte]
  by_cases hkr : (k == rd) = true
  · simp [hkr]
  · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
    have hprev := h k hk
    unfold regGet at hprev
    simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hprev
    exact hprev

private theorem stepReg8_refines (w : BitVec 32) (r r' : Reg8) (regs : BitVec 5 → BitVec 64)
    (hAg : Reg8Agrees r regs) (hStep : stepReg8 w r = some r') :
    ∃ regs', stepAlu w regs = some regs' ∧ Reg8Agrees r' regs' ∧
      ∀ k, isAreg k = false → regGet regs' k = regGet regs k := by
  have hframe : ∀ rd v, isAreg rd = true → ∀ k, isAreg k = false →
      regGet (regSet regs rd v) k = regGet regs k := by
    intro rd v hrd k hk
    unfold regGet regSet
    by_cases hk0 : (k == 0#5) = true
    · simp [hk0]
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrd0 : (rd == 0#5) = true
      · simp [hrd0]
      · simp only [hrd0, Bool.false_eq_true, ↓reduceIte]
        have hne : (k == rd) = false := by
          cases hkr : (k == rd)
          · rfl
          · have heq := beq_iff_eq.mp hkr; subst heq; rw [hrd] at hk; cases hk
        simp [hne]
  unfold stepReg8 stepDec at hStep
  unfold stepAlu
  cases hdec : decodeStage3 w with
  | mul rd rs1 rs2 =>
    simp only [hdec] at hStep ⊢
    by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
      simp only [Bool.and_eq_true] at hc
      rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
      exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
    · simp [hc] at hStep
  | mulhu rd rs1 rs2 =>
    simp only [hdec] at hStep ⊢
    by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep
      simp only [Bool.and_eq_true] at hc
      rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
      exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
    · simp [hc] at hStep
  | base b =>
    simp only [hdec] at hStep ⊢
    cases b with
    | addi rd rs1 imm12 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1 _, hframe rd _ hc.1⟩
      · simp [hc] at hStep
    | slli rd rs1 shamt =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1 _, hframe rd _ hc.1⟩
      · simp [hc] at hStep
    | srli rd rs1 shamt =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1 _, hframe rd _ hc.1⟩
      · simp [hc] at hStep
    | add rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | sub rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | sltu rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | xor rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | or rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | and rd rs1 rs2 =>
      dsimp only at hStep ⊢
      by_cases hc : (isAreg rd && isAregOrZero rs1 && isAregOrZero rs2) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hStep; subst hStep; simp only [Bool.and_eq_true] at hc
        rw [← reg8_get_eq hAg rs1 hc.1.2, ← reg8_get_eq hAg rs2 hc.2]
        exact ⟨_, rfl, reg8_set_agrees hAg rd hc.1.1 _, hframe rd _ hc.1.1⟩
      · simp [hc] at hStep
    | _ => simp at hStep
  | _ => simp only [hdec] at hStep; cases hStep

private theorem runReg8_refines (ws : List (BitVec 32)) :
    ∀ r r' regs, Reg8Agrees r regs → runReg8 ws r = some r' →
      ∃ regs', runAlu ws regs = some regs' ∧ Reg8Agrees r' regs' ∧
        ∀ k, isAreg k = false → regGet regs' k = regGet regs k := by
  induction ws with
  | nil =>
    intro r r' regs hAg hRun
    unfold runReg8 at hRun; cases hRun
    exact ⟨regs, rfl, hAg, fun _ _ => rfl⟩
  | cons w rest ih =>
    intro r r' regs hAg hRun
    unfold runReg8 at hRun
    cases hs : stepReg8 w r with
    | none => rw [hs] at hRun; cases hRun
    | some r1 =>
      rw [hs] at hRun
      rcases stepReg8_refines w r r1 regs hAg hs with ⟨regs1, ha1, hAg1, hFr1⟩
      rcases ih r1 r' regs1 hAg1 hRun with ⟨regs2, ha2, hAg2, hFr2⟩
      refine ⟨regs2, ?_, hAg2, fun k hk => (hFr2 k hk).trans (hFr1 k hk)⟩
      unfold runAlu; rw [ha1]; exact ha2

private theorem writeReg3_eq_regSet (st : Stage3State) (rd : BitVec 5) (v : BitVec 64) :
    { writeReg3 st rd v with pc := st.pc + 4#64 } =
      { st with regs := regSet st.regs rd v, pc := st.pc + 4#64 } := by
  unfold writeReg3 regSet
  by_cases h : rd == 0#5 <;> simp [h]

private def AluWordOk (st stf : Stage3State) (w : BitVec 32) (ins : Stage3Instr) (o : Option (BitVec 5 → BitVec 64)) : Prop :=
  ∀ regs', o = some regs' → s3ExecBody st stf w ins = { stf with pc := stf.pc + 4#64, regs := regs' }

private theorem aluWordOk_some {st stf : Stage3State} {w : BitVec 32} {ins : Stage3Instr} (rd : BitVec 5) (v : BitVec 64)
    (k : s3ExecBody st stf w ins = { writeReg3 stf rd v with pc := stf.pc + 4#64 }) :
    AluWordOk st stf w ins (some (regSet stf.regs rd v)) := by
  intro r h
  cases h
  exact k.trans (writeReg3_eq_regSet stf rd v)

private theorem aluWordOk_none {st stf : Stage3State} {w : BitVec 32} {ins : Stage3Instr} : AluWordOk st stf w ins none :=
  fun _ h => nomatch h

private def aluInsn (regs : BitVec 5 → BitVec 64) : Stage3Instr → Option (BitVec 5 → BitVec 64)
  | .mul rd rs1 rs2 => some (regSet regs rd (regGet regs rs1 * regGet regs rs2))
  | .mulhu rd rs1 rs2 => some (regSet regs rd (BitVec.ofNat 64 (((regGet regs rs1).toNat * (regGet regs rs2).toNat) >>> 64)))
  | .base (.addi rd rs1 imm12) => some (regSet regs rd (regGet regs rs1 + imm12.signExtend 64))
  | .base (.slli rd rs1 shamt) => some (regSet regs rd (regGet regs rs1 <<< shamt.toNat))
  | .base (.srli rd rs1 shamt) => some (regSet regs rd (regGet regs rs1 >>> shamt.toNat))
  | .base (.add rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 + regGet regs rs2))
  | .base (.sub rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 - regGet regs rs2))
  | .base (.sltu rd rs1 rs2) => some (regSet regs rd (if BitVec.ult (regGet regs rs1) (regGet regs rs2) then 1#64 else 0#64))
  | .base (.xor rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 ^^^ regGet regs rs2))
  | .base (.or rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 ||| regGet regs rs2))
  | .base (.and rd rs1 rs2) => some (regSet regs rd (regGet regs rs1 &&& regGet regs rs2))
  | _ => none

private theorem aluInsn_ok (st stf : Stage3State) (hPc : st.pc = stf.pc) (w : BitVec 32) (ins : Stage3Instr) :
    AluWordOk st stf w ins (aluInsn stf.regs ins) := by
  have hP : ∀ x : Stage3State, { x with pc := st.pc + 4#64 } = { x with pc := stf.pc + 4#64 } := fun x => by rw [hPc]
  cases ins with
  | base b => cases b <;> first | exact aluWordOk_none | exact aluWordOk_some _ _ (hP _)
  | _ => first | exact aluWordOk_none | exact aluWordOk_some _ _ (hP _)

private theorem stepStage3_of_stepAlu (st : Stage3State) (w : BitVec 32) (regs' : BitVec 5 → BitVec 64)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : st.pmpcfg0 = 0#64) (hW : readU32 st.mem st.pc = w) (hA : stepAlu w st.regs = some regs') :
    stepStage3 st = { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := regs' } := by
  have hcond : (st.halted || st.trapped) = false := by simp [hH, hT]
  have hbump : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; simp [hPriv]
  have hpmp : ∀ a, pmpAllow8 { st with mcycle := st.mcycle + 1 } PRIV_M a PMP_X = true := fun a => by
    unfold pmpAllow8 pmpAllow8Raw; simp [hPmp, pmpEntryMatch, PRIV_M]
  have hpmp4 : pmpAllow8Range { st with mcycle := st.mcycle + 1 } PRIV_M st.pc 4 PMP_X = true := by
    unfold pmpAllow8Range; simp [hpmp]
  have htrans : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc := by
    cases st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
      simp only at hPriv hPmp hpmp4
      subst hPriv hPmp
      change (if pmpAllow8Range _ PRIV_M pc 4 PMP_X then TransResult.ok pc else TransResult.accessFault) = _
      rw [hpmp4]; rfl
  have hdram : inDramRange st.pc 4 = true := by
    have hb : ∀ k < 4, inDram (st.pc + BitVec.ofNat 64 k) = true := fun k hk => by
      unfold inDram DRAM_BASE RESET_PC DRAM_SIZE
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def,
                 BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold inDramRange
    have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
    simp only [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), Bool.and_self]
  exact (stepStage3_eq_execBody st _ _ w hcond hbump htrans hdram hW).trans
    (aluInsn_ok st { st with mcycle := st.mcycle + 1 } rfl w (decodeStage3 w) regs' hA)

private theorem dec_ret : decodeStage3 0x00008067#32 = .base (.jalr 0#5 1#5 0#12) := rfl

private theorem stepStage3_ret (st : Stage3State)
    (hPriv : st.privMode = PRIV_M) (hH : st.halted = false) (hT : st.trapped = false)
    (hLo : 0x80000000 ≤ st.pc.toNat) (hHi : st.pc.toNat + 4 ≤ 0x80001000)
    (hPmp : st.pmpcfg0 = 0#64) (hW : readU32 st.mem st.pc = 0x00008067#32)
    (hAl : jumpMisaligned (readReg3 st 1#5 &&& ~~~1#64) = false) :
    stepStage3 st = { st with mcycle := st.mcycle + 1, pc := (readReg3 st 1#5) &&& (~~~1#64) } := by
  have hcond : (st.halted || st.trapped) = false := by simp [hH, hT]
  have hbump : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; simp [hPriv]
  have hpmp : ∀ a, pmpAllow8 { st with mcycle := st.mcycle + 1 } PRIV_M a PMP_X = true := fun a => by
    unfold pmpAllow8 pmpAllow8Raw; simp [hPmp, pmpEntryMatch, PRIV_M]
  have hpmp4 : pmpAllow8Range { st with mcycle := st.mcycle + 1 } PRIV_M st.pc 4 PMP_X = true := by
    unfold pmpAllow8Range; simp [hpmp]
  have htrans : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc := by
    cases st with
    | mk pc regs mem pmpcfg0 a0 a1 a2 a3 a4 a5 a6 a7 mstatus mtvec mepc mcause mtval satp mcycle mmuWalks privMode uartTx halted trapped =>
      simp only at hPriv hPmp hpmp4
      subst hPriv hPmp
      change (if pmpAllow8Range _ PRIV_M pc 4 PMP_X then TransResult.ok pc else TransResult.accessFault) = _
      rw [hpmp4]; rfl
  have hdram : inDramRange st.pc 4 = true := by
    have hb : ∀ k < 4, inDram (st.pc + BitVec.ofNat 64 k) = true := fun k hk => by
      unfold inDram DRAM_BASE RESET_PC DRAM_SIZE
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def,
                 BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold inDramRange
    have h0 := hb 0 (by omega); simp only [BitVec.add_zero] at h0
    simp only [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), Bool.and_self]
  unfold stepStage3
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hbump, htrans, hdram, Bool.not_true, hW, dec_ret]
  have h0s : (0#12).signExtend 64 = 0#64 := by decide
  have hAl' : jumpMisaligned
      ((readReg3 { st with mcycle := st.mcycle + 1 } 1#5 + (0#12).signExtend 64) &&& ~~~1#64) = false := by
    rw [h0s, BitVec.add_zero]; exact hAl
  simp only [hAl', Bool.false_eq_true, ↓reduceIte]
  unfold writeReg3 readReg3
  simp [h0s]

private theorem execCryptoFunc_body_ret (body : List (BitVec 32)) (regs regs' : BitVec 5 → BitVec 64)
    (hLen : 4 * (body.length + 1) ≤ 0x0E00)
    (hRa : regs 1#5 = RET_ADDR)
    (hAlu : runAlu body regs = some regs')
    (hRaKeep : regGet regs' 1#5 = regGet regs 1#5) :
    let st' := execCryptoFunc (body.length + 1) (mkCryptoCallState (body ++ [0x00008067#32]) regs)
    st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧ st'.regs = regs' ∧
    st'.mem = (mkCryptoCallState (body ++ [0x00008067#32]) regs).mem := by
  have hLoaded := romLoadedAt_initStage3Mem (body ++ [0x00008067#32]) (by simp; omega)
  have hRunBody : ∀ (ws : List (BitVec 32)) (st : Stage3State) (rOut : BitVec 5 → BitVec 64) (extra : Nat),
      st.privMode = PRIV_M → st.halted = false → st.trapped = false → st.pmpcfg0 = 0#64 →
      0x80000000 ≤ st.pc.toNat → st.pc.toNat + 4 * ws.length < 0x80000F00 →
      romLoadedAt st.mem st.pc ws →
      runAlu ws st.regs = some rOut →
      execCryptoFunc (ws.length + extra) st =
        execCryptoFunc extra { st with mcycle := st.mcycle + ws.length, pc := st.pc + BitVec.ofNat 64 (4 * ws.length), regs := rOut } := by
    intro ws
    induction ws with
    | nil =>
      intro st rOut extra _ _ _ _ _ _ _ hA
      unfold runAlu at hA; cases hA; simp
    | cons w rest ih =>
      intro st rOut extra hP hH hT hPmp hLo hHi hCode hA
      unfold runAlu at hA
      cases hs : stepAlu w st.regs with
      | none => rw [hs] at hA; cases hA
      | some r1 =>
        rw [hs] at hA
        have hNotRet : (st.pc == RET_ADDR) = false := by
          apply beq_false_of_ne; intro heq
          have := congrArg BitVec.toNat heq
          simp only [RET_ADDR, BitVec.toNat_ofNat] at this
          omega
        have hStep := stepStage3_of_stepAlu st w r1 hP hH hT hLo (by simp at hHi; omega) hPmp (by simpa using hCode 0 w rfl) hs
        have hCodeRest : romLoadedAt st.mem (st.pc + 4#64) rest := by
          intro i wi hwi
          have hci := hCode (i + 1) wi hwi
          have haddr : st.pc + 4#64 + BitVec.ofNat 64 (4 * i) = st.pc + BitVec.ofNat 64 (4 * (i + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          rw [haddr]; exact hci
        have hStepLen : (w :: rest).length + extra = (rest.length + extra) + 1 := by simp; omega
        rw [hStepLen]
        conv => lhs; unfold execCryptoFunc
        simp only [hNotRet, Bool.false_eq_true, ↓reduceIte, hStep]
        have hPc1 : (st.pc + 4#64).toNat = st.pc.toNat + 4 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hpcEq : st.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length) = st.pc + BitVec.ofNat 64 (4 * (w :: rest).length) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]
          omega
        have hcycEq : st.mcycle + 1 + rest.length = st.mcycle + (w :: rest).length := by
          simp only [List.length_cons]; omega
        rw [ih { st with mcycle := st.mcycle + 1, pc := st.pc + 4#64, regs := r1 } rOut extra hP hH hT hPmp (by dsimp only; omega) (by dsimp only; simp at hHi; omega) hCodeRest hA]
        change execCryptoFunc extra { st with mcycle := st.mcycle + 1 + rest.length, pc := st.pc + 4#64 + BitVec.ofNat 64 (4 * rest.length), regs := rOut } = _
        rw [hpcEq, hcycEq]
  have hBodyLenLt : MROM_BASE.toNat + 4 * body.length < 0x80000F00 := by
    simp only [MROM_BASE, BitVec.toNat_ofNat]; omega
  have hCodeBody : romLoadedAt (initStage3Mem (body ++ [0x00008067#32]) [] []) MROM_BASE body := by
    intro i w hw
    have hi : i < body.length := by
      cases h : body[i]? with
      | none => rw [h] at hw; cases hw
      | some _ => exact Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at h; cases h)
    exact hLoaded i w (by rw [List.getElem?_append_left hi]; exact hw)
  have hAfterBody := hRunBody body (mkCryptoCallState (body ++ [0x00008067#32]) regs) regs' 1
    rfl rfl rfl rfl (by simp [mkCryptoCallState, MROM_BASE]) hBodyLenLt hCodeBody hAlu
  dsimp only
  rw [hAfterBody]
  let stMid : Stage3State :=
    { mkCryptoCallState (body ++ [0x00008067#32]) regs with
      mcycle := 0 + body.length
      pc := MROM_BASE + BitVec.ofNat 64 (4 * body.length)
      regs := regs' }
  have hNotRetMid : (stMid.pc == RET_ADDR) = false := by
    apply beq_false_of_ne; intro heq
    have := congrArg BitVec.toNat heq
    simp only [stMid, MROM_BASE, RET_ADDR, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    omega
  have hRetWord : readU32 stMid.mem stMid.pc = 0x00008067#32 := by
    exact hLoaded body.length 0x00008067#32 (by simp)
  have hRaMid : readReg3 stMid 1#5 = RET_ADDR := by
    change regGet regs' 1#5 = RET_ADDR
    rw [hRaKeep]; exact hRa
  have hRetStep := stepStage3_ret stMid rfl rfl rfl
    (by simp [stMid, MROM_BASE]; omega)
    (by simp [stMid, MROM_BASE]; omega)
    rfl hRetWord (by rw [hRaMid]; decide)
  have hMaskRet : RET_ADDR &&& (~~~1#64) = RET_ADDR := by decide
  change let st' := execCryptoFunc 1 stMid
         st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧ st'.regs = regs' ∧
         st'.mem = (mkCryptoCallState (body ++ [0x00008067#32]) regs).mem
  dsimp only
  unfold execCryptoFunc
  simp only [hNotRetMid, Bool.false_eq_true, ↓reduceIte, hRetStep, hRaMid, hMaskRet]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### Section 3: Theorem 1 — `rustc_vault_otp_seal_byte_valid` (2 insns / 8 B) -/

private theorem dec_otp_xor : decodeStage3 0x00A5C533#32 = .base (.xor 10#5 11#5 10#5) := rfl

/-- **Theorem 1 (`rustc_vault_otp_seal_byte_valid`):**
    For ALL `(msg, key : BitVec 8)` and ALL caller register banks (`ra = RET_ADDR`,
    `a0 = msg.zeroExtend 64`, `a1 = key.zeroExtend 64`), executing the real `rustc 1.100.0`
    machine words `rv64_vault_otp_seal_byte_words` (2 insns, 8 B, 0 relocations) returns cleanly
    with `a0 = (otpEncrypt msg key).zeroExtend 64` (packing `sealed_byte` in bits `[7:0]` and
    `zeroized_key_slot = 0` in bits `[15:8]`).

    *Caller-side scrubbing note:* `a1` still holds `key.zeroExtend 64` upon return; the M-mode
    `SYS_OTP_SEAL` caller is responsible for scrubbing `a1` and the backing Vault key slot. -/
theorem rustc_vault_otp_seal_byte_valid (regs : BitVec 5 → BitVec 64) (msg key : BitVec 8)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = msg.zeroExtend 64)
    (hA1 : regs 11#5 = key.zeroExtend 64) :
    let st' := execCryptoFunc 2 (mkCryptoCallState rv64_vault_otp_seal_byte_words regs)
    st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = (otpEncrypt msg key).zeroExtend 64 ∧
    (readReg3 st' 10#5).extractLsb' 0 8 = otpEncrypt msg key ∧
    (readReg3 st' 10#5).extractLsb' 8 8 = 0#8 := by
  let r0 : Reg8 := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  have hAg0 : Reg8Agrees r0 regs := by
    intro k hk; unfold isAreg at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl
  have hStep : stepReg8 0x00A5C533#32 r0 = some { r0 with a0 := r0.a1 ^^^ r0.a0 } :=
    stepReg8_of_decode dec_otp_xor rfl
  have hRun : runReg8 [0x00A5C533#32] r0 = some { r0 with a0 := r0.a1 ^^^ r0.a0 } :=
    runReg8_cons hStep rfl
  rcases runReg8_refines [0x00A5C533#32] r0 _ regs hAg0 hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execCryptoFunc_body_ret [0x00A5C533#32] regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel2 : ([0x00A5C533#32] : List (BitVec 32)).length + 1 = 2 := rfl
  rw [hFuel2] at hEx
  dsimp only at hEx ⊢
  rw [rv64_vault_otp_seal_byte_words_eq]
  have hA0Eq : readReg3 (execCryptoFunc 2 (mkCryptoCallState ([0x00A5C533#32] ++ [0x00008067#32]) regs)) 10#5 =
      (otpEncrypt msg key).zeroExtend 64 := by
    change regGet (execCryptoFunc 2 (mkCryptoCallState ([0x00A5C533#32] ++ [0x00008067#32]) regs)).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]
    change regs 11#5 ^^^ regs 10#5 = (msg ^^^ key).zeroExtend 64
    rw [hA0, hA1, BitVec.xor_comm]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h8 : i < 8 <;> simp [BitVec.zeroExtend, hi, h8]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, hA0Eq, ?_, ?_⟩
  · rw [hA0Eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : i < 64 := by omega
    simp [BitVec.zeroExtend, hi, hi64]
  · rw [hA0Eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.zeroExtend, hi]

/-! ### Section 4: Granlund–Montgomery Modular Reduction Arithmetic (`F_{2^61 - 1}`) -/

private def gmRed64 (x : BitVec 64) : BitVec 64 :=
  let t1 := BitVec.ofNat 64 ((x.toNat * 9) >>> 64)
  let t2 := ((x - t1) >>> 1) + t1
  let q  := t2 >>> 60
  (x + q) - (q <<< 61)

private theorem nat_div_eq_of_bounds (n d q : Nat) (hd : 0 < d)
    (hLo : q * d ≤ n) (hHi : n < (q + 1) * d) : n / d = q :=
  Nat.le_antisymm
    (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm (q + 1) d ▸ hHi)))
    ((Nat.le_div_iff_mul_le hd).mpr hLo)

private theorem bv64_sub_toNat_of_le (a b : BitVec 64) (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have h1 : 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by
    rw [← Nat.sub_add_comm (Nat.le_of_lt b.isLt), Nat.add_sub_assoc hle, Nat.add_comm]
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)]

private theorem bv64_add_ofNat_eq (m n : Nat) :
    BitVec.ofNat 64 (m + n) = BitVec.ofNat 64 m + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod]

private theorem bv64_or_shift3_nat (hi lo3 : BitVec 64)
    (hhi : hi.toNat < 2 ^ 58) (hlo : lo3.toNat < 8) :
    ((hi <<< 3) ||| lo3).toNat = hi.toNat * 8 + lo3.toNat := by
  have hlt64 : hi.toNat * 2 ^ 3 < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hhi (by decide)) (by decide)
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
  show (hi.toNat * 8) ||| lo3.toNat = hi.toNat * 8 + lo3.toNat
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rw [show (8 : Nat) = 4 * 2 from rfl, ← Nat.mul_assoc, Nat.mul_mod_left, Nat.mul_add_mod_self_right]
    simp
  | succ i1 =>
    cases i1 with
    | zero =>
      simp only [Nat.testBit_succ, Nat.testBit_zero]
      have h8 : hi.toNat * 8 = 2 * (hi.toNat * 4) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
      rw [h8, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_div (by decide)]
      have h4 : hi.toNat * 4 = (hi.toNat * 2) * 2 := by rw [Nat.mul_assoc]
      rw [h4, Nat.mul_mod_left, Nat.mul_add_mod_self_right]; simp
    | succ i2 =>
      cases i2 with
      | zero =>
        simp only [Nat.testBit_succ, Nat.testBit_zero, Nat.div_div_eq_div_mul]
        have h8 : hi.toNat * 8 = 4 * (hi.toNat * 2) := by rw [Nat.mul_comm 4, Nat.mul_assoc]
        rw [h8, show (2 : Nat) * 2 = 4 from rfl, Nat.mul_div_cancel_left _ (by decide), Nat.mul_add_div (by decide)]
        rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right]; simp
      | succ k =>
        have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
        have hrb : lo3.toNat.testBit (k + 3) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (by rw [hpow]; exact Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by decide))))
        rw [hrb, Bool.or_false]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow, ← Nat.div_div_eq_div_mul]
        have hdiv1 : hi.toNat * 8 / 8 = hi.toNat := Nat.mul_div_cancel _ (by decide)
        have hdiv2 : (hi.toNat * 8 + lo3.toNat) / 8 = hi.toNat := by
          rw [Nat.mul_comm hi.toNat 8, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlo, Nat.add_zero]
        rw [hdiv1, hdiv2]

private theorem gmRed64_toNat (x : BitVec 64) : (gmRed64 x).toNat = x.toNat % P61 := by
  unfold gmRed64
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have ht1_lt9 : (x.toNat * 9) / 2 ^ 64 < 9 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hx (by decide))
  have ht1 : (BitVec.ofNat 64 ((x.toNat * 9) >>> 64)).toNat = (x.toNat * 9) / 2 ^ 64 := by
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_trans ht1_lt9 (by decide))
  have ht1_le_x : (x.toNat * 9) / 2 ^ 64 ≤ x.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_comm x.toNat (2 ^ 64) ▸ Nat.mul_le_mul_left x.toNat (by decide : 9 ≤ 2 ^ 64))
  have hsub : (x - BitVec.ofNat 64 ((x.toNat * 9) >>> 64)).toNat = x.toNat - (x.toNat * 9) / 2 ^ 64 := by
    rw [bv64_sub_toNat_of_le _ _ (ht1 ▸ ht1_le_x), ht1]
  have ht2_sum : (x.toNat - (x.toNat * 9) / 2 ^ 64) / 2 + (x.toNat * 9) / 2 ^ 64 =
      (x.toNat + (x.toNat * 9) / 2 ^ 64) / 2 := by
    have hxt : x.toNat + (x.toNat * 9) / 2 ^ 64 =
        (x.toNat - (x.toNat * 9) / 2 ^ 64) + 2 * ((x.toNat * 9) / 2 ^ 64) := by
      rw [Nat.two_mul, ← Nat.add_assoc, Nat.sub_add_cancel ht1_le_x]
    rw [hxt, Nat.add_mul_div_left _ _ (by decide)]
  have ht2_lt64 : (x.toNat + (x.toNat * 9) / 2 ^ 64) / 2 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.lt_trans (Nat.add_lt_add hx ht1_lt9) (by decide : 2 ^ 64 + 9 < 2 * 2 ^ 64))
  have ht2 : (((x - BitVec.ofNat 64 ((x.toNat * 9) >>> 64)) >>> 1) + BitVec.ofNat 64 ((x.toNat * 9) >>> 64)).toNat =
      (x.toNat + (x.toNat * 9) / 2 ^ 64) / 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsub, ht1,
        show (2 : Nat) ^ 1 = 2 from rfl, ht2_sum, Nat.mod_eq_of_lt ht2_lt64]
  let qv := ((((x - BitVec.ofNat 64 ((x.toNat * 9) >>> 64)) >>> 1) + BitVec.ofNat 64 ((x.toNat * 9) >>> 64)) >>> 60)
  let q : Nat := x.toNat / P61
  let r : Nat := x.toNat % P61
  have hx_eq : x.toNat = q * P61 + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod x.toNat P61).symm
  have hr_lt : r < P61 := Nat.mod_lt _ (by decide)
  have hq_le8 : q ≤ 8 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_trans hx (by decide : 2 ^ 64 < P61 * 9)))
  have hq_le_t1 : q ≤ (x.toNat * 9) / 2 ^ 64 := by
    have h1 : q * 2 ^ 64 ≤ q * (P61 * 9) := Nat.mul_le_mul_left q (by decide)
    have h2 : q * (P61 * 9) ≤ x.toNat * 9 := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right 9 (hx_eq ▸ Nat.le_add_right _ _)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_trans h1 h2)
  have ht1_le_q1 : (x.toNat * 9) / 2 ^ 64 ≤ q + 1 := by
    by_cases hq8 : q = 8
    · exact Nat.le_trans (Nat.le_of_lt_succ ht1_lt9) (by rw [hq8]; decide)
    · have hq7 : q + 1 ≤ 8 := Nat.lt_of_le_of_ne hq_le8 hq8
      have hx_lt_q1 : x.toNat < (q + 1) * P61 := by
        rw [hx_eq, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hr_lt _
      have h9 : x.toNat * 9 < (q + 1) * (P61 * 9) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hx_lt_q1 (by decide)
      have hbd : (q + 1) * (P61 * 9) ≤ (q + 2) * 2 ^ 64 := by
        have hP9 : P61 * 9 ≤ 2 ^ 64 + 2 ^ 61 := by decide
        have hA : (q + 1) * (P61 * 9) ≤ (q + 1) * (2 ^ 64 + 2 ^ 61) := Nat.mul_le_mul_left _ hP9
        have hB : (q + 1) * 2 ^ 61 ≤ 2 ^ 64 := Nat.mul_le_mul_right _ hq7
        rw [Nat.mul_add] at hA
        have hC : (q + 1) * 2 ^ 64 + (q + 1) * 2 ^ 61 ≤ (q + 1) * 2 ^ 64 + 2 ^ 64 :=
          Nat.add_le_add_left hB _
        rw [show (q + 2) * 2 ^ 64 = (q + 1) * 2 ^ 64 + 2 ^ 64 by rw [show q + 2 = (q + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]]
        exact Nat.le_trans hA hC
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm (q + 2) (2 ^ 64) ▸ Nat.lt_of_lt_of_le h9 hbd))
  have hqv : qv.toNat = q := by
    dsimp only [qv]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht2, Nat.div_div_eq_div_mul,
        show 2 * 2 ^ 60 = 2 ^ 61 from rfl]
    have hq261 : q * 2 ^ 61 = q * P61 + q := by
      rw [show (2 : Nat) ^ 61 = P61 + 1 from rfl, Nat.mul_add, Nat.mul_one]
    have hLo : q * 2 ^ 61 ≤ x.toNat + (x.toNat * 9) / 2 ^ 64 := by
      calc q * 2 ^ 61 = q * P61 + q := hq261
        _ ≤ (q * P61 + r) + (x.toNat * 9) / 2 ^ 64 := Nat.add_le_add (Nat.le_add_right _ _) hq_le_t1
        _ = x.toNat + (x.toNat * 9) / 2 ^ 64 := by rw [← hx_eq]
    have hHi : x.toNat + (x.toNat * 9) / 2 ^ 64 < (q + 1) * 2 ^ 61 := by
      have h1 : r + (x.toNat * 9) / 2 ^ 64 < P61 + (q + 1) :=
        Nat.add_lt_add_of_lt_of_le hr_lt ht1_le_q1
      have h2 : q * P61 + (r + (x.toNat * 9) / 2 ^ 64) < q * P61 + (P61 + (q + 1)) :=
        Nat.add_lt_add_left h1 _
      have h3 : q * P61 + (P61 + (q + 1)) = (q + 1) * 2 ^ 61 := by
        rw [Nat.add_mul, Nat.one_mul, hq261, show (2 : Nat) ^ 61 = P61 + 1 from rfl,
            ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm (q * P61) P61 q]
      calc x.toNat + (x.toNat * 9) / 2 ^ 64
          = q * P61 + (r + (x.toNat * 9) / 2 ^ 64) := by rw [← Nat.add_assoc, ← hx_eq]
        _ < q * P61 + (P61 + (q + 1)) := h2
        _ = (q + 1) * 2 ^ 61 := h3
    exact nat_div_eq_of_bounds _ _ _ (by decide) hLo hHi
  have hqv_eq : qv = BitVec.ofNat 64 q :=
    BitVec.eq_of_toNat_eq (by rw [hqv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq_le8 (by decide))])
  have hx_bv : x = BitVec.ofNat 64 (q * P61) + BitVec.ofNat 64 r := by
    rw [← bv64_add_ofNat_eq, ← hx_eq]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx])
  have hsh_bv : qv <<< 61 = BitVec.ofNat 64 (q * P61) + BitVec.ofNat 64 q := by
    rw [← bv64_add_ofNat_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hqv, BitVec.toNat_ofNat,
        show (2 : Nat) ^ 61 = P61 + 1 from rfl, Nat.mul_add, Nat.mul_one]
  have hres : (x + qv) - (qv <<< 61) = BitVec.ofNat 64 r := by
    rw [hx_bv, hsh_bv, hqv_eq, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 r),
        ← BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 r),
        BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  show ((x + qv) - (qv <<< 61)).toNat = r
  rw [hres, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hr_lt (by decide))]

private def gmRed64_final (s : BitVec 64) : BitVec 64 :=
  let magic : BitVec 64 := ((-1#64) <<< 63) + 5#64
  let q := (BitVec.ofNat 64 ((s.toNat * magic.toNat) >>> 64)) >>> 60
  s + (q - (q <<< 61))

private theorem gmRed64_final_toNat (s : BitVec 64) (hs : s.toNat < 3 * 2 ^ 61) :
    (gmRed64_final s).toNat = s.toNat % P61 := by
  unfold gmRed64_final
  have hmagic : (((-1#64) <<< 63) + 5#64).toNat = 2 ^ 63 + 5 := by decide
  let qv := (BitVec.ofNat 64 ((s.toNat * (((-1#64) <<< 63) + 5#64).toNat) >>> 64)) >>> 60
  let q : Nat := s.toNat / P61
  let r : Nat := s.toNat % P61
  have hs_eq : s.toNat = q * P61 + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod s.toNat P61).symm
  have hr_lt : r < P61 := Nat.mod_lt _ (by decide)
  have hq_le3 : q ≤ 3 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_trans hs (by decide : 3 * 2 ^ 61 < P61 * 4)))
  have hqv : qv.toNat = q := by
    dsimp only [qv]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hmagic]
    have hlt : s.toNat * (2 ^ 63 + 5) / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hs (by decide)) (by decide))
    rw [Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, show 2 ^ 64 * 2 ^ 60 = 2 ^ 124 from rfl]
    have hLo : q * 2 ^ 124 ≤ s.toNat * (2 ^ 63 + 5) := by
      have h1 : q * 2 ^ 124 ≤ q * (P61 * (2 ^ 63 + 5)) := Nat.mul_le_mul_left q (by decide)
      have h2 : q * (P61 * (2 ^ 63 + 5)) ≤ s.toNat * (2 ^ 63 + 5) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (hs_eq ▸ Nat.le_add_right _ _)
      exact Nat.le_trans h1 h2
    have hHi : s.toNat * (2 ^ 63 + 5) < (q + 1) * 2 ^ 124 := by
      have hs_le : s.toNat ≤ (q + 1) * P61 - 1 :=
        Nat.le_sub_one_of_lt (by rw [hs_eq, Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hr_lt _)
      have h1 : s.toNat * (2 ^ 63 + 5) + (2 ^ 63 + 5) ≤ (q + 1) * (P61 * (2 ^ 63 + 5)) := by
        have hpos : 1 ≤ (q + 1) * P61 := Nat.le_trans (by decide : 1 ≤ P61) (Nat.le_mul_of_pos_left P61 (Nat.succ_pos q))
        have := Nat.mul_le_mul_right (2 ^ 63 + 5) (Nat.add_le_add_right hs_le 1)
        rw [Nat.sub_add_cancel hpos, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
        exact this
      have hPmul : P61 * (2 ^ 63 + 5) = 2 ^ 124 + (2 ^ 61 - 5) := by decide
      have hq1_le4 : q + 1 ≤ 4 := Nat.succ_le_succ hq_le3
      have h2 : (q + 1) * (P61 * (2 ^ 63 + 5)) < (q + 1) * 2 ^ 124 + (2 ^ 63 + 5) := by
        rw [hPmul, Nat.mul_add]
        exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hq1_le4) (by decide)) _
      exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt h1 h2)
    exact nat_div_eq_of_bounds _ _ _ (by decide) hLo hHi
  have hqv_eq : qv = BitVec.ofNat 64 q :=
    BitVec.eq_of_toNat_eq (by rw [hqv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq_le3 (by decide))])
  have hs_bv : s = BitVec.ofNat 64 (q * P61) + BitVec.ofNat 64 r := by
    rw [← bv64_add_ofNat_eq, ← hs_eq]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.isLt])
  have hsh_bv : qv <<< 61 = BitVec.ofNat 64 (q * P61) + BitVec.ofNat 64 q := by
    rw [← bv64_add_ofNat_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hqv, BitVec.toNat_ofNat,
        show (2 : Nat) ^ 61 = P61 + 1 from rfl, Nat.mul_add, Nat.mul_one]
  have hres : s + (qv - (qv <<< 61)) = BitVec.ofNat 64 r := by
    rw [hs_bv, hsh_bv, hqv_eq, BitVec.sub_eq_add_neg, ← BitVec.add_assoc,
        BitVec.add_assoc (BitVec.ofNat 64 (q * P61)), BitVec.add_comm (BitVec.ofNat 64 r),
        ← BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 r),
        BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  show (s + (qv - (qv <<< 61))).toNat = r
  rw [hres, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hr_lt (by decide))]

private def evalWcMacBlockReg8 (k1 k2 msg : BitVec 64) : BitVec 64 :=
  let a := gmRed64 k1
  let m := gmRed64 msg
  let b := gmRed64 k2
  let lo0 := m * a
  let hi0 := BitVec.ofNat 64 ((m.toNat * a.toNat) >>> 64)
  let lo  := lo0 + b
  let c   := if BitVec.ult lo lo0 then 1#64 else 0#64
  let hi  := hi0 + c
  let p61 := (-1#64) >>> 3
  let l0  := lo &&& p61
  let l1  := ((lo >>> 61) ||| (hi <<< 3)) &&& p61
  let l2  := hi >>> 58
  let s   := (l0 + l2) + l1
  gmRed64_final s

private theorem bv64_and_p61_nat (x : BitVec 64) : (x &&& ((-1#64) >>> 3)).toNat = x.toNat % 2 ^ 61 := by
  have hp : ((-1#64) >>> 3).toNat = 2 ^ 61 - 1 := by decide
  rw [BitVec.toNat_and, hp]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < 61 <;> simp [hi]

private theorem evalWcMacBlockReg8_exact (k1 k2 msg : BitVec 64) :
    evalWcMacBlockReg8 k1 k2 msg =
      BitVec.ofNat 64 (wcMac61 ⟨k1.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨k2.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨msg.toNat % P61, Nat.mod_lt _ (by decide)⟩).val := by
  unfold evalWcMacBlockReg8
  let a := gmRed64 k1
  let m := gmRed64 msg
  let b := gmRed64 k2
  have ha : a.toNat = k1.toNat % P61 := gmRed64_toNat k1
  have hm : m.toNat = msg.toNat % P61 := gmRed64_toNat msg
  have hb : b.toNat = k2.toNat % P61 := gmRed64_toNat k2
  have ha_lt : a.toNat < P61 := by rw [ha]; exact Nat.mod_lt _ (by decide)
  have hm_lt : m.toNat < P61 := by rw [hm]; exact Nat.mod_lt _ (by decide)
  have hb_lt : b.toNat < P61 := by rw [hb]; exact Nat.mod_lt _ (by decide)
  let lo0 := m * a
  let hi0 := BitVec.ofNat 64 ((m.toNat * a.toNat) >>> 64)
  let lo := lo0 + b
  let c : BitVec 64 := if BitVec.ult lo lo0 then 1#64 else 0#64
  let hi := hi0 + c
  have hprod_lt : m.toNat * a.toNat + b.toNat < 2 ^ 122 := by
    have hmle : m.toNat ≤ 2 ^ 61 - 2 := Nat.le_sub_one_of_lt hm_lt
    have hale : a.toNat ≤ 2 ^ 61 - 2 := Nat.le_sub_one_of_lt ha_lt
    have hble : b.toNat ≤ 2 ^ 61 - 2 := Nat.le_sub_one_of_lt hb_lt
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hmle hale) hble) (by decide)
  have hma_lt : m.toNat * a.toNat < 2 ^ 122 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hprod_lt
  have hlo0 : lo0.toNat = (m.toNat * a.toNat) % 2 ^ 64 := BitVec.toNat_mul m a
  have hhi0_lt : (m.toNat * a.toNat) / 2 ^ 64 < 2 ^ 58 :=
    Nat.div_lt_of_lt_mul (show m.toNat * a.toNat < 2 ^ 64 * 2 ^ 58 from hma_lt)
  have hhi0 : hi0.toNat = (m.toNat * a.toNat) / 2 ^ 64 := by
    simp only [hi0, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hhi0_lt (by decide))
  have hdm_ma : hi0.toNat * 2 ^ 64 + lo0.toNat = m.toNat * a.toNat := by
    rw [hhi0, hlo0, Nat.mul_comm _ (2 ^ 64)]; exact Nat.div_add_mod _ _
  have hsum128 : hi.toNat * 2 ^ 64 + lo.toNat = m.toNat * a.toNat + b.toNat := by
    have hlt_lo : lo.toNat = (lo0.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add lo0 b
    have hhi_add : hi.toNat = (hi0.toNat + c.toNat) % 2 ^ 64 := BitVec.toNat_add hi0 c
    by_cases hov : lo0.toNat + b.toNat < 2 ^ 64
    · have hc : c.toNat = 0 := by
        simp only [c, BitVec.ult, hlt_lo, Nat.mod_eq_of_lt hov]
        have hnot : ¬ (lo0.toNat + b.toNat < lo0.toNat) := Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp [hnot]
      rw [hhi_add, hc, hlt_lo, Nat.mod_eq_of_lt hov, Nat.add_zero,
          Nat.mod_eq_of_lt (Nat.lt_trans (hhi0 ▸ hhi0_lt) (by decide)), ← Nat.add_assoc, hdm_ma]
    · have hge : 2 ^ 64 ≤ lo0.toNat + b.toNat := Nat.le_of_not_lt hov
      have hsub_lt : lo0.toNat + b.toNat - 2 ^ 64 < 2 ^ 64 :=
        Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add lo0.isLt (Nat.lt_trans hb_lt (by decide)))
      have hwrap : (lo0.toNat + b.toNat) % 2 ^ 64 = lo0.toNat + b.toNat - 2 ^ 64 := by
        have h1 : lo0.toNat + b.toNat = (lo0.toNat + b.toNat - 2 ^ 64) + 2 ^ 64 := (Nat.sub_add_cancel hge).symm
        conv => lhs; rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      have hlt2 : lo0.toNat + b.toNat - 2 ^ 64 < lo0.toNat := by
        have h1 : lo0.toNat + b.toNat < lo0.toNat + 2 ^ 64 := Nat.add_lt_add_left (Nat.lt_trans hb_lt (by decide)) _
        exact Nat.sub_lt_left_of_lt_add hge (Nat.add_comm lo0.toNat (2 ^ 64) ▸ h1)
      have hc : c.toNat = 1 := by
        simp only [c, BitVec.ult, hlt_lo, hwrap, hlt2, decide_true, ↓reduceIte]; rfl
      have hhi1_lt : hi0.toNat + 1 < 2 ^ 64 :=
        Nat.lt_trans (Nat.succ_lt_succ (hhi0 ▸ hhi0_lt)) (by decide)
      rw [hhi_add, hc, hlt_lo, hwrap, Nat.mod_eq_of_lt hhi1_lt, Nat.add_mul, Nat.one_mul,
          Nat.add_assoc, Nat.add_comm (2 ^ 64), Nat.sub_add_cancel hge, ← Nat.add_assoc, hdm_ma]
  have hhi_lt : hi.toNat < 2 ^ 58 := by
    have h1 : hi.toNat * 2 ^ 64 < 2 ^ 58 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ lo.toNat) (hsum128.symm ▸ hprod_lt)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hl2 : (hi >>> 58).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hhi_lt]
  have hl0 : (lo &&& ((-1#64) >>> 3)).toNat = lo.toNat % 2 ^ 61 := bv64_and_p61_nat lo
  have hlo_div_lt8 : (lo >>> 61).toNat < 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (show lo.toNat < 2 ^ 61 * 8 from lo.isLt)
  have hl1_raw : ((lo >>> 61) ||| (hi <<< 3)).toNat = hi.toNat * 8 + lo.toNat / 2 ^ 61 := by
    rw [BitVec.or_comm, bv64_or_shift3_nat hi (lo >>> 61) hhi_lt hlo_div_lt8,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hl1_lt261 : hi.toNat * 8 + lo.toNat / 2 ^ 61 < 2 ^ 61 := by
    have hhi_le : hi.toNat ≤ 2 ^ 58 - 1 := Nat.le_sub_one_of_lt hhi_lt
    have hlo_lt8 : lo.toNat / 2 ^ 61 < 8 := Nat.div_lt_of_lt_mul (show lo.toNat < 2 ^ 61 * 8 from lo.isLt)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right 8 hhi_le) (Nat.le_sub_one_of_lt hlo_lt8)) (by decide)
  have hl1 : (((lo >>> 61) ||| (hi <<< 3)) &&& ((-1#64) >>> 3)).toNat = hi.toNat * 8 + lo.toNat / 2 ^ 61 := by
    rw [bv64_and_p61_nat, hl1_raw, Nat.mod_eq_of_lt hl1_lt261]
  let s := ((lo &&& ((-1#64) >>> 3)) + (hi >>> 58)) + (((lo >>> 61) ||| (hi <<< 3)) &&& ((-1#64) >>> 3))
  have hl0_lt261 : lo.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
  have hs_nat : s.toNat = lo.toNat % 2 ^ 61 + (hi.toNat * 8 + lo.toNat / 2 ^ 61) := by
    simp only [s, BitVec.toNat_add, hl0, hl2, hl1]
    rw [Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_trans hl0_lt261 (by decide)),
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hl0_lt261 hl1_lt261) (by decide))]
  have hs_lt : s.toNat < 3 * 2 ^ 61 := by
    rw [hs_nat]; exact Nat.lt_trans (Nat.add_lt_add hl0_lt261 hl1_lt261) (by decide)
  change gmRed64_final s = _
  apply BitVec.eq_of_toNat_eq
  rw [gmRed64_final_toNat s hs_lt, BitVec.toNat_ofNat]
  simp only [wcMac61, wcMac, fpAdd, fpMul]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : P61 < 2 ^ 64))]
  have hcong : m.toNat * a.toNat + b.toNat = s.toNat + (hi.toNat * 8 + lo.toNat / 2 ^ 61) * P61 := by
    have hdm_lo : (lo.toNat / 2 ^ 61) * 2 ^ 61 + lo.toNat % 2 ^ 61 = lo.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have h261 : (2 : Nat) ^ 61 = P61 + 1 := rfl
    have h1 : (hi.toNat * 8 + lo.toNat / 2 ^ 61) * 2 ^ 61 = hi.toNat * 2 ^ 64 + (lo.toNat / 2 ^ 61) * 2 ^ 61 := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have h2 : (hi.toNat * 8 + lo.toNat / 2 ^ 61) * 2 ^ 61 =
        (hi.toNat * 8 + lo.toNat / 2 ^ 61) * P61 + (hi.toNat * 8 + lo.toNat / 2 ^ 61) := by
      rw [h261, Nat.mul_add, Nat.mul_one]
    calc m.toNat * a.toNat + b.toNat
        = hi.toNat * 2 ^ 64 + lo.toNat := hsum128.symm
      _ = hi.toNat * 2 ^ 64 + ((lo.toNat / 2 ^ 61) * 2 ^ 61 + lo.toNat % 2 ^ 61) := by rw [hdm_lo]
      _ = (hi.toNat * 8 + lo.toNat / 2 ^ 61) * 2 ^ 61 + lo.toNat % 2 ^ 61 := by rw [← Nat.add_assoc, ← h1]
      _ = (hi.toNat * 8 + lo.toNat / 2 ^ 61) * P61 + (hi.toNat * 8 + lo.toNat / 2 ^ 61) + lo.toNat % 2 ^ 61 := by rw [h2]
      _ = (lo.toNat % 2 ^ 61 + (hi.toNat * 8 + lo.toNat / 2 ^ 61)) + (hi.toNat * 8 + lo.toNat / 2 ^ 61) * P61 := by
            rw [Nat.add_assoc, Nat.add_comm ((hi.toNat * 8 + lo.toNat / 2 ^ 61) * P61), Nat.add_comm (hi.toNat * 8 + lo.toNat / 2 ^ 61) (lo.toNat % 2 ^ 61)]
      _ = s.toNat + (hi.toNat * 8 + lo.toNat / 2 ^ 61) * P61 := by rw [hs_nat]
  rw [← ha, ← hm, ← hb, Nat.mul_comm a.toNat m.toNat, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hcong]
  rw [Nat.add_mul_mod_self_right]

/-! ### Section 5: Per-Instruction Deduplicated `decodeStage3` Lemmas & 4-Block Execution -/

private theorem dec_w00 : decodeStage3 0x00900693#32 = .base (.addi 13#5 0#5 9#12) := rfl
private theorem dec_w01 : decodeStage3 0x02D53733#32 = .mulhu 14#5 10#5 13#5 := rfl
private theorem dec_w02 : decodeStage3 0x02D637B3#32 = .mulhu 15#5 12#5 13#5 := rfl
private theorem dec_w03 : decodeStage3 0x02D5B6B3#32 = .mulhu 13#5 11#5 13#5 := rfl
private theorem dec_w04 : decodeStage3 0x40E50833#32 = .base (.sub 16#5 10#5 14#5) := rfl
private theorem dec_w05 : decodeStage3 0x40F608B3#32 = .base (.sub 17#5 12#5 15#5) := rfl
private theorem dec_w06 : decodeStage3 0x00185813#32 = .base (.srli 16#5 16#5 1#6) := rfl
private theorem dec_w07 : decodeStage3 0x0018D893#32 = .base (.srli 17#5 17#5 1#6) := rfl
private theorem dec_w08 : decodeStage3 0x00E80733#32 = .base (.add 14#5 16#5 14#5) := rfl
private theorem dec_w09 : decodeStage3 0x00F887B3#32 = .base (.add 15#5 17#5 15#5) := rfl
private theorem dec_w10 : decodeStage3 0x03C75713#32 = .base (.srli 14#5 14#5 60#6) := rfl
private theorem dec_w11 : decodeStage3 0x03C7D793#32 = .base (.srli 15#5 15#5 60#6) := rfl
private theorem dec_w12 : decodeStage3 0x00E50533#32 = .base (.add 10#5 10#5 14#5) := rfl
private theorem dec_w13 : decodeStage3 0x03D71713#32 = .base (.slli 14#5 14#5 61#6) := rfl
private theorem dec_w14 : decodeStage3 0x00F60633#32 = .base (.add 12#5 12#5 15#5) := rfl
private theorem dec_w15 : decodeStage3 0x03D79793#32 = .base (.slli 15#5 15#5 61#6) := rfl
private theorem dec_w16 : decodeStage3 0x40E50533#32 = .base (.sub 10#5 10#5 14#5) := rfl
private theorem dec_w17 : decodeStage3 0x40F60633#32 = .base (.sub 12#5 12#5 15#5) := rfl

private theorem dec_w18 : decodeStage3 0x40D58733#32 = .base (.sub 14#5 11#5 13#5) := rfl
private theorem dec_w19 : decodeStage3 0x02A607B3#32 = .mul 15#5 12#5 10#5 := rfl
private theorem dec_w20 : decodeStage3 0x00175713#32 = .base (.srli 14#5 14#5 1#6) := rfl
private theorem dec_w21 : decodeStage3 0x00D706B3#32 = .base (.add 13#5 14#5 13#5) := rfl
private theorem dec_w22 : decodeStage3 0x02A63533#32 = .mulhu 10#5 12#5 10#5 := rfl
private theorem dec_w23 : decodeStage3 0x03C6D693#32 = .base (.srli 13#5 13#5 60#6) := rfl
private theorem dec_w24 : decodeStage3 0x03D69613#32 = .base (.slli 12#5 13#5 61#6) := rfl
private theorem dec_w25 : decodeStage3 0x00D585B3#32 = .base (.add 11#5 11#5 13#5) := rfl
private theorem dec_w26 : decodeStage3 0x40C585B3#32 = .base (.sub 11#5 11#5 12#5) := rfl
private theorem dec_w27 : decodeStage3 0x00B785B3#32 = .base (.add 11#5 15#5 11#5) := rfl

private theorem dec_w28 : decodeStage3 0xFFF00613#32 = .base (.addi 12#5 0#5 (-1#12)) := rfl
private theorem dec_w29 : decodeStage3 0x00F5B6B3#32 = .base (.sltu 13#5 11#5 15#5) := rfl
private theorem dec_w30 : decodeStage3 0x00365713#32 = .base (.srli 14#5 12#5 3#6) := rfl
private theorem dec_w31 : decodeStage3 0x00D50533#32 = .base (.add 10#5 10#5 13#5) := rfl
private theorem dec_w32 : decodeStage3 0x03D5D693#32 = .base (.srli 13#5 11#5 61#6) := rfl
private theorem dec_w33 : decodeStage3 0x00351793#32 = .base (.slli 15#5 10#5 3#6) := rfl
private theorem dec_w34 : decodeStage3 0x00E5F5B3#32 = .base (.and 11#5 11#5 14#5) := rfl
private theorem dec_w35 : decodeStage3 0x00F6E6B3#32 = .base (.or 13#5 13#5 15#5) := rfl
private theorem dec_w36 : decodeStage3 0x03A55513#32 = .base (.srli 10#5 10#5 58#6) := rfl
private theorem dec_w37 : decodeStage3 0x00E6F6B3#32 = .base (.and 13#5 13#5 14#5) := rfl
private theorem dec_w38 : decodeStage3 0x00A58533#32 = .base (.add 10#5 11#5 10#5) := rfl

private theorem dec_w39 : decodeStage3 0x03F61613#32 = .base (.slli 12#5 12#5 63#6) := rfl
private theorem dec_w41 : decodeStage3 0x00560613#32 = .base (.addi 12#5 12#5 5#12) := rfl
private theorem dec_w42 : decodeStage3 0x02C535B3#32 = .mulhu 11#5 10#5 12#5 := rfl
private theorem dec_w43 : decodeStage3 0x03C5D593#32 = .base (.srli 11#5 11#5 60#6) := rfl
private theorem dec_w44 : decodeStage3 0x03D59613#32 = .base (.slli 12#5 11#5 61#6) := rfl
private theorem dec_w46 : decodeStage3 0x00B50533#32 = .base (.add 10#5 10#5 11#5) := rfl

private theorem imm9_eq : (0#64 + (9#12).signExtend 64) = 9#64 := by decide
private theorem immm1_eq : (0#64 + (-1#12).signExtend 64) = -1#64 := by decide
private theorem imm5_eq : (5#12).signExtend 64 = 5#64 := by decide

/-- Block 1 (18 insns): computes `a0 = gmRed64 k1`, `a2 = gmRed64 msg`, `a3 = mulhu(k2, 9)`. -/
private theorem runReg8_wcMacBlk1 (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) :
    let t1a := BitVec.ofNat 64 ((a0.toNat * 9) >>> 64)
    let t1m := BitVec.ofNat 64 ((a2.toNat * 9) >>> 64)
    let t1b := BitVec.ofNat 64 ((a1.toNat * 9) >>> 64)
    let d0s := (a0 - t1a) >>> 1
    let d2s := (a2 - t1m) >>> 1
    let qa  := (d0s + t1a) >>> 60
    let qm  := (d2s + t1m) >>> 60
    runReg8 wcMacBlk1 ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ =
      some ⟨gmRed64 a0, a1, gmRed64 a2, t1b, qa <<< 61, qm <<< 61, d0s, d2s⟩ := by
  let t1a := BitVec.ofNat 64 ((a0.toNat * 9) >>> 64)
  let t1m := BitVec.ofNat 64 ((a2.toNat * 9) >>> 64)
  let t1b := BitVec.ofNat 64 ((a1.toNat * 9) >>> 64)
  let d0  := a0 - t1a; let d2 := a2 - t1m
  let d0s := d0 >>> 1; let d2s := d2 >>> 1
  let u0  := d0s + t1a; let u2 := d2s + t1m
  let qa  := u0 >>> 60; let qm := u2 >>> 60
  let a0p := a0 + qa; let qas := qa <<< 61
  let a2p := a2 + qm; let qms := qm <<< 61
  let s0  : Reg8 := ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  let s1  : Reg8 := ⟨a0, a1, a2, 9#64, a4, a5, a6, a7⟩
  let s2  : Reg8 := ⟨a0, a1, a2, 9#64, t1a, a5, a6, a7⟩
  let s3  : Reg8 := ⟨a0, a1, a2, 9#64, t1a, t1m, a6, a7⟩
  let s4  : Reg8 := ⟨a0, a1, a2, t1b, t1a, t1m, a6, a7⟩
  let s5  : Reg8 := ⟨a0, a1, a2, t1b, t1a, t1m, d0, a7⟩
  let s6  : Reg8 := ⟨a0, a1, a2, t1b, t1a, t1m, d0, d2⟩
  let s7  : Reg8 := ⟨a0, a1, a2, t1b, t1a, t1m, d0s, d2⟩
  let s8  : Reg8 := ⟨a0, a1, a2, t1b, t1a, t1m, d0s, d2s⟩
  let s9  : Reg8 := ⟨a0, a1, a2, t1b, u0, t1m, d0s, d2s⟩
  let s10 : Reg8 := ⟨a0, a1, a2, t1b, u0, u2, d0s, d2s⟩
  let s11 : Reg8 := ⟨a0, a1, a2, t1b, qa, u2, d0s, d2s⟩
  let s12 : Reg8 := ⟨a0, a1, a2, t1b, qa, qm, d0s, d2s⟩
  let s13 : Reg8 := ⟨a0p, a1, a2, t1b, qa, qm, d0s, d2s⟩
  let s14 : Reg8 := ⟨a0p, a1, a2, t1b, qas, qm, d0s, d2s⟩
  let s15 : Reg8 := ⟨a0p, a1, a2p, t1b, qas, qm, d0s, d2s⟩
  let s16 : Reg8 := ⟨a0p, a1, a2p, t1b, qas, qms, d0s, d2s⟩
  let s17 : Reg8 := ⟨gmRed64 a0, a1, a2p, t1b, qas, qms, d0s, d2s⟩
  let s18 : Reg8 := ⟨gmRed64 a0, a1, gmRed64 a2, t1b, qas, qms, d0s, d2s⟩
  have h00 : stepReg8 0x00900693#32 s0 = some s1 :=
    stepReg8_of_decode dec_w00 (by change some ⟨a0, a1, a2, 0#64 + (9#12).signExtend 64, a4, a5, a6, a7⟩ = some s1; rw [imm9_eq])
  exact runReg8_cons h00 <|
    runReg8_cons (stepReg8_of_decode dec_w01 (rfl : stepDec _ s1 = some s2)) <|
    runReg8_cons (stepReg8_of_decode dec_w02 (rfl : stepDec _ s2 = some s3)) <|
    runReg8_cons (stepReg8_of_decode dec_w03 (rfl : stepDec _ s3 = some s4)) <|
    runReg8_cons (stepReg8_of_decode dec_w04 (rfl : stepDec _ s4 = some s5)) <|
    runReg8_cons (stepReg8_of_decode dec_w05 (rfl : stepDec _ s5 = some s6)) <|
    runReg8_cons (stepReg8_of_decode dec_w06 (rfl : stepDec _ s6 = some s7)) <|
    runReg8_cons (stepReg8_of_decode dec_w07 (rfl : stepDec _ s7 = some s8)) <|
    runReg8_cons (stepReg8_of_decode dec_w08 (rfl : stepDec _ s8 = some s9)) <|
    runReg8_cons (stepReg8_of_decode dec_w09 (rfl : stepDec _ s9 = some s10)) <|
    runReg8_cons (stepReg8_of_decode dec_w10 (rfl : stepDec _ s10 = some s11)) <|
    runReg8_cons (stepReg8_of_decode dec_w11 (rfl : stepDec _ s11 = some s12)) <|
    runReg8_cons (stepReg8_of_decode dec_w12 (rfl : stepDec _ s12 = some s13)) <|
    runReg8_cons (stepReg8_of_decode dec_w13 (rfl : stepDec _ s13 = some s14)) <|
    runReg8_cons (stepReg8_of_decode dec_w14 (rfl : stepDec _ s14 = some s15)) <|
    runReg8_cons (stepReg8_of_decode dec_w15 (rfl : stepDec _ s15 = some s16)) <|
    runReg8_cons (stepReg8_of_decode dec_w16 (rfl : stepDec _ s16 = some s17)) <|
    runReg8_cons (stepReg8_of_decode dec_w17 (rfl : stepDec _ s17 = some s18)) rfl

/-- Block 2 (10 insns): finishes `b = (a1 + qb) - (qb <<< 61)`, computes `lo0 = m*a`, `hi0 = mulhu(m,a)`, `lo = lo0 + b`. -/
private theorem runReg8_wcMacBlk2 (a a1 m t1b a4 a5 a6 a7 : BitVec 64) :
    let dbs := (a1 - t1b) >>> 1
    let qb  := (dbs + t1b) >>> 60
    let b   := (a1 + qb) - (qb <<< 61)
    let lo0 := m * a
    let hi0 := BitVec.ofNat 64 ((m.toNat * a.toNat) >>> 64)
    runReg8 wcMacBlk2 ⟨a, a1, m, t1b, a4, a5, a6, a7⟩ =
      some ⟨hi0, lo0 + b, qb <<< 61, qb, dbs, lo0, a6, a7⟩ := by
  let db  := a1 - t1b
  let dbs := db >>> 1
  let ub  := dbs + t1b
  let qb  := ub >>> 60
  let qbs := qb <<< 61
  let a1p := a1 + qb
  let b   := a1p - qbs
  let lo0 := m * a
  let hi0 := BitVec.ofNat 64 ((m.toNat * a.toNat) >>> 64)
  let lo  := lo0 + b
  let s0  : Reg8 := ⟨a, a1, m, t1b, a4, a5, a6, a7⟩
  let s1  : Reg8 := ⟨a, a1, m, t1b, db, a5, a6, a7⟩
  let s2  : Reg8 := ⟨a, a1, m, t1b, db, lo0, a6, a7⟩
  let s3  : Reg8 := ⟨a, a1, m, t1b, dbs, lo0, a6, a7⟩
  let s4  : Reg8 := ⟨a, a1, m, ub, dbs, lo0, a6, a7⟩
  let s5  : Reg8 := ⟨hi0, a1, m, ub, dbs, lo0, a6, a7⟩
  let s6  : Reg8 := ⟨hi0, a1, m, qb, dbs, lo0, a6, a7⟩
  let s7  : Reg8 := ⟨hi0, a1, qbs, qb, dbs, lo0, a6, a7⟩
  let s8  : Reg8 := ⟨hi0, a1p, qbs, qb, dbs, lo0, a6, a7⟩
  let s9  : Reg8 := ⟨hi0, b, qbs, qb, dbs, lo0, a6, a7⟩
  let s10 : Reg8 := ⟨hi0, lo, qbs, qb, dbs, lo0, a6, a7⟩
  exact runReg8_cons (stepReg8_of_decode dec_w18 (rfl : stepDec _ s0 = some s1)) <|
    runReg8_cons (stepReg8_of_decode dec_w19 (rfl : stepDec _ s1 = some s2)) <|
    runReg8_cons (stepReg8_of_decode dec_w20 (rfl : stepDec _ s2 = some s3)) <|
    runReg8_cons (stepReg8_of_decode dec_w21 (rfl : stepDec _ s3 = some s4)) <|
    runReg8_cons (stepReg8_of_decode dec_w22 (rfl : stepDec _ s4 = some s5)) <|
    runReg8_cons (stepReg8_of_decode dec_w23 (rfl : stepDec _ s5 = some s6)) <|
    runReg8_cons (stepReg8_of_decode dec_w24 (rfl : stepDec _ s6 = some s7)) <|
    runReg8_cons (stepReg8_of_decode dec_w25 (rfl : stepDec _ s7 = some s8)) <|
    runReg8_cons (stepReg8_of_decode dec_w26 (rfl : stepDec _ s8 = some s9)) <|
    runReg8_cons (stepReg8_of_decode dec_w27 (rfl : stepDec _ s9 = some s10)) rfl

/-- Block 3 (11 insns): propagates 128-bit add carry and folds `(hi, lo)` into `l0 + l2` and `l1`. -/
private theorem runReg8_wcMacBlk3 (hi0 lo a2 a3 a4 lo0 a6 a7 : BitVec 64) :
    let c   : BitVec 64 := if BitVec.ult lo lo0 then 1#64 else 0#64
    let hi  := hi0 + c
    let p61 := (-1#64) >>> 3
    let l0  := lo &&& p61
    let l1  := ((lo >>> 61) ||| (hi <<< 3)) &&& p61
    let l2  := hi >>> 58
    runReg8 wcMacBlk3 ⟨hi0, lo, a2, a3, a4, lo0, a6, a7⟩ =
      some ⟨l0 + l2, l0, -1#64, l1, p61, hi <<< 3, a6, a7⟩ := by
  let c   : BitVec 64 := if BitVec.ult lo lo0 then 1#64 else 0#64
  let hi  := hi0 + c
  let p61 := (-1#64) >>> 3
  let lo3 := lo >>> 61
  let hi3 := hi <<< 3
  let l0  := lo &&& p61
  let or1 := lo3 ||| hi3
  let l2  := hi >>> 58
  let l1  := or1 &&& p61
  let s02 := l0 + l2
  let s0  : Reg8 := ⟨hi0, lo, a2, a3, a4, lo0, a6, a7⟩
  let s1  : Reg8 := ⟨hi0, lo, -1#64, a3, a4, lo0, a6, a7⟩
  let s2  : Reg8 := ⟨hi0, lo, -1#64, c, a4, lo0, a6, a7⟩
  let s3  : Reg8 := ⟨hi0, lo, -1#64, c, p61, lo0, a6, a7⟩
  let s4  : Reg8 := ⟨hi, lo, -1#64, c, p61, lo0, a6, a7⟩
  let s5  : Reg8 := ⟨hi, lo, -1#64, lo3, p61, lo0, a6, a7⟩
  let s6  : Reg8 := ⟨hi, lo, -1#64, lo3, p61, hi3, a6, a7⟩
  let s7  : Reg8 := ⟨hi, l0, -1#64, lo3, p61, hi3, a6, a7⟩
  let s8  : Reg8 := ⟨hi, l0, -1#64, or1, p61, hi3, a6, a7⟩
  let s9  : Reg8 := ⟨l2, l0, -1#64, or1, p61, hi3, a6, a7⟩
  let s10 : Reg8 := ⟨l2, l0, -1#64, l1, p61, hi3, a6, a7⟩
  let s11 : Reg8 := ⟨s02, l0, -1#64, l1, p61, hi3, a6, a7⟩
  have h28 : stepReg8 0xFFF00613#32 s0 = some s1 :=
    stepReg8_of_decode dec_w28 (by change some ⟨hi0, lo, 0#64 + (-1#12).signExtend 64, a3, a4, lo0, a6, a7⟩ = some s1; rw [immm1_eq])
  exact runReg8_cons h28 <|
    runReg8_cons (stepReg8_of_decode dec_w29 (rfl : stepDec _ s1 = some s2)) <|
    runReg8_cons (stepReg8_of_decode dec_w30 (rfl : stepDec _ s2 = some s3)) <|
    runReg8_cons (stepReg8_of_decode dec_w31 (rfl : stepDec _ s3 = some s4)) <|
    runReg8_cons (stepReg8_of_decode dec_w32 (rfl : stepDec _ s4 = some s5)) <|
    runReg8_cons (stepReg8_of_decode dec_w33 (rfl : stepDec _ s5 = some s6)) <|
    runReg8_cons (stepReg8_of_decode dec_w34 (rfl : stepDec _ s6 = some s7)) <|
    runReg8_cons (stepReg8_of_decode dec_w35 (rfl : stepDec _ s7 = some s8)) <|
    runReg8_cons (stepReg8_of_decode dec_w36 (rfl : stepDec _ s8 = some s9)) <|
    runReg8_cons (stepReg8_of_decode dec_w37 (rfl : stepDec _ s9 = some s10)) <|
    runReg8_cons (stepReg8_of_decode dec_w38 (rfl : stepDec _ s10 = some s11)) rfl

/-- Block 4 (8 insns): computes `sv = s02 + l1` and final Granlund–Montgomery `gmRed64_final sv`. -/
private theorem runReg8_wcMacBlk4 (s02 a1 l1 a4 a5 a6 a7 : BitVec 64) :
    let sv    := s02 + l1
    let magic := ((-1#64) <<< 63) + 5#64
    let qf    := (BitVec.ofNat 64 ((sv.toNat * magic.toNat) >>> 64)) >>> 60
    let qfs   := qf <<< 61
    runReg8 wcMacBlk4 ⟨s02, a1, -1#64, l1, a4, a5, a6, a7⟩ =
      some ⟨gmRed64_final sv, qf - qfs, qfs, l1, a4, a5, a6, a7⟩ := by
  let m1s   := (-1#64) <<< 63
  let sv    := s02 + l1
  let magic := m1s + 5#64
  let qm0   := BitVec.ofNat 64 ((sv.toNat * magic.toNat) >>> 64)
  let qf    := qm0 >>> 60
  let qfs   := qf <<< 61
  let qd    := qf - qfs
  let s0 : Reg8 := ⟨s02, a1, -1#64, l1, a4, a5, a6, a7⟩
  let s1 : Reg8 := ⟨s02, a1, m1s, l1, a4, a5, a6, a7⟩
  let s2 : Reg8 := ⟨sv, a1, m1s, l1, a4, a5, a6, a7⟩
  let s3 : Reg8 := ⟨sv, a1, magic, l1, a4, a5, a6, a7⟩
  let s4 : Reg8 := ⟨sv, qm0, magic, l1, a4, a5, a6, a7⟩
  let s5 : Reg8 := ⟨sv, qf, magic, l1, a4, a5, a6, a7⟩
  let s6 : Reg8 := ⟨sv, qf, qfs, l1, a4, a5, a6, a7⟩
  let s7 : Reg8 := ⟨sv, qd, qfs, l1, a4, a5, a6, a7⟩
  let s8 : Reg8 := ⟨gmRed64_final sv, qd, qfs, l1, a4, a5, a6, a7⟩
  have h41 : stepReg8 0x00560613#32 s2 = some s3 :=
    stepReg8_of_decode dec_w41 (by change some ⟨sv, a1, m1s + (5#12).signExtend 64, l1, a4, a5, a6, a7⟩ = some s3; rw [imm5_eq])
  exact runReg8_cons (stepReg8_of_decode dec_w39 (rfl : stepDec _ s0 = some s1)) <|
    runReg8_cons (stepReg8_of_decode dec_w31 (rfl : stepDec _ s1 = some s2)) <|
    runReg8_cons h41 <|
    runReg8_cons (stepReg8_of_decode dec_w42 (rfl : stepDec _ s3 = some s4)) <|
    runReg8_cons (stepReg8_of_decode dec_w43 (rfl : stepDec _ s4 = some s5)) <|
    runReg8_cons (stepReg8_of_decode dec_w44 (rfl : stepDec _ s5 = some s6)) <|
    runReg8_cons (stepReg8_of_decode dec_w26 (rfl : stepDec _ s6 = some s7)) <|
    runReg8_cons (stepReg8_of_decode dec_w46 (rfl : stepDec _ s7 = some s8)) rfl

private theorem runReg8_wc_mac_block_body (r0 : Reg8) :
    ∃ r', runReg8 rv64_wc_mac_block_body r0 = some r' ∧
      r'.a0 = evalWcMacBlockReg8 r0.a0 r0.a1 r0.a2 := by
  have h12 := runReg8_append
    (runReg8_wcMacBlk1 r0.a0 r0.a1 r0.a2 r0.a3 r0.a4 r0.a5 r0.a6 r0.a7)
    (runReg8_wcMacBlk2 _ _ _ _ _ _ _ _)
  have h123 := runReg8_append h12 (runReg8_wcMacBlk3 _ _ _ _ _ _ _ _)
  have h1234 := runReg8_append h123 (runReg8_wcMacBlk4 _ _ _ _ _ _ _)
  exact ⟨_, h1234, rfl⟩

/-! ### Section 6: Headline Universal Translation-Validation Theorems -/

/-- **Theorem 2 (`rustc_wc_mac_block_valid`):**
    For ALL `(k1, k2, msg : BitVec 64)` (all $2^{192}$ arbitrary 64-bit inputs!) and ALL caller
    register banks (`ra = RET_ADDR`, `a0 = k1`, `a1 = k2`, `a2 = msg`), executing the live
    `rustc 1.100.0` machine code `rv64_wc_mac_block_words` (48 insns, 192 B, 0 relocations,
    0 branches, 0 `divu`/`remu`) via `execCryptoFunc 48` (fuel bound 48 `Stage3Isa.stepStage3` steps) returns cleanly with
    `a0 = BitVec.ofNat 64 (wcMac61 (k1 mod P61) (k2 mod P61) (msg mod P61)).val`. -/
theorem rustc_wc_mac_block_valid (regs : BitVec 5 → BitVec 64) (k1 k2 msg : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = k1)
    (hA1 : regs 11#5 = k2)
    (hA2 : regs 12#5 = msg) :
    let st' := execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)
    st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 =
      BitVec.ofNat 64 (wcMac61 ⟨k1.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨k2.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨msg.toNat % P61, Nat.mod_lt _ (by decide)⟩).val := by
  let r0 : Reg8 := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  have hAg0 : Reg8Agrees r0 regs := by
    intro k hk; unfold isAreg at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl
  rcases runReg8_wc_mac_block_body r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8_refines rv64_wc_mac_block_body r0 r' regs hAg0 hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execCryptoFunc_body_ret rv64_wc_mac_block_body regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel48 : rv64_wc_mac_block_body.length + 1 = 48 := rfl
  rw [hFuel48] at hEx
  dsimp only at hEx ⊢
  rw [rv64_wc_mac_block_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_⟩
  change regGet (execCryptoFunc 48 (mkCryptoCallState (rv64_wc_mac_block_body ++ [0x00008067#32]) regs)).regs 10#5 = _
  rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]
  change r'.a0 = _
  rw [hA0']
  change evalWcMacBlockReg8 (regs 10#5) (regs 11#5) (regs 12#5) = _
  rw [hA0, hA1, hA2]
  exact evalWcMacBlockReg8_exact k1 k2 msg

/-- Frame-preserving refinement of `rustc_wc_mac_block_valid`: additionally proves exact
    data-memory invariance (`st'.mem = init.mem`) and register preservation for every
    non-argument register (`r ∉ {a0..a7}`, covering all C-ABI callee-saved `ra, sp, s0..s11`). -/
theorem rustc_wc_mac_block_valid_frame (regs : BitVec 5 → BitVec 64) (k1 k2 msg : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = k1)
    (hA1 : regs 11#5 = k2)
    (hA2 : regs 12#5 = msg) :
    let init := mkCryptoCallState rv64_wc_mac_block_words regs
    let st' := execCryptoFunc 48 init
    st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 =
      BitVec.ofNat 64 (wcMac61 ⟨k1.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨k2.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨msg.toNat % P61, Nat.mod_lt _ (by decide)⟩).val ∧
    st'.mem = init.mem ∧
    (∀ r : BitVec 5, (r < 10#5 ∨ 17#5 < r) → readReg3 st' r = readReg3 init r) := by
  let r0 : Reg8 := ⟨regs 10#5, regs 11#5, regs 12#5, regs 13#5, regs 14#5, regs 15#5, regs 16#5, regs 17#5⟩
  have hAg0 : Reg8Agrees r0 regs := by
    intro k hk; unfold isAreg at hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rfl
  rcases runReg8_wc_mac_block_body r0 with ⟨r', hRun, hA0'⟩
  rcases runReg8_refines rv64_wc_mac_block_body r0 r' regs hAg0 hRun with ⟨regs', hAlu, hAg', hFr⟩
  have hEx := execCryptoFunc_body_ret rv64_wc_mac_block_body regs regs' (by decide) hRa hAlu (hFr 1#5 (by decide))
  have hFuel48 : rv64_wc_mac_block_body.length + 1 = 48 := rfl
  rw [hFuel48] at hEx
  dsimp only at hEx ⊢
  rw [rv64_wc_mac_block_words_eq]
  refine ⟨hEx.1, hEx.2.1, hEx.2.2.1, ?_, hEx.2.2.2.2, ?_⟩
  · change regGet (execCryptoFunc 48 (mkCryptoCallState (rv64_wc_mac_block_body ++ [0x00008067#32]) regs)).regs 10#5 = _
    rw [hEx.2.2.2.1, ← hAg' 10#5 (by decide)]
    change r'.a0 = _
    rw [hA0']
    change evalWcMacBlockReg8 (regs 10#5) (regs 11#5) (regs 12#5) = _
    rw [hA0, hA1, hA2]
    exact evalWcMacBlockReg8_exact k1 k2 msg
  · intro r hr
    change regGet (execCryptoFunc 48 (mkCryptoCallState (rv64_wc_mac_block_body ++ [0x00008067#32]) regs)).regs r = regGet regs r
    rw [hEx.2.2.2.1]
    have hNotA : isAreg r = false := by
      unfold isAreg
      have hne : ∀ k : BitVec 5, (10#5 ≤ k ∧ k ≤ 17#5) → (r == k) = false := fun k hk => by
        apply beq_false_of_ne; intro heq; subst heq
        rcases hr with hlt | hgt
        · have := BitVec.lt_def.mp hlt; have := BitVec.le_def.mp hk.1; omega
        · have := BitVec.lt_def.mp hgt; have := BitVec.le_def.mp hk.2; omega
      simp only [hne 10#5 ⟨by decide, by decide⟩, hne 11#5 ⟨by decide, by decide⟩,
                 hne 12#5 ⟨by decide, by decide⟩, hne 13#5 ⟨by decide, by decide⟩,
                 hne 14#5 ⟨by decide, by decide⟩, hne 15#5 ⟨by decide, by decide⟩,
                 hne 16#5 ⟨by decide, by decide⟩, hne 17#5 ⟨by decide, by decide⟩, Bool.or_self]
    exact hFr r hNotA

/-- **Canonical-Field Specialization (`rustc_wc_mac_block_valid_fin`):**
    When `k1, k2, msg : Fin P61`, `rv64_wc_mac_block_words` computes the exact field tag
    `BitVec.ofNat 64 (wcMac61 k1 k2 msg).val` directly without extra modular wrappers. -/
theorem rustc_wc_mac_block_valid_fin (regs : BitVec 5 → BitVec 64) (k1 k2 msg : Fin P61)
    (hRa : regs 1#5 = RET_ADDR)
    (hA0 : regs 10#5 = BitVec.ofNat 64 k1.val)
    (hA1 : regs 11#5 = BitVec.ofNat 64 k2.val)
    (hA2 : regs 12#5 = BitVec.ofNat 64 msg.val) :
    let st' := execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words regs)
    st'.pc = RET_ADDR ∧ st'.trapped = false ∧ st'.halted = false ∧
    readReg3 st' 10#5 = BitVec.ofNat 64 (wcMac61 k1 k2 msg).val := by
  have hP61lt : P61 < 2 ^ 64 := by decide
  have hk1 : (BitVec.ofNat 64 k1.val).toNat % P61 = k1.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k1.isLt hP61lt), Nat.mod_eq_of_lt k1.isLt]
  have hk2 : (BitVec.ofNat 64 k2.val).toNat % P61 = k2.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans k2.isLt hP61lt), Nat.mod_eq_of_lt k2.isLt]
  have hm : (BitVec.ofNat 64 msg.val).toNat % P61 = msg.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans msg.isLt hP61lt), Nat.mod_eq_of_lt msg.isLt]
  have h := rustc_wc_mac_block_valid regs _ _ _ hRa hA0 hA1 hA2
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2]
  have fk1 : (⟨(BitVec.ofNat 64 k1.val).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = k1 := Fin.ext hk1
  have fk2 : (⟨(BitVec.ofNat 64 k2.val).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = k2 := Fin.ext hk2
  have fm  : (⟨(BitVec.ofNat 64 msg.val).toNat % P61, Nat.mod_lt _ (by decide)⟩ : Fin P61) = msg := Fin.ext hm
  rw [fk1, fk2, fm]

/-- **Headline Combined Crypto Bundle (`rustc_crypto_bundle_valid`):**
    Single browser-verifiable `nanoda_lib` closure certifying BOTH live `rustc 1.100.0` RV64GC
    cryptographic firmware routines (`rv64_vault_otp_seal_byte` + `rv64_wc_mac_block`,
    50 instructions / 200 bytes, 0 relocations) against `PhysProofISA.ItsCrypto`. -/
theorem rustc_crypto_bundle_valid (regs : BitVec 5 → BitVec 64)
    (msgB keyB : BitVec 8) (k1 k2 msg : BitVec 64)
    (hRa : regs 1#5 = RET_ADDR) :
    let otpRegs := fun r => if r == 10#5 then msgB.zeroExtend 64 else if r == 11#5 then keyB.zeroExtend 64 else regs r
    let macRegs := fun r => if r == 10#5 then k1 else if r == 11#5 then k2 else if r == 12#5 then msg else regs r
    readReg3 (execCryptoFunc 2 (mkCryptoCallState rv64_vault_otp_seal_byte_words otpRegs)) 10#5 = (otpEncrypt msgB keyB).zeroExtend 64 ∧
    readReg3 (execCryptoFunc 48 (mkCryptoCallState rv64_wc_mac_block_words macRegs)) 10#5 =
      BitVec.ofNat 64 (wcMac61 ⟨k1.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨k2.toNat % P61, Nat.mod_lt _ (by decide)⟩
                               ⟨msg.toNat % P61, Nat.mod_lt _ (by decide)⟩).val :=
  ⟨(rustc_vault_otp_seal_byte_valid _ msgB keyB (by simp [hRa]) (by simp) (by simp)).2.2.2.1,
   (rustc_wc_mac_block_valid _ k1 k2 msg (by simp [hRa]) (by simp) (by simp) (by simp)).2.2.2⟩

end PhysProofOS.RustcCryptoValidation
