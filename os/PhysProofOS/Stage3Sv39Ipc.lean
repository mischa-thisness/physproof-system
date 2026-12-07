import PhysProofISA.Rv64Isa
import PhysProofISA.Sv39Mmu
import PhysProofISA.ItsCrypto
import PhysProofISA.Stage3Isa

/-!
# PhysProofOS.Stage3Sv39Ipc — Stage-3 Live Sv39 Virtual Memory, Two-Domain ASID Context Switch & Bare-Metal `F_{2^61 - 1}` Wegman–Carter Authenticated IPC

Mechanically verifies **Stage-3** on top of `PhysProofISA.Stage3Isa` (8-entry hardware-locked PMP +
live 3-level Sv39 MMU + RV64M/W) and `PhysProofISA.ItsCrypto` (Pocklington-certified Mersenne prime
`P61 = 2^61 - 1` Wegman–Carter MAC) with **0 `sorry`**, **0 `Lean.ofReduceBool`**, and
**0 custom axioms** (strictly `⊆ [propext, Classical.choice, Quot.sound]`):

1. **Live 3-Level Sv39 Page Tables in DRAM (`0x8000_8000..0x8000_DFFF`, hardware-locked read-only via `pmp6`):**
   - Domain A (`ASID = 1`, `satp = 0x8000_1000_0008_0008`): maps `VA 0x2000 → PA 0x8000_2000` (`R|X|U|A|D`)
     and `VA 0x3000 → PA 0x8000_3000` (`R|W|U|A|D`).
   - Domain B (`ASID = 2`, `satp = 0x8000_2000_0008_000B`): maps `VA 0x4000 → PA 0x8000_4000` (`R|X|U|A|D`),
     `VA 0x5000 → PA 0x8000_5000` (`R|W|U|A|D`), leaves Domain A's `VA 0x3000` **unmapped (`0`)**, and
     deliberately installs an **adversarial PTE** mapping `VA 0x1000 → PA 0x8000_1000` (Secret Vault!)
     to demonstrate live Sv39-vs-PMP defense-in-depth (`mcause = 13` Page Fault vs `mcause = 5` Access Fault).
2. **Bare-Metal RV64M `F_{2^61 - 1}` Wegman–Carter Authenticated IPC & Scrubbed ASID Context Switch:**
   - Domain A (`domAPayload`, 8 insns / 32 B) writes `0x5EED_CAFE` to its virtual data page `VA 0x3000`,
     loads it back, and invokes `SYS_IPC_SEND_MAC (a7 = 3)`.
   - M-mode computes exact `tag = (k1 * msg + k2) mod (2^61 - 1)` in real RV64M `mul`/`mulhu` +
     Mersenne-61 fold instructions, stores `(msg, tag)` in Vault IPC mailbox (`0x8000_1040..0x8000_104F`),
     emits `"IPC_"`, scrubs all dirty GPRs (`allRegsZero3`), switches `satp` to `SATP_DOMB` + `sfence.vma`,
     and `mret`s to Domain B at virtual PC `0x4000`.
   - Domain B (`domBPayload`, 12 insns / 48 B) verifies the authentic packet (`"MAC_"`), writes the status
     to its own virtual data page `VA 0x5000`, tests a 1-bit tampered message `msg ^^^ 1` (`"REJ_"`),
     probes Domain A's unmapped `VA 0x3000` (Sv39 Load Page Fault `mcause = 13`, `"MMU_"`), and probes the
     adversarial Vault PTE `VA 0x1000` (PMP1 Load Access Fault `mcause = 5`, `"OK\n"`, `wfi`).
   - Total UART0 stream: `"IPC_MAC_REJ_MMU_OK\n"` (19 bytes).
3. **Baseline vs. Superoptimized Stage-3 ROMs & Universal Theorems:**
   - `bootStage3BaselineRom` (275 insns / 1100 B) and `bootStage3SuperoptRom` (193 insns / 772 B, `-29.8%` size).
   - `rv64m_mersenne61_mac_exact`: universal algebraic proof that the RV64M `mul`/`mulhu` Mersenne-61 fold
     matches `PhysProofISA.ItsCrypto.wcMac61` for ALL `k1, k2, m : Fin P61`.
   - `stage3_sv39_cross_domain_page_fault`: universal proof over all 4,096 byte addresses `0x3000..0x3FFF`.
   - `stage3_pmp_blocks_adversarial_vault_pte`: universal proof over all 4,096 byte addresses `0x1000..0x1FFF`.
-/

namespace PhysProofOS.Stage3Sv39Ipc

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.ItsCrypto
open PhysProofISA.Stage3Isa

/-! ### Section 1: Stage-3 Vault, Sv39 `satp`, PTE & Syscall Constants -/

/-- Stage-3 M-mode Secret Vault (`pmp1`, `0x8000_1000..0x8000_1FFF`) slot addresses. -/
def STAGE3_VAULT_CANARY_ADDR : BitVec 64 := 0x80001000#64
def STAGE3_VAULT_K1_ADDR     : BitVec 64 := 0x80001020#64
def STAGE3_VAULT_K2_ADDR     : BitVec 64 := 0x80001028#64
def STAGE3_IPC_MSG_ADDR      : BitVec 64 := 0x80001040#64
def STAGE3_IPC_TAG_ADDR      : BitVec 64 := 0x80001048#64

/-- Concrete 61-bit Wegman–Carter keys (`k1, k2 < P61 = 2^61 - 1`) seeded into the Secret Vault
    at boot, chosen so `k1 * msg ≥ 2^64` (exercising live RV64M `mulhu` 128-bit reduction). -/
def STAGE3_WC_K1   : BitVec 64 := 0x13370000000005A5#64
def STAGE3_WC_K2   : BitVec 64 := 0x0CAFE000000003C3#64
def STAGE3_IPC_MSG : BitVec 64 := 0x000000005EEDCAFE#64
def STAGE3_IPC_TAG : BitVec 64 := 0x0341E2180D3B28B5#64

def STAGE3_WC_K1_FIN   : Fin P61 := ⟨STAGE3_WC_K1.toNat, by decide⟩
def STAGE3_WC_K2_FIN   : Fin P61 := ⟨STAGE3_WC_K2.toNat, by decide⟩
def STAGE3_IPC_MSG_FIN : Fin P61 := ⟨STAGE3_IPC_MSG.toNat, by decide⟩

/-- Stage-3 IPC `ECALL` syscall ABI numbers (`a7`). -/
def SYS_IPC_SEND_MAC   : BitVec 64 := 3#64
def SYS_IPC_VERIFY_MAC : BitVec 64 := 4#64

/-- Stage-3 Sv39 `satp` roots (`MODE = 8`, `ASID = 1` for Domain A, `ASID = 2` for Domain B). -/
def SATP_DOMA : BitVec 64 := (8#64 <<< 60) ||| (1#64 <<< 44) ||| 0x80008#64
def SATP_DOMB : BitVec 64 := (8#64 <<< 60) ||| (2#64 <<< 44) ||| 0x8000B#64

/-- Physical addresses of the 3-level Sv39 page tables inside `pmp6` (`0x8000_8000..0x8000_FFFF`). -/
def DOMA_L2_ADDR : BitVec 64 := 0x80008000#64
def DOMA_L1_ADDR : BitVec 64 := 0x80009000#64
def DOMA_L0_ADDR : BitVec 64 := 0x8000A000#64
def DOMB_L2_ADDR : BitVec 64 := 0x8000B000#64
def DOMB_L1_ADDR : BitVec 64 := 0x8000C000#64
def DOMB_L0_ADDR : BitVec 64 := 0x8000D000#64

/-- Exact 64-bit Sv39 PTE values written by M-mode before locking `STAGE3_PMPCFG0`. -/
def PTE_DOMA_L2        : BitVec 64 := (0x80009#64 <<< 10) ||| 0x01#64  -- 0x2000_2401
def PTE_DOMA_L1        : BitVec 64 := (0x8000A#64 <<< 10) ||| 0x01#64  -- 0x2000_2801
def PTE_DOMA_CODE      : BitVec 64 := (0x80002#64 <<< 10) ||| 0xDB#64  -- 0x2000_08DB (V|R|X|U|A|D)
def PTE_DOMA_DATA      : BitVec 64 := (0x80003#64 <<< 10) ||| 0xD7#64  -- 0x2000_0CD7 (V|R|W|U|A|D)
def PTE_DOMB_L2        : BitVec 64 := (0x8000C#64 <<< 10) ||| 0x01#64  -- 0x2000_3001
def PTE_DOMB_L1        : BitVec 64 := (0x8000D#64 <<< 10) ||| 0x01#64  -- 0x2000_3401
def PTE_DOMB_ADV_VAULT : BitVec 64 := (0x80001#64 <<< 10) ||| 0xD7#64  -- 0x2000_04D7 (adversarial Vault!)
def PTE_DOMB_CODE      : BitVec 64 := (0x80004#64 <<< 10) ||| 0xDB#64  -- 0x2000_10DB (V|R|X|U|A|D)
def PTE_DOMB_DATA      : BitVec 64 := (0x80005#64 <<< 10) ||| 0xD7#64  -- 0x2000_14D7 (V|R|W|U|A|D)

/-- Stage-3 Domain A & Domain B virtual addresses. -/
def DOMA_VA_CODE      : BitVec 64 := 0x2000#64
def DOMA_VA_DATA      : BitVec 64 := 0x3000#64
def DOMB_VA_CODE      : BitVec 64 := 0x4000#64
def DOMB_VA_DATA      : BitVec 64 := 0x5000#64
def DOMB_VA_ADV_VAULT : BitVec 64 := 0x1000#64

-- RISC-V ABI register indices
private def x0 : BitVec 5 := 0#5
private def ra : BitVec 5 := 1#5
private def t0 : BitVec 5 := 5#5
private def t1 : BitVec 5 := 6#5
private def t2 : BitVec 5 := 7#5
private def a0 : BitVec 5 := 10#5
private def a1 : BitVec 5 := 11#5
private def a2 : BitVec 5 := 12#5
private def a3 : BitVec 5 := 13#5
private def a4 : BitVec 5 := 14#5
private def a5 : BitVec 5 := 15#5
private def a6 : BitVec 5 := 16#5
private def a7 : BitVec 5 := 17#5
private def t3 : BitVec 5 := 28#5
private def t4 : BitVec 5 := 29#5
private def t5 : BitVec 5 := 30#5
private def t6 : BitVec 5 := 31#5

/-! ### Section 2: Exact RV64M `F_{2^61 - 1}` Wegman–Carter MAC Fold Equivalence -/

/-- Exact bit-vector mirror of the 13-instruction RV64M (`mul`/`mulhu`) Mersenne-61 MAC kernel
    executed inside `bootStage3BaselineRom` and `bootStage3SuperoptRom`. -/
def rv64mMersenne61Mac (k1 k2 m : BitVec 64) : BitVec 64 :=
  let p61   : BitVec 64 := (-1#64) >>> 3
  let lo    : BitVec 64 := k1 * m
  let hi    : BitVec 64 := BitVec.ofNat 64 ((k1.toNat * m.toNat) >>> 64)
  let upper : BitVec 64 := (hi <<< 3) ||| (lo >>> 61)
  let loLo  : BitVec 64 := lo &&& p61
  let s2    : BitVec 64 := loLo + upper + k2
  let f     : BitVec 64 := (s2 &&& p61) + (s2 >>> 61)
  if BitVec.ult f p61 then f else f - p61

private theorem bv64_shift3_or_small (a b : BitVec 64) (_ha : a.toNat < 2 ^ 58) (hb : b.toNat < 8) :
    ((a <<< 3) ||| b) = BitVec.ofNat 64 (a.toNat * 8 + b.toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
             decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · simp only [h3, decide_true, Bool.not_true, Bool.false_and, Bool.false_or]
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hmod : b.toNat / 2 ^ i % 2 = (a.toNat * 8 + b.toNat) / 2 ^ i % 2 := by
      rcases hpow with rfl | rfl | rfl <;> omega
    rw [hmod]
  · have hge : 3 ≤ i := by omega
    have hb0 : b.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have hpow : 8 ≤ 2 ^ i := by
        have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        omega
      exact Nat.testBit_lt_two_pow (by omega)
    simp only [h3, decide_false, Bool.not_false, Bool.true_and, hb0, Bool.or_false]
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow_split : 2 ^ i = 8 * 2 ^ (i - 3) := by
      have : i = 3 + (i - 3) := by omega
      conv => lhs; rw [this, Nat.pow_add]
    have hdiv : (a.toNat * 8 + b.toNat) / 2 ^ i = a.toNat / 2 ^ (i - 3) := by
      rw [hpow_split, ← Nat.div_div_eq_div_mul]
      have hdiv8 : (a.toNat * 8 + b.toNat) / 8 = a.toNat := by omega
      rw [hdiv8]
    rw [hdiv]

/-- Universal algebraic equivalence: for ALL keys `k1, k2 : Fin P61` and ALL messages
    `m : Fin P61`, the exact RV64M `mul`/`mulhu` + Mersenne-61 fold routine computes
    `(wcMac61 k1 k2 m).val` identically. -/
theorem rv64m_mersenne61_mac_exact (k1 k2 m : Fin P61) :
    (rv64mMersenne61Mac (BitVec.ofNat 64 k1.val) (BitVec.ofNat 64 k2.val) (BitVec.ofNat 64 m.val)).toNat =
      (wcMac61 k1 k2 m).val := by
  have hP61val : P61 = 2 ^ 61 - 1 := rfl
  have hk1_lt : k1.val < 2 ^ 61 - 1 := k1.isLt
  have hk2_lt : k2.val < 2 ^ 61 - 1 := k2.isLt
  have hm_lt  : m.val  < 2 ^ 61 - 1 := m.isLt
  have hp61_eq : (((-1#64) >>> 3) : BitVec 64).toNat = 2 ^ 61 - 1 := by decide
  have hk1_bv : (BitVec.ofNat 64 k1.val).toNat = k1.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hk2_bv : (BitVec.ofNat 64 k2.val).toNat = k2.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hm_bv : (BitVec.ofNat 64 m.val).toNat = m.val := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let p61   : BitVec 64 := (-1#64) >>> 3
  let lo    : BitVec 64 := BitVec.ofNat 64 k1.val * BitVec.ofNat 64 m.val
  let hi    : BitVec 64 := BitVec.ofNat 64 (((BitVec.ofNat 64 k1.val).toNat * (BitVec.ofNat 64 m.val).toNat) >>> 64)
  let upper : BitVec 64 := (hi <<< 3) ||| (lo >>> 61)
  let loLo  : BitVec 64 := lo &&& p61
  let s2    : BitVec 64 := loLo + upper + BitVec.ofNat 64 k2.val
  let f     : BitVec 64 := (s2 &&& p61) + (s2 >>> 61)
  change (if BitVec.ult f p61 then f else f - p61).toNat = ((k1.val * m.val) % P61 + k2.val) % P61
  have hprod_le : k1.val * m.val ≤ (2 ^ 61 - 2) * (2 ^ 61 - 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlo_toNat : lo.toNat = (k1.val * m.val) % 2 ^ 64 := by
    simp only [lo, BitVec.toNat_mul, hk1_bv, hm_bv]
  have hhi_toNat : hi.toNat = (k1.val * m.val) / 2 ^ 64 := by
    simp only [hi, hk1_bv, hm_bv, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    have hlt64 : k1.val * m.val / 2 ^ 64 < 2 ^ 64 := by
      have : (2 ^ 61 - 2) * (2 ^ 61 - 2) < 2 ^ 64 * 2 ^ 64 := by decide
      exact Nat.div_lt_of_lt_mul (by omega)
    exact Nat.mod_eq_of_lt hlt64
  have hhi_lt58 : hi.toNat < 2 ^ 58 := by
    rw [hhi_toNat]
    have : (2 ^ 61 - 2) * (2 ^ 61 - 2) < 2 ^ 58 * 2 ^ 64 := by decide
    exact Nat.div_lt_of_lt_mul (by omega)
  have hlo_hi_lt8 : (lo >>> 61).toNat < 8 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := lo.isLt
    omega
  have hupper_toNat : upper.toNat = (k1.val * m.val) / 2 ^ 61 := by
    have hor : upper = BitVec.ofNat 64 (hi.toNat * 8 + (lo >>> 61).toNat) :=
      bv64_shift3_or_small hi (lo >>> 61) hhi_lt58 hlo_hi_lt8
    rw [hor, BitVec.toNat_ofNat]
    have hlt64 : hi.toNat * 8 + (lo >>> 61).toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhi_toNat, hlo_toNat]
    have hdiv64 : k1.val * m.val = (k1.val * m.val / 2 ^ 64) * 2 ^ 64 + (k1.val * m.val) % 2 ^ 64 := by
      have := Nat.div_add_mod (k1.val * m.val) (2 ^ 64); omega
    omega
  have hupper_le : upper.toNat ≤ 2 ^ 61 - 4 := by
    rw [hupper_toNat]
    have hbound : (2 ^ 61 - 2) * (2 ^ 61 - 2) / 2 ^ 61 = 2 ^ 61 - 4 := by decide
    exact Nat.le_trans (Nat.div_le_div_right hprod_le) (Nat.le_of_eq hbound)
  have hloLo_toNat : loLo.toNat = (k1.val * m.val) % 2 ^ 61 := by
    simp only [loLo, BitVec.toNat_and, p61, hp61_eq]
    rw [Nat.and_two_pow_sub_one_eq_mod, hlo_toNat]
    have hdiv64 : k1.val * m.val = (k1.val * m.val / 2 ^ 64) * 2 ^ 64 + (k1.val * m.val) % 2 ^ 64 := by
      have := Nat.div_add_mod (k1.val * m.val) (2 ^ 64); omega
    omega
  have hloLo_lt : loLo.toNat < 2 ^ 61 := by
    rw [hloLo_toNat]; exact Nat.mod_lt _ (by decide)
  have hs2_toNat : s2.toNat = loLo.toNat + upper.toNat + k2.val := by
    simp only [s2, BitVec.toNat_add, hk2_bv]
    have h1 : loLo.toNat + upper.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : loLo.toNat + upper.toNat + k2.val < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt h2
  have hs2_le : s2.toNat ≤ 3 * 2 ^ 61 - 7 := by omega
  have hprod_eq : k1.val * m.val = upper.toNat * 2 ^ 61 + loLo.toNat := by
    rw [hupper_toNat, hloLo_toNat]
    have := Nat.div_add_mod (k1.val * m.val) (2 ^ 61); omega
  have hs2_mod : (k1.val * m.val + k2.val) % P61 = s2.toNat % P61 := by
    have hsum : k1.val * m.val + k2.val = s2.toNat + upper.toNat * P61 := by
      rw [hprod_eq, hs2_toNat]
      show upper.toNat * 2 ^ 61 + loLo.toNat + k2.val = loLo.toNat + upper.toNat + k2.val + upper.toNat * (2 ^ 61 - 1)
      omega
    rw [hsum, Nat.add_mul_mod_self_right]
  have hf_toNat : f.toNat = s2.toNat % 2 ^ 61 + s2.toNat / 2 ^ 61 := by
    simp only [f, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight,
               p61, hp61_eq, Nat.shiftRight_eq_div_pow]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hlt64 : s2.toNat % 2 ^ 61 + s2.toNat / 2 ^ 61 < 2 ^ 64 := by omega
    exact Nat.mod_eq_of_lt hlt64
  have hf_le : f.toNat ≤ 2 ^ 61 := by omega
  have hf_mod : s2.toNat % P61 = f.toNat % P61 := by
    have hsplit : s2.toNat = f.toNat + (s2.toNat / 2 ^ 61) * P61 := by
      have := Nat.div_add_mod s2.toNat (2 ^ 61)
      rw [hf_toNat]
      show s2.toNat = s2.toNat % 2 ^ 61 + s2.toNat / 2 ^ 61 + s2.toNat / 2 ^ 61 * (2 ^ 61 - 1)
      omega
    rw [hsplit, Nat.add_mul_mod_self_right]
  have hgoal_mod : ((k1.val * m.val) % P61 + k2.val) % P61 = f.toNat % P61 := by
    rw [Nat.mod_add_mod, hs2_mod, hf_mod]
  rw [hgoal_mod]
  by_cases hlt : f.toNat < P61
  · have hult : BitVec.ult f p61 = true := by
      simp only [BitVec.ult, p61, hp61_eq, decide_eq_true_eq]; omega
    rw [hult]
    simp only [↓reduceIte, Nat.mod_eq_of_lt hlt]
  · have hult : BitVec.ult f p61 = false := by
      simp only [BitVec.ult, p61, hp61_eq, decide_eq_false_iff_not]; omega
    rw [hult]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, p61, hp61_eq]
    have hsub : (2 ^ 64 - (2 ^ 61 - 1) + f.toNat) % 2 ^ 64 = f.toNat - (2 ^ 61 - 1) := by omega
    rw [hsub]
    have hf_ge : P61 ≤ f.toNat := by omega
    have hf_sub_lt : f.toNat - P61 < P61 := by omega
    have hf_eq : f.toNat = (f.toNat - P61) + P61 := by omega
    conv => rhs; rw [hf_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hf_sub_lt]
    rfl

theorem stage3_ipc_tag_eq_wcMac61 :
    STAGE3_IPC_TAG.toNat = (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_IPC_MSG_FIN).val := by
  decide

/-! ### Section 3: Universal Sv39 Cross-Domain Isolation & Adversarial Vault PTE Defense-in-Depth -/

/-- Domain B 3-level Sv39 page-table invariant established in `pmp6` before locking `pmpcfg0`:
    - `L2[0]` (`0x8000_B000`) → `L1` (`0x8000_C000`)
    - `L1[0]` (`0x8000_C000`) → `L0` (`0x8000_D000`)
    - `L0[1]` (`0x8000_D008`) = `PTE_DOMB_ADV_VAULT` (adversarial PTE mapping `VA 0x1000 → PA 0x8000_1000`!)
    - `L0[3]` (`0x8000_D018`) = `0` (Domain A's `VA 0x3000` unmapped) -/
def stage3DomBPtValid (st : Stage3State) : Prop :=
  readU64 st.mem DOMB_L2_ADDR = PTE_DOMB_L2 ∧
  readU64 st.mem DOMB_L1_ADDR = PTE_DOMB_L1 ∧
  readU64 st.mem (DOMB_L0_ADDR + 8#64) = PTE_DOMB_ADV_VAULT ∧
  readU64 st.mem (DOMB_L0_ADDR + 24#64) = 0#64

/-- Universal Theorem (`stage3_sv39_cross_domain_page_fault`):
    In Domain B (`privMode = PRIV_U`, `satp = SATP_DOMB`) under active Stage-3 PMP and Domain B's
    Sv39 page table, EVERY byte address `va ∈ [0x3000, 0x3FFF]` (Domain A's virtual data page)
    unconditionally traps at the Sv39 MMU layer with `.pageFault` (`mcause = 13/15/12`) for ALL
    access widths and ALL access modes. -/
theorem stage3_sv39_cross_domain_page_fault (st : Stage3State) (va : BitVec 64)
    (width : Nat) (acc : MemAccess)
    (hPmp : stage3PmpActive st)
    (hPt : stage3DomBPtValid st)
    (hU : st.privMode = PRIV_U)
    (hSatp : st.satp = SATP_DOMB)
    (hLo : 0x3000#64 ≤ va) (hHi : va ≤ 0x3FFF#64) :
    translateStage3 st va width acc = .pageFault := by
  have hvaNat : 0x3000 ≤ va.toNat ∧ va.toNat ≤ 0x3FFF := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hLo hHi; omega
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by omega)
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    simpa [hb38, htop]
  have hvpn2 : va.extractLsb' 30 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn0 : va.extractLsb' 12 9 = 3#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases hPt with ⟨hl2, hl1, _, hl0⟩
  have hptw2 : (pmpAllow8Range st PRIV_S 0x8000B000#64 8 PMP_R && inDramRange 0x8000B000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw1 : (pmpAllow8Range st PRIV_S 0x8000C000#64 8 PMP_R && inDramRange 0x8000C000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw0 : (pmpAllow8Range st PRIV_S 0x8000D018#64 8 PMP_R && inDramRange 0x8000D018#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hstep :
    (match
      (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
        TransResult.ok va
      else if satpMode st.satp != SATP_MODE_SV39 then
        TransResult.accessFault
      else if !isCanonicalSv39 va then
        TransResult.pageFault
      else
        let mstatusSum := st.mstatus.getLsbD 18
        let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
        let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
        let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
        if !(pmpAllow8Range st PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then
          TransResult.accessFault
        else
          let pte2 := readU64 st.mem pteAddr2
          if !pteValid pte2 || pteReservedRW pte2 then TransResult.pageFault
          else if pteIsLeaf pte2 then
            if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
            else if !pteAllowsHw st.privMode mstatusSum pte2 acc then TransResult.pageFault
            else
              let ppn64 : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
              TransResult.ok ((ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
          else
            let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
            let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
            let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
            if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
              TransResult.accessFault
            else
              let pte1 := readU64 st.mem pteAddr1
              if !pteValid pte1 || pteReservedRW pte1 then TransResult.pageFault
              else if pteIsLeaf pte1 then
                if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
                else if !pteAllowsHw st.privMode mstatusSum pte1 acc then TransResult.pageFault
                else
                  let ppn64 : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
                  TransResult.ok ((ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
              else
                let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
                let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
                let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
                if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
                  TransResult.accessFault
                else
                  let pte0 := readU64 st.mem pteAddr0
                  if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                  else if !pteAllowsHw st.privMode mstatusSum pte0 acc then TransResult.pageFault
                  else
                    let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                    TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
    with
    | TransResult.ok pa       => if pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
    | TransResult.pageFault   => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault) = TransResult.pageFault := by
    simp only [hU, hSatp, hCan, hvpn2, hvpn1, hvpn0]
    have hsatp_m : (PRIV_U == PRIV_M || satpMode SATP_DOMB == SATP_MODE_BARE) = false := by decide
    have hsatp_sv : (satpMode SATP_DOMB != SATP_MODE_SV39) = false := by decide
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    simp only [hsatp_m, hsatp_sv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha2, hptw2]
    have hl2' : readU64 st.mem 0x8000B000#64 = PTE_DOMB_L2 := hl2
    rw [hl2']
    have h2v : (!pteValid PTE_DOMB_L2 || pteReservedRW PTE_DOMB_L2) = false := by decide
    have h2l : pteIsLeaf PTE_DOMB_L2 = false := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    simp only [h2v, h2l, Bool.false_eq_true, ↓reduceIte, ha1, hptw1, Bool.not_true]
    have hl1' : readU64 st.mem 0x8000C000#64 = PTE_DOMB_L1 := hl1
    rw [hl1']
    have h1v : (!pteValid PTE_DOMB_L1 || pteReservedRW PTE_DOMB_L1) = false := by decide
    have h1l : pteIsLeaf PTE_DOMB_L1 = false := by decide
    have ha0' : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + ((3#9).zeroExtend 64 <<< 3) = 0x8000D018#64 := by decide
    simp only [h1v, h1l, Bool.false_eq_true, ↓reduceIte, ha0', hptw0, Bool.not_true]
    have hl0' : readU64 st.mem 0x8000D018#64 = 0#64 := hl0
    rw [hl0']
    have h0inv : (!pteValid 0#64 || pteReservedRW 0#64 || !pteIsLeaf 0#64) = true := by decide
    simp only [h0inv, ↓reduceIte]
  exact hstep

/-- Universal Defense-in-Depth Theorem (`stage3_pmp_blocks_adversarial_vault_pte`):
    In Domain B (`privMode = PRIV_U`, `satp = SATP_DOMB`), EVEN WITH the adversarial Sv39 PTE
    mapping `VA 0x1000..0x1FFF → PA 0x8000_1000..0x8000_1FFF` (Secret Vault!) with `V|R|W|U|A|D`,
    hardware-locked `pmp1` unconditionally blocks EVERY `.read` and `.write` access of width
    `1, 2, 4, 8` across ALL 4,096 byte addresses `0x1000..0x1FFF` with `.accessFault` (`mcause = 5/7`),
    and `.exec` faults at Sv39 with `.pageFault` (`mcause = 12`). -/
theorem stage3_pmp_blocks_adversarial_vault_pte (st : Stage3State) (va : BitVec 64)
    (width : Nat) (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (acc : MemAccess)
    (hPmp : stage3PmpActive st)
    (hPt : stage3DomBPtValid st)
    (hU : st.privMode = PRIV_U)
    (hSatp : st.satp = SATP_DOMB)
    (hLo : 0x1000#64 ≤ va) (hHi : va ≤ 0x1FFF#64) :
    translateStage3 st va width acc =
      (match acc with | .exec => .pageFault | _ => .accessFault) := by
  have hvaNat : 0x1000 ≤ va.toNat ∧ va.toNat ≤ 0x1FFF := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat] at hLo hHi; omega
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (by omega)
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
    simpa [hb38, htop]
  have hvpn2 : va.extractLsb' 30 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hvpn0 : va.extractLsb' 12 9 = 1#9 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hPmpOrig := hPmp
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases hPt with ⟨hl2, hl1, hl0, _⟩
  have hptw2 : (pmpAllow8Range st PRIV_S 0x8000B000#64 8 PMP_R && inDramRange 0x8000B000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw1 : (pmpAllow8Range st PRIV_S 0x8000C000#64 8 PMP_R && inDramRange 0x8000C000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw0 : (pmpAllow8Range st PRIV_S 0x8000D008#64 8 PMP_R && inDramRange 0x8000D008#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  let pa : BitVec 64 := (((ptePpn PTE_DOMB_ADV_VAULT).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)
  have hpaInVault : inVault pa = true := by
    have hbase : (((ptePpn PTE_DOMB_ADV_VAULT).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) = 0x80001000#64 := by decide
    have hva_lo : (va &&& 0xFFF#64).toNat = va.toNat % 4096 := by
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
      exact Nat.and_two_pow_sub_one_eq_mod va.toNat 12
    have hpa_eq : pa = BitVec.ofNat 64 (0x80001000 + va.toNat % 4096) := by
      have hpa0 : pa = 0x80001000#64 ||| (va &&& 0xFFF#64) :=
        congrArg (· ||| (va &&& 0xFFF#64)) hbase
      rw [hpa0]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      by_cases h12 : i < 12
      · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
                        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
        have hbase0 : Nat.testBit 0x80001000 i = false := by
          rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl |
                               rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hbase0, Bool.false_or, BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
            hva_lo, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hmod : va.toNat % 4096 / 2 ^ i % 2 = (0x80001000 + va.toNat % 4096) / 2 ^ i % 2 := by
          rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl |
                               rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [hmod]
      · have hlo0 : (va &&& 0xFFF#64).getLsbD i = false := by
          rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hva_lo]
          have hpow : 4096 ≤ 2 ^ i := by
            have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega
          exact Nat.testBit_lt_two_pow (by omega)
        rw [hlo0, Bool.or_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow_split : 2 ^ i = 4096 * 2 ^ (i - 12) := by
          have : i = 12 + (i - 12) := by omega
          conv => lhs; rw [this, Nat.pow_add]
        have hdiv : (0x80001000 + va.toNat % 4096) / 2 ^ i = 0x80001000 / 2 ^ i := by
          rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have h1 : (0x80001000 + va.toNat % 4096) / 4096 = 0x80001000 / 4096 := by omega
          rw [h1]
        rw [hdiv]
    rw [hpa_eq]
    unfold inVault
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]
    omega
  have hPmpDeny : ∀ a' : MemAccess, pmpAllow8Range st PRIV_U pa width (accessToPmpMask a') = false := by
    intro a'
    have hb : pmpAllow8 st PRIV_U pa (accessToPmpMask a') = false := by
      apply stage3_pmp_denies_rom_and_vault st PRIV_U hPmpOrig (by decide) pa (accessToPmpMask a')
      · cases a' <;> simp [accessToPmpMask]
      · exact Or.inr hpaInVault
    rcases hWidth with rfl | rfl | rfl | rfl <;> simp [pmpAllow8Range, hb]
  have hstep :
    (match
      (if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
        TransResult.ok va
      else if satpMode st.satp != SATP_MODE_SV39 then
        TransResult.accessFault
      else if !isCanonicalSv39 va then
        TransResult.pageFault
      else
        let mstatusSum := st.mstatus.getLsbD 18
        let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
        let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
        let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
        if !(pmpAllow8Range st PRIV_S pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then
          TransResult.accessFault
        else
          let pte2 := readU64 st.mem pteAddr2
          if !pteValid pte2 || pteReservedRW pte2 then TransResult.pageFault
          else if pteIsLeaf pte2 then
            if (ptePpn pte2).extractLsb' 0 18 != 0#18 then TransResult.pageFault
            else if !pteAllowsHw st.privMode mstatusSum pte2 acc then TransResult.pageFault
            else
              let ppn64 : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
              TransResult.ok ((ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
          else
            let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
            let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
            let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
            if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
              TransResult.accessFault
            else
              let pte1 := readU64 st.mem pteAddr1
              if !pteValid pte1 || pteReservedRW pte1 then TransResult.pageFault
              else if pteIsLeaf pte1 then
                if (ptePpn pte1).extractLsb' 0 9 != 0#9 then TransResult.pageFault
                else if !pteAllowsHw st.privMode mstatusSum pte1 acc then TransResult.pageFault
                else
                  let ppn64 : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
                  TransResult.ok ((ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
              else
                let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
                let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
                let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
                if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
                  TransResult.accessFault
                else
                  let pte0 := readU64 st.mem pteAddr0
                  if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                  else if !pteAllowsHw st.privMode mstatusSum pte0 acc then TransResult.pageFault
                  else
                    let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                    TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
    with
    | TransResult.ok pa'      => if pmpAllow8Range st st.privMode pa' width (accessToPmpMask acc) then TransResult.ok pa' else TransResult.accessFault
    | TransResult.pageFault   => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault) =
    (match acc with | .exec => TransResult.pageFault | _ => TransResult.accessFault) := by
    simp only [hU, hSatp, hCan, hvpn2, hvpn1, hvpn0]
    have hsatp_m : (PRIV_U == PRIV_M || satpMode SATP_DOMB == SATP_MODE_BARE) = false := by decide
    have hsatp_sv : (satpMode SATP_DOMB != SATP_MODE_SV39) = false := by decide
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    simp only [hsatp_m, hsatp_sv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha2, hptw2]
    have hl2' : readU64 st.mem 0x8000B000#64 = PTE_DOMB_L2 := hl2
    rw [hl2']
    have h2v : (!pteValid PTE_DOMB_L2 || pteReservedRW PTE_DOMB_L2) = false := by decide
    have h2l : pteIsLeaf PTE_DOMB_L2 = false := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    simp only [h2v, h2l, Bool.false_eq_true, ↓reduceIte, ha1, hptw1, Bool.not_true]
    have hl1' : readU64 st.mem 0x8000C000#64 = PTE_DOMB_L1 := hl1
    rw [hl1']
    have h1v : (!pteValid PTE_DOMB_L1 || pteReservedRW PTE_DOMB_L1) = false := by decide
    have h1l : pteIsLeaf PTE_DOMB_L1 = false := by decide
    have ha0' : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + ((1#9).zeroExtend 64 <<< 3) = 0x8000D008#64 := by decide
    simp only [h1v, h1l, Bool.false_eq_true, ↓reduceIte, ha0', hptw0, Bool.not_true]
    have hl0' : readU64 st.mem 0x8000D008#64 = PTE_DOMB_ADV_VAULT := hl0
    rw [hl0']
    have h0v : (!pteValid PTE_DOMB_ADV_VAULT || pteReservedRW PTE_DOMB_ADV_VAULT || !pteIsLeaf PTE_DOMB_ADV_VAULT) = false := by decide
    simp only [h0v, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | read =>
      have hall : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) PTE_DOMB_ADV_VAULT .read = true := by
        cases st.mstatus.getLsbD 18 <;> decide
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (if pmpAllow8Range st PRIV_U pa width (accessToPmpMask .read) = true then TransResult.ok pa else TransResult.accessFault) = TransResult.accessFault
      simp [hPmpDeny]
    | write =>
      have hall : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) PTE_DOMB_ADV_VAULT .write = true := by
        cases st.mstatus.getLsbD 18 <;> decide
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (if pmpAllow8Range st PRIV_U pa width (accessToPmpMask .write) = true then TransResult.ok pa else TransResult.accessFault) = TransResult.accessFault
      simp [hPmpDeny]
    | exec =>
      have hall : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) PTE_DOMB_ADV_VAULT .exec = false := by
        cases st.mstatus.getLsbD 18 <;> decide
      simp only [hall, Bool.not_false, ↓reduceIte]
  exact hstep

/-! ### Section 4: Domain A & Domain B U-Mode Payloads -/

/-- Domain A U-mode payload placed at physical `0x8000_2000` (PMP2 `L|R|X`) and executed at
    virtual PC `0x2000` under `SATP_DOMA` (8 RV64GC instructions / 32 bytes). -/
def domAPayload : List (BitVec 32) :=
  [ encLui   a0 0x5EEDD#20       -- 2000: lui  a0, 0x5EEDD
  , encAddi  a0 a0 0xAFE#12      -- 2004: addi a0, a0, -0x502  (a0 = 0x5EED_CAFE)
  , encLui   a1 3#20             -- 2008: lui  a1, 3           (a1 = VA 0x3000)
  , encSd    a1 a0 0#12          -- 200C: sd   a0, 0(a1)       (Sv39 write -> PA 0x8000_3000)
  , encLd    a0 a1 0#12          -- 2010: ld   a0, 0(a1)       (Sv39 read  <- PA 0x8000_3000)
  , encAddi  a7 x0 3#12          -- 2014: addi a7, x0, 3       (SYS_IPC_SEND_MAC)
  , encEcall                     -- 2018: ecall -> M-mode MAC + context switch to Domain B
  , encJalBack4                  -- 201C: unreachable fallback loop
  ]

/-- Domain B U-mode payload placed at physical `0x8000_4000` (PMP4 `L|R|X`) and executed at
    virtual PC `0x4000` under `SATP_DOMB` (12 RV64GC instructions / 48 bytes). -/
def domBPayload : List (BitVec 32) :=
  [ encAddi  a7 x0 4#12          -- 4000: addi a7, x0, 4       (SYS_IPC_VERIFY_MAC)
  , encAddi  a0 x0 0#12          -- 4004: addi a0, x0, 0       (tamper mask = 0, authentic)
  , encEcall                     -- 4008: ecall -> "MAC_", a0 = 1
  , encLui   a1 5#20             -- 400C: lui  a1, 5           (a1 = VA 0x5000)
  , encSd    a1 a0 0#12          -- 4010: sd   a0, 0(a1)       (Sv39 write -> PA 0x8000_5000)
  , encAddi  a0 x0 1#12          -- 4014: addi a0, x0, 1       (tamper mask = 1, 1-bit flip)
  , encEcall                     -- 4018: ecall -> "REJ_", a0 = 0
  , encLui   a0 3#20             -- 401C: lui  a0, 3           (a0 = VA 0x3000, unmapped!)
  , encLd    a1 a0 0#12          -- 4020: ld   a1, 0(a0)       -> Sv39 Load Page Fault (mcause = 13)!
  , encLui   a0 1#20             -- 4024: lui  a0, 1           (a0 = VA 0x1000 -> PA 0x8000_1000!)
  , encLd    a1 a0 0#12          -- 4028: ld   a1, 0(a0)       -> PMP1 Load Access Fault (mcause = 5)!
  , encJalBack4                  -- 402C: unreachable fallback loop
  ]

/-! ### Section 5: Stage-3 Baseline & Superoptimized M-Mode ROMs -/

/-- Stage-3 Baseline M-Mode ROM (275 RV64GC instructions / 1100 bytes). -/
def bootStage3BaselineRom : List (BitVec 32) :=
  [ encAuipc a0 1#20                             -- 000: auipc a0, 1 (a0 = 0x8000_1000)
  , encAddi  a1 x0 0x0A5#12                      -- 004: addi a1, x0, 0xA5
  , encSb    a0 a1 0#12                          -- 008: sb a1, 0(a0) (canary = 0xA5)
  , encAuipc a0 1#20                             -- 00C: auipc a0, 1
  , encAddi  a0 a0 0x014#12                      -- 010: addi a0, a0, +20 (a0 = 0x8000_1020)
  , encLui   a1 0x13370#20                       -- 014: lui a1, 0x13370
  , encSlli  a1 a1 32#6                          -- 018: slli a1, a1, 32
  , encOri   a1 a1 0x5A5#12                      -- 01C: ori a1, a1, 0x5A5 (k1 = 0x1337_0000_0000_05A5)
  , encSd    a0 a1 0#12                          -- 020: sd a1, 0(a0) (mem[0x8000_1020] = k1)
  , encAuipc a0 1#20                             -- 024: auipc a0, 1
  , encAddi  a0 a0 0x004#12                      -- 028: addi a0, a0, +4 (a0 = 0x8000_1028)
  , encLui   a1 0x0CAFE#20                       -- 02C: lui a1, 0x0CAFE
  , encSlli  a1 a1 32#6                          -- 030: slli a1, a1, 32
  , encOri   a1 a1 0x3C3#12                      -- 034: ori a1, a1, 0x3C3 (k2 = 0x0CAF_E000_0000_03C3)
  , encSd    a0 a1 0#12                          -- 038: sd a1, 0(a0) (mem[0x8000_1028] = k2)
  , encAuipc a0 8#20                             -- 03C: auipc a0, 8
  , encAddi  a0 a0 0xFC4#12                      -- 040: addi a0, a0, -60 (a0 = 0x8000_8000)
  , encLui   a1 0x20002#20                       -- 044: lui a1, 0x20002
  , encAddi  a1 a1 0x401#12                      -- 048: addi a1, a1, 0x401 (PTE_DOMA_L2)
  , encSd    a0 a1 0#12                          -- 04C: sd a1, 0(a0)
  , encAuipc a0 9#20                             -- 050: auipc a0, 9
  , encAddi  a0 a0 0xFB0#12                      -- 054: addi a0, a0, -80 (a0 = 0x8000_9000)
  , encLui   a1 0x20003#20                       -- 058: lui a1, 0x20003
  , encAddi  a1 a1 0x801#12                      -- 05C: addi a1, a1, -0x7FF (PTE_DOMA_L1 = 0x2000_2801)
  , encSd    a0 a1 0#12                          -- 060: sd a1, 0(a0)
  , encAuipc a0 10#20                            -- 064: auipc a0, 10
  , encAddi  a0 a0 0xF9C#12                      -- 068: addi a0, a0, -100 (a0 = 0x8000_A000)
  , encLui   a1 0x20001#20                       -- 06C: lui a1, 0x20001
  , encAddi  a1 a1 0x8DB#12                      -- 070: addi a1, a1, -0x725 (PTE_DOMA_CODE = 0x2000_08DB)
  , encSd    a0 a1 16#12                         -- 074: sd a1, 16(a0) (L0_A[2])
  , encLui   a1 0x20001#20                       -- 078: lui a1, 0x20001
  , encAddi  a1 a1 0xCD7#12                      -- 07C: addi a1, a1, -0x329 (PTE_DOMA_DATA = 0x2000_0CD7)
  , encSd    a0 a1 24#12                         -- 080: sd a1, 24(a0) (L0_A[3])
  , encAuipc a0 11#20                            -- 084: auipc a0, 11
  , encAddi  a0 a0 0xF7C#12                      -- 088: addi a0, a0, -132 (a0 = 0x8000_B000)
  , encLui   a1 0x20003#20                       -- 08C: lui a1, 0x20003
  , encAddi  a1 a1 0x001#12                      -- 090: addi a1, a1, 1 (PTE_DOMB_L2 = 0x2000_3001)
  , encSd    a0 a1 0#12                          -- 094: sd a1, 0(a0)
  , encAuipc a0 12#20                            -- 098: auipc a0, 12
  , encAddi  a0 a0 0xF68#12                      -- 09C: addi a0, a0, -152 (a0 = 0x8000_C000)
  , encLui   a1 0x20003#20                       -- 0A0: lui a1, 0x20003
  , encAddi  a1 a1 0x401#12                      -- 0A4: addi a1, a1, 0x401 (PTE_DOMB_L1 = 0x2000_3401)
  , encSd    a0 a1 0#12                          -- 0A8: sd a1, 0(a0)
  , encAuipc a0 13#20                            -- 0AC: auipc a0, 13
  , encAddi  a0 a0 0xF54#12                      -- 0B0: addi a0, a0, -172 (a0 = 0x8000_D000)
  , encLui   a1 0x20000#20                       -- 0B4: lui a1, 0x20000
  , encAddi  a1 a1 0x4D7#12                      -- 0B8: addi a1, a1, 0x4D7 (PTE_DOMB_ADV_VAULT = 0x2000_04D7)
  , encSd    a0 a1 8#12                          -- 0BC: sd a1, 8(a0) (L0_B[1] -> Secret Vault PA 0x8000_1000)
  , encSd    a0 x0 24#12                         -- 0C0: sd x0, 24(a0) (L0_B[3] = 0 UNMAPPED)
  , encLui   a1 0x20001#20                       -- 0C4: lui a1, 0x20001
  , encAddi  a1 a1 0x0DB#12                      -- 0C8: addi a1, a1, 0x0DB (PTE_DOMB_CODE = 0x2000_10DB)
  , encSd    a0 a1 32#12                         -- 0CC: sd a1, 32(a0) (L0_B[4])
  , encLui   a1 0x20001#20                       -- 0D0: lui a1, 0x20001
  , encAddi  a1 a1 0x4D7#12                      -- 0D4: addi a1, a1, 0x4D7 (PTE_DOMB_DATA = 0x2000_14D7)
  , encSd    a0 a1 40#12                         -- 0D8: sd a1, 40(a0) (L0_B[5])
  , encAuipc t0 0#20                             -- 0DC: auipc t0, 0
  , encAddi  t0 t0 0x0E8#12                      -- 0E0: addi t0, t0, +232 (-> 0x1C4 trap_handler)
  , encCsrrw x0 t0 CSR_MTVEC                     -- 0E4: csrrw x0, mtvec, t0
  , encLui   t0 0x20000#20                       -- 0E8: lui t0, 0x20000
  , encAddi  t0 t0 0x1FF#12                      -- 0EC: addi t0, t0, 0x1FF (PMP0)
  , encCsrrw x0 t0 CSR_PMPADDR0                  -- 0F0: csrrw x0, pmpaddr0, t0
  , encLui   t0 0x20000#20                       -- 0F4: lui t0, 0x20000
  , encAddi  t0 t0 0x5FF#12                      -- 0F8: addi t0, t0, 0x5FF (PMP1)
  , encCsrrw x0 t0 CSR_PMPADDR1                  -- 0FC: csrrw x0, pmpaddr1, t0
  , encLui   t0 0x20001#20                       -- 100: lui t0, 0x20001
  , encAddi  t0 t0 0x9FF#12                      -- 104: addi t0, t0, -0x601 (PMP2)
  , encCsrrw x0 t0 CSR_PMPADDR2                  -- 108: csrrw x0, pmpaddr2, t0
  , encLui   t0 0x20001#20                       -- 10C: lui t0, 0x20001
  , encAddi  t0 t0 0xDFF#12                      -- 110: addi t0, t0, -0x201 (PMP3)
  , encCsrrw x0 t0 CSR_PMPADDR3                  -- 114: csrrw x0, pmpaddr3, t0
  , encLui   t0 0x20001#20                       -- 118: lui t0, 0x20001
  , encAddi  t0 t0 0x1FF#12                      -- 11C: addi t0, t0, 0x1FF (PMP4)
  , encCsrrw x0 t0 CSR_PMPADDR4                  -- 120: csrrw x0, pmpaddr4, t0
  , encLui   t0 0x20001#20                       -- 124: lui t0, 0x20001
  , encAddi  t0 t0 0x5FF#12                      -- 128: addi t0, t0, 0x5FF (PMP5)
  , encCsrrw x0 t0 CSR_PMPADDR5                  -- 12C: csrrw x0, pmpaddr5, t0
  , encLui   t0 0x20003#20                       -- 130: lui t0, 0x20003
  , encAddi  t0 t0 0xFFF#12                      -- 134: addi t0, t0, -1 (PMP6: 0x2000_2FFF)
  , encCsrrw x0 t0 CSR_PMPADDR6                  -- 138: csrrw x0, pmpaddr6, t0
  , encAddi  t1 x0 0x099#12                      -- 13C: addi t1, x0, 0x99 (cfg6: L|R PT arena)
  , encSlli  t1 t1 8#6                           -- 140: slli t1, t1, 8
  , encOri   t1 t1 0x09B#12                      -- 144: ori t1, t1, 0x9B (cfg5: L|R|W DomB data)
  , encSlli  t1 t1 8#6                           -- 148: slli t1, t1, 8
  , encOri   t1 t1 0x09D#12                      -- 14C: ori t1, t1, 0x9D (cfg4: L|R|X DomB code)
  , encSlli  t1 t1 8#6                           -- 150: slli t1, t1, 8
  , encOri   t1 t1 0x09B#12                      -- 154: ori t1, t1, 0x9B (cfg3: L|R|W DomA data)
  , encSlli  t1 t1 8#6                           -- 158: slli t1, t1, 8
  , encOri   t1 t1 0x09D#12                      -- 15C: ori t1, t1, 0x9D (cfg2: L|R|X DomA code)
  , encSlli  t1 t1 8#6                           -- 160: slli t1, t1, 8
  , encOri   t1 t1 0x018#12                      -- 164: ori t1, t1, 0x18 (cfg1: Vault)
  , encSlli  t1 t1 8#6                           -- 168: slli t1, t1, 8
  , encOri   t1 t1 0x018#12                      -- 16C: ori t1, t1, 0x18 (cfg0: M-ROM)
  , encCsrrw x0 t1 CSR_PMPCFG0                   -- 170: csrrw x0, pmpcfg0, t1 (LOCK pmp2..6!)
  , encAddi  t0 x0 8#12                          -- 174: addi t0, x0, 8 (Sv39 mode)
  , encSlli  t0 t0 16#6                          -- 178: slli t0, t0, 16
  , encOri   t0 t0 1#12                          -- 17C: ori t0, t0, 1 (ASID=1)
  , encSlli  t0 t0 44#6                          -- 180: slli t0, t0, 44
  , encLui   t1 0x00080#20                       -- 184: lui t1, 0x00080
  , encOri   t1 t1 8#12                          -- 188: ori t1, t1, 8 (PPN=0x80008)
  , encOr    t0 t0 t1                            -- 18C: or t0, t0, t1 (SATP_DOMA)
  , encCsrrw x0 t0 CSR_SATP                      -- 190: csrrw x0, satp, t0
  , encSfenceVma x0 x0                           -- 194: sfence.vma x0, x0
  , encLui   t0 2#20                             -- 198: lui t0, 2 (VA 0x2000)
  , encCsrrw x0 t0 CSR_MEPC                      -- 19C: csrrw x0, mepc, t0
  , encAddi  t2 x0 3#12                          -- 1A0: addi t2, x0, 3
  , encSlli  t2 t2 11#6                          -- 1A4: slli t2, t2, 11 (0x1800)
  , encCsrrc x0 t2 CSR_MSTATUS                   -- 1A8: csrrc x0, mstatus, t2 (MPP -> PRIV_U)
  , encAddi  t0 x0 0#12                          -- 1AC: scrub t0
  , encAddi  t1 x0 0#12                          -- 1B0: scrub t1
  , encAddi  t2 x0 0#12                          -- 1B4: scrub t2
  , encAddi  a0 x0 0#12                          -- 1B8: scrub a0
  , encAddi  a1 x0 0#12                          -- 1BC: scrub a1
  , encMret                                      -- 1C0: mret -> Domain A (VA 0x2000, ASID 1)
    -- trap_handler (0x1C4)
  , encCsrrs t0 x0 CSR_MCAUSE                    -- 1C4: csrrs t0, mcause, x0
  , encAddi  t1 x0 8#12                          -- 1C8: addi t1, x0, 8 (CAUSE_ECALL_U)
  , encBne   t0 t1 528#13                        -- 1CC: bne t0, t1, +528 (-> 0x3DC check_page_fault)
  , encAddi  t1 x0 3#12                          -- 1D0: addi t1, x0, 3 (SYS_IPC_SEND_MAC)
  , encBne   a7 t1 236#13                        -- 1D4: bne a7, t1, +236 (-> 0x2C0 check_verify_mac)
  , encAuipc t0 1#20                             -- 1D8: auipc t0, 1
  , encAddi  t0 t0 0xE28#12                      -- 1DC: addi t0, t0, -472 (t0 = 0x8000_1000)
  , encLd    t3 t0 32#12                         -- 1E0: ld t3, 32(t0) (k1)
  , encLd    t4 t0 40#12                         -- 1E4: ld t4, 40(t0) (k2)
  , encAddi  t5 a0 0#12                          -- 1E8: addi t5, a0, 0 (msg)
  , encAddi  t6 x0 0xFFF#12                      -- 1EC: addi t6, x0, -1
  , encSrli  t6 t6 3#6                           -- 1F0: srli t6, t6, 3 (P61 = 2^61 - 1)
  , encMul   t1 t3 t5                            -- 1F4: mul t1, t3, t5 (lo)
  , encMulhu t2 t3 t5                            -- 1F8: mulhu t2, t3, t5 (hi)
  , encSlli  t2 t2 3#6                           -- 1FC: slli t2, t2, 3
  , encSrli  t5 t1 61#6                          -- 200: srli t5, t1, 61
  , encOr    t2 t2 t5                            -- 204: or t2, t2, t5 (upper)
  , encAnd   t1 t1 t6                            -- 208: and t1, t1, t6 (lo_lo)
  , encAdd   t1 t1 t2                            -- 20C: add t1, t1, t2 (s1)
  , encAdd   t1 t1 t4                            -- 210: add t1, t1, t4 (s2 = s1 + k2)
  , encSrli  t2 t1 61#6                          -- 214: srli t2, t1, 61
  , encAnd   t1 t1 t6                            -- 218: and t1, t1, t6
  , encAdd   t1 t1 t2                            -- 21C: add t1, t1, t2 (folded)
  , encBltu  t1 t6 8#13                          -- 220: bltu t1, t6, +8
  , encSub   t1 t1 t6                            -- 224: sub t1, t1, t6 (canonical mod P61)
  , encSd    t0 a0 64#12                         -- 228: sd a0, 64(t0) (mem[0x8000_1040] = msg)
  , encSd    t0 t1 72#12                         -- 22C: sd t1, 72(t0) (mem[0x8000_1048] = tag)
  , encLui   t0 0x10000#20                       -- 230: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x049#12                      -- 234: addi t1, x0, 'I'
  , encSb    t0 t1 0#12                          -- 238: sb 'I'
  , encAddi  t1 x0 0x050#12                      -- 23C: addi t1, x0, 'P'
  , encSb    t0 t1 0#12                          -- 240: sb 'P'
  , encAddi  t1 x0 0x043#12                      -- 244: addi t1, x0, 'C'
  , encSb    t0 t1 0#12                          -- 248: sb 'C'
  , encAddi  t1 x0 0x05F#12                      -- 24C: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 250: sb '_'
  , encAddi  t0 x0 8#12                          -- 254: addi t0, x0, 8
  , encSlli  t0 t0 16#6                          -- 258: slli t0, t0, 16
  , encOri   t0 t0 2#12                          -- 25C: ori t0, t0, 2 (ASID=2)
  , encSlli  t0 t0 44#6                          -- 260: slli t0, t0, 44
  , encLui   t1 0x00080#20                       -- 264: lui t1, 0x00080
  , encOri   t1 t1 0x00B#12                      -- 268: ori t1, t1, 0xB (PPN=0x8000B)
  , encOr    t0 t0 t1                            -- 26C: or t0, t0, t1 (SATP_DOMB)
  , encCsrrw x0 t0 CSR_SATP                      -- 270: csrrw x0, satp, t0
  , encSfenceVma x0 x0                           -- 274: sfence.vma x0, x0
  , encLui   t0 4#20                             -- 278: lui t0, 4 (VA 0x4000)
  , encCsrrw x0 t0 CSR_MEPC                      -- 27C: csrrw x0, mepc, t0
  , encAddi  t0 x0 0#12                          -- 280: scrub t0
  , encAddi  t1 x0 0#12                          -- 284: scrub t1
  , encAddi  t2 x0 0#12                          -- 288: scrub t2
  , encAddi  t3 x0 0#12                          -- 28C: scrub t3
  , encAddi  t4 x0 0#12                          -- 290: scrub t4
  , encAddi  t5 x0 0#12                          -- 294: scrub t5
  , encAddi  t6 x0 0#12                          -- 298: scrub t6
  , encAddi  a0 x0 0#12                          -- 29C: scrub a0
  , encAddi  a1 x0 0#12                          -- 2A0: scrub a1
  , encAddi  a2 x0 0#12                          -- 2A4: scrub a2
  , encAddi  a3 x0 0#12                          -- 2A8: scrub a3
  , encAddi  a4 x0 0#12                          -- 2AC: scrub a4
  , encAddi  a5 x0 0#12                          -- 2B0: scrub a5
  , encAddi  a6 x0 0#12                          -- 2B4: scrub a6
  , encAddi  a7 x0 0#12                          -- 2B8: scrub a7
  , encMret                                      -- 2BC: mret -> Domain B (VA 0x4000, ASID 2)
    -- check_verify_mac (0x2C0)
  , encAddi  t1 x0 4#12                          -- 2C0: addi t1, x0, 4 (SYS_IPC_VERIFY_MAC)
  , encBne   a7 t1 252#13                        -- 2C4: bne a7, t1, +252 (-> 0x3C0 eperm)
  , encCsrrs t0 x0 CSR_MEPC                      -- 2C8: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 2CC: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 2D0: csrrw x0, mepc, t0
  , encAuipc t0 1#20                             -- 2D4: auipc t0, 1
  , encAddi  t0 t0 0xD2C#12                      -- 2D8: addi t0, t0, -724 (t0 = 0x8000_1000)
  , encLd    t3 t0 32#12                         -- 2DC: ld t3, 32(t0) (k1)
  , encLd    t4 t0 40#12                         -- 2E0: ld t4, 40(t0) (k2)
  , encLd    t5 t0 64#12                         -- 2E4: ld t5, 64(t0) (stored_msg)
  , encXor   t5 t5 a0                            -- 2E8: xor t5, t5, a0 (cand_msg = msg ^ mask)
  , encLd    t0 t0 72#12                         -- 2EC: ld t0, 72(t0) (stored_tag)
  , encAddi  t6 x0 0xFFF#12                      -- 2F0: addi t6, x0, -1
  , encSrli  t6 t6 3#6                           -- 2F4: srli t6, t6, 3 (P61)
  , encMul   t1 t3 t5                            -- 2F8: mul t1, t3, t5 (lo)
  , encMulhu t2 t3 t5                            -- 2FC: mulhu t2, t3, t5 (hi)
  , encSlli  t2 t2 3#6                           -- 300: slli t2, t2, 3
  , encSrli  t5 t1 61#6                          -- 304: srli t5, t1, 61
  , encOr    t2 t2 t5                            -- 308: or t2, t2, t5 (upper)
  , encAnd   t1 t1 t6                            -- 30C: and t1, t1, t6 (lo_lo)
  , encAdd   t1 t1 t2                            -- 310: add t1, t1, t2 (s1)
  , encAdd   t1 t1 t4                            -- 314: add t1, t1, t4 (s2)
  , encSrli  t2 t1 61#6                          -- 318: srli t2, t1, 61
  , encAnd   t1 t1 t6                            -- 31C: and t1, t1, t6
  , encAdd   t1 t1 t2                            -- 320: add t1, t1, t2 (folded)
  , encBltu  t1 t6 8#13                          -- 324: bltu t1, t6, +8
  , encSub   t1 t1 t6                            -- 328: sub t1, t1, t6 (computed_tag)
  , encBne   t1 t0 76#13                         -- 32C: bne t1, t0, +76 (-> 0x378 verify_reject)
  , encLui   t0 0x10000#20                       -- 330: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04D#12                      -- 334: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 338: sb 'M'
  , encAddi  t1 x0 0x041#12                      -- 33C: addi t1, x0, 'A'
  , encSb    t0 t1 0#12                          -- 340: sb 'A'
  , encAddi  t1 x0 0x043#12                      -- 344: addi t1, x0, 'C'
  , encSb    t0 t1 0#12                          -- 348: sb 'C'
  , encAddi  t1 x0 0x05F#12                      -- 34C: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 350: sb '_'
  , encAddi  a0 x0 1#12                          -- 354: addi a0, x0, 1 (MAC valid)
  , encAddi  t0 x0 0#12                          -- 358: scrub t0
  , encAddi  t1 x0 0#12                          -- 35C: scrub t1
  , encAddi  t2 x0 0#12                          -- 360: scrub t2
  , encAddi  t3 x0 0#12                          -- 364: scrub t3
  , encAddi  t4 x0 0#12                          -- 368: scrub t4
  , encAddi  t5 x0 0#12                          -- 36C: scrub t5
  , encAddi  t6 x0 0#12                          -- 370: scrub t6
  , encMret                                      -- 374: mret -> Domain B
    -- verify_reject (0x378)
  , encLui   t0 0x10000#20                       -- 378: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x052#12                      -- 37C: addi t1, x0, 'R'
  , encSb    t0 t1 0#12                          -- 380: sb 'R'
  , encAddi  t1 x0 0x045#12                      -- 384: addi t1, x0, 'E'
  , encSb    t0 t1 0#12                          -- 388: sb 'E'
  , encAddi  t1 x0 0x04A#12                      -- 38C: addi t1, x0, 'J'
  , encSb    t0 t1 0#12                          -- 390: sb 'J'
  , encAddi  t1 x0 0x05F#12                      -- 394: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 398: sb '_'
  , encAddi  a0 x0 0#12                          -- 39C: addi a0, x0, 0 (MAC rejected)
  , encAddi  t0 x0 0#12                          -- 3A0: scrub t0
  , encAddi  t1 x0 0#12                          -- 3A4: scrub t1
  , encAddi  t2 x0 0#12                          -- 3A8: scrub t2
  , encAddi  t3 x0 0#12                          -- 3AC: scrub t3
  , encAddi  t4 x0 0#12                          -- 3B0: scrub t4
  , encAddi  t5 x0 0#12                          -- 3B4: scrub t5
  , encAddi  t6 x0 0#12                          -- 3B8: scrub t6
  , encMret                                      -- 3BC: mret -> Domain B
    -- eperm (0x3C0)
  , encCsrrs t0 x0 CSR_MEPC                      -- 3C0: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 3C4: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 3C8: csrrw x0, mepc, t0
  , encAddi  a0 x0 0xFFF#12                      -- 3CC: addi a0, x0, -1 (EPERM)
  , encAddi  t0 x0 0#12                          -- 3D0: scrub t0
  , encAddi  t1 x0 0#12                          -- 3D4: scrub t1
  , encMret                                      -- 3D8: mret
    -- check_page_fault (0x3DC)
  , encAddi  t1 x0 13#12                         -- 3DC: addi t1, x0, 13 (CAUSE_LOAD_PAGE_FAULT)
  , encBne   t0 t1 64#13                         -- 3E0: bne t0, t1, +64 (-> 0x420 check_access_fault)
  , encCsrrs t0 x0 CSR_MEPC                      -- 3E4: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 3E8: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 3EC: csrrw x0, mepc, t0
  , encLui   t0 0x10000#20                       -- 3F0: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04D#12                      -- 3F4: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 3F8: sb 'M'
  , encAddi  t1 x0 0x04D#12                      -- 3FC: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 400: sb 'M'
  , encAddi  t1 x0 0x055#12                      -- 404: addi t1, x0, 'U'
  , encSb    t0 t1 0#12                          -- 408: sb 'U'
  , encAddi  t1 x0 0x05F#12                      -- 40C: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 410: sb '_'
  , encAddi  t0 x0 0#12                          -- 414: scrub t0
  , encAddi  t1 x0 0#12                          -- 418: scrub t1
  , encMret                                      -- 41C: mret -> Domain B
    -- check_access_fault (0x420)
  , encAddi  t1 x0 5#12                          -- 420: addi t1, x0, 5 (CAUSE_LOAD_FAULT)
  , encBne   t0 t1 32#13                         -- 424: bne t0, t1, +32 (-> 0x444 halt_loop)
  , encLui   t0 0x10000#20                       -- 428: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04F#12                      -- 42C: addi t1, x0, 'O'
  , encSb    t0 t1 0#12                          -- 430: sb 'O'
  , encAddi  t1 x0 0x04B#12                      -- 434: addi t1, x0, 'K'
  , encSb    t0 t1 0#12                          -- 438: sb 'K'
  , encAddi  t1 x0 0x00A#12                      -- 43C: addi t1, x0, '\n'
  , encSb    t0 t1 0#12                          -- 440: sb '\n'
    -- halt_loop (0x444)
  , encWfi                                       -- 444: wfi
  , encJalBack4                                  -- 448: jal x0, -4
  ]

/-- Stage-3 Superoptimized M-Mode ROM (193 RV64GC instructions / 772 bytes — `-29.8%` smaller). -/
def bootStage3SuperoptRom : List (BitVec 32) :=
  [ encAuipc t0 8#20                             -- 000: auipc t0, 8 (t0 = 0x8000_8000 exact at reset PC!)
  , encLui   t2 1#20                             -- 004: lui t2, 1 (t2 = 0x1000 page stride)
  , encSlli  t1 t2 1#6                           -- 008: slli t1, t2, 1 (0x2000)
  , encCsrrw x0 t1 CSR_MEPC                      -- 00C: csrrw x0, mepc, t1 (Domain A VA 0x2000)
  , encLui   t1 0x20002#20                       -- 010: lui t1, 0x20002
  , encAddi  t1 t1 0x401#12                      -- 014: addi t1, t1, 0x401 (PTE_DOMA_L2 = 0x2000_2401)
  , encSd    t0 t1 0#12                          -- 018: sd t1, 0(t0) (0x8000_8000)
  , encAdd   t0 t0 t2                            -- 01C: add t0, t0, t2 (0x8000_9000)
  , encAddi  t1 t1 0x400#12                      -- 020: addi t1, t1, 0x400 (PTE_DOMA_L1 = 0x2000_2801)
  , encSd    t0 t1 0#12                          -- 024: sd t1, 0(t0) (0x8000_9000)
  , encAdd   t0 t0 t2                            -- 028: add t0, t0, t2 (0x8000_A000)
  , encLui   t3 0x20001#20                       -- 02C: lui t3, 0x20001
  , encAddi  t3 t3 0x8DB#12                      -- 030: addi t3, t3, -0x725 (PTE_DOMA_CODE = 0x2000_08DB)
  , encSd    t0 t3 16#12                         -- 034: sd t3, 16(t0) (L0_A[2])
  , encAddi  t3 t3 0x3FC#12                      -- 038: addi t3, t3, 0x3FC (PTE_DOMA_DATA = 0x2000_0CD7)
  , encSd    t0 t3 24#12                         -- 03C: sd t3, 24(t0) (L0_A[3])
  , encAdd   t0 t0 t2                            -- 040: add t0, t0, t2 (0x8000_B000)
  , encAdd   t1 t1 t2                            -- 044: add t1, t1, t2 (0x2000_3801)
  , encAddi  t1 t1 0x800#12                      -- 048: addi t1, t1, -0x800 (PTE_DOMB_L2 = 0x2000_3001)
  , encSd    t0 t1 0#12                          -- 04C: sd t1, 0(t0) (0x8000_B000)
  , encAdd   t0 t0 t2                            -- 050: add t0, t0, t2 (0x8000_C000)
  , encAddi  t1 t1 0x400#12                      -- 054: addi t1, t1, 0x400 (PTE_DOMB_L1 = 0x2000_3401)
  , encSd    t0 t1 0#12                          -- 058: sd t1, 0(t0) (0x8000_C000)
  , encAdd   t0 t0 t2                            -- 05C: add t0, t0, t2 (0x8000_D000)
  , encAddi  t3 t3 0x404#12                      -- 060: addi t3, t3, 0x404 (PTE_DOMB_CODE = 0x2000_10DB)
  , encSd    t0 t3 32#12                         -- 064: sd t3, 32(t0) (L0_B[4])
  , encAddi  t3 t3 0x3FC#12                      -- 068: addi t3, t3, 0x3FC (PTE_DOMB_DATA = 0x2000_14D7)
  , encSd    t0 t3 40#12                         -- 06C: sd t3, 40(t0) (L0_B[5])
  , encSub   t3 t3 t2                            -- 070: sub t3, t3, t2 (PTE_DOMB_ADV_VAULT = 0x2000_04D7!)
  , encSd    t0 t3 8#12                          -- 074: sd t3, 8(t0) (L0_B[1] -> Vault PA 0x8000_1000)
  , encSd    t0 x0 24#12                         -- 078: sd x0, 24(t0) (L0_B[3] = 0 UNMAPPED)
    -- boot_vault_auipc (0x07C)
  , encAuipc t0 1#20                             -- 07C: auipc t0, 1 (shared Vault ptr)
  , encAddi  t1 x0 0x0A5#12                      -- 080: addi t1, x0, 0xA5
  , encSb    t0 t1 0xF84#12                      -- 084: sb t1, -124(t0) (0x8000_1000)
  , encLui   t1 0x13370#20                       -- 088: lui t1, 0x13370
  , encSlli  t1 t1 32#6                          -- 08C: slli t1, t1, 32
  , encOri   t1 t1 0x5A5#12                      -- 090: ori t1, t1, 0x5A5 (k1 = 0x1337_0000_0000_05A5)
  , encSd    t0 t1 0xFA4#12                      -- 094: sd t1, -92(t0) (0x8000_1020)
  , encLui   t1 0x0CAFE#20                       -- 098: lui t1, 0x0CAFE
  , encSlli  t1 t1 32#6                          -- 09C: slli t1, t1, 32
  , encOri   t1 t1 0x3C3#12                      -- 0A0: ori t1, t1, 0x3C3 (k2 = 0x0CAF_E000_0000_03C3)
  , encSd    t0 t1 0xFAC#12                      -- 0A4: sd t1, -84(t0) (0x8000_1028)
  , encAuipc t0 0#20                             -- 0A8: auipc t0, 0
  , encAddi  t0 t0 0x0A0#12                      -- 0AC: addi t0, t0, +160 (-> 0x148 trap_handler)
  , encCsrrw x0 t0 CSR_MTVEC                     -- 0B0: csrrw x0, mtvec, t0
  , encLui   t0 0x20000#20                       -- 0B4: lui t0, 0x20000
  , encAddi  t0 t0 0x1FF#12                      -- 0B8: addi t0, t0, 0x1FF (PMP0)
  , encCsrrw x0 t0 CSR_PMPADDR0                  -- 0BC: csrrw x0, pmpaddr0, t0
  , encAddi  t0 t0 0x400#12                      -- 0C0: addi t0, t0, 0x400 (PMP1)
  , encCsrrw x0 t0 CSR_PMPADDR1                  -- 0C4: csrrw x0, pmpaddr1, t0
  , encAddi  t0 t0 0x400#12                      -- 0C8: addi t0, t0, 0x400 (PMP2)
  , encCsrrw x0 t0 CSR_PMPADDR2                  -- 0CC: csrrw x0, pmpaddr2, t0
  , encAddi  t0 t0 0x400#12                      -- 0D0: addi t0, t0, 0x400 (PMP3)
  , encCsrrw x0 t0 CSR_PMPADDR3                  -- 0D4: csrrw x0, pmpaddr3, t0
  , encAddi  t0 t0 0x400#12                      -- 0D8: addi t0, t0, 0x400 (PMP4)
  , encCsrrw x0 t0 CSR_PMPADDR4                  -- 0DC: csrrw x0, pmpaddr4, t0
  , encAddi  t0 t0 0x400#12                      -- 0E0: addi t0, t0, 0x400 (PMP5)
  , encCsrrw x0 t0 CSR_PMPADDR5                  -- 0E4: csrrw x0, pmpaddr5, t0
  , encLui   t0 0x20003#20                       -- 0E8: lui t0, 0x20003
  , encAddi  t0 t0 0xFFF#12                      -- 0EC: addi t0, t0, -1 (PMP6: 0x2000_2FFF)
  , encCsrrw x0 t0 CSR_PMPADDR6                  -- 0F0: csrrw x0, pmpaddr6, t0
  , encLui   t0 0x4DCE9#20                       -- 0F4: lui t0, 0x4DCE9
  , encAddi  t0 t0 0xC0C#12                      -- 0F8: addi t0, t0, -1012
  , encSlli  t0 t0 1#6                           -- 0FC: slli t0, t0, 1 (0x0000_0000_9B9D_1818)
  , encCsrrc x0 t0 CSR_MSTATUS                   -- 100: csrrc x0, mstatus, t0 (zero-cost MPP clear!)
  , encLui   t1 0x0099A#20                       -- 104: lui t1, 0x0099A
  , encAddi  t1 t1 0xB9D#12                      -- 108: addi t1, t1, -0x463 (0x0099_9B9D)
  , encSlli  t1 t1 32#6                          -- 10C: slli t1, t1, 32
  , encOr    t0 t0 t1                            -- 110: or t0, t0, t1 (STAGE3_PMPCFG0)
  , encCsrrw x0 t0 CSR_PMPCFG0                   -- 114: csrrw x0, pmpcfg0, t0 (LOCK pmp2..6!)
  , encLui   t0 0x80001#20                       -- 118: lui t0, 0x80001
  , encSlli  t0 t0 32#6                          -- 11C: slli t0, t0, 32 (MODE=8 | ASID=1)
  , encLui   t1 0x00080#20                       -- 120: lui t1, 0x00080
  , encOr    t0 t0 t1                            -- 124: or t0, t0, t1
  , encOri   t0 t0 8#12                          -- 128: ori t0, t0, 8 (SATP_DOMA = 0x8000_1000_0008_0008)
  , encCsrrw x0 t0 CSR_SATP                      -- 12C: csrrw x0, satp, t0
  , encSfenceVma x0 x0                           -- 130: sfence.vma x0, x0
  , encAddi  t0 x0 0#12                          -- 134: scrub t0
  , encAddi  t1 x0 0#12                          -- 138: scrub t1
  , encAddi  t2 x0 0#12                          -- 13C: scrub t2
  , encAddi  t3 x0 0#12                          -- 140: scrub t3
  , encMret                                      -- 144: mret -> Domain A (VA 0x2000, ASID 1)
    -- trap_handler (0x148)
  , encCsrrs t0 x0 CSR_MCAUSE                    -- 148: csrrs t0, mcause, x0
  , encAddi  t0 t0 0xFF8#12                      -- 14C: addi t0, t0, -8 (0 iff ECALL_U, +5 iff PF, -3 iff AF)
  , encBne   t0 x0 272#13                        -- 150: bne t0, x0, +272 (-> 0x260 check_faults)
    -- ecall_vault_auipc (0x154)
  , encAuipc t0 1#20                             -- 154: auipc t0, 1 (shared ECALL Vault ptr)
  , encLd    t3 t0 0xECC#12                      -- 158: ld t3, -308(t0) (0x8000_1020)
  , encLd    t4 t0 0xED4#12                      -- 15C: ld t4, -300(t0) (0x8000_1028)
  , encAddi  t1 a7 0xFFD#12                      -- 160: addi t1, a7, -3 (0 iff SEND_MAC, 1 iff VERIFY_MAC)
  , encBne   t1 x0 108#13                        -- 164: bne t1, x0, +108 (-> 0x1D0 check_verify_mac)
  , encAddi  t5 a0 0#12                          -- 168: addi t5, a0, 0 (msg)
  , encJal   ra 344#21                           -- 16C: jal ra, +344 (-> 0x2C4 wc_mac61) (t1 = wcMac61(k1, k2, msg))
  , encSd    t0 a0 0xEEC#12                      -- 170: sd a0, -276(t0) (0x8000_1040)
  , encSd    t0 t1 0xEF4#12                      -- 174: sd t1, -268(t0) (0x8000_1048)
  , encLui   t0 0x10000#20                       -- 178: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x049#12                      -- 17C: addi t1, x0, 'I'
  , encSb    t0 t1 0#12                          -- 180: sb 'I'
  , encAddi  t1 x0 0x050#12                      -- 184: addi t1, x0, 'P'
  , encSb    t0 t1 0#12                          -- 188: sb 'P'
  , encAddi  t1 x0 0x043#12                      -- 18C: addi t1, x0, 'C'
  , encSb    t0 t1 0#12                          -- 190: sb 'C'
  , encAddi  t1 x0 0x05F#12                      -- 194: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 198: sb '_'
  , encLui   t0 0x80002#20                       -- 19C: lui t0, 0x80002
  , encSlli  t0 t0 32#6                          -- 1A0: slli t0, t0, 32 (MODE=8 | ASID=2)
  , encLui   t1 0x00080#20                       -- 1A4: lui t1, 0x00080
  , encOr    t0 t0 t1                            -- 1A8: or t0, t0, t1
  , encOri   t0 t0 0x00B#12                      -- 1AC: ori t0, t0, 0xB (SATP_DOMB = 0x8000_2000_0008_000B)
  , encCsrrw x0 t0 CSR_SATP                      -- 1B0: csrrw x0, satp, t0
  , encSfenceVma x0 x0                           -- 1B4: sfence.vma x0, x0
  , encLui   t0 4#20                             -- 1B8: lui t0, 4 (VA 0x4000)
  , encCsrrw x0 t0 CSR_MEPC                      -- 1BC: csrrw x0, mepc, t0
  , encAddi  a0 x0 0#12                          -- 1C0: scrub a0
  , encAddi  a1 x0 0#12                          -- 1C4: scrub a1
  , encAddi  a7 x0 0#12                          -- 1C8: scrub a7
  , encJal   x0 104#21                           -- 1CC: jal x0, +104 (-> 0x234 scrub_ret)
    -- check_verify_mac (0x1D0)
  , encCsrrs t2 x0 CSR_MEPC                      -- 1D0: csrrs t2, mepc, x0
  , encAddi  t2 t2 4#12                          -- 1D4: addi t2, t2, 4
  , encCsrrw x0 t2 CSR_MEPC                      -- 1D8: csrrw x0, mepc, t2
  , encAddi  t1 t1 0xFFF#12                      -- 1DC: addi t1, t1, -1 (0 iff a7 == 4)
  , encBne   t1 x0 120#13                        -- 1E0: bne t1, x0, +120 (-> 0x258 eperm)
  , encLd    t5 t0 0xEEC#12                      -- 1E4: ld t5, -276(t0) (0x8000_1040)
  , encXor   t5 t5 a0                            -- 1E8: xor t5, t5, a0 (cand_msg = msg ^ mask)
  , encLd    t0 t0 0xEF4#12                      -- 1EC: ld t0, -268(t0) (0x8000_1048)
  , encJal   ra 212#21                           -- 1F0: jal ra, +212 (-> 0x2C4 wc_mac61) (t1 = computed_tag)
  , encBne   t1 t0 20#13                         -- 1F4: bne t1, t0, +20 (-> 0x208 verify_reject)
  , encAddi  a0 x0 1#12                          -- 1F8: addi a0, x0, 1 (MAC valid)
  , encLui   t2 0x5F434#20                       -- 1FC: lui t2, 0x5F434
  , encAddi  t2 t2 0x14D#12                      -- 200: addi t2, t2, 0x14D ('MAC_')
  , encJal   x0 16#21                            -- 204: jal x0, +16 (-> 0x214 uart_put4_scrub)
    -- verify_reject (0x208)
  , encAddi  a0 x0 0#12                          -- 208: addi a0, x0, 0 (MAC rejected)
  , encLui   t2 0x5F4A4#20                       -- 20C: lui t2, 0x5F4A4
  , encAddi  t2 t2 0x552#12                      -- 210: addi t2, t2, 0x552 ('REJ_')
    -- uart_put4_scrub (0x214)
  , encLui   t1 0x10000#20                       -- 214: lui t1, 0x10000 (UART0)
  , encSb    t1 t2 0#12                          -- 218: sb byte 0
  , encSrli  t2 t2 8#6                           -- 21C: srli t2, t2, 8
  , encSb    t1 t2 0#12                          -- 220: sb byte 1
  , encSrli  t2 t2 8#6                           -- 224: srli t2, t2, 8
  , encSb    t1 t2 0#12                          -- 228: sb byte 2
  , encSrli  t2 t2 8#6                           -- 22C: srli t2, t2, 8
  , encSb    t1 t2 0#12                          -- 230: sb byte 3
    -- scrub_ret (0x234)
  , encAddi  t3 x0 0#12                          -- 234: scrub t3
  , encAddi  t4 x0 0#12                          -- 238: scrub t4
  , encAddi  t5 x0 0#12                          -- 23C: scrub t5
  , encAddi  t6 x0 0#12                          -- 240: scrub t6
    -- scrub_short (0x244)
  , encAddi  ra x0 0#12                          -- 244: scrub ra
  , encAddi  t0 x0 0#12                          -- 248: scrub t0
  , encAddi  t1 x0 0#12                          -- 24C: scrub t1
  , encAddi  t2 x0 0#12                          -- 250: scrub t2
  , encMret                                      -- 254: mret
    -- eperm (0x258)
  , encAddi  a0 x0 0xFFF#12                      -- 258: addi a0, x0, -1 (EPERM)
  , encJal   x0 (-40#21)                         -- 25C: jal x0, -40 (-> 0x234 scrub_ret)
    -- check_faults (0x260)
  , encAddi  t0 t0 0xFFB#12                      -- 260: addi t0, t0, -5 (0 iff PF mcause=13, -8 iff AF mcause=5)
  , encBne   t0 x0 52#13                         -- 264: bne t0, x0, +52 (-> 0x298 check_access_fault)
  , encCsrrs t0 x0 CSR_MEPC                      -- 268: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 26C: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 270: csrrw x0, mepc, t0
  , encLui   t0 0x10000#20                       -- 274: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04D#12                      -- 278: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 27C: sb 'M'
  , encSb    t0 t1 0#12                          -- 280: sb 'M' (reused!)
  , encAddi  t1 x0 0x055#12                      -- 284: addi t1, x0, 'U'
  , encSb    t0 t1 0#12                          -- 288: sb 'U'
  , encAddi  t1 x0 0x05F#12                      -- 28C: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 290: sb '_'
  , encJal   x0 (-80#21)                         -- 294: jal x0, -80 (-> 0x244 scrub_short)
    -- check_access_fault (0x298)
  , encAddi  t0 t0 8#12                          -- 298: addi t0, t0, 8 (0 iff AF mcause=5)
  , encBne   t0 x0 32#13                         -- 29C: bne t0, x0, +32 (-> 0x2BC halt_loop)
  , encLui   t1 0x10000#20                       -- 2A0: lui t1, 0x10000 (UART0)
  , encAddi  t2 x0 0x04F#12                      -- 2A4: addi t2, x0, 'O'
  , encSb    t1 t2 0#12                          -- 2A8: sb 'O'
  , encAddi  t2 x0 0x04B#12                      -- 2AC: addi t2, x0, 'K'
  , encSb    t1 t2 0#12                          -- 2B0: sb 'K'
  , encAddi  t2 x0 0x00A#12                      -- 2B4: addi t2, x0, '\n'
  , encSb    t1 t2 0#12                          -- 2B8: sb '\n'
    -- halt_loop (0x2BC)
  , encWfi                                       -- 2BC: wfi
  , encJalBack4                                  -- 2C0: jal x0, -4
    -- wc_mac61 (0x2C4)
  , encAddi  t6 x0 0xFFF#12                      -- 2C4: addi t6, x0, -1
  , encSrli  t6 t6 3#6                           -- 2C8: srli t6, t6, 3 (P61 = 2^61 - 1)
  , encMul   t1 t3 t5                            -- 2CC: mul t1, t3, t5 (lo)
  , encMulhu t2 t3 t5                            -- 2D0: mulhu t2, t3, t5 (hi)
  , encSlli  t2 t2 3#6                           -- 2D4: slli t2, t2, 3
  , encSrli  t5 t1 61#6                          -- 2D8: srli t5, t1, 61
  , encOr    t2 t2 t5                            -- 2DC: or t2, t2, t5 (upper)
  , encAnd   t1 t1 t6                            -- 2E0: and t1, t1, t6 (lo_lo)
  , encAdd   t1 t1 t2                            -- 2E4: add t1, t1, t2 (s1)
  , encAdd   t1 t1 t4                            -- 2E8: add t1, t1, t4 (s2)
  , encSrli  t2 t1 61#6                          -- 2EC: srli t2, t1, 61
  , encAnd   t1 t1 t6                            -- 2F0: and t1, t1, t6
  , encAdd   t1 t1 t2                            -- 2F4: add t1, t1, t2 (folded)
  , encBltu  t1 t6 8#13                          -- 2F8: bltu t1, t6, +8
  , encSub   t1 t1 t6                            -- 2FC: sub t1, t1, t6 (canonical mod P61)
  , encJalr  x0 ra 0#12                          -- 300: jalr x0, ra, 0 (ret)
  ]

/-! ### Section 6: Stage-3 Observable Contract, Proven-Identity Kernel Accelerator & Theorems -/

/-- Expected NS16550A UART0 stream: ASCII `"IPC_MAC_REJ_MMU_OK\n"` (19 bytes). -/
def expectedUartStage3 : List (BitVec 8) :=
  [ 0x49#8, 0x50#8, 0x43#8, 0x5F#8
  , 0x4D#8, 0x41#8, 0x43#8, 0x5F#8
  , 0x52#8, 0x45#8, 0x4A#8, 0x5F#8
  , 0x4D#8, 0x4D#8, 0x55#8, 0x5F#8
  , 0x4F#8, 0x4B#8, 0x0A#8 ]

structure Stage3Observable where
  uartTx      : List (BitVec 8)
  pmpcfg0     : BitVec 64
  pmpaddr0    : BitVec 64
  pmpaddr1    : BitVec 64
  pmpaddr2    : BitVec 64
  pmpaddr3    : BitVec 64
  pmpaddr4    : BitVec 64
  pmpaddr5    : BitVec 64
  pmpaddr6    : BitVec 64
  pmpaddr7    : BitVec 64
  satp        : BitVec 64
  mcause      : BitVec 64
  mtval       : BitVec 64
  mepc        : BitVec 64
  privMode    : BitVec 2
  vaultCanary : BitVec 8
  vaultK1     : BitVec 64
  vaultK2     : BitVec 64
  ipcMsg      : BitVec 64
  ipcTag      : BitVec 64
  domAData    : BitVec 64
  domBData    : BitVec 64
  mmuWalks    : Nat
  halted      : Bool
  trapped     : Bool
  deriving DecidableEq, Repr

def observeStage3 (st : Stage3State) : Stage3Observable :=
  { uartTx      := st.uartTx
  , pmpcfg0     := st.pmpcfg0
  , pmpaddr0    := st.pmpaddr0
  , pmpaddr1    := st.pmpaddr1
  , pmpaddr2    := st.pmpaddr2
  , pmpaddr3    := st.pmpaddr3
  , pmpaddr4    := st.pmpaddr4
  , pmpaddr5    := st.pmpaddr5
  , pmpaddr6    := st.pmpaddr6
  , pmpaddr7    := st.pmpaddr7
  , satp        := st.satp
  , mcause      := st.mcause
  , mtval       := st.mtval
  , mepc        := st.mepc
  , privMode    := st.privMode
  , vaultCanary := st.mem STAGE3_VAULT_CANARY_ADDR
  , vaultK1     := readU64 st.mem STAGE3_VAULT_K1_ADDR
  , vaultK2     := readU64 st.mem STAGE3_VAULT_K2_ADDR
  , ipcMsg      := readU64 st.mem STAGE3_IPC_MSG_ADDR
  , ipcTag      := readU64 st.mem STAGE3_IPC_TAG_ADDR
  , domAData    := readU64 st.mem DOMA_DATA_BASE
  , domBData    := readU64 st.mem DOMB_DATA_BASE
  , mmuWalks    := st.mmuWalks
  , halted      := st.halted
  , trapped     := st.trapped }

def expectedStage3Obs : Stage3Observable :=
  { uartTx      := expectedUartStage3
  , pmpcfg0     := STAGE3_PMPCFG0
  , pmpaddr0    := STAGE3_PMPADDR0
  , pmpaddr1    := STAGE3_PMPADDR1
  , pmpaddr2    := STAGE3_PMPADDR2
  , pmpaddr3    := STAGE3_PMPADDR3
  , pmpaddr4    := STAGE3_PMPADDR4
  , pmpaddr5    := STAGE3_PMPADDR5
  , pmpaddr6    := STAGE3_PMPADDR6
  , pmpaddr7    := STAGE3_PMPADDR7
  , satp        := SATP_DOMB
  , mcause      := CAUSE_LOAD_FAULT
  , mtval       := DOMB_VA_ADV_VAULT
  , mepc        := DOMB_VA_CODE + 0x28#64
  , privMode    := PRIV_M
  , vaultCanary := 0xA5#8
  , vaultK1     := STAGE3_WC_K1
  , vaultK2     := STAGE3_WC_K2
  , ipcMsg      := STAGE3_IPC_MSG
  , ipcTag      := STAGE3_IPC_TAG
  , domAData    := STAGE3_IPC_MSG
  , domBData    := 1#64
  , mmuWalks    := 23
  , halted      := true
  , trapped     := false }

def allRegsZero3 (st : Stage3State) : Bool :=
  (List.range 32).all (fun i => readReg3 st (BitVec.ofNat 5 i) == 0#64)

def scratchRegsZero3 (st : Stage3State) : Bool :=
  readReg3 st 1#5 == 0#64 &&
  readReg3 st 5#5 == 0#64 &&
  readReg3 st 6#5 == 0#64 &&
  readReg3 st 7#5 == 0#64 &&
  readReg3 st 28#5 == 0#64 &&
  readReg3 st 29#5 == 0#64 &&
  readReg3 st 30#5 == 0#64 &&
  readReg3 st 31#5 == 0#64

/-- Step `fuel` cycles, asserting at EVERY `M → U` transition that M-mode scratch GPRs
    (`ra, t0..t6`) are zeroed, AND at BOTH domain entries (`pc == 0x2000` / `pc == 0x4000`)
    ALL 32 GPRs are zeroed (`allRegsZero3`), while counting `M → U` returns. -/
def verifyStage3Trace : Nat → Stage3State → Bool → Nat → (Bool × Nat × Stage3State)
  | 0, st, ok, mToU => (ok, mToU, st)
  | n + 1, st, ok, mToU =>
    let st' := stepStage3 st
    if st.privMode == PRIV_M && st'.privMode == PRIV_U then
      let scrubbed :=
        if st'.pc == DOMA_VA_CODE || st'.pc == DOMB_VA_CODE then
          allRegsZero3 st'
        else
          scratchRegsZero3 st'
      verifyStage3Trace n st' (ok && scrubbed) (mToU + 1)
    else
      verifyStage3Trace n st' ok mToU

theorem verifyStage3Trace_state (n : Nat) (st : Stage3State) (ok : Bool) (c : Nat) :
    (verifyStage3Trace n st ok c).2.2 = runStage3 n st := by
  induction n generalizing st ok c with
  | zero => rfl
  | succ k ih =>
    unfold verifyStage3Trace runStage3
    dsimp only
    split
    · exact ih (stepStage3 st) _ _
    · exact ih (stepStage3 st) _ _

/-! #### End-to-End Stage-3 Contract & Kernel-Verified Theorems -/

/-- Sufficient cycle budget for both Stage-3 ROMs (`328` baseline, `302` superopt). -/
def STAGE3_FUEL : Nat := 330

/-- Exact cycle count of `bootStage3BaselineRom` to `WFI` (`328` cycles). -/
def stage3BaselineCycles : Nat :=
  (runStage3 STAGE3_FUEL (mkStage3State bootStage3BaselineRom domAPayload domBPayload)).mcycle

/-- Exact cycle count of `bootStage3SuperoptRom` to `WFI` (`302` cycles). -/
def stage3SuperoptCycles : Nat :=
  (runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)).mcycle

/-- Complete Stage-3 end-to-end contract checked against a candidate M-mode ROM:
    1. All 5 `M → U` transitions (`boot → DomA`, `SYS_IPC_SEND_MAC → DomB`, `SYS_IPC_VERIFY_MAC (0)`,
       `SYS_IPC_VERIFY_MAC (1)`, `CAUSE_LOAD_PAGE_FAULT`) scrub M-mode scratch GPRs (`ra, t0..t6`),
       and both domain entries (`0x2000` & `0x4000`) enter U-mode with `allRegsZero3`.
    2. Final halted state matches `expectedStage3Obs` (`"IPC_MAC_REJ_MMU_OK\n"`, locked 7-entry
       Stage-3 PMP, `satp = SATP_DOMB`, `mcause = 5`, `mtval = 0x1000`, `mmuWalks = 23`,
       Vault canary `0xA5`, `k1`, `k2`, mailbox `(msg, tag)` matching `wcMac61`, `domAData`, `domBData`).
    3. Final `mcycle` equals `expectedCycles`.
    4. Hardware-locked Domain B Sv39 page-table entries (`stage3DomBPtValid`) hold in `pmp6`. -/
def passesStage3Contract (mRom : List (BitVec 32)) (expectedCycles : Nat) : Bool :=
  let init := mkStage3State mRom domAPayload domBPayload
  let res  := verifyStage3Trace STAGE3_FUEL init true 0
  let st   := res.2.2
  res.1 &&
  res.2.1 == 5 &&
  st.mcycle == expectedCycles &&
  observeStage3 st == expectedStage3Obs &&
  readU64 st.mem DOMB_L2_ADDR == PTE_DOMB_L2 &&
  readU64 st.mem DOMB_L1_ADDR == PTE_DOMB_L1 &&
  readU64 st.mem (DOMB_L0_ADDR + 8#64) == PTE_DOMB_ADV_VAULT &&
  readU64 st.mem (DOMB_L0_ADDR + 24#64) == 0#64

private theorem unpack_stage3_state (st : Stage3State) (expectedCycles : Nat)
    (hCyc : st.mcycle = expectedCycles)
    (hObs : observeStage3 st = expectedStage3Obs)
    (hL2 : readU64 st.mem DOMB_L2_ADDR = PTE_DOMB_L2)
    (hL1 : readU64 st.mem DOMB_L1_ADDR = PTE_DOMB_L1)
    (hAdv : readU64 st.mem (DOMB_L0_ADDR + 8#64) = PTE_DOMB_ADV_VAULT)
    (hUnmap : readU64 st.mem (DOMB_L0_ADDR + 24#64) = 0#64) :
    observeStage3 st = expectedStage3Obs ∧
    st.mcycle = expectedCycles ∧
    stage3PmpActive st ∧
    stage3DomBPtValid st ∧
    st.halted = true ∧
    st.trapped = false ∧
    st.uartTx = expectedUartStage3 ∧
    st.satp = SATP_DOMB ∧
    st.mcause = CAUSE_LOAD_FAULT ∧
    st.mtval = DOMB_VA_ADV_VAULT ∧
    st.mmuWalks > 0 ∧
    st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    (readU64 st.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_IPC_MSG_FIN).val := by
  have hUart  : st.uartTx = expectedUartStage3 := congrArg Stage3Observable.uartTx hObs
  have hCfg   : st.pmpcfg0 = STAGE3_PMPCFG0 := congrArg Stage3Observable.pmpcfg0 hObs
  have ha0    : st.pmpaddr0 = STAGE3_PMPADDR0 := congrArg Stage3Observable.pmpaddr0 hObs
  have ha1    : st.pmpaddr1 = STAGE3_PMPADDR1 := congrArg Stage3Observable.pmpaddr1 hObs
  have ha2    : st.pmpaddr2 = STAGE3_PMPADDR2 := congrArg Stage3Observable.pmpaddr2 hObs
  have ha3    : st.pmpaddr3 = STAGE3_PMPADDR3 := congrArg Stage3Observable.pmpaddr3 hObs
  have ha4    : st.pmpaddr4 = STAGE3_PMPADDR4 := congrArg Stage3Observable.pmpaddr4 hObs
  have ha5    : st.pmpaddr5 = STAGE3_PMPADDR5 := congrArg Stage3Observable.pmpaddr5 hObs
  have ha6    : st.pmpaddr6 = STAGE3_PMPADDR6 := congrArg Stage3Observable.pmpaddr6 hObs
  have ha7    : st.pmpaddr7 = STAGE3_PMPADDR7 := congrArg Stage3Observable.pmpaddr7 hObs
  have hSatp  : st.satp = SATP_DOMB := congrArg Stage3Observable.satp hObs
  have hCause : st.mcause = CAUSE_LOAD_FAULT := congrArg Stage3Observable.mcause hObs
  have hTval  : st.mtval = DOMB_VA_ADV_VAULT := congrArg Stage3Observable.mtval hObs
  have hCan   : st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 := congrArg Stage3Observable.vaultCanary hObs
  have hTag   : readU64 st.mem STAGE3_IPC_TAG_ADDR = STAGE3_IPC_TAG := congrArg Stage3Observable.ipcTag hObs
  have hWalks : st.mmuWalks = 23 := congrArg Stage3Observable.mmuWalks hObs
  have hHalt  : st.halted = true := congrArg Stage3Observable.halted hObs
  have hTrap  : st.trapped = false := congrArg Stage3Observable.trapped hObs
  refine ⟨hObs, hCyc, ⟨hCfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩,
          ⟨hL2, hL1, hAdv, hUnmap⟩, hHalt, hTrap, hUart, hSatp, hCause, hTval,
          by omega, hCan, ?_⟩
  rw [hTag]
  exact stage3_ipc_tag_eq_wcMac61

private theorem passesStage3Contract_unpack (mRom : List (BitVec 32)) (expectedCycles : Nat)
    (h : passesStage3Contract mRom expectedCycles = true) :
    let st := runStage3 STAGE3_FUEL (mkStage3State mRom domAPayload domBPayload)
    observeStage3 st = expectedStage3Obs ∧
    st.mcycle = expectedCycles ∧
    stage3PmpActive st ∧
    stage3DomBPtValid st ∧
    st.halted = true ∧
    st.trapped = false ∧
    st.uartTx = expectedUartStage3 ∧
    st.satp = SATP_DOMB ∧
    st.mcause = CAUSE_LOAD_FAULT ∧
    st.mtval = DOMB_VA_ADV_VAULT ∧
    st.mmuWalks > 0 ∧
    st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    (readU64 st.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_IPC_MSG_FIN).val := by
  unfold passesStage3Contract at h
  dsimp only at h
  rw [verifyStage3Trace_state] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hCyc⟩, hObs⟩, hL2⟩, hL1⟩, hAdv⟩, hUnmap⟩
  exact unpack_stage3_state
    (runStage3 STAGE3_FUEL (mkStage3State mRom domAPayload domBPayload))
    expectedCycles hCyc hObs hL2 hL1 hAdv hUnmap

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
private theorem stage3_baseline_contract_ok :
    passesStage3Contract bootStage3BaselineRom 328 = true := by
  decide

/-! #### Compositional Fast-Memory Checkpoint Verification for `bootStage3SuperoptRom` -/

private inductive WordTree where
  | empty
  | leaf (w : BitVec 32)
  | node (mid : Nat) (l r : WordTree)

private def WordTree.get : WordTree → Nat → Option (BitVec 32)
  | .empty, _ => none
  | .leaf w, idx => if idx == 0 then some w else none
  | .node mid l r, idx =>
    if idx.blt mid then l.get idx else r.get (idx - mid)

private def WordTree.size : WordTree → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node _ l r => l.size + r.size

private def WordTree.toList : WordTree → List (BitVec 32)
  | .empty => []
  | .leaf w => [w]
  | .node _ l r => l.toList ++ r.toList

private theorem WordTree.size_eq_toList_length : ∀ (t : WordTree), t.size = t.toList.length
  | .empty => rfl
  | .leaf _ => rfl
  | .node _ l r => by
    simp only [WordTree.size, WordTree.toList, List.length_append]
    rw [size_eq_toList_length l, size_eq_toList_length r]

private def WordTree.wellFormed : WordTree → Bool
  | .empty => true
  | .leaf _ => true
  | .node mid l r => mid == l.size && l.wellFormed && r.wellFormed

private theorem WordTree.get_eq_toList (t : WordTree) (hWf : t.wellFormed = true) (idx : Nat) :
    t.get idx = t.toList[idx]? := by
  induction t generalizing idx with
  | empty => rfl
  | leaf w =>
    simp only [WordTree.get, WordTree.toList]
    cases idx <;> rfl
  | node mid l r ihl ihr =>
    simp only [WordTree.wellFormed, Bool.and_eq_true, beq_iff_eq] at hWf
    rcases hWf with ⟨⟨hMid, hL⟩, hR⟩
    rw [WordTree.size_eq_toList_length l] at hMid
    simp only [WordTree.get, WordTree.toList]
    split
    · rename_i hlt
      rw [Nat.blt_eq, hMid] at hlt
      rw [ihl hL idx, List.getElem?_append_left hlt]
    · rename_i hge
      rw [Nat.blt_eq, hMid] at hge
      have hle : l.toList.length ≤ idx := Nat.le_of_not_lt hge
      rw [ihr hR (idx - mid), hMid, List.getElem?_append_right hle]

private def zeroPage : Nat → BitVec 8 := fun _ => 0#8

private def fastRomPage (tree : WordTree) (off : Nat) : BitVec 8 :=
  match tree.get (off / 4) with
  | some w => w.extractLsb' ((off % 4) * 8) 8
  | none => 0#8

private def pageWriteByte (p : Nat → BitVec 8) (off : Nat) (v : BitVec 8) : Nat → BitVec 8 :=
  fun k => if k == off then v else p k

private def pageWriteU64 (p : Nat → BitVec 8) (off : Nat) (v : BitVec 64) : Nat → BitVec 8 :=
  fun k =>
    if off.ble k && k.blt (off + 8) then
      v.extractLsb' ((k - off) * 8) 8
    else p k

private structure Stage3Pages where
  p0 : Nat → BitVec 8
  p1 : Nat → BitVec 8
  p2 : Nat → BitVec 8
  p3 : Nat → BitVec 8
  p4 : Nat → BitVec 8
  p5 : Nat → BitVec 8
  p8 : Nat → BitVec 8
  p9 : Nat → BitVec 8
  pA : Nat → BitVec 8
  pB : Nat → BitVec 8
  pC : Nat → BitVec 8
  pD : Nat → BitVec 8

private def isValidS3Page (pg : Nat) : Bool :=
  pg == 0 || pg == 1 || pg == 2 || pg == 3 || pg == 4 || pg == 5 ||
  pg == 8 || pg == 9 || pg == 10 || pg == 11 || pg == 12 || pg == 13

private def Stage3Pages.get (ps : Stage3Pages) (pg : Nat) : Nat → BitVec 8 :=
  if pg.blt 8 then
    if pg.blt 4 then
      if pg.blt 2 then if pg == 0 then ps.p0 else if pg == 1 then ps.p1 else zeroPage
      else if pg == 2 then ps.p2 else if pg == 3 then ps.p3 else zeroPage
    else if pg == 4 then ps.p4
    else if pg == 5 then ps.p5
    else zeroPage
  else if pg.blt 12 then
    if pg.blt 10 then if pg == 8 then ps.p8 else if pg == 9 then ps.p9 else zeroPage
    else if pg == 10 then ps.pA else if pg == 11 then ps.pB else zeroPage
  else if pg == 12 then ps.pC
  else if pg == 13 then ps.pD
  else zeroPage

private def Stage3Pages.set (ps : Stage3Pages) (pg : Nat) (f : Nat → BitVec 8) : Stage3Pages :=
  if pg.blt 8 then
    if pg.blt 4 then
      if pg.blt 2 then if pg == 0 then { ps with p0 := f } else if pg == 1 then { ps with p1 := f } else ps
      else if pg == 2 then { ps with p2 := f } else if pg == 3 then { ps with p3 := f } else ps
    else if pg == 4 then { ps with p4 := f }
    else if pg == 5 then { ps with p5 := f }
    else ps
  else if pg.blt 12 then
    if pg.blt 10 then if pg == 8 then { ps with p8 := f } else if pg == 9 then { ps with p9 := f } else ps
    else if pg == 10 then { ps with pA := f } else if pg == 11 then { ps with pB := f } else ps
  else if pg == 12 then { ps with pC := f }
  else if pg == 13 then { ps with pD := f }
  else ps

private theorem Stage3Pages.get_set_self (ps : Stage3Pages) (pg : Nat) (f : Nat → BitVec 8)
    (h : isValidS3Page pg = true) : (ps.set pg f).get pg = f := by
  unfold isValidS3Page at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    (subst h; rfl)

private theorem Stage3Pages.get_set_ne (ps : Stage3Pages) (pg q : Nat) (f : Nat → BitVec 8)
    (hne : q ≠ pg) : (ps.set pg f).get q = ps.get q := by
  match pg with
  | 0  => rw [show ps.set 0 f = { ps with p0 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 1  => rw [show ps.set 1 f = { ps with p1 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 2  => rw [show ps.set 2 f = { ps with p2 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 3  => rw [show ps.set 3 f = { ps with p3 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 4  => rw [show ps.set 4 f = { ps with p4 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 5  => rw [show ps.set 5 f = { ps with p5 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 6  => rfl
  | 7  => rfl
  | 8  => rw [show ps.set 8 f = { ps with p8 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 9  => rw [show ps.set 9 f = { ps with p9 := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 10 => rw [show ps.set 10 f = { ps with pA := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 11 => rw [show ps.set 11 f = { ps with pB := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 12 => rw [show ps.set 12 f = { ps with pC := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | 13 => rw [show ps.set 13 f = { ps with pD := f } from rfl]; simp only [Stage3Pages.get, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  | n + 14 =>
    have h8 : (n + 14).blt 8 = false := by cases h : (n + 14).blt 8; rfl; rw [Nat.blt_eq] at h; omega
    have h12 : (n + 14).blt 12 = false := by cases h : (n + 14).blt 12; rfl; rw [Nat.blt_eq] at h; omega
    have h12e : (n + 14 == 12) = false := beq_false_of_ne (by omega)
    have h13e : (n + 14 == 13) = false := beq_false_of_ne (by omega)
    simp only [Stage3Pages.set, h8, h12, h12e, h13e, Bool.false_eq_true, ↓reduceIte]

private def mkPageMem (ps : Stage3Pages) (addr : BitVec 64) : BitVec 8 :=
  if (0x80000000#64).ule addr && addr.ult 0x80010000#64 then
    ps.get ((addr.toNat - 0x80000000) / 4096) ((addr.toNat - 0x80000000) % 4096)
  else 0#8

private theorem mkPageMem_writeByte (ps : Stage3Pages) (pa : BitVec 64) (pg off : Nat) (v : BitVec 8)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off < 4096)
    (hPa : pa.toNat = 0x80000000 + pg * 4096 + off) :
    writeByte (mkPageMem ps) pa v = mkPageMem (ps.set pg (pageWriteByte (ps.get pg) off v)) := by
  funext addr
  unfold writeByte
  by_cases hEq : addr = pa
  · subst hEq
    have hIn : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = true := by
      simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
      omega
    have hDiv : (addr.toNat - 0x80000000) / 4096 = pg := by omega
    have hMod : (addr.toNat - 0x80000000) % 4096 = off := by omega
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold mkPageMem
    simp only [hIn, ↓reduceIte, hDiv, hMod]
    rw [Stage3Pages.get_set_self ps pg _ hValid]
    simp only [pageWriteByte, beq_self_eq_true, ↓reduceIte]
  · have hBeq : (addr == pa) = false := beq_false_of_ne hEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    unfold mkPageMem
    split
    · rename_i hIn
      simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hIn
      by_cases hq : (addr.toNat - 0x80000000) / 4096 = pg
      · rw [hq, Stage3Pages.get_set_self ps pg _ hValid]
        unfold pageWriteByte
        have hModNe : ((addr.toNat - 0x80000000) % 4096 == off) = false := by
          apply beq_false_of_ne
          intro hModEq
          apply hEq
          exact BitVec.eq_of_toNat_eq (by omega)
        simp only [hModNe, Bool.false_eq_true, ↓reduceIte]
      · rw [Stage3Pages.get_set_ne ps pg _ _ hq]
    · rfl

private theorem mkPageMem_hit_u64 (ps : Stage3Pages) (pg off i : Nat) (pa addr v : BitVec 64)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off + 8 ≤ 4096) (hi : i < 8)
    (hPa : pa.toNat = 0x80000000 + pg * 4096 + off)
    (hAddr : addr = pa + BitVec.ofNat 64 i) :
    mkPageMem (ps.set pg (pageWriteU64 (ps.get pg) off v)) addr = v.extractLsb' (i * 8) 8 := by
  have hAddrNat : addr.toNat = 0x80000000 + pg * 4096 + (off + i) := by
    rw [hAddr, BitVec.toNat_add, hPa, BitVec.toNat_ofNat]; omega
  have hIn : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = true := by
    simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
    omega
  have hDiv : (addr.toNat - 0x80000000) / 4096 = pg := by omega
  have hMod : (addr.toNat - 0x80000000) % 4096 = off + i := by omega
  unfold mkPageMem
  simp only [hIn, ↓reduceIte, hDiv, hMod]
  rw [Stage3Pages.get_set_self ps pg _ hValid]
  unfold pageWriteU64
  have hRng : (off.ble (off + i) && (off + i).blt (off + 8)) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
  simp only [hRng, ↓reduceIte, show off + i - off = i by omega]

private theorem mkPageMem_miss_u64 (ps : Stage3Pages) (pg off : Nat) (pa addr v : BitVec 64)
    (hValid : isValidS3Page pg = true)
    (hPa : pa.toNat = 0x80000000 + pg * 4096 + off)
    (hNe : ∀ i : Nat, i < 8 → addr ≠ pa + BitVec.ofNat 64 i) :
    mkPageMem (ps.set pg (pageWriteU64 (ps.get pg) off v)) addr = mkPageMem ps addr := by
  unfold mkPageMem
  split
  · rename_i hIn
    simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hIn
    by_cases hq : (addr.toNat - 0x80000000) / 4096 = pg
    · rw [hq, Stage3Pages.get_set_self ps pg _ hValid]
      unfold pageWriteU64
      have hOut : (off.ble ((addr.toNat - 0x80000000) % 4096) && ((addr.toNat - 0x80000000) % 4096).blt (off + 8)) = false := by
        cases hC : (off.ble ((addr.toNat - 0x80000000) % 4096) && ((addr.toNat - 0x80000000) % 4096).blt (off + 8))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hC
          let i := (addr.toNat - 0x80000000) % 4096 - off
          have hi : i < 8 := by omega
          apply hNe i hi
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hPa, BitVec.toNat_ofNat]
          omega
      simp only [hOut, Bool.false_eq_true, ↓reduceIte]
    · rw [Stage3Pages.get_set_ne ps pg _ _ hq]
  · rfl

private theorem mkPageMem_writeU64 (ps : Stage3Pages) (pa : BitVec 64) (pg off : Nat) (v : BitVec 64)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off + 8 ≤ 4096)
    (hPa : pa.toNat = 0x80000000 + pg * 4096 + off) :
    writeU64 (mkPageMem ps) pa v = mkPageMem (ps.set pg (pageWriteU64 (ps.get pg) off v)) := by
  funext addr
  unfold writeU64 writeByte
  by_cases h7 : addr = pa + 7#64
  · simp only [beq_iff_eq.mpr h7, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 7 pa addr v hValid hPg hOff (by omega) hPa h7).symm
  simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : addr = pa + 6#64
  · simp only [beq_iff_eq.mpr h6, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 6 pa addr v hValid hPg hOff (by omega) hPa h6).symm
  simp only [beq_false_of_ne h6, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : addr = pa + 5#64
  · simp only [beq_iff_eq.mpr h5, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 5 pa addr v hValid hPg hOff (by omega) hPa h5).symm
  simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : addr = pa + 4#64
  · simp only [beq_iff_eq.mpr h4, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 4 pa addr v hValid hPg hOff (by omega) hPa h4).symm
  simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : addr = pa + 3#64
  · simp only [beq_iff_eq.mpr h3, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 3 pa addr v hValid hPg hOff (by omega) hPa h3).symm
  simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : addr = pa + 2#64
  · simp only [beq_iff_eq.mpr h2, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 2 pa addr v hValid hPg hOff (by omega) hPa h2).symm
  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : addr = pa + 1#64
  · simp only [beq_iff_eq.mpr h1, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 1 pa addr v hValid hPg hOff (by omega) hPa h1).symm
  simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : addr = pa
  · simp only [beq_iff_eq.mpr h0, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 0 pa addr v hValid hPg hOff (by omega) hPa (by simpa using h0)).symm
  simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
  refine (mkPageMem_miss_u64 ps pg off pa addr v hValid hPa ?_).symm
  intro i hi
  match i, hi with
  | 0, _ => simpa using h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6
  | 7, _ => exact h7

private theorem loadWordListByte_none_of_lt (base addr : BitVec 64) (ws : List (BitVec 32))
    (h : addr.toNat < base.toNat) : loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  have hlt : (addr < base) = true := by simp [BitVec.lt_def, h]
  simp only [hlt, ↓reduceIte]

private theorem loadWordListByte_none_of_ge (base addr : BitVec 64) (ws : List (BitVec 32))
    (hGe : base.toNat ≤ addr.toNat) (hOut : ws.length ≤ (addr.toNat - base.toNat) / 4) :
    loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  have hNotLt : ¬ (addr < base) := by simp [BitVec.lt_def]; omega
  simp only [hNotLt, ↓reduceIte]
  have hDelta : (addr - base).toNat = addr.toNat - base.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hGe)]
  rw [hDelta, List.getElem?_eq_none hOut]

private theorem loadWordListByte_eq_fastRomPage (base addr : BitVec 64) (ws : List (BitVec 32))
    (tree : WordTree) (hTree : ∀ idx, tree.get idx = ws[idx]?)
    (hLo : base.toNat ≤ addr.toNat) :
    (match loadWordListByte base ws addr with | some b => b | none => 0#8) =
      fastRomPage tree (addr.toNat - base.toNat) := by
  unfold loadWordListByte fastRomPage
  have hNotLt : ¬ (addr < base) := by simp [BitVec.lt_def]; omega
  simp only [hNotLt, ↓reduceIte]
  have hDelta : (addr - base).toNat = addr.toNat - base.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLo)]
  rw [hDelta, hTree]
  cases ws[(addr.toNat - base.toNat) / 4]? <;> rfl

private def s3RomTree : WordTree := (.node 96 (.node 48 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x00008297#32) (.node 1 (.leaf 0x000013b7#32) (.leaf 0x00139313#32))) (.node 1 (.leaf 0x34131073#32) (.node 1 (.leaf 0x20002337#32) (.leaf 0x40130313#32)))) (.node 3 (.node 1 (.leaf 0x0062b023#32) (.node 1 (.leaf 0x007282b3#32) (.leaf 0x40030313#32))) (.node 1 (.leaf 0x0062b023#32) (.node 1 (.leaf 0x007282b3#32) (.leaf 0x20001e37#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x8dbe0e13#32) (.node 1 (.leaf 0x01c2b823#32) (.leaf 0x3fce0e13#32))) (.node 1 (.leaf 0x01c2bc23#32) (.node 1 (.leaf 0x007282b3#32) (.leaf 0x00730333#32)))) (.node 3 (.node 1 (.leaf 0x80030313#32) (.node 1 (.leaf 0x0062b023#32) (.leaf 0x007282b3#32))) (.node 1 (.leaf 0x40030313#32) (.node 1 (.leaf 0x0062b023#32) (.leaf 0x007282b3#32)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x404e0e13#32) (.node 1 (.leaf 0x03c2b023#32) (.leaf 0x3fce0e13#32))) (.node 1 (.leaf 0x03c2b423#32) (.node 1 (.leaf 0x407e0e33#32) (.leaf 0x01c2b423#32)))) (.node 3 (.node 1 (.leaf 0x0002bc23#32) (.node 1 (.leaf 0x00001297#32) (.leaf 0x0a500313#32))) (.node 1 (.leaf 0xf8628223#32) (.node 1 (.leaf 0x13370337#32) (.leaf 0x02031313#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x5a536313#32) (.node 1 (.leaf 0xfa62b223#32) (.leaf 0x0cafe337#32))) (.node 1 (.leaf 0x02031313#32) (.node 1 (.leaf 0x3c336313#32) (.leaf 0xfa62b623#32)))) (.node 3 (.node 1 (.leaf 0x00000297#32) (.node 1 (.leaf 0x0a028293#32) (.leaf 0x30529073#32))) (.node 1 (.leaf 0x200002b7#32) (.node 1 (.leaf 0x1ff28293#32) (.leaf 0x3b029073#32))))))) (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x40028293#32) (.node 1 (.leaf 0x3b129073#32) (.leaf 0x40028293#32))) (.node 1 (.leaf 0x3b229073#32) (.node 1 (.leaf 0x40028293#32) (.leaf 0x3b329073#32)))) (.node 3 (.node 1 (.leaf 0x40028293#32) (.node 1 (.leaf 0x3b429073#32) (.leaf 0x40028293#32))) (.node 1 (.leaf 0x3b529073#32) (.node 1 (.leaf 0x200032b7#32) (.leaf 0xfff28293#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x3b629073#32) (.node 1 (.leaf 0x4dce92b7#32) (.leaf 0xc0c28293#32))) (.node 1 (.leaf 0x00129293#32) (.node 1 (.leaf 0x3002b073#32) (.leaf 0x0099a337#32)))) (.node 3 (.node 1 (.leaf 0xb9d30313#32) (.node 1 (.leaf 0x02031313#32) (.leaf 0x0062e2b3#32))) (.node 1 (.leaf 0x3a029073#32) (.node 1 (.leaf 0x800012b7#32) (.leaf 0x02029293#32)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x00080337#32) (.node 1 (.leaf 0x0062e2b3#32) (.leaf 0x0082e293#32))) (.node 1 (.leaf 0x18029073#32) (.node 1 (.leaf 0x12000073#32) (.leaf 0x00000293#32)))) (.node 3 (.node 1 (.leaf 0x00000313#32) (.node 1 (.leaf 0x00000393#32) (.leaf 0x00000e13#32))) (.node 1 (.leaf 0x30200073#32) (.node 1 (.leaf 0x342022f3#32) (.leaf 0xff828293#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x10029863#32) (.node 1 (.leaf 0x00001297#32) (.leaf 0xecc2be03#32))) (.node 1 (.leaf 0xed42be83#32) (.node 1 (.leaf 0xffd88313#32) (.leaf 0x06031663#32)))) (.node 3 (.node 1 (.leaf 0x00050f13#32) (.node 1 (.leaf 0x158000ef#32) (.leaf 0xeea2b623#32))) (.node 1 (.leaf 0xee62ba23#32) (.node 1 (.leaf 0x100002b7#32) (.leaf 0x04900313#32)))))))) (.node 48 (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x00628023#32) (.node 1 (.leaf 0x05000313#32) (.leaf 0x00628023#32))) (.node 1 (.leaf 0x04300313#32) (.node 1 (.leaf 0x00628023#32) (.leaf 0x05f00313#32)))) (.node 3 (.node 1 (.leaf 0x00628023#32) (.node 1 (.leaf 0x800022b7#32) (.leaf 0x02029293#32))) (.node 1 (.leaf 0x00080337#32) (.node 1 (.leaf 0x0062e2b3#32) (.leaf 0x00b2e293#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x18029073#32) (.node 1 (.leaf 0x12000073#32) (.leaf 0x000042b7#32))) (.node 1 (.leaf 0x34129073#32) (.node 1 (.leaf 0x00000513#32) (.leaf 0x00000593#32)))) (.node 3 (.node 1 (.leaf 0x00000893#32) (.node 1 (.leaf 0x0680006f#32) (.leaf 0x341023f3#32))) (.node 1 (.leaf 0x00438393#32) (.node 1 (.leaf 0x34139073#32) (.leaf 0xfff30313#32)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x06031c63#32) (.node 1 (.leaf 0xeec2bf03#32) (.leaf 0x00af4f33#32))) (.node 1 (.leaf 0xef42b283#32) (.node 1 (.leaf 0x0d4000ef#32) (.leaf 0x00531a63#32)))) (.node 3 (.node 1 (.leaf 0x00100513#32) (.node 1 (.leaf 0x5f4343b7#32) (.leaf 0x14d38393#32))) (.node 1 (.leaf 0x0100006f#32) (.node 1 (.leaf 0x00000513#32) (.leaf 0x5f4a43b7#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x55238393#32) (.node 1 (.leaf 0x10000337#32) (.leaf 0x00730023#32))) (.node 1 (.leaf 0x0083d393#32) (.node 1 (.leaf 0x00730023#32) (.leaf 0x0083d393#32)))) (.node 3 (.node 1 (.leaf 0x00730023#32) (.node 1 (.leaf 0x0083d393#32) (.leaf 0x00730023#32))) (.node 1 (.leaf 0x00000e13#32) (.node 1 (.leaf 0x00000e93#32) (.leaf 0x00000f13#32))))))) (.node 24 (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x00000f93#32) (.node 1 (.leaf 0x00000093#32) (.leaf 0x00000293#32))) (.node 1 (.leaf 0x00000313#32) (.node 1 (.leaf 0x00000393#32) (.leaf 0x30200073#32)))) (.node 3 (.node 1 (.leaf 0xfff00513#32) (.node 1 (.leaf 0xfd9ff06f#32) (.leaf 0xffb28293#32))) (.node 1 (.leaf 0x02029a63#32) (.node 1 (.leaf 0x341022f3#32) (.leaf 0x00428293#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x34129073#32) (.node 1 (.leaf 0x100002b7#32) (.leaf 0x04d00313#32))) (.node 1 (.leaf 0x00628023#32) (.node 1 (.leaf 0x00628023#32) (.leaf 0x05500313#32)))) (.node 3 (.node 1 (.leaf 0x00628023#32) (.node 1 (.leaf 0x05f00313#32) (.leaf 0x00628023#32))) (.node 1 (.leaf 0xfb1ff06f#32) (.node 1 (.leaf 0x00828293#32) (.leaf 0x02029063#32)))))) (.node 12 (.node 6 (.node 3 (.node 1 (.leaf 0x10000337#32) (.node 1 (.leaf 0x04f00393#32) (.leaf 0x00730023#32))) (.node 1 (.leaf 0x04b00393#32) (.node 1 (.leaf 0x00730023#32) (.leaf 0x00a00393#32)))) (.node 3 (.node 1 (.leaf 0x00730023#32) (.node 1 (.leaf 0x10500073#32) (.leaf 0xffdff06f#32))) (.node 1 (.leaf 0xfff00f93#32) (.node 1 (.leaf 0x003fdf93#32) (.leaf 0x03ee0333#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x03ee33b3#32) (.node 1 (.leaf 0x00339393#32) (.leaf 0x03d35f13#32))) (.node 1 (.leaf 0x01e3e3b3#32) (.node 1 (.leaf 0x01f37333#32) (.leaf 0x00730333#32)))) (.node 3 (.node 1 (.leaf 0x01d30333#32) (.node 1 (.leaf 0x03d35393#32) (.leaf 0x01f37333#32))) (.node 2 (.node 1 (.leaf 0x00730333#32) (.leaf 0x01f36463#32)) (.node 1 (.leaf 0x41f30333#32) (.leaf 0x00008067#32)))))))))
private def s3DomATree : WordTree := (.node 4 (.node 2 (.node 1 (.leaf 0x5eedd537#32) (.leaf 0xafe50513#32)) (.node 1 (.leaf 0x000035b7#32) (.leaf 0x00a5b023#32))) (.node 2 (.node 1 (.leaf 0x0005b503#32) (.leaf 0x00300893#32)) (.node 1 (.leaf 0x00000073#32) (.leaf 0xffdff06f#32))))
private def s3DomBTree : WordTree := (.node 6 (.node 3 (.node 1 (.leaf 0x00400893#32) (.node 1 (.leaf 0x00000513#32) (.leaf 0x00000073#32))) (.node 1 (.leaf 0x000055b7#32) (.node 1 (.leaf 0x00a5b023#32) (.leaf 0x00100513#32)))) (.node 3 (.node 1 (.leaf 0x00000073#32) (.node 1 (.leaf 0x00003537#32) (.leaf 0x00053583#32))) (.node 1 (.leaf 0x00001537#32) (.node 1 (.leaf 0x00053583#32) (.leaf 0xffdff06f#32)))))

set_option maxRecDepth 2048 in
private theorem s3RomLen_eq : bootStage3SuperoptRom.length = 193 := by decide

set_option maxRecDepth 8192 in
private theorem s3RomTree_wf : s3RomTree.wellFormed = true := by decide

set_option maxRecDepth 8192 in
private theorem s3RomTree_toList : s3RomTree.toList = bootStage3SuperoptRom := by decide

private theorem s3RomTree_get (idx : Nat) : s3RomTree.get idx = bootStage3SuperoptRom[idx]? := by
  rw [WordTree.get_eq_toList s3RomTree s3RomTree_wf idx, s3RomTree_toList]

private theorem s3DomATree_get (idx : Nat) : s3DomATree.get idx = domAPayload[idx]? := by
  rw [WordTree.get_eq_toList s3DomATree (by decide) idx]
  have h : s3DomATree.toList = domAPayload := by decide
  rw [h]

private theorem s3DomBTree_get (idx : Nat) : s3DomBTree.get idx = domBPayload[idx]? := by
  rw [WordTree.get_eq_toList s3DomBTree (by decide) idx]
  have h : s3DomBTree.toList = domBPayload := by decide
  rw [h]

private def s3Pages0 : Stage3Pages :=
  { p0 := fastRomPage s3RomTree
    p1 := zeroPage
    p2 := fastRomPage s3DomATree
    p3 := zeroPage
    p4 := fastRomPage s3DomBTree
    p5 := zeroPage
    p8 := zeroPage
    p9 := zeroPage
    pA := zeroPage
    pB := zeroPage
    pC := zeroPage
    pD := zeroPage }

private theorem Stage3Pages.get_0 (ps : Stage3Pages) : ps.get 0 = ps.p0 := rfl
private theorem Stage3Pages.get_2 (ps : Stage3Pages) : ps.get 2 = ps.p2 := rfl
private theorem Stage3Pages.get_4 (ps : Stage3Pages) : ps.get 4 = ps.p4 := rfl

private theorem initStage3Mem_eq_mkPageMem :
    initStage3Mem bootStage3SuperoptRom domAPayload domBPayload = mkPageMem s3Pages0 := by
  have hLenM : bootStage3SuperoptRom.length = 193 := s3RomLen_eq
  have hLenA : domAPayload.length ≤ 2 ^ 4 := by decide
  have hLenB : domBPayload.length ≤ 2 ^ 4 := by decide
  funext addr
  unfold initStage3Mem mkPageMem
  by_cases hIn : 0x80000000 ≤ addr.toNat ∧ addr.toNat < 0x80010000
  · have hInB : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = true := by
      simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]
      exact hIn
    simp only [hInB, ↓reduceIte]
    by_cases hP0 : (addr.toNat - 0x80000000) / 4096 = 0
    · rw [hP0, Stage3Pages.get_0]
      have hOff : addr.toNat - MROM_BASE.toNat = (addr.toNat - 0x80000000) % 4096 := by simp [MROM_BASE]; omega
      have hA := loadWordListByte_none_of_lt DOMA_CODE_BASE addr domAPayload (by simp [DOMA_CODE_BASE]; omega)
      have hB := loadWordListByte_none_of_lt DOMB_CODE_BASE addr domBPayload (by simp [DOMB_CODE_BASE]; omega)
      rw [hA, hB]
      dsimp only [s3Pages0]
      have hM := loadWordListByte_eq_fastRomPage MROM_BASE addr bootStage3SuperoptRom s3RomTree s3RomTree_get
        (by simp [MROM_BASE]; omega)
      rw [hOff] at hM
      exact hM
    · by_cases hP2 : (addr.toNat - 0x80000000) / 4096 = 2
      · rw [hP2, Stage3Pages.get_2]
        have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom
          (by simp [MROM_BASE]; omega) (by simp [MROM_BASE]; omega)
        have hB := loadWordListByte_none_of_lt DOMB_CODE_BASE addr domBPayload (by simp [DOMB_CODE_BASE]; omega)
        rw [hM, hB]
        dsimp only [s3Pages0]
        have hOff : addr.toNat - DOMA_CODE_BASE.toNat = (addr.toNat - 0x80000000) % 4096 := by simp [DOMA_CODE_BASE]; omega
        have hA := loadWordListByte_eq_fastRomPage DOMA_CODE_BASE addr domAPayload s3DomATree s3DomATree_get
          (by simp [DOMA_CODE_BASE]; omega)
        rw [hOff] at hA
        exact hA
      · by_cases hP4 : (addr.toNat - 0x80000000) / 4096 = 4
        · rw [hP4, Stage3Pages.get_4]
          have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom
            (by simp [MROM_BASE]; omega) (by simp [MROM_BASE]; omega)
          have hA := loadWordListByte_none_of_ge DOMA_CODE_BASE addr domAPayload
            (by simp [DOMA_CODE_BASE]; omega) (by simp [DOMA_CODE_BASE]; omega)
          rw [hM, hA]
          dsimp only [s3Pages0]
          have hOff : addr.toNat - DOMB_CODE_BASE.toNat = (addr.toNat - 0x80000000) % 4096 := by simp [DOMB_CODE_BASE]; omega
          have hB := loadWordListByte_eq_fastRomPage DOMB_CODE_BASE addr domBPayload s3DomBTree s3DomBTree_get
            (by simp [DOMB_CODE_BASE]; omega)
          rw [hOff] at hB
          exact hB
        · have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom
            (by simp [MROM_BASE]; omega) (by simp [MROM_BASE]; omega)
          have hA : loadWordListByte DOMA_CODE_BASE domAPayload addr = none := by
            by_cases hlt : addr.toNat < DOMA_CODE_BASE.toNat
            · exact loadWordListByte_none_of_lt _ _ _ hlt
            · exact loadWordListByte_none_of_ge _ _ _ (by omega) (by simp [DOMA_CODE_BASE] at hlt ⊢; omega)
          have hB : loadWordListByte DOMB_CODE_BASE domBPayload addr = none := by
            by_cases hlt : addr.toNat < DOMB_CODE_BASE.toNat
            · exact loadWordListByte_none_of_lt _ _ _ hlt
            · exact loadWordListByte_none_of_ge _ _ _ (by omega) (by simp [DOMB_CODE_BASE] at hlt ⊢; omega)
          rw [hM, hA, hB]
          have hPgZero : s3Pages0.get ((addr.toNat - 0x80000000) / 4096) ((addr.toNat - 0x80000000) % 4096) = 0#8 := by
            unfold Stage3Pages.get s3Pages0 zeroPage
            simp only [beq_false_of_ne hP0, beq_false_of_ne hP2, beq_false_of_ne hP4, Bool.false_eq_true, ↓reduceIte, ite_self]
          exact hPgZero.symm
  · have hInB : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = false := by
      cases hC : ((0x80000000#64).ule addr && addr.ult 0x80010000#64)
      · rfl
      · exfalso
        simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat] at hC
        exact hIn hC
    simp only [hInB, Bool.false_eq_true, ↓reduceIte]
    have hM : loadWordListByte MROM_BASE bootStage3SuperoptRom addr = none := by
      by_cases hlt : addr.toNat < MROM_BASE.toNat
      · exact loadWordListByte_none_of_lt _ _ _ hlt
      · exact loadWordListByte_none_of_ge _ _ _ (by omega) (by simp [MROM_BASE] at hlt ⊢; omega)
    have hA : loadWordListByte DOMA_CODE_BASE domAPayload addr = none := by
      by_cases hlt : addr.toNat < DOMA_CODE_BASE.toNat
      · exact loadWordListByte_none_of_lt _ _ _ hlt
      · exact loadWordListByte_none_of_ge _ _ _ (by omega) (by simp [DOMA_CODE_BASE] at hlt ⊢; omega)
    have hB : loadWordListByte DOMB_CODE_BASE domBPayload addr = none := by
      by_cases hlt : addr.toNat < DOMB_CODE_BASE.toNat
      · exact loadWordListByte_none_of_lt _ _ _ hlt
      · exact loadWordListByte_none_of_ge _ _ _ (by omega) (by simp [DOMB_CODE_BASE] at hlt ⊢; omega)
    rw [hM, hA, hB]

private theorem verifyStage3Trace_add (m n : Nat) (st : Stage3State) (ok : Bool) (c : Nat) :
    verifyStage3Trace (m + n) st ok c =
      let r := verifyStage3Trace m st ok c
      verifyStage3Trace n r.2.2 r.1 r.2.1 := by
  induction m generalizing st ok c with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [verifyStage3Trace]
    split
    · exact ih (stepStage3 st) _ _
    · exact ih (stepStage3 st) _ _

private theorem stepStage3_of_halted (st : Stage3State) (h : st.halted = true) :
    stepStage3 st = st := by
  unfold stepStage3
  simp only [h, Bool.true_or, ↓reduceIte]

private theorem verifyStage3Trace_halted (n : Nat) (st : Stage3State) (ok : Bool) (c : Nat)
    (hH : st.halted = true) (hM : st.privMode = PRIV_M) :
    verifyStage3Trace n st ok c = (ok, c, st) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold verifyStage3Trace
    rw [stepStage3_of_halted st hH]
    have hCond : (st.privMode == PRIV_M && st.privMode == PRIV_U) = false := by
      rw [hM]; decide
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    exact ih

private def checkRegs3Aux (f g : BitVec 5 → BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => f (BitVec.ofNat 5 n) == g (BitVec.ofNat 5 n) && checkRegs3Aux f g n

private theorem s3_bv5_funext_aux (f g : BitVec 5 → BitVec 64) :
    ∀ (n : Nat), checkRegs3Aux f g n = true → ∀ k, k < n → f (BitVec.ofNat 5 k) = g (BitVec.ofNat 5 k)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [checkRegs3Aux, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : k = n
    · subst heq; exact h.1
    · exact s3_bv5_funext_aux f g n h.2 k (by omega)

private theorem s3_bv5_funext (f g : BitVec 5 → BitVec 64)
    (h : checkRegs3Aux f g 32 = true) : f = g := by
  funext r
  have hEq := s3_bv5_funext_aux f g 32 h r.toNat r.isLt
  rwa [BitVec.ofNat_toNat] at hEq

private def checkStage3StateCore (a b : Stage3State) : Bool :=
  a.pc == b.pc &&
  a.pmpcfg0 == b.pmpcfg0 &&
  a.pmpaddr0 == b.pmpaddr0 &&
  a.pmpaddr1 == b.pmpaddr1 &&
  a.pmpaddr2 == b.pmpaddr2 &&
  a.pmpaddr3 == b.pmpaddr3 &&
  a.pmpaddr4 == b.pmpaddr4 &&
  a.pmpaddr5 == b.pmpaddr5 &&
  a.pmpaddr6 == b.pmpaddr6 &&
  a.pmpaddr7 == b.pmpaddr7 &&
  a.mstatus == b.mstatus &&
  a.mtvec == b.mtvec &&
  a.mepc == b.mepc &&
  a.mcause == b.mcause &&
  a.mtval == b.mtval &&
  a.satp == b.satp &&
  a.mcycle == b.mcycle &&
  a.mmuWalks == b.mmuWalks &&
  a.privMode == b.privMode &&
  a.uartTx == b.uartTx &&
  a.halted == b.halted &&
  a.trapped == b.trapped &&
  checkRegs3Aux a.regs b.regs 32

private theorem stage3State_eq_of_check (a b : Stage3State)
    (hCore : checkStage3StateCore a b = true) (hMem : a.mem = b.mem) : a = b := by
  cases a; cases b
  simp only [checkStage3StateCore, Bool.and_eq_true, beq_iff_eq] at hCore
  rcases hCore with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, hRegs⟩
  dsimp only at hMem
  exact (Stage3State.mk.injEq ..).mpr
    ⟨h1, s3_bv5_funext _ _ hRegs, hMem, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩

private def checkStage3TraceRes (r : Bool × Nat × Stage3State) (ok : Bool) (c : Nat) (s : Stage3State) : Bool :=
  r.1 == ok && r.2.1 == c && checkStage3StateCore r.2.2 s

private theorem s3TraceChunk_eq (r : Bool × Nat × Stage3State) (ok : Bool) (c : Nat) (s : Stage3State)
    (hCheck : checkStage3TraceRes r ok c s = true) (hMem : r.2.2.mem = s.mem) :
    r = (ok, c, s) := by
  rcases r with ⟨ok', c', st'⟩
  simp only [checkStage3TraceRes, Bool.and_eq_true, beq_iff_eq] at hCheck
  rcases hCheck with ⟨⟨hOk, hC⟩, hCore⟩
  dsimp only at hMem
  rw [hOk, hC, stage3State_eq_of_check st' s hCore hMem]

private def s3Pages1 : Stage3Pages :=
  { s3Pages0 with
    p8 := pageWriteU64 zeroPage 0x000 PTE_DOMA_L2
    p9 := pageWriteU64 zeroPage 0x000 PTE_DOMA_L1
    pA := pageWriteU64 (pageWriteU64 zeroPage 0x010 PTE_DOMA_CODE) 0x018 PTE_DOMA_DATA }

private def s3Pages2 : Stage3Pages :=
  { s3Pages1 with
    pB := pageWriteU64 zeroPage 0x000 PTE_DOMB_L2
    pC := pageWriteU64 zeroPage 0x000 PTE_DOMB_L1
    pD := pageWriteU64
            (pageWriteU64
              (pageWriteU64
                (pageWriteU64 zeroPage 0x020 PTE_DOMB_CODE)
                0x028 PTE_DOMB_DATA)
              0x008 PTE_DOMB_ADV_VAULT)
            0x018 0#64 }

private def s3Pages3 : Stage3Pages :=
  { s3Pages2 with
    p1 := pageWriteU64
            (pageWriteU64
              (pageWriteByte zeroPage 0x000 0xA5#8)
              0x020 STAGE3_WC_K1)
            0x028 STAGE3_WC_K2 }

private def s3Pages4 : Stage3Pages :=
  { s3Pages3 with
    p3 := pageWriteU64 zeroPage 0x000 STAGE3_IPC_MSG }

private def s3Pages5 : Stage3Pages :=
  { s3Pages4 with
    p1 := pageWriteU64 (pageWriteU64 s3Pages4.p1 0x040 STAGE3_IPC_MSG) 0x048 STAGE3_IPC_TAG }

private def s3Pages6 : Stage3Pages :=
  { s3Pages5 with
    p5 := pageWriteU64 zeroPage 0x000 1#64 }

private def s3S0 : Stage3State :=
  { mem := mkPageMem s3Pages0 }

private def s3S16 : Stage3State :=
  { s3S0 with
    pc     := 0x80000040#64
    regs   := fun r => if r == 5#5 then 0x8000a000#64 else if r == 6#5 then 0x20002801#64 else if r == 7#5 then 0x1000#64 else if r == 28#5 then 0x20000cd7#64 else 0#64
    mem    := mkPageMem s3Pages1
    mepc   := 0x2000#64
    mcycle := 16 }

private def s3S31 : Stage3State :=
  { s3S16 with
    pc     := 0x8000007c#64
    regs   := fun r => if r == 5#5 then 0x8000d000#64 else if r == 6#5 then 0x20003401#64 else if r == 7#5 then 0x1000#64 else if r == 28#5 then 0x200004d7#64 else 0#64
    mem    := mkPageMem s3Pages2
    mcycle := 31 }

private def s3S42 : Stage3State :=
  { s3S31 with
    pc     := 0x800000a8#64
    regs   := fun r => if r == 5#5 then 0x8000107c#64 else if r == 6#5 then 0x0cafe000000003c3#64 else if r == 7#5 then 0x1000#64 else if r == 28#5 then 0x200004d7#64 else 0#64
    mem    := mkPageMem s3Pages3
    mcycle := 42 }

private def s3S82 : Stage3State :=
  { s3S42 with
    pc       := 0x2000#64
    regs     := fun _ => 0#64
    pmpcfg0  := STAGE3_PMPCFG0
    pmpaddr0 := STAGE3_PMPADDR0
    pmpaddr1 := STAGE3_PMPADDR1
    pmpaddr2 := STAGE3_PMPADDR2
    pmpaddr3 := STAGE3_PMPADDR3
    pmpaddr4 := STAGE3_PMPADDR4
    pmpaddr5 := STAGE3_PMPADDR5
    pmpaddr6 := STAGE3_PMPADDR6
    mstatus  := 0x0000000a00000000#64
    mtvec    := 0x80000148#64
    satp     := SATP_DOMA
    mcycle   := 82
    privMode := PRIV_U }

private def s3S86 : Stage3State :=
  { s3S82 with
    pc       := 0x2010#64
    regs     := fun r => if r == 10#5 then 0x5eedcafe#64 else if r == 11#5 then 0x3000#64 else 0#64
    mem      := mkPageMem s3Pages4
    mcycle   := 86
    mmuWalks := 5 }

private def s3S95 : Stage3State :=
  { s3S86 with
    pc       := 0x80000160#64
    regs     := fun r => if r == 5#5 then 0x80001154#64 else if r == 10#5 then 0x5eedcafe#64 else if r == 11#5 then 0x3000#64 else if r == 17#5 then 3#64 else if r == 28#5 then 0x13370000000005a5#64 else if r == 29#5 then 0x0cafe000000003c3#64 else 0#64
    mepc     := 0x2018#64
    mcause   := 8#64
    mcycle   := 95
    mmuWalks := 9
    privMode := PRIV_M }

private def s3S116 : Stage3State :=
  { s3S95 with
    pc     := 0x80000178#64
    regs   := fun r => if r == 1#5 then 0x80000170#64 else if r == 5#5 then 0x80001154#64 else if r == 6#5 then 0x0341e2180d3b28b5#64 else if r == 7#5 then 1#64 else if r == 10#5 then 0x5eedcafe#64 else if r == 11#5 then 0x3000#64 else if r == 17#5 then 3#64 else if r == 28#5 then 0x13370000000005a5#64 else if r == 29#5 then 0x0cafe000000003c3#64 else if r == 30#5 then 3#64 else if r == 31#5 then 0x1fffffffffffffff#64 else 0#64
    mem    := mkPageMem s3Pages5
    mcycle := 116 }

private def s3S147 : Stage3State :=
  { s3S116 with
    pc       := 0x4000#64
    regs     := fun _ => 0#64
    mepc     := 0x4000#64
    satp     := SATP_DOMB
    mcycle   := 147
    privMode := PRIV_U
    uartTx   := [0x49#8, 0x50#8, 0x43#8, 0x5f#8] }

private def s3S166 : Stage3State :=
  { s3S147 with
    pc       := 0x800001f0#64
    regs     := fun r => if r == 5#5 then 0x0341e2180d3b28b5#64 else if r == 7#5 then 0x400c#64 else if r == 17#5 then 4#64 else if r == 28#5 then 0x13370000000005a5#64 else if r == 29#5 then 0x0cafe000000003c3#64 else if r == 30#5 then 0x5eedcafe#64 else 0#64
    mepc     := 0x400c#64
    mcycle   := 166
    mmuWalks := 12
    privMode := PRIV_M }

private def s3S204 : Stage3State :=
  { s3S166 with
    pc       := 0x400c#64
    regs     := fun r => if r == 10#5 then 1#64 else if r == 17#5 then 4#64 else 0#64
    mcycle   := 204
    privMode := PRIV_U
    uartTx   := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8] }

private def s3S206 : Stage3State :=
  { s3S204 with
    pc       := 0x4014#64
    regs     := fun r => if r == 10#5 then 1#64 else if r == 11#5 then 0x5000#64 else if r == 17#5 then 4#64 else 0#64
    mem      := mkPageMem s3Pages6
    mcycle   := 206
    mmuWalks := 15 }

private def s3S223 : Stage3State :=
  { s3S206 with
    pc       := 0x800001ec#64
    regs     := fun r => if r == 5#5 then 0x80001154#64 else if r == 7#5 then 0x401c#64 else if r == 10#5 then 1#64 else if r == 11#5 then 0x5000#64 else if r == 17#5 then 4#64 else if r == 28#5 then 0x13370000000005a5#64 else if r == 29#5 then 0x0cafe000000003c3#64 else if r == 30#5 then 0x5eedcaff#64 else 0#64
    mepc     := 0x401c#64
    mcycle   := 223
    mmuWalks := 17
    privMode := PRIV_M }

private def s3S261 : Stage3State :=
  { s3S223 with
    pc       := 0x401c#64
    regs     := fun r => if r == 11#5 then 0x5000#64 else if r == 17#5 then 4#64 else 0#64
    mcycle   := 261
    privMode := PRIV_U
    uartTx   := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8, 0x52#8, 0x45#8, 0x4a#8, 0x5f#8] }

private def s3S285 : Stage3State :=
  { s3S261 with
    pc       := 0x4024#64
    regs     := fun r => if r == 10#5 then 0x3000#64 else if r == 11#5 then 0x5000#64 else if r == 17#5 then 4#64 else 0#64
    mepc     := 0x4024#64
    mcause   := 0xd#64
    mtval    := 0x3000#64
    mcycle   := 285
    mmuWalks := 20
    privMode := PRIV_U
    uartTx   := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8, 0x52#8, 0x45#8, 0x4a#8, 0x5f#8, 0x4d#8, 0x4d#8, 0x55#8, 0x5f#8] }

private def s3S302 : Stage3State :=
  { s3S285 with
    pc       := 0x800002c0#64
    regs     := fun r => if r == 6#5 then 0x10000000#64 else if r == 7#5 then 0xa#64 else if r == 10#5 then 0x1000#64 else if r == 11#5 then 0x5000#64 else if r == 17#5 then 4#64 else 0#64
    mepc     := 0x4028#64
    mcause   := 5#64
    mtval    := 0x1000#64
    mcycle   := 302
    mmuWalks := 23
    privMode := PRIV_M
    uartTx   := expectedUartStage3
    halted   := true }

set_option maxRecDepth 16384 in
private theorem s3_chunk1 :
    verifyStage3Trace 16 s3S0 true 0 = (true, 0, s3S16) := by
  refine s3TraceChunk_eq _ true 0 s3S16 rfl ?_
  have hRaw : (verifyStage3Trace 16 s3S0 true 0).2.2.mem =
      writeU64 (writeU64 (writeU64 (writeU64 (mkPageMem s3Pages0)
        0x80008000#64 PTE_DOMA_L2)
        0x80009000#64 PTE_DOMA_L1)
        0x8000A010#64 PTE_DOMA_CODE)
        0x8000A018#64 PTE_DOMA_DATA := rfl
  rw [hRaw,
      mkPageMem_writeU64 _ 0x80008000#64 8 0x000 PTE_DOMA_L2 rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x80009000#64 9 0x000 PTE_DOMA_L1 rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000A010#64 10 0x010 PTE_DOMA_CODE rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000A018#64 10 0x018 PTE_DOMA_DATA rfl (by omega) (by omega) rfl]
  rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk2 :
    verifyStage3Trace 15 s3S16 true 0 = (true, 0, s3S31) := by
  refine s3TraceChunk_eq _ true 0 s3S31 rfl ?_
  have hRaw : (verifyStage3Trace 15 s3S16 true 0).2.2.mem =
      writeU64 (writeU64 (writeU64 (writeU64 (writeU64 (writeU64 (mkPageMem s3Pages1)
        0x8000B000#64 PTE_DOMB_L2)
        0x8000C000#64 PTE_DOMB_L1)
        0x8000D020#64 PTE_DOMB_CODE)
        0x8000D028#64 PTE_DOMB_DATA)
        0x8000D008#64 PTE_DOMB_ADV_VAULT)
        0x8000D018#64 0#64 := rfl
  rw [hRaw,
      mkPageMem_writeU64 _ 0x8000B000#64 11 0x000 PTE_DOMB_L2 rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000C000#64 12 0x000 PTE_DOMB_L1 rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000D020#64 13 0x020 PTE_DOMB_CODE rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000D028#64 13 0x028 PTE_DOMB_DATA rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000D008#64 13 0x008 PTE_DOMB_ADV_VAULT rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x8000D018#64 13 0x018 0#64 rfl (by omega) (by omega) rfl]
  rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk3 :
    verifyStage3Trace 11 s3S31 true 0 = (true, 0, s3S42) := by
  refine s3TraceChunk_eq _ true 0 s3S42 rfl ?_
  have hRaw : (verifyStage3Trace 11 s3S31 true 0).2.2.mem =
      writeU64 (writeU64 (writeByte (mkPageMem s3Pages2)
        0x80001000#64 0xA5#8)
        0x80001020#64 STAGE3_WC_K1)
        0x80001028#64 STAGE3_WC_K2 := rfl
  rw [hRaw,
      mkPageMem_writeByte _ 0x80001000#64 1 0x000 0xA5#8 rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x80001020#64 1 0x020 STAGE3_WC_K1 rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x80001028#64 1 0x028 STAGE3_WC_K2 rfl (by omega) (by omega) rfl]
  rfl

set_option maxRecDepth 32768 in
private theorem s3_chunk4 :
    verifyStage3Trace 40 s3S42 true 0 = (true, 1, s3S82) :=
  s3TraceChunk_eq _ true 1 s3S82 rfl rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk6a :
    verifyStage3Trace 4 s3S82 true 1 = (true, 1, s3S86) := by
  refine s3TraceChunk_eq _ true 1 s3S86 rfl ?_
  have hRaw : (verifyStage3Trace 4 s3S82 true 1).2.2.mem =
      writeU64 (mkPageMem s3Pages3) 0x80003000#64 STAGE3_IPC_MSG := rfl
  rw [hRaw, mkPageMem_writeU64 _ 0x80003000#64 3 0x000 STAGE3_IPC_MSG rfl (by omega) (by omega) rfl]
  rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk6b :
    verifyStage3Trace 9 s3S86 true 1 = (true, 1, s3S95) :=
  s3TraceChunk_eq _ true 1 s3S95 rfl rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk7 :
    verifyStage3Trace 21 s3S95 true 1 = (true, 1, s3S116) := by
  refine s3TraceChunk_eq _ true 1 s3S116 rfl ?_
  have hRaw : (verifyStage3Trace 21 s3S95 true 1).2.2.mem =
      writeU64 (writeU64 (mkPageMem s3Pages4)
        0x80001040#64 STAGE3_IPC_MSG)
        0x80001048#64 STAGE3_IPC_TAG := rfl
  rw [hRaw,
      mkPageMem_writeU64 _ 0x80001040#64 1 0x040 STAGE3_IPC_MSG rfl (by omega) (by omega) rfl,
      mkPageMem_writeU64 _ 0x80001048#64 1 0x048 STAGE3_IPC_TAG rfl (by omega) (by omega) rfl]
  rfl

set_option maxRecDepth 32768 in
private theorem s3_chunk8 :
    verifyStage3Trace 31 s3S116 true 1 = (true, 2, s3S147) :=
  s3TraceChunk_eq _ true 2 s3S147 rfl rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk10 :
    verifyStage3Trace 19 s3S147 true 2 = (true, 2, s3S166) :=
  s3TraceChunk_eq _ true 2 s3S166 rfl rfl

set_option maxRecDepth 32768 in
private theorem s3_chunk11 :
    verifyStage3Trace 38 s3S166 true 2 = (true, 3, s3S204) :=
  s3TraceChunk_eq _ true 3 s3S204 rfl rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk13a :
    verifyStage3Trace 2 s3S204 true 3 = (true, 3, s3S206) := by
  refine s3TraceChunk_eq _ true 3 s3S206 rfl ?_
  have hRaw : (verifyStage3Trace 2 s3S204 true 3).2.2.mem =
      writeU64 (mkPageMem s3Pages5) 0x80005000#64 1#64 := rfl
  rw [hRaw, mkPageMem_writeU64 _ 0x80005000#64 5 0x000 1#64 rfl (by omega) (by omega) rfl]
  rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk13b :
    verifyStage3Trace 17 s3S206 true 3 = (true, 3, s3S223) :=
  s3TraceChunk_eq _ true 3 s3S223 rfl rfl

set_option maxRecDepth 32768 in
private theorem s3_chunk14 :
    verifyStage3Trace 38 s3S223 true 3 = (true, 4, s3S261) :=
  s3TraceChunk_eq _ true 4 s3S261 rfl rfl

set_option maxRecDepth 32768 in
private theorem s3_chunk16 :
    verifyStage3Trace 24 s3S261 true 4 = (true, 5, s3S285) :=
  s3TraceChunk_eq _ true 5 s3S285 rfl rfl

set_option maxRecDepth 16384 in
private theorem s3_chunk18 :
    verifyStage3Trace 17 s3S285 true 5 = (true, 5, s3S302) :=
  s3TraceChunk_eq _ true 5 s3S302 rfl rfl

private theorem s3_chain {m n : Nat} {s0 s1 s2 : Stage3State} {ok0 ok1 ok2 : Bool} {c0 c1 c2 : Nat}
    (h1 : verifyStage3Trace m s0 ok0 c0 = (ok1, c1, s1))
    (h2 : verifyStage3Trace n s1 ok1 c1 = (ok2, c2, s2)) :
    verifyStage3Trace (m + n) s0 ok0 c0 = (ok2, c2, s2) := by
  rw [verifyStage3Trace_add, h1]
  exact h2

private theorem s3_trace_330 :
    verifyStage3Trace STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload) true 0 =
      (true, 5, s3S302) := by
  have hInit : mkStage3State bootStage3SuperoptRom domAPayload domBPayload = s3S0 := by
    unfold mkStage3State s3S0
    rw [initStage3Mem_eq_mkPageMem]
  rw [hInit]
  have h330 : STAGE3_FUEL =
      16 + (15 + (11 + (40 + (4 + (9 + (21 + (31 + (19 + (38 + (2 + (17 + (38 + (24 + (17 + 28)))))))))))))) := rfl
  rw [h330]
  exact
    s3_chain s3_chunk1
    (s3_chain s3_chunk2
    (s3_chain s3_chunk3
    (s3_chain s3_chunk4
    (s3_chain s3_chunk6a
    (s3_chain s3_chunk6b
    (s3_chain s3_chunk7
    (s3_chain s3_chunk8
    (s3_chain s3_chunk10
    (s3_chain s3_chunk11
    (s3_chain s3_chunk13a
    (s3_chain s3_chunk13b
    (s3_chain s3_chunk14
    (s3_chain s3_chunk16
    (s3_chain s3_chunk18
      (verifyStage3Trace_halted 28 s3S302 true 5 rfl rfl)))))))))))))))

private theorem stage3_superopt_contract_ok :
    passesStage3Contract bootStage3SuperoptRom 302 = true := by
  unfold passesStage3Contract
  dsimp only
  rw [s3_trace_330]
  decide

/-- Stage-3 Headline Theorem 1 (`stage3_baseline_boots_ok`):
    Baseline Stage-3 ROM (275 insns / 1100 B / 328 cycles) boots live 3-level Sv39 page tables
    before locking 7-entry PMP (`pmp6` read-only), runs Domain A (`ASID 1`) -> M-mode RV64M
    `F_{2^61 - 1}` Wegman–Carter MAC -> scrubbed ASID context switch -> Domain B (`ASID 2`),
    verifies authentic MAC (`"MAC_"`), rejects 1-bit tamper (`"REJ_"`), traps cross-domain Sv39
    Load Page Fault (`mcause = 13`, `"MMU_"`), traps adversarial Vault PTE at PMP1 (`mcause = 5`,
    `mtval = 0x1000`, `"OK\n"`), and halts cleanly at WFI with `mmuWalks = 23`, Vault canary `0xA5`,
    and stored mailbox tag matching `PhysProofISA.ItsCrypto.wcMac61`. -/
theorem stage3_baseline_boots_ok :
    let st := runStage3 STAGE3_FUEL (mkStage3State bootStage3BaselineRom domAPayload domBPayload)
    passesStage3Contract bootStage3BaselineRom 328 = true ∧
    observeStage3 st = expectedStage3Obs ∧
    st.mcycle = 328 ∧
    stage3PmpActive st ∧
    stage3DomBPtValid st ∧
    st.halted = true ∧
    st.trapped = false ∧
    st.uartTx = expectedUartStage3 ∧
    st.satp = SATP_DOMB ∧
    st.mcause = CAUSE_LOAD_FAULT ∧
    st.mtval = DOMB_VA_ADV_VAULT ∧
    st.mmuWalks > 0 ∧
    st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    (readU64 st.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_IPC_MSG_FIN).val :=
  ⟨stage3_baseline_contract_ok,
   passesStage3Contract_unpack bootStage3BaselineRom 328 stage3_baseline_contract_ok⟩

/-- Stage-3 Headline Theorem 2 (`stage3_superopt_boots_ok`):
    Superoptimized Stage-3 ROM (193 insns / 772 B / 302 cycles) satisfies the exact same full
    Stage-3 live Sv39 + ASID context-switch + `F_{2^61 - 1}` Wegman–Carter IPC contract. -/
theorem stage3_superopt_boots_ok :
    let st := runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)
    passesStage3Contract bootStage3SuperoptRom 302 = true ∧
    observeStage3 st = expectedStage3Obs ∧
    st.mcycle = 302 ∧
    stage3PmpActive st ∧
    stage3DomBPtValid st ∧
    st.halted = true ∧
    st.trapped = false ∧
    st.uartTx = expectedUartStage3 ∧
    st.satp = SATP_DOMB ∧
    st.mcause = CAUSE_LOAD_FAULT ∧
    st.mtval = DOMB_VA_ADV_VAULT ∧
    st.mmuWalks > 0 ∧
    st.mem STAGE3_VAULT_CANARY_ADDR = 0xA5#8 ∧
    (readU64 st.mem STAGE3_IPC_TAG_ADDR).toNat =
      (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_IPC_MSG_FIN).val :=
  ⟨stage3_superopt_contract_ok,
   passesStage3Contract_unpack bootStage3SuperoptRom 302 stage3_superopt_contract_ok⟩

/-- Stage-3 Headline Theorem 3 (`stage3_superopt_equiv_baseline`):
    Bit-for-bit observational equivalence between `bootStage3SuperoptRom` and `bootStage3BaselineRom`
    across UART0 output, all 8 PMP entries, `satp`, trap CSRs, `mmuWalks`, Secret Vault canary/keys,
    IPC mailbox `(msg, tag)`, Domain A/B data pages, and halt status. -/
theorem stage3_superopt_equiv_baseline :
    observeStage3 (runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)) =
      observeStage3 (runStage3 STAGE3_FUEL (mkStage3State bootStage3BaselineRom domAPayload domBPayload)) := by
  rw [stage3_superopt_boots_ok.2.1, stage3_baseline_boots_ok.2.1]

set_option maxRecDepth 2048 in
/-- Stage-3 Headline Theorem 4 (`stage3_superopt_strictly_faster`):
    Strict ROM size reduction (`193 < 275` insns = `-29.8%` / `-328` B) AND strict execution
    cycle reduction (`302 < 328` cycles = `-7.9%` / `-26` cycles) of `bootStage3SuperoptRom`
    over `bootStage3BaselineRom`. -/
theorem stage3_superopt_strictly_faster :
    bootStage3SuperoptRom.length < bootStage3BaselineRom.length ∧
    stage3SuperoptCycles < stage3BaselineCycles := by
  refine ⟨by decide, ?_⟩
  unfold stage3SuperoptCycles stage3BaselineCycles
  rw [stage3_superopt_boots_ok.2.2.1, stage3_baseline_boots_ok.2.2.1]
  decide

private theorem stage3_privU_cross_domain_page_fault (st : Stage3State)
    (hPmp : stage3PmpActive st) (hPt : stage3DomBPtValid st) (hSatp : st.satp = SATP_DOMB)
    (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hLo : 0x3000#64 ≤ va) (hHi : va ≤ 0x3FFF#64) :
    translateStage3 { st with privMode := PRIV_U } va width acc = .pageFault :=
  stage3_sv39_cross_domain_page_fault { st with privMode := PRIV_U } va width acc
    hPmp hPt rfl hSatp hLo hHi

private theorem stage3_privU_pmp_blocks_vault (st : Stage3State)
    (hPmp : stage3PmpActive st) (hPt : stage3DomBPtValid st) (hSatp : st.satp = SATP_DOMB)
    (va : BitVec 64) (width : Nat)
    (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (acc : MemAccess)
    (hLo : 0x1000#64 ≤ va) (hHi : va ≤ 0x1FFF#64) :
    translateStage3 { st with privMode := PRIV_U } va width acc =
      (match acc with | .exec => .pageFault | _ => .accessFault) :=
  stage3_pmp_blocks_adversarial_vault_pte { st with privMode := PRIV_U } va width hWidth acc
    hPmp hPt rfl hSatp hLo hHi

/-- Concrete Booted-State Corollary 1: on the actual Stage-3 booted state (in Domain B U-mode),
    EVERY byte address `va ∈ [0x3000, 0x3FFF]` triggers Sv39 `.pageFault` (`mcause = 13`). -/
theorem stage3_booted_cross_domain_page_fault (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hLo : 0x3000#64 ≤ va) (hHi : va ≤ 0x3FFF#64) :
    let stBoot := runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)
    translateStage3 { stBoot with privMode := PRIV_U } va width acc = .pageFault :=
  stage3_privU_cross_domain_page_fault
    (runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload))
    stage3_superopt_boots_ok.2.2.2.1
    stage3_superopt_boots_ok.2.2.2.2.1
    stage3_superopt_boots_ok.2.2.2.2.2.2.2.2.1
    va width acc hLo hHi

/-- Concrete Booted-State Corollary 2: on the actual Stage-3 booted state (in Domain B U-mode),
    EVEN WITH the live adversarial Vault PTE `VA 0x1000 → PA 0x8000_1000`, hardware-locked `pmp1`
    blocks EVERY `.read`/`.write` across `va ∈ [0x1000, 0x1FFF]` with `.accessFault` (`mcause = 5/7`). -/
theorem stage3_booted_pmp_blocks_adversarial_vault_pte (va : BitVec 64) (width : Nat)
    (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (acc : MemAccess)
    (hLo : 0x1000#64 ≤ va) (hHi : va ≤ 0x1FFF#64) :
    let stBoot := runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)
    translateStage3 { stBoot with privMode := PRIV_U } va width acc =
      (match acc with | .exec => .pageFault | _ => .accessFault) :=
  stage3_privU_pmp_blocks_vault
    (runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload))
    stage3_superopt_boots_ok.2.2.2.1
    stage3_superopt_boots_ok.2.2.2.2.1
    stage3_superopt_boots_ok.2.2.2.2.2.2.2.2.1
    va width hWidth acc hLo hHi

end PhysProofOS.Stage3Sv39Ipc
