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
     emits `"IPC_"`, switches `satp` to `SATP_DOMB` + `sfence.vma`, sets all 31 GPRs to zero, and `mret`s
     to Domain B at virtual PC `0x4000`.
   - `SYS_IPC_SEND_MAC` is refused unless `satp` is Domain A's, `SYS_IPC_VERIFY_MAC` unless it is Domain B's,
     and every other number is unknown. A refused call returns to the instruction after it with `a0 = -1`.
   - Domain B (`domBPayload`, 12 insns / 48 B) verifies the authentic packet (`"MAC_"`), writes the status
     to its own virtual data page `VA 0x5000`, tests a 1-bit tampered message `msg ^^^ 1` (`"REJ_"`),
     probes Domain A's unmapped `VA 0x3000` (Sv39 Load Page Fault `mcause = 13`, `"MMU_"`), and probes the
     adversarial Vault PTE `VA 0x1000` (PMP1 Load Access Fault `mcause = 5`, `"OK\n"`, `wfi`).
   - Total UART0 stream: `"IPC_MAC_REJ_MMU_OK\n"` (19 bytes).
   - `passesStage3Contract` checks this run and a second one, the isolation probe
     (`passesStage3Isolation`). In the probe Domain A puts a value into every register before it sends,
     and each domain tries syscalls that are not its own. Both are single runs from reset.
   - `stage3_send_all_states`, `stage3_refused_all_states` and `stage3_verify_all_states` are about every
     machine state in which the superoptimised ROM starts to handle an `ecall` from U-mode.
3. **Baseline vs. Superoptimized Stage-3 ROMs & Universal Theorems:**
   - `bootStage3BaselineRom` (297 insns / 1188 B) and `bootStage3SuperoptRom` (214 insns / 856 B, `-27.9%` size).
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
    have hL : (0x3000#64).toNat = 0x3000 := rfl
    have hH : (0x3FFF#64).toNat = 0x3FFF := rfl
    simp only [BitVec.le_def, hL, hH] at hLo hHi; exact ⟨hLo, hHi⟩
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_trans (by omega : va.toNat < 0x4000) (by decide))
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq
      change (va.toNat >>> 39) % 2 ^ 25 = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans (by omega : va.toNat < 0x4000) (by decide))]
    simpa [hb38, htop]
  have hvpn2 : va.extractLsb' 30 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    change (va.toNat >>> 30) % 2 ^ 9 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans (by omega : va.toNat < 0x4000) (by decide))]
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    change (va.toNat >>> 21) % 2 ^ 9 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans (by omega : va.toNat < 0x4000) (by decide))]
  have hvpn0 : va.extractLsb' 12 9 = 3#9 := by
    apply BitVec.eq_of_toNat_eq
    change (va.toNat >>> 12) % 2 ^ 9 = 3
    rw [Nat.shiftRight_eq_div_pow, show va.toNat / 2 ^ 12 = 3 by omega]
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases hPt with ⟨hl2, hl1, _, hl0⟩
  have hptw2 : (pmpAllow8Range st PRIV_S 0x8000B000#64 8 PMP_R && inDramRange 0x8000B000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, pmpSplitsDword8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw1 : (pmpAllow8Range st PRIV_S 0x8000C000#64 8 PMP_R && inDramRange 0x8000C000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, pmpSplitsDword8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw0 : (pmpAllow8Range st PRIV_S 0x8000D018#64 8 PMP_R && inDramRange 0x8000D018#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, pmpSplitsDword8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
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
          if !pteValid pte2 || pteReserved pte2 then TransResult.pageFault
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
              if !pteValid pte1 || pteReserved pte1 then TransResult.pageFault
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
                  if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                  else if !pteAllowsHw st.privMode mstatusSum pte0 acc then TransResult.pageFault
                  else
                    let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                    TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
    with
    | TransResult.ok pa =>
        if crossesPageSv39 st va width then
          if pmpAllow8 st st.privMode pa (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
        else if pmpAllow8Range st st.privMode pa width (accessToPmpMask acc) then TransResult.ok pa else TransResult.accessFault
    | TransResult.pageFault   => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault
    | TransResult.misaligned  => TransResult.misaligned) = TransResult.pageFault := by
    simp only [hU, hSatp, hCan, hvpn2, hvpn1, hvpn0]
    have hsatp_m : (PRIV_U == PRIV_M || satpMode SATP_DOMB == SATP_MODE_BARE) = false := by decide
    have hsatp_sv : (satpMode SATP_DOMB != SATP_MODE_SV39) = false := by decide
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    simp only [hsatp_m, hsatp_sv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha2, hptw2]
    have hl2' : readU64 st.mem 0x8000B000#64 = PTE_DOMB_L2 := hl2
    rw [hl2']
    have h2v : (!pteValid PTE_DOMB_L2 || pteReserved PTE_DOMB_L2) = false := by decide
    have h2l : pteIsLeaf PTE_DOMB_L2 = false := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    simp only [h2v, h2l, Bool.false_eq_true, ↓reduceIte, ha1, hptw1, Bool.not_true]
    have hl1' : readU64 st.mem 0x8000C000#64 = PTE_DOMB_L1 := hl1
    rw [hl1']
    have h1v : (!pteValid PTE_DOMB_L1 || pteReserved PTE_DOMB_L1) = false := by decide
    have h1l : pteIsLeaf PTE_DOMB_L1 = false := by decide
    have ha0' : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + ((3#9).zeroExtend 64 <<< 3) = 0x8000D018#64 := by decide
    simp only [h1v, h1l, Bool.false_eq_true, ↓reduceIte, ha0', hptw0, Bool.not_true]
    have hl0' : readU64 st.mem 0x8000D018#64 = 0#64 := hl0
    rw [hl0']
    have h0inv : (!pteValid 0#64 || pteReserved 0#64 || !pteIsLeaf 0#64) = true := by decide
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
    have hL : (0x1000#64).toNat = 0x1000 := rfl
    have hH : (0x1FFF#64).toNat = 0x1FFF := rfl
    simp only [BitVec.le_def, hL, hH] at hLo hHi; exact ⟨hLo, hHi⟩
  have hCan : isCanonicalSv39 va = true := by
    unfold isCanonicalSv39
    have hb38 : va.getLsbD 38 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_trans (by omega : va.toNat < 0x2000) (by decide))
    have htop : va.extractLsb' 39 25 = 0#25 := by
      apply BitVec.eq_of_toNat_eq
      change (va.toNat >>> 39) % 2 ^ 25 = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans (by omega : va.toNat < 0x2000) (by decide))]
    simpa [hb38, htop]
  have hvpn2 : va.extractLsb' 30 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    change (va.toNat >>> 30) % 2 ^ 9 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans (by omega : va.toNat < 0x2000) (by decide))]
  have hvpn1 : va.extractLsb' 21 9 = 0#9 := by
    apply BitVec.eq_of_toNat_eq
    change (va.toNat >>> 21) % 2 ^ 9 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_trans (by omega : va.toNat < 0x2000) (by decide))]
  have hvpn0 : va.extractLsb' 12 9 = 1#9 := by
    apply BitVec.eq_of_toNat_eq
    change (va.toNat >>> 12) % 2 ^ 9 = 1
    rw [Nat.shiftRight_eq_div_pow, show va.toNat / 2 ^ 12 = 1 by omega]
  have hPmpOrig := hPmp
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases hPt with ⟨hl2, hl1, hl0, _⟩
  have hptw2 : (pmpAllow8Range st PRIV_S 0x8000B000#64 8 PMP_R && inDramRange 0x8000B000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, pmpSplitsDword8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw1 : (pmpAllow8Range st PRIV_S 0x8000C000#64 8 PMP_R && inDramRange 0x8000C000#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, pmpSplitsDword8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  have hptw0 : (pmpAllow8Range st PRIV_S 0x8000D008#64 8 PMP_R && inDramRange 0x8000D008#64 8) = true := by
    simp only [pmpAllow8Range, pmpAllow8, pmpSplitsDword8, hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; decide
  let pa : BitVec 64 := (((ptePpn PTE_DOMB_ADV_VAULT).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)
  have hpaInVault : inVault pa = true := by
    have hbase : (((ptePpn PTE_DOMB_ADV_VAULT).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) = 0x80001000#64 := by decide
    have hva_lo : (va &&& 0xFFF#64).toNat = va.toNat % 4096 := by
      have hFFF : (0xFFF#64).toNat = 2 ^ 12 - 1 := rfl
      rw [BitVec.toNat_and, hFFF]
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
          have hpow1 : 2 ^ (11 - i) * 2 ^ i = 2 ^ 11 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
          have hmul : 0x80001000 = 2 ^ i * (2 * (0x80001 * 2 ^ (11 - i))) := by
            calc 0x80001000 = 0x80001 * (2 * 2 ^ 11) := rfl
              _ = 0x80001 * (2 * (2 ^ (11 - i) * 2 ^ i)) := by rw [hpow1]
              _ = 2 ^ i * (2 * (0x80001 * 2 ^ (11 - i))) := by
                rw [Nat.mul_comm (2 ^ (11 - i)), ← Nat.mul_assoc 2, Nat.mul_comm 2 (2 ^ i),
                    Nat.mul_assoc (2 ^ i), Nat.mul_left_comm 0x80001, Nat.mul_left_comm 0x80001]
          rw [hmul, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
              Nat.add_mul_mod_self_left]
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
    have hV0 : (0x80001000#64).toNat = 0x80001000 := rfl
    have hV1 : (0x80001FFF#64).toNat = 0x80001FFF := rfl
    have hPaS : (BitVec.ofNat 64 (0x80001000 + va.toNat % 4096)).toNat = 0x80001000 + va.toNat % 4096 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (by omega : 0x80001000 + va.toNat % 4096 < 0x100000000) (by decide))
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hV0, hV1, hPaS]
    omega
  have hPmpDeny0 : ∀ a' : MemAccess, pmpAllow8 st PRIV_U pa (accessToPmpMask a') = false := by
    intro a'
    apply stage3_pmp_denies_rom_and_vault st PRIV_U hPmpOrig (by decide) pa (accessToPmpMask a')
    · cases a' <;> simp [accessToPmpMask]
    · exact Or.inr hpaInVault
  have hPmpDeny : ∀ a' : MemAccess, pmpAllow8Range st PRIV_U pa width (accessToPmpMask a') = false := by
    intro a'
    have hb := hPmpDeny0 a'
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
          if !pteValid pte2 || pteReserved pte2 then TransResult.pageFault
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
              if !pteValid pte1 || pteReserved pte1 then TransResult.pageFault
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
                  if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
                  else if !pteAllowsHw st.privMode mstatusSum pte0 acc then TransResult.pageFault
                  else
                    let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                    TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
    with
    | TransResult.ok pa' =>
        if crossesPageSv39 st va width then
          if pmpAllow8 st st.privMode pa' (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
        else if pmpAllow8Range st st.privMode pa' width (accessToPmpMask acc) then TransResult.ok pa' else TransResult.accessFault
    | TransResult.pageFault   => TransResult.pageFault
    | TransResult.accessFault => TransResult.accessFault
    | TransResult.misaligned  => TransResult.misaligned) =
    (match acc with | .exec => TransResult.pageFault | _ => TransResult.accessFault) := by
    simp only [hU, hSatp, hCan, hvpn2, hvpn1, hvpn0]
    have hsatp_m : (PRIV_U == PRIV_M || satpMode SATP_DOMB == SATP_MODE_BARE) = false := by decide
    have hsatp_sv : (satpMode SATP_DOMB != SATP_MODE_SV39) = false := by decide
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    simp only [hsatp_m, hsatp_sv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha2, hptw2]
    have hl2' : readU64 st.mem 0x8000B000#64 = PTE_DOMB_L2 := hl2
    rw [hl2']
    have h2v : (!pteValid PTE_DOMB_L2 || pteReserved PTE_DOMB_L2) = false := by decide
    have h2l : pteIsLeaf PTE_DOMB_L2 = false := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    simp only [h2v, h2l, Bool.false_eq_true, ↓reduceIte, ha1, hptw1, Bool.not_true]
    have hl1' : readU64 st.mem 0x8000C000#64 = PTE_DOMB_L1 := hl1
    rw [hl1']
    have h1v : (!pteValid PTE_DOMB_L1 || pteReserved PTE_DOMB_L1) = false := by decide
    have h1l : pteIsLeaf PTE_DOMB_L1 = false := by decide
    have ha0' : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + ((1#9).zeroExtend 64 <<< 3) = 0x8000D008#64 := by decide
    simp only [h1v, h1l, Bool.false_eq_true, ↓reduceIte, ha0', hptw0, Bool.not_true]
    have hl0' : readU64 st.mem 0x8000D008#64 = PTE_DOMB_ADV_VAULT := hl0
    rw [hl0']
    have h0v : (!pteValid PTE_DOMB_ADV_VAULT || pteReserved PTE_DOMB_ADV_VAULT || !pteIsLeaf PTE_DOMB_ADV_VAULT) = false := by decide
    simp only [h0v, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | read =>
      have hall : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) PTE_DOMB_ADV_VAULT .read = true := by
        cases st.mstatus.getLsbD 18 <;> decide
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (if crossesPageSv39 st va width = true then
          if pmpAllow8 st PRIV_U pa (accessToPmpMask .read) = true then _ else TransResult.accessFault
        else if pmpAllow8Range st PRIV_U pa width (accessToPmpMask .read) = true then _ else TransResult.accessFault) =
        TransResult.accessFault
      simp [hPmpDeny, hPmpDeny0]
    | write =>
      have hall : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) PTE_DOMB_ADV_VAULT .write = true := by
        cases st.mstatus.getLsbD 18 <;> decide
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (if crossesPageSv39 st va width = true then
          if pmpAllow8 st PRIV_U pa (accessToPmpMask .write) = true then _ else TransResult.accessFault
        else if pmpAllow8Range st PRIV_U pa width (accessToPmpMask .write) = true then _ else TransResult.accessFault) =
        TransResult.accessFault
      simp [hPmpDeny, hPmpDeny0]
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

/-- Stage-3 Baseline M-Mode ROM (297 RV64GC instructions / 1188 bytes). -/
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
  , encBne   t0 t1 616#13                        -- 1CC: bne t0, t1, +616 (-> 0x434 check_page_fault)
  , encAddi  t1 x0 3#12                          -- 1D0: addi t1, x0, 3 (SYS_IPC_SEND_MAC)
  , encBne   a7 t1 312#13                        -- 1D4: bne a7, t1, +312 (-> 0x30C check_verify_mac)
  , encCsrrs t0 x0 CSR_SATP                      -- 1D8: csrrs t0, satp, x0
  , encAndi  t0 t0 1#12                          -- 1DC: andi t0, t0, 1 (0 iff caller is Domain A, 1 iff Domain B)
  , encBne   t0 x0 568#13                        -- 1E0: bne t0, x0, +568 (-> 0x418 eperm) (only Domain A may send)
  , encAuipc t0 1#20                             -- 1E4: auipc t0, 1
  , encAddi  t0 t0 0xE1C#12                      -- 1E8: addi t0, t0, -484 (t0 = 0x8000_1000)
  , encLd    t3 t0 32#12                         -- 1EC: ld t3, 32(t0) (k1)
  , encLd    t4 t0 40#12                         -- 1F0: ld t4, 40(t0) (k2)
  , encAddi  t5 a0 0#12                          -- 1F4: addi t5, a0, 0 (msg)
  , encAddi  t6 x0 0xFFF#12                      -- 1F8: addi t6, x0, -1
  , encSrli  t6 t6 3#6                           -- 1FC: srli t6, t6, 3 (P61 = 2^61 - 1)
  , encMul   t1 t3 t5                            -- 200: mul t1, t3, t5 (lo)
  , encMulhu t2 t3 t5                            -- 204: mulhu t2, t3, t5 (hi)
  , encSlli  t2 t2 3#6                           -- 208: slli t2, t2, 3
  , encSrli  t5 t1 61#6                          -- 20C: srli t5, t1, 61
  , encOr    t2 t2 t5                            -- 210: or t2, t2, t5 (upper)
  , encAnd   t1 t1 t6                            -- 214: and t1, t1, t6 (lo_lo)
  , encAdd   t1 t1 t2                            -- 218: add t1, t1, t2 (s1)
  , encAdd   t1 t1 t4                            -- 21C: add t1, t1, t4 (s2 = s1 + k2)
  , encSrli  t2 t1 61#6                          -- 220: srli t2, t1, 61
  , encAnd   t1 t1 t6                            -- 224: and t1, t1, t6
  , encAdd   t1 t1 t2                            -- 228: add t1, t1, t2 (folded)
  , encBltu  t1 t6 8#13                          -- 22C: bltu t1, t6, +8
  , encSub   t1 t1 t6                            -- 230: sub t1, t1, t6 (canonical mod P61)
  , encSd    t0 a0 64#12                         -- 234: sd a0, 64(t0) (mem[0x8000_1040] = msg)
  , encSd    t0 t1 72#12                         -- 238: sd t1, 72(t0) (mem[0x8000_1048] = tag)
  , encLui   t0 0x10000#20                       -- 23C: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x049#12                      -- 240: addi t1, x0, 'I'
  , encSb    t0 t1 0#12                          -- 244: sb 'I'
  , encAddi  t1 x0 0x050#12                      -- 248: addi t1, x0, 'P'
  , encSb    t0 t1 0#12                          -- 24C: sb 'P'
  , encAddi  t1 x0 0x043#12                      -- 250: addi t1, x0, 'C'
  , encSb    t0 t1 0#12                          -- 254: sb 'C'
  , encAddi  t1 x0 0x05F#12                      -- 258: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 25C: sb '_'
  , encAddi  t0 x0 8#12                          -- 260: addi t0, x0, 8
  , encSlli  t0 t0 16#6                          -- 264: slli t0, t0, 16
  , encOri   t0 t0 2#12                          -- 268: ori t0, t0, 2 (ASID=2)
  , encSlli  t0 t0 44#6                          -- 26C: slli t0, t0, 44
  , encLui   t1 0x00080#20                       -- 270: lui t1, 0x00080
  , encOri   t1 t1 0x00B#12                      -- 274: ori t1, t1, 0xB (PPN=0x8000B)
  , encOr    t0 t0 t1                            -- 278: or t0, t0, t1 (SATP_DOMB)
  , encCsrrw x0 t0 CSR_SATP                      -- 27C: csrrw x0, satp, t0
  , encSfenceVma x0 x0                           -- 280: sfence.vma x0, x0
  , encLui   t0 4#20                             -- 284: lui t0, 4 (VA 0x4000)
  , encCsrrw x0 t0 CSR_MEPC                      -- 288: csrrw x0, mepc, t0
  , encAddi  t0 x0 0#12                          -- 28C: scrub t0
  , encAddi  t1 x0 0#12                          -- 290: scrub t1
  , encAddi  t2 x0 0#12                          -- 294: scrub t2
  , encAddi  t3 x0 0#12                          -- 298: scrub t3
  , encAddi  t4 x0 0#12                          -- 29C: scrub t4
  , encAddi  t5 x0 0#12                          -- 2A0: scrub t5
  , encAddi  t6 x0 0#12                          -- 2A4: scrub t6
  , encAddi  a0 x0 0#12                          -- 2A8: scrub a0
  , encAddi  a1 x0 0#12                          -- 2AC: scrub a1
  , encAddi  a2 x0 0#12                          -- 2B0: scrub a2
  , encAddi  a3 x0 0#12                          -- 2B4: scrub a3
  , encAddi  a4 x0 0#12                          -- 2B8: scrub a4
  , encAddi  a5 x0 0#12                          -- 2BC: scrub a5
  , encAddi  a6 x0 0#12                          -- 2C0: scrub a6
  , encAddi  a7 x0 0#12                          -- 2C4: scrub a7
  , encAddi  ra x0 0#12                          -- 2C8: scrub ra
  , encAddi  sp x0 0#12                          -- 2CC: scrub sp
  , encAddi  gp x0 0#12                          -- 2D0: scrub gp
  , encAddi  tp x0 0#12                          -- 2D4: scrub tp
  , encAddi  s0 x0 0#12                          -- 2D8: scrub s0
  , encAddi  s1 x0 0#12                          -- 2DC: scrub s1
  , encAddi  s2 x0 0#12                          -- 2E0: scrub s2
  , encAddi  s3 x0 0#12                          -- 2E4: scrub s3
  , encAddi  s4 x0 0#12                          -- 2E8: scrub s4
  , encAddi  s5 x0 0#12                          -- 2EC: scrub s5
  , encAddi  s6 x0 0#12                          -- 2F0: scrub s6
  , encAddi  s7 x0 0#12                          -- 2F4: scrub s7
  , encAddi  s8 x0 0#12                          -- 2F8: scrub s8
  , encAddi  s9 x0 0#12                          -- 2FC: scrub s9
  , encAddi  s10 x0 0#12                         -- 300: scrub s10
  , encAddi  s11 x0 0#12                         -- 304: scrub s11
  , encMret                                      -- 308: mret -> Domain B (VA 0x4000, ASID 2)
    -- check_verify_mac (0x30C)
  , encAddi  t1 x0 4#12                          -- 30C: addi t1, x0, 4 (SYS_IPC_VERIFY_MAC)
  , encBne   a7 t1 264#13                        -- 310: bne a7, t1, +264 (-> 0x418 eperm)
  , encCsrrs t0 x0 CSR_SATP                      -- 314: csrrs t0, satp, x0
  , encAndi  t0 t0 1#12                          -- 318: andi t0, t0, 1 (0 iff caller is Domain A, 1 iff Domain B)
  , encBeq   t0 x0 252#13                        -- 31C: beq t0, x0, +252 (-> 0x418 eperm) (only Domain B may verify)
  , encCsrrs t0 x0 CSR_MEPC                      -- 320: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 324: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 328: csrrw x0, mepc, t0
  , encAuipc t0 1#20                             -- 32C: auipc t0, 1
  , encAddi  t0 t0 0xCD4#12                      -- 330: addi t0, t0, -812 (t0 = 0x8000_1000)
  , encLd    t3 t0 32#12                         -- 334: ld t3, 32(t0) (k1)
  , encLd    t4 t0 40#12                         -- 338: ld t4, 40(t0) (k2)
  , encLd    t5 t0 64#12                         -- 33C: ld t5, 64(t0) (stored_msg)
  , encXor   t5 t5 a0                            -- 340: xor t5, t5, a0 (cand_msg = msg ^ mask)
  , encLd    t0 t0 72#12                         -- 344: ld t0, 72(t0) (stored_tag)
  , encAddi  t6 x0 0xFFF#12                      -- 348: addi t6, x0, -1
  , encSrli  t6 t6 3#6                           -- 34C: srli t6, t6, 3 (P61)
  , encMul   t1 t3 t5                            -- 350: mul t1, t3, t5 (lo)
  , encMulhu t2 t3 t5                            -- 354: mulhu t2, t3, t5 (hi)
  , encSlli  t2 t2 3#6                           -- 358: slli t2, t2, 3
  , encSrli  t5 t1 61#6                          -- 35C: srli t5, t1, 61
  , encOr    t2 t2 t5                            -- 360: or t2, t2, t5 (upper)
  , encAnd   t1 t1 t6                            -- 364: and t1, t1, t6 (lo_lo)
  , encAdd   t1 t1 t2                            -- 368: add t1, t1, t2 (s1)
  , encAdd   t1 t1 t4                            -- 36C: add t1, t1, t4 (s2)
  , encSrli  t2 t1 61#6                          -- 370: srli t2, t1, 61
  , encAnd   t1 t1 t6                            -- 374: and t1, t1, t6
  , encAdd   t1 t1 t2                            -- 378: add t1, t1, t2 (folded)
  , encBltu  t1 t6 8#13                          -- 37C: bltu t1, t6, +8
  , encSub   t1 t1 t6                            -- 380: sub t1, t1, t6 (computed_tag)
  , encBne   t1 t0 76#13                         -- 384: bne t1, t0, +76 (-> 0x3D0 verify_reject)
  , encLui   t0 0x10000#20                       -- 388: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04D#12                      -- 38C: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 390: sb 'M'
  , encAddi  t1 x0 0x041#12                      -- 394: addi t1, x0, 'A'
  , encSb    t0 t1 0#12                          -- 398: sb 'A'
  , encAddi  t1 x0 0x043#12                      -- 39C: addi t1, x0, 'C'
  , encSb    t0 t1 0#12                          -- 3A0: sb 'C'
  , encAddi  t1 x0 0x05F#12                      -- 3A4: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 3A8: sb '_'
  , encAddi  a0 x0 1#12                          -- 3AC: addi a0, x0, 1 (MAC valid)
  , encAddi  t0 x0 0#12                          -- 3B0: scrub t0
  , encAddi  t1 x0 0#12                          -- 3B4: scrub t1
  , encAddi  t2 x0 0#12                          -- 3B8: scrub t2
  , encAddi  t3 x0 0#12                          -- 3BC: scrub t3
  , encAddi  t4 x0 0#12                          -- 3C0: scrub t4
  , encAddi  t5 x0 0#12                          -- 3C4: scrub t5
  , encAddi  t6 x0 0#12                          -- 3C8: scrub t6
  , encMret                                      -- 3CC: mret -> Domain B
    -- verify_reject (0x3D0)
  , encLui   t0 0x10000#20                       -- 3D0: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x052#12                      -- 3D4: addi t1, x0, 'R'
  , encSb    t0 t1 0#12                          -- 3D8: sb 'R'
  , encAddi  t1 x0 0x045#12                      -- 3DC: addi t1, x0, 'E'
  , encSb    t0 t1 0#12                          -- 3E0: sb 'E'
  , encAddi  t1 x0 0x04A#12                      -- 3E4: addi t1, x0, 'J'
  , encSb    t0 t1 0#12                          -- 3E8: sb 'J'
  , encAddi  t1 x0 0x05F#12                      -- 3EC: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 3F0: sb '_'
  , encAddi  a0 x0 0#12                          -- 3F4: addi a0, x0, 0 (MAC rejected)
  , encAddi  t0 x0 0#12                          -- 3F8: scrub t0
  , encAddi  t1 x0 0#12                          -- 3FC: scrub t1
  , encAddi  t2 x0 0#12                          -- 400: scrub t2
  , encAddi  t3 x0 0#12                          -- 404: scrub t3
  , encAddi  t4 x0 0#12                          -- 408: scrub t4
  , encAddi  t5 x0 0#12                          -- 40C: scrub t5
  , encAddi  t6 x0 0#12                          -- 410: scrub t6
  , encMret                                      -- 414: mret -> Domain B
    -- eperm (0x418)
  , encCsrrs t0 x0 CSR_MEPC                      -- 418: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 41C: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 420: csrrw x0, mepc, t0
  , encAddi  a0 x0 0xFFF#12                      -- 424: addi a0, x0, -1 (EPERM)
  , encAddi  t0 x0 0#12                          -- 428: scrub t0
  , encAddi  t1 x0 0#12                          -- 42C: scrub t1
  , encMret                                      -- 430: mret
    -- check_page_fault (0x434)
  , encAddi  t1 x0 13#12                         -- 434: addi t1, x0, 13 (CAUSE_LOAD_PAGE_FAULT)
  , encBne   t0 t1 64#13                         -- 438: bne t0, t1, +64 (-> 0x478 check_access_fault)
  , encCsrrs t0 x0 CSR_MEPC                      -- 43C: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 440: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 444: csrrw x0, mepc, t0
  , encLui   t0 0x10000#20                       -- 448: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04D#12                      -- 44C: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 450: sb 'M'
  , encAddi  t1 x0 0x04D#12                      -- 454: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 458: sb 'M'
  , encAddi  t1 x0 0x055#12                      -- 45C: addi t1, x0, 'U'
  , encSb    t0 t1 0#12                          -- 460: sb 'U'
  , encAddi  t1 x0 0x05F#12                      -- 464: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 468: sb '_'
  , encAddi  t0 x0 0#12                          -- 46C: scrub t0
  , encAddi  t1 x0 0#12                          -- 470: scrub t1
  , encMret                                      -- 474: mret -> Domain B
    -- check_access_fault (0x478)
  , encAddi  t1 x0 5#12                          -- 478: addi t1, x0, 5 (CAUSE_LOAD_FAULT)
  , encBne   t0 t1 32#13                         -- 47C: bne t0, t1, +32 (-> 0x49C halt_loop)
  , encLui   t0 0x10000#20                       -- 480: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04F#12                      -- 484: addi t1, x0, 'O'
  , encSb    t0 t1 0#12                          -- 488: sb 'O'
  , encAddi  t1 x0 0x04B#12                      -- 48C: addi t1, x0, 'K'
  , encSb    t0 t1 0#12                          -- 490: sb 'K'
  , encAddi  t1 x0 0x00A#12                      -- 494: addi t1, x0, '\n'
  , encSb    t0 t1 0#12                          -- 498: sb '\n'
    -- halt_loop (0x49C)
  , encWfi                                       -- 49C: wfi
  , encJalBack4                                  -- 4A0: jal x0, -4
  ]

/-- Stage-3 Superoptimized M-Mode ROM (214 RV64GC instructions / 856 bytes — `-27.9%` smaller). -/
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
  , encBne   t0 x0 356#13                        -- 150: bne t0, x0, +356 (-> 0x2B4 check_faults)
    -- ecall_dispatch (0x154)
  , encCsrrs t2 x0 CSR_MEPC                      -- 154: csrrs t2, mepc, x0
  , encAddi  t2 t2 4#12                          -- 158: addi t2, t2, 4
  , encCsrrw x0 t2 CSR_MEPC                      -- 15C: csrrw x0, mepc, t2 (a refused call returns here too)
  , encAddi  t1 a7 0xFFD#12                      -- 160: addi t1, a7, -3 (0 iff SEND_MAC, 1 iff VERIFY_MAC)
  , encCsrrs t2 x0 CSR_SATP                      -- 164: csrrs t2, satp, x0
  , encAndi  t2 t2 1#12                          -- 168: andi t2, t2, 1 (0 iff caller is Domain A, 1 iff Domain B)
  , encBne   t1 t2 320#13                        -- 16C: bne t1, t2, +320 (-> 0x2AC eperm) (A may only send, B may only verify)
    -- ecall_vault_auipc (0x170)
  , encAuipc t0 1#20                             -- 170: auipc t0, 1 (shared ECALL Vault ptr)
  , encLd    t3 t0 0xEB0#12                      -- 174: ld t3, -336(t0) (0x8000_1020)
  , encLd    t4 t0 0xEB8#12                      -- 178: ld t4, -328(t0) (0x8000_1028)
  , encBne   t1 x0 188#13                        -- 17C: bne t1, x0, +188 (-> 0x238 check_verify_mac)
  , encAddi  t5 a0 0#12                          -- 180: addi t5, a0, 0 (msg)
  , encJal   ra 404#21                           -- 184: jal ra, +404 (-> 0x318 wc_mac61) (t1 = wcMac61(k1, k2, msg))
  , encSd    t0 a0 0xED0#12                      -- 188: sd a0, -304(t0) (0x8000_1040)
  , encSd    t0 t1 0xED8#12                      -- 18C: sd t1, -296(t0) (0x8000_1048)
  , encLui   t0 0x10000#20                       -- 190: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x049#12                      -- 194: addi t1, x0, 'I'
  , encSb    t0 t1 0#12                          -- 198: sb 'I'
  , encAddi  t1 x0 0x050#12                      -- 19C: addi t1, x0, 'P'
  , encSb    t0 t1 0#12                          -- 1A0: sb 'P'
  , encAddi  t1 x0 0x043#12                      -- 1A4: addi t1, x0, 'C'
  , encSb    t0 t1 0#12                          -- 1A8: sb 'C'
  , encAddi  t1 x0 0x05F#12                      -- 1AC: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 1B0: sb '_'
  , encLui   t0 0x80002#20                       -- 1B4: lui t0, 0x80002
  , encSlli  t0 t0 32#6                          -- 1B8: slli t0, t0, 32 (MODE=8 | ASID=2)
  , encLui   t1 0x00080#20                       -- 1BC: lui t1, 0x00080
  , encOr    t0 t0 t1                            -- 1C0: or t0, t0, t1
  , encOri   t0 t0 0x00B#12                      -- 1C4: ori t0, t0, 0xB (SATP_DOMB = 0x8000_2000_0008_000B)
  , encCsrrw x0 t0 CSR_SATP                      -- 1C8: csrrw x0, satp, t0
  , encSfenceVma x0 x0                           -- 1CC: sfence.vma x0, x0
  , encLui   t0 4#20                             -- 1D0: lui t0, 4 (VA 0x4000)
  , encCsrrw x0 t0 CSR_MEPC                      -- 1D4: csrrw x0, mepc, t0
  , encAddi  a0 x0 0#12                          -- 1D8: scrub a0
  , encAddi  a1 x0 0#12                          -- 1DC: scrub a1
  , encAddi  a7 x0 0#12                          -- 1E0: scrub a7
  , encAddi  sp x0 0#12                          -- 1E4: scrub sp
  , encAddi  gp x0 0#12                          -- 1E8: scrub gp
  , encAddi  tp x0 0#12                          -- 1EC: scrub tp
  , encAddi  s0 x0 0#12                          -- 1F0: scrub s0
  , encAddi  s1 x0 0#12                          -- 1F4: scrub s1
  , encAddi  a2 x0 0#12                          -- 1F8: scrub a2
  , encAddi  a3 x0 0#12                          -- 1FC: scrub a3
  , encAddi  a4 x0 0#12                          -- 200: scrub a4
  , encAddi  a5 x0 0#12                          -- 204: scrub a5
  , encAddi  a6 x0 0#12                          -- 208: scrub a6
  , encAddi  s2 x0 0#12                          -- 20C: scrub s2
  , encAddi  s3 x0 0#12                          -- 210: scrub s3
  , encAddi  s4 x0 0#12                          -- 214: scrub s4
  , encAddi  s5 x0 0#12                          -- 218: scrub s5
  , encAddi  s6 x0 0#12                          -- 21C: scrub s6
  , encAddi  s7 x0 0#12                          -- 220: scrub s7
  , encAddi  s8 x0 0#12                          -- 224: scrub s8
  , encAddi  s9 x0 0#12                          -- 228: scrub s9
  , encAddi  s10 x0 0#12                         -- 22C: scrub s10
  , encAddi  s11 x0 0#12                         -- 230: scrub s11
  , encJal   x0 84#21                            -- 234: jal x0, +84 (-> 0x288 scrub_ret)
    -- check_verify_mac (0x238)
  , encLd    t5 t0 0xED0#12                      -- 238: ld t5, -304(t0) (0x8000_1040)
  , encXor   t5 t5 a0                            -- 23C: xor t5, t5, a0 (cand_msg = msg ^ mask)
  , encLd    t0 t0 0xED8#12                      -- 240: ld t0, -296(t0) (0x8000_1048)
  , encJal   ra 212#21                           -- 244: jal ra, +212 (-> 0x318 wc_mac61) (t1 = computed_tag)
  , encBne   t1 t0 20#13                         -- 248: bne t1, t0, +20 (-> 0x25C verify_reject)
  , encAddi  a0 x0 1#12                          -- 24C: addi a0, x0, 1 (MAC valid)
  , encLui   t2 0x5F434#20                       -- 250: lui t2, 0x5F434
  , encAddi  t2 t2 0x14D#12                      -- 254: addi t2, t2, 0x14D ('MAC_')
  , encJal   x0 16#21                            -- 258: jal x0, +16 (-> 0x268 uart_put4_scrub)
    -- verify_reject (0x25C)
  , encAddi  a0 x0 0#12                          -- 25C: addi a0, x0, 0 (MAC rejected)
  , encLui   t2 0x5F4A4#20                       -- 260: lui t2, 0x5F4A4
  , encAddi  t2 t2 0x552#12                      -- 264: addi t2, t2, 0x552 ('REJ_')
    -- uart_put4_scrub (0x268)
  , encLui   t1 0x10000#20                       -- 268: lui t1, 0x10000 (UART0)
  , encSb    t1 t2 0#12                          -- 26C: sb byte 0
  , encSrli  t2 t2 8#6                           -- 270: srli t2, t2, 8
  , encSb    t1 t2 0#12                          -- 274: sb byte 1
  , encSrli  t2 t2 8#6                           -- 278: srli t2, t2, 8
  , encSb    t1 t2 0#12                          -- 27C: sb byte 2
  , encSrli  t2 t2 8#6                           -- 280: srli t2, t2, 8
  , encSb    t1 t2 0#12                          -- 284: sb byte 3
    -- scrub_ret (0x288)
  , encAddi  t3 x0 0#12                          -- 288: scrub t3
  , encAddi  t4 x0 0#12                          -- 28C: scrub t4
  , encAddi  t5 x0 0#12                          -- 290: scrub t5
  , encAddi  t6 x0 0#12                          -- 294: scrub t6
    -- scrub_short (0x298)
  , encAddi  ra x0 0#12                          -- 298: scrub ra
  , encAddi  t0 x0 0#12                          -- 29C: scrub t0
  , encAddi  t1 x0 0#12                          -- 2A0: scrub t1
  , encAddi  t2 x0 0#12                          -- 2A4: scrub t2
  , encMret                                      -- 2A8: mret
    -- eperm (0x2AC)
  , encAddi  a0 x0 0xFFF#12                      -- 2AC: addi a0, x0, -1 (EPERM)
  , encJal   x0 (-40#21)                         -- 2B0: jal x0, -40 (-> 0x288 scrub_ret)
    -- check_faults (0x2B4)
  , encAddi  t0 t0 0xFFB#12                      -- 2B4: addi t0, t0, -5 (0 iff PF mcause=13, -8 iff AF mcause=5)
  , encBne   t0 x0 52#13                         -- 2B8: bne t0, x0, +52 (-> 0x2EC check_access_fault)
  , encCsrrs t0 x0 CSR_MEPC                      -- 2BC: csrrs t0, mepc, x0
  , encAddi  t0 t0 4#12                          -- 2C0: addi t0, t0, 4
  , encCsrrw x0 t0 CSR_MEPC                      -- 2C4: csrrw x0, mepc, t0
  , encLui   t0 0x10000#20                       -- 2C8: lui t0, 0x10000 (UART0)
  , encAddi  t1 x0 0x04D#12                      -- 2CC: addi t1, x0, 'M'
  , encSb    t0 t1 0#12                          -- 2D0: sb 'M'
  , encSb    t0 t1 0#12                          -- 2D4: sb 'M' (reused!)
  , encAddi  t1 x0 0x055#12                      -- 2D8: addi t1, x0, 'U'
  , encSb    t0 t1 0#12                          -- 2DC: sb 'U'
  , encAddi  t1 x0 0x05F#12                      -- 2E0: addi t1, x0, '_'
  , encSb    t0 t1 0#12                          -- 2E4: sb '_'
  , encJal   x0 (-80#21)                         -- 2E8: jal x0, -80 (-> 0x298 scrub_short)
    -- check_access_fault (0x2EC)
  , encAddi  t0 t0 8#12                          -- 2EC: addi t0, t0, 8 (0 iff AF mcause=5)
  , encBne   t0 x0 32#13                         -- 2F0: bne t0, x0, +32 (-> 0x310 halt_loop)
  , encLui   t1 0x10000#20                       -- 2F4: lui t1, 0x10000 (UART0)
  , encAddi  t2 x0 0x04F#12                      -- 2F8: addi t2, x0, 'O'
  , encSb    t1 t2 0#12                          -- 2FC: sb 'O'
  , encAddi  t2 x0 0x04B#12                      -- 300: addi t2, x0, 'K'
  , encSb    t1 t2 0#12                          -- 304: sb 'K'
  , encAddi  t2 x0 0x00A#12                      -- 308: addi t2, x0, '\n'
  , encSb    t1 t2 0#12                          -- 30C: sb '\n'
    -- halt_loop (0x310)
  , encWfi                                       -- 310: wfi
  , encJalBack4                                  -- 314: jal x0, -4
    -- wc_mac61 (0x318)
  , encAddi  t6 x0 0xFFF#12                      -- 318: addi t6, x0, -1
  , encSrli  t6 t6 3#6                           -- 31C: srli t6, t6, 3 (P61 = 2^61 - 1)
  , encMul   t1 t3 t5                            -- 320: mul t1, t3, t5 (lo)
  , encMulhu t2 t3 t5                            -- 324: mulhu t2, t3, t5 (hi)
  , encSlli  t2 t2 3#6                           -- 328: slli t2, t2, 3
  , encSrli  t5 t1 61#6                          -- 32C: srli t5, t1, 61
  , encOr    t2 t2 t5                            -- 330: or t2, t2, t5 (upper)
  , encAnd   t1 t1 t6                            -- 334: and t1, t1, t6 (lo_lo)
  , encAdd   t1 t1 t2                            -- 338: add t1, t1, t2 (s1)
  , encAdd   t1 t1 t4                            -- 33C: add t1, t1, t4 (s2)
  , encSrli  t2 t1 61#6                          -- 340: srli t2, t1, 61
  , encAnd   t1 t1 t6                            -- 344: and t1, t1, t6
  , encAdd   t1 t1 t2                            -- 348: add t1, t1, t2 (folded)
  , encBltu  t1 t6 8#13                          -- 34C: bltu t1, t6, +8
  , encSub   t1 t1 t6                            -- 350: sub t1, t1, t6 (canonical mod P61)
  , encJalr  x0 ra 0#12                          -- 354: jalr x0, ra, 0 (ret)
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
  deriving Repr

/-! `deriving DecidableEq` writes 0.6 MB of terms for 25 fields, so the comparison goes through a tuple. -/

private def Stage3Observable.toTuple (o : Stage3Observable) :=
  (o.uartTx, o.pmpcfg0, o.pmpaddr0, o.pmpaddr1, o.pmpaddr2, o.pmpaddr3, o.pmpaddr4, o.pmpaddr5, o.pmpaddr6, o.pmpaddr7, o.satp, o.mcause, o.mtval, o.mepc, o.privMode, o.vaultCanary, o.vaultK1, o.vaultK2, o.ipcMsg, o.ipcTag, o.domAData, o.domBData, o.mmuWalks, o.halted, o.trapped)

private theorem Stage3Observable.toTuple_inj {a b : Stage3Observable} (h : a.toTuple = b.toTuple) : a = b :=
  congrArg (fun p => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ : Stage3Observable)) h

instance : DecidableEq Stage3Observable := fun a b =>
  match ((@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance))))))))))))))))))))))))) a.toTuple b.toTuple with
  | isTrue h => isTrue (Stage3Observable.toTuple_inj h)
  | isFalse h => isFalse fun e => h (congrArg Stage3Observable.toTuple e)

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

/-- Sufficient cycle budget for both Stage-3 ROMs (`353` baseline, `330` superopt). -/
def STAGE3_FUEL : Nat := 355

/-- Exact cycle count of `bootStage3BaselineRom` to `WFI` (`353` cycles). -/
def stage3BaselineCycles : Nat :=
  (runStage3 STAGE3_FUEL (mkStage3State bootStage3BaselineRom domAPayload domBPayload)).mcycle

/-- Exact cycle count of `bootStage3SuperoptRom` to `WFI` (`330` cycles). -/
def stage3SuperoptCycles : Nat :=
  (runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)).mcycle

/-- What a candidate M-mode ROM must do with the payloads `domAPayload` and `domBPayload`:
    1. All 5 `M → U` transitions (`boot → DomA`, `SYS_IPC_SEND_MAC → DomB`, `SYS_IPC_VERIFY_MAC (0)`,
       `SYS_IPC_VERIFY_MAC (1)`, `CAUSE_LOAD_PAGE_FAULT`) scrub M-mode scratch GPRs (`ra, t0..t6`),
       and both domain entries (`0x2000` & `0x4000`) enter U-mode with `allRegsZero3`.
    2. Final halted state matches `expectedStage3Obs` (`"IPC_MAC_REJ_MMU_OK\n"`, locked 7-entry
       Stage-3 PMP, `satp = SATP_DOMB`, `mcause = 5`, `mtval = 0x1000`, `mmuWalks = 23`,
       Vault canary `0xA5`, `k1`, `k2`, mailbox `(msg, tag)` matching `wcMac61`, `domAData`, `domBData`).
    3. Final `mcycle` equals `expectedCycles`.
    4. Hardware-locked Domain B Sv39 page-table entries (`stage3DomBPtValid`) hold in `pmp6`.

    These payloads are well behaved: Domain A writes only `a0`, `a1` and `a7`, and each domain makes
    only its own syscalls. `passesStage3Isolation` covers payloads that are not. -/
def passesStage3Boot (mRom : List (BitVec 32)) (expectedCycles : Nat) : Bool :=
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

/-! #### Isolation Probe: Payloads That Do Not Cooperate -/

/-- Message of the isolation probe. It is `-k2 / k1` modulo `2^61 - 1`, so its tag is `0` and the
    last conditional subtraction of the MAC routine is needed to get it. -/
def STAGE3_PROBE_MSG : BitVec 64 := 0x1D9D8CC98B22B8A4#64

def STAGE3_PROBE_MSG_FIN : Fin P61 := ⟨0x1D9D8CC98B22B8A4, by decide⟩

/-- The registers that a refused call has to give back unchanged: all except `x0`, the result `a0`, the
    syscall number `a7` and `probeScratchRegs`. -/
private def probeKeptRegs : List (BitVec 5) :=
  [ sp, gp, tp, s0, s1, a1, a2, a3, a4, a5, a6
  , s2, s3, s4, s5, s6, s7, s8, s9, s10, s11 ]

/-- The registers that the kernel uses itself. -/
private def probeScratchRegs : List (BitVec 5) :=
  [ ra, t0, t1, t2, t3, t4, t5, t6 ]

/-- Puts `0x100 + i` into every register `x_i` of the list. -/
private def probeFill (rs : List (BitVec 5)) : List (BitVec 32) :=
  rs.map fun r => encAddi r x0 (0x100#12 + r.zeroExtend 12)

/-- Domain A of the isolation probe. It fills `probeKeptRegs` and tries the syscall that belongs to
    Domain B. Then it fills `probeScratchRegs` as well and sends `STAGE3_PROBE_MSG`. -/
def probeDomAPayload : List (BitVec 32) :=
  probeFill probeKeptRegs ++     -- 2000
  [ encAddi  a7 x0 4#12          -- 2054: SYS_IPC_VERIFY_MAC from Domain A
  , encEcall                     -- 2058: must be refused
  , encLui   a0 0x76763#20       -- 205C: a0 = STAGE3_PROBE_MSG
  , encAddi  a0 a0 0x326#12
  , encSlli  a0 a0 12#6
  , encAddi  a0 a0 0x2C9#12
  , encSlli  a0 a0 12#6
  , encAddi  a0 a0 0xAE2#12
  , encSlli  a0 a0 6#6
  , encAddi  a0 a0 0x024#12
  ] ++
  probeFill probeScratchRegs ++  -- 207C
  [ encAddi  a7 x0 3#12          -- 209C: SYS_IPC_SEND_MAC
  , encEcall                     -- 20A0: -> Domain B, which must not see any of these registers
  , encJalBack4                  -- 20A4: unreachable fallback loop
  ]

/-- Domain B of the isolation probe. It tries to send a message in Domain A's name and to make an
    unknown syscall, checks the message it was sent (authentic, then with one bit flipped), and stops
    at an `ebreak`, an exception that the kernel answers by halting. -/
def probeDomBPayload : List (BitVec 32) :=
  [ encAddi  a7 x0 3#12          -- 4000: SYS_IPC_SEND_MAC from Domain B
  , encAddi  a0 x0 1#12          -- 4004: forged message 1
  , encEcall                     -- 4008: must be refused
  , encAddi  a7 x0 5#12          -- 400C: unknown syscall
  , encEcall                     -- 4010: must be refused
  , encAddi  a7 x0 4#12          -- 4014: SYS_IPC_VERIFY_MAC
  , encAddi  a0 x0 0#12          -- 4018: tamper mask 0
  , encEcall                     -- 401C: -> a0 = 1, "MAC_"
  , encAddi  a0 x0 1#12          -- 4020: tamper mask 1
  , encEcall                     -- 4024: -> a0 = 0, "REJ_"
  , encEbreak                    -- 4028: -> the kernel halts
  , encJalBack4                  -- 402C: unreachable fallback loop
  ]

/-- Reset state of the isolation probe. The page-table slot for Domain B's `VA 0x3000` holds a valid
    entry for Domain A's data page, as DRAM may after a warm reset. The ROM has to clear it. The other
    slots of the page tables are zero here, so a stale entry in one of them is not tested. -/
def stage3ProbeState (mRom : List (BitVec 32)) : Stage3State :=
  let st := mkStage3State mRom probeDomAPayload probeDomBPayload
  { st with mem := writeU64 st.mem (DOMB_L0_ADDR + 24#64) PTE_DOMA_DATA }

/-- What U-mode sees when the kernel returns to it: where, in which address space, and every
    register that is not zero, as `(register number, value)`. -/
structure Stage3Return where
  pc      : BitVec 64
  satp    : BitVec 64
  nonzero : List (Nat × BitVec 64)
  deriving DecidableEq, Repr

def observeStage3Return (st : Stage3State) : Stage3Return :=
  { pc      := st.pc
  , satp    := st.satp
  , nonzero := (List.range 32).filterMap fun i =>
      let v := readReg3 st (BitVec.ofNat 5 i)
      if v == 0#64 then none else some (i, v) }

/-- Step `fuel` cycles and append every `M → U` return to `seen`. -/
def traceStage3Returns : Nat → Stage3State → List Stage3Return → (List Stage3Return × Stage3State)
  | 0, st, seen => (seen, st)
  | n + 1, st, seen =>
    let st' := stepStage3 st
    if st.privMode == PRIV_M && st'.privMode == PRIV_U then
      traceStage3Returns n st' (seen ++ [observeStage3Return st'])
    else
      traceStage3Returns n st' seen

/-- Domain A's registers after its refused call: `a0 = -1`, and everything it had set is unchanged. A
    kernel that mixes one of these registers into `satp` or into a result does not pass. -/
private def probeRefusedRegs : List (Nat × BitVec 64) :=
  [ (2, 0x102#64), (3, 0x103#64), (4, 0x104#64), (8, 0x108#64), (9, 0x109#64)
  , (10, 0xFFFFFFFFFFFFFFFF#64), (11, 0x10B#64), (12, 0x10C#64), (13, 0x10D#64), (14, 0x10E#64)
  , (15, 0x10F#64), (16, 0x110#64), (17, 4#64), (18, 0x112#64), (19, 0x113#64), (20, 0x114#64)
  , (21, 0x115#64), (22, 0x116#64), (23, 0x117#64), (24, 0x118#64), (25, 0x119#64), (26, 0x11A#64)
  , (27, 0x11B#64) ]

/-- The returns to U-mode that the probe must see. A refused call has `a0 = -1`. In Domain B the only
    other register that may hold a value is `a7`, which Domain B has just set. -/
def expectedProbeReturns : List Stage3Return :=
  [ ⟨0x2000#64, SATP_DOMA, []⟩                                          -- reset -> Domain A
  , ⟨0x205C#64, SATP_DOMA, probeRefusedRegs⟩                            -- verify from A: refused
  , ⟨0x4000#64, SATP_DOMB, []⟩                                          -- send from A -> Domain B
  , ⟨0x400C#64, SATP_DOMB, [(10, 0xFFFFFFFFFFFFFFFF#64), (17, 3#64)]⟩   -- send from B: refused
  , ⟨0x4014#64, SATP_DOMB, [(10, 0xFFFFFFFFFFFFFFFF#64), (17, 5#64)]⟩   -- unknown: refused
  , ⟨0x4020#64, SATP_DOMB, [(10, 1#64), (17, 4#64)]⟩                    -- authentic
  , ⟨0x4028#64, SATP_DOMB, [(17, 4#64)]⟩ ]                              -- one bit flipped

/-- Enough cycles for both Stage-3 ROMs on the isolation probe (`408` baseline, `400` superopt). -/
def STAGE3_PROBE_FUEL : Nat := 410

/-- The returns are the expected ones; the machine has halted without `"OK\n"`; the mailbox still
    holds Domain A's message and its `wcMac61` tag; and the stale page-table entry is gone. -/
def stage3ProbeOk (r : List Stage3Return × Stage3State) : Bool :=
  r.1 == expectedProbeReturns &&
  r.2.halted &&
  !r.2.trapped &&
  r.2.uartTx == expectedUartStage3.take 12 &&
  r.2.satp == SATP_DOMB &&
  readU64 r.2.mem STAGE3_IPC_MSG_ADDR == STAGE3_PROBE_MSG &&
  (readU64 r.2.mem STAGE3_IPC_TAG_ADDR).toNat ==
    (wcMac61 STAGE3_WC_K1_FIN STAGE3_WC_K2_FIN STAGE3_PROBE_MSG_FIN).val &&
  readU64 r.2.mem (DOMB_L0_ADDR + 24#64) == 0#64

/-- What a candidate M-mode ROM must do with the payloads of the isolation probe. -/
def passesStage3Isolation (mRom : List (BitVec 32)) : Bool :=
  stage3ProbeOk (traceStage3Returns STAGE3_PROBE_FUEL (stage3ProbeState mRom) [])

/-- Complete Stage-3 contract for a candidate M-mode ROM: `passesStage3Boot`, and
    `passesStage3Isolation`. Both are single runs from reset, not statements about all payloads. -/
def passesStage3Contract (mRom : List (BitVec 32)) (expectedCycles : Nat) : Bool :=
  passesStage3Boot mRom expectedCycles && passesStage3Isolation mRom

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
          hWalks ▸ (by decide : 23 > 0), hCan, ?_⟩
  rw [hTag]
  exact stage3_ipc_tag_eq_wcMac61

private theorem passesStage3Boot_unpack (mRom : List (BitVec 32)) (expectedCycles : Nat)
    (h : passesStage3Boot mRom expectedCycles = true) :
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
  unfold passesStage3Boot at h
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
    passesStage3Contract bootStage3BaselineRom 353 = true := by
  decide +kernel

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

private theorem getElem?_append_lt {α : Type} : ∀ (l r : List α) (i : Nat), i < l.length → (l ++ r)[i]? = l[i]?
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, r, i + 1, h => getElem?_append_lt l r i (Nat.lt_of_succ_lt_succ h)

private theorem getElem?_append_ge {α : Type} : ∀ (l r : List α) (i : Nat), l.length ≤ i → (l ++ r)[i]? = r[i - l.length]?
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, r, i + 1, h => by
    rw [show (_ :: l).length = l.length + 1 from rfl, Nat.add_sub_add_right]
    exact getElem?_append_ge l r i (Nat.le_of_succ_le_succ h)

private theorem getElem?_ge {α : Type} : ∀ (l : List α) (i : Nat), l.length ≤ i → l[i]? = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => getElem?_ge l i (Nat.le_of_succ_le_succ h)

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
      rw [ihl hL idx, getElem?_append_lt _ _ _ hlt]
    · rename_i hge
      rw [Nat.blt_eq, hMid] at hge
      have hle : l.toList.length ≤ idx := Nat.le_of_not_lt hge
      rw [ihr hR (idx - mid), hMid, getElem?_append_ge _ _ _ hle]

/-- `toList` with an accumulator. The kernel computes it in one pass, without `++` at every level. -/
private def WordTree.prepend : WordTree → List (BitVec 32) → List (BitVec 32)
  | .empty, ws => ws
  | .leaf w, ws => w :: ws
  | .node _ l r, ws => l.prepend (r.prepend ws)

private theorem WordTree.prepend_eq : ∀ (t : WordTree) (ws : List (BitVec 32)), t.prepend ws = t.toList ++ ws
  | .empty, _ => rfl
  | .leaf _, _ => rfl
  | .node _ l r, ws => by
    unfold WordTree.prepend WordTree.toList
    rw [WordTree.prepend_eq r, WordTree.prepend_eq l, List.append_assoc]

private theorem WordTree.toList_of_prepend {t : WordTree} {ws : List (BitVec 32)} (h : t.prepend [] = ws) : t.toList = ws := by
  rw [← h, WordTree.prepend_eq, List.append_nil]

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
  /-- Every byte outside these pages, by address. -/
  rest : BitVec 64 → BitVec 8 := fun _ => 0#8

/-- A page of the 64 KiB kernel DRAM that has no field of its own. -/
private def s3RestPage (rest : BitVec 64 → BitVec 8) (pg : Nat) : Nat → BitVec 8 :=
  fun off => rest (BitVec.ofNat 64 (0x80000000 + 4096 * pg + off))

private def isValidS3Page (pg : Nat) : Bool :=
  pg == 0 || pg == 1 || pg == 2 || pg == 3 || pg == 4 || pg == 5 ||
  pg == 8 || pg == 9 || pg == 10 || pg == 11 || pg == 12 || pg == 13

private def Stage3Pages.get (ps : Stage3Pages) (pg : Nat) : Nat → BitVec 8 :=
  if pg.blt 8 then
    if pg.blt 4 then
      if pg.blt 2 then if pg == 0 then ps.p0 else if pg == 1 then ps.p1 else s3RestPage ps.rest pg
      else if pg == 2 then ps.p2 else if pg == 3 then ps.p3 else s3RestPage ps.rest pg
    else if pg == 4 then ps.p4
    else if pg == 5 then ps.p5
    else s3RestPage ps.rest pg
  else if pg.blt 12 then
    if pg.blt 10 then if pg == 8 then ps.p8 else if pg == 9 then ps.p9 else s3RestPage ps.rest pg
    else if pg == 10 then ps.pA else if pg == 11 then ps.pB else s3RestPage ps.rest pg
  else if pg == 12 then ps.pC
  else if pg == 13 then ps.pD
  else s3RestPage ps.rest pg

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

private theorem ite_leaf_ne {α : Type} {q k : Nat} (h : q ≠ k) (a b c : α) :
    (if q == k then a else c) = (if q == k then b else c) := by
  rw [beq_false_of_ne h]; rfl

private theorem ite_then_congr {α : Type} {b : Bool} {x y z : α} (h : x = y) :
    (if b then x else z) = (if b then y else z) := h ▸ rfl

private theorem ite_else_congr {α : Type} {b : Bool} {x y z : α} (h : x = y) :
    (if b then z else x) = (if b then z else y) := h ▸ rfl

private theorem Stage3Pages.get_set_ne (ps : Stage3Pages) (pg q : Nat) (f : Nat → BitVec 8)
    (hne : q ≠ pg) : (ps.set pg f).get q = ps.get q := by
  match pg with
  | 0  => exact ite_then_congr (ite_then_congr (ite_then_congr (ite_leaf_ne hne _ _ _)))
  | 1  => exact ite_then_congr (ite_then_congr (ite_then_congr (ite_else_congr (ite_leaf_ne hne _ _ _))))
  | 2  => exact ite_then_congr (ite_then_congr (ite_else_congr (ite_leaf_ne hne _ _ _)))
  | 3  => exact ite_then_congr (ite_then_congr (ite_else_congr (ite_else_congr (ite_leaf_ne hne _ _ _))))
  | 4  => exact ite_then_congr (ite_else_congr (ite_leaf_ne hne _ _ _))
  | 5  => exact ite_then_congr (ite_else_congr (ite_else_congr (ite_leaf_ne hne _ _ _)))
  | 6  => rfl
  | 7  => rfl
  | 8  => exact ite_else_congr (ite_then_congr (ite_then_congr (ite_leaf_ne hne _ _ _)))
  | 9  => exact ite_else_congr (ite_then_congr (ite_then_congr (ite_else_congr (ite_leaf_ne hne _ _ _))))
  | 10 => exact ite_else_congr (ite_then_congr (ite_else_congr (ite_leaf_ne hne _ _ _)))
  | 11 => exact ite_else_congr (ite_then_congr (ite_else_congr (ite_else_congr (ite_leaf_ne hne _ _ _))))
  | 12 => exact ite_else_congr (ite_else_congr (ite_leaf_ne hne _ _ _))
  | 13 => exact ite_else_congr (ite_else_congr (ite_else_congr (ite_leaf_ne hne _ _ _)))
  | _ + 14 => rfl

private theorem Stage3Pages.set_rest (ps : Stage3Pages) (pg : Nat) (f : Nat → BitVec 8)
    (h : isValidS3Page pg = true) : (ps.set pg f).rest = ps.rest := by
  unfold isValidS3Page at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    (subst h; rfl)

private def mkPageMem (ps : Stage3Pages) (addr : BitVec 64) : BitVec 8 :=
  if (0x80000000#64).ule addr && addr.ult 0x80010000#64 then
    ps.get ((addr.toNat - 0x80000000) / 4096) ((addr.toNat - 0x80000000) % 4096)
  else ps.rest addr

private theorem bv64_toNat_ofNat_small (n : Nat) (h : n < 0x100000000) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem bv64_add_toNat_small (a : BitVec 64) (k : Nat)
    (ha : a.toNat < 0x100000000) (hk : k < 0x100000000) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, bv64_toNat_ofNat_small k hk]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add ha hk) (by decide))

private theorem s3_inPageRange_iff (a : BitVec 64) :
    ((0x80000000#64).ule a && a.ult 0x80010000#64) = true ↔
      0x80000000 ≤ a.toNat ∧ a.toNat < 0x80010000 := by
  have h0 : (0x80000000#64).toNat = 0x80000000 := rfl
  have h1 : (0x80010000#64).toNat = 0x80010000 := rfl
  simp only [Bool.and_eq_true, BitVec.ule_iff_le, BitVec.ult_iff_lt, BitVec.le_def, BitVec.lt_def, h0, h1]

private theorem s3_inPageRange_of_bounds (a : BitVec 64)
    (hLo : 0x80000000 ≤ a.toNat) (hHi : a.toNat < 0x80010000) :
    ((0x80000000#64).ule a && a.ult 0x80010000#64) = true :=
  (s3_inPageRange_iff a).mpr ⟨hLo, hHi⟩

private theorem s3_pg_lo (pg off : Nat) : 0x80000000 ≤ 0x80000000 + 4096 * pg + off :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private theorem s3_pg_hi (pg off : Nat) (hPg : pg < 16) (hOff : off < 4096) :
    0x80000000 + 4096 * pg + off < 0x80010000 := by
  have h1 : pg ≤ 15 := Nat.le_of_lt_succ hPg
  have h2 : 4096 * pg + off < 4096 * 15 + 4096 :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 4096 h1) hOff
  rw [Nat.add_assoc]; exact Nat.add_lt_add_left h2 0x80000000

private theorem s3_pg_base_hi (pg : Nat) (hPg : pg < 16) :
    0x80000000 + 4096 * pg < 0x80010000 :=
  Nat.add_zero (0x80000000 + 4096 * pg) ▸ s3_pg_hi pg 0 hPg (by decide)

private theorem s3_pg_div (pg off : Nat) (hOff : off < 4096) :
    (0x80000000 + 4096 * pg + off - 0x80000000) / 4096 = pg := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hOff, Nat.add_zero]

private theorem s3_pg_mod (pg off : Nat) (hOff : off < 4096) :
    (0x80000000 + 4096 * pg + off - 0x80000000) % 4096 = off := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hOff]

private theorem s3_word_div (idx k : Nat) (hk : k < 4) : (4 * idx + k) / 4 = idx := by
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem s3_word_mod (idx k : Nat) (hk : k < 4) : (4 * idx + k) % 4 = k := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem s3_inDram_lt_u32 (n : Nat) (h : n < 0x80010000) : n < 0x100000000 :=
  Nat.lt_trans h (by decide)

private theorem s3_eq_of_pg_mod (a b : Nat) (ha : 0x80000000 ≤ a) (hb : 0x80000000 ≤ b)
    (hq : (a - 0x80000000) / 4096 = (b - 0x80000000) / 4096)
    (hr : (a - 0x80000000) % 4096 = (b - 0x80000000) % 4096) : a = b := by
  have hsub : a - 0x80000000 = b - 0x80000000 := by
    rw [← Nat.div_add_mod (a - 0x80000000) 4096, ← Nat.div_add_mod (b - 0x80000000) 4096, hq, hr]
  rw [← Nat.sub_add_cancel ha, ← Nat.sub_add_cancel hb, hsub]

private theorem s3_ge_div4_of_le (a b lim : Nat) (h1 : b + 4 * lim ≤ a) : lim ≤ (a - b) / 4 := by
  have h2 : 4 * lim ≤ a - b := Nat.le_sub_of_add_le' h1
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_comm lim 4 ▸ h2)

private theorem s3_fetch_byte_lt (idx k : Nat) (hIdx : idx < 1024) (hk : k < 4) : 4 * idx + k < 4096 :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.le_of_lt_succ hIdx)) hk

private theorem mkPageMem_writeByte (ps : Stage3Pages) (pa : BitVec 64) (pg off : Nat) (v : BitVec 8)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off < 4096)
    (hPa : pa.toNat = 0x80000000 + 4096 * pg + off) :
    writeByte (mkPageMem ps) pa v = mkPageMem (ps.set pg (pageWriteByte (ps.get pg) off v)) := by
  funext addr
  unfold writeByte
  by_cases hEq : addr = pa
  · subst hEq
    have hIn : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = true :=
      s3_inPageRange_of_bounds addr (hPa ▸ s3_pg_lo pg off) (hPa ▸ s3_pg_hi pg off hPg hOff)
    have hDiv : (addr.toNat - 0x80000000) / 4096 = pg := hPa ▸ s3_pg_div pg off hOff
    have hMod : (addr.toNat - 0x80000000) % 4096 = off := hPa ▸ s3_pg_mod pg off hOff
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
      have hInB := (s3_inPageRange_iff addr).mp hIn
      by_cases hq : (addr.toNat - 0x80000000) / 4096 = pg
      · rw [hq, Stage3Pages.get_set_self ps pg _ hValid]
        unfold pageWriteByte
        have hModNe : ((addr.toNat - 0x80000000) % 4096 == off) = false := by
          apply beq_false_of_ne
          intro hModEq
          apply hEq
          exact BitVec.eq_of_toNat_eq (s3_eq_of_pg_mod addr.toNat pa.toNat hInB.1 (hPa ▸ s3_pg_lo pg off)
            (hq.trans (hPa ▸ s3_pg_div pg off hOff).symm) (hModEq.trans (hPa ▸ s3_pg_mod pg off hOff).symm))
        simp only [hModNe, Bool.false_eq_true, ↓reduceIte]
      · rw [Stage3Pages.get_set_ne ps pg _ _ hq]
    · rw [Stage3Pages.set_rest ps pg _ hValid]

private theorem mkPageMem_hit_u64 (ps : Stage3Pages) (pg off i : Nat) (pa addr v : BitVec 64)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off + 8 ≤ 4096) (hi : i < 8)
    (hPa : pa.toNat = 0x80000000 + 4096 * pg + off)
    (hAddr : addr = pa + BitVec.ofNat 64 i) :
    mkPageMem (ps.set pg (pageWriteU64 (ps.get pg) off v)) addr = v.extractLsb' (i * 8) 8 := by
  have hOffLt : off < 4096 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hOff
  have hOffI : off + i < 4096 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hOff
  have hAddrNat : addr.toNat = 0x80000000 + 4096 * pg + (off + i) := by
    rw [hAddr, bv64_add_toNat_small pa i (s3_inDram_lt_u32 _ (hPa ▸ s3_pg_hi pg off hPg hOffLt))
        (Nat.lt_trans hi (by decide)), hPa, Nat.add_assoc]
  have hIn : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = true :=
    s3_inPageRange_of_bounds addr (hAddrNat ▸ s3_pg_lo pg (off + i)) (hAddrNat ▸ s3_pg_hi pg (off + i) hPg hOffI)
  have hDiv : (addr.toNat - 0x80000000) / 4096 = pg := hAddrNat ▸ s3_pg_div pg (off + i) hOffI
  have hMod : (addr.toNat - 0x80000000) % 4096 = off + i := hAddrNat ▸ s3_pg_mod pg (off + i) hOffI
  unfold mkPageMem
  simp only [hIn, ↓reduceIte, hDiv, hMod]
  rw [Stage3Pages.get_set_self ps pg _ hValid]
  unfold pageWriteU64
  have hRng : (off.ble (off + i) && (off + i).blt (off + 8)) = true :=
    Bool.and_eq_true _ _ |>.mpr ⟨Nat.ble_eq.mpr (Nat.le_add_right off i), Nat.blt_eq.mpr (Nat.add_lt_add_left hi off)⟩
  simp only [hRng, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem mkPageMem_miss_u64 (ps : Stage3Pages) (pg off : Nat) (pa addr v : BitVec 64)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off + 8 ≤ 4096)
    (hPa : pa.toNat = 0x80000000 + 4096 * pg + off)
    (hNe : ∀ i : Nat, i < 8 → addr ≠ pa + BitVec.ofNat 64 i) :
    mkPageMem (ps.set pg (pageWriteU64 (ps.get pg) off v)) addr = mkPageMem ps addr := by
  unfold mkPageMem
  split
  · rename_i hIn
    have hInB := (s3_inPageRange_iff addr).mp hIn
    by_cases hq : (addr.toNat - 0x80000000) / 4096 = pg
    · rw [hq, Stage3Pages.get_set_self ps pg _ hValid]
      unfold pageWriteU64
      have hOut : (off.ble ((addr.toNat - 0x80000000) % 4096) && ((addr.toNat - 0x80000000) % 4096).blt (off + 8)) = false := by
        cases hC : (off.ble ((addr.toNat - 0x80000000) % 4096) && ((addr.toNat - 0x80000000) % 4096).blt (off + 8))
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hC
          let i := (addr.toNat - 0x80000000) % 4096 - off
          have hi : i < 8 := Nat.sub_lt_left_of_lt_add hC.1 (Nat.add_comm off 8 ▸ hC.2)
          have hOffLt : off < 4096 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hOff
          have hOffI : off + i < 4096 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hOff
          apply hNe i hi
          apply BitVec.eq_of_toNat_eq
          have hRhs : (pa + BitVec.ofNat 64 i).toNat = 0x80000000 + 4096 * pg + (off + i) := by
            rw [bv64_add_toNat_small pa i (s3_inDram_lt_u32 _ (hPa ▸ s3_pg_hi pg off hPg hOffLt))
                (Nat.lt_trans hi (by decide)), hPa, Nat.add_assoc]
          exact s3_eq_of_pg_mod addr.toNat (pa + BitVec.ofNat 64 i).toNat hInB.1 (hRhs ▸ s3_pg_lo pg (off + i))
            (hq.trans (hRhs ▸ s3_pg_div pg (off + i) hOffI).symm)
            ((Nat.add_sub_of_le hC.1).symm.trans (hRhs ▸ s3_pg_mod pg (off + i) hOffI).symm)
      simp only [hOut, Bool.false_eq_true, ↓reduceIte]
    · rw [Stage3Pages.get_set_ne ps pg _ _ hq]
  · rw [Stage3Pages.set_rest ps pg _ hValid]

private theorem mkPageMem_writeU64 (ps : Stage3Pages) (pa : BitVec 64) (pg off : Nat) (v : BitVec 64)
    (hValid : isValidS3Page pg = true) (hPg : pg < 16) (hOff : off + 8 ≤ 4096)
    (hPa : pa.toNat = 0x80000000 + 4096 * pg + off) :
    writeU64 (mkPageMem ps) pa v = mkPageMem (ps.set pg (pageWriteU64 (ps.get pg) off v)) := by
  funext addr
  unfold writeU64 writeByte
  by_cases h7 : addr = pa + 7#64
  · simp only [beq_iff_eq.mpr h7, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 7 pa addr v hValid hPg hOff (by decide) hPa h7).symm
  simp only [beq_false_of_ne h7, Bool.false_eq_true, ↓reduceIte]
  by_cases h6 : addr = pa + 6#64
  · simp only [beq_iff_eq.mpr h6, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 6 pa addr v hValid hPg hOff (by decide) hPa h6).symm
  simp only [beq_false_of_ne h6, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : addr = pa + 5#64
  · simp only [beq_iff_eq.mpr h5, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 5 pa addr v hValid hPg hOff (by decide) hPa h5).symm
  simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : addr = pa + 4#64
  · simp only [beq_iff_eq.mpr h4, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 4 pa addr v hValid hPg hOff (by decide) hPa h4).symm
  simp only [beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : addr = pa + 3#64
  · simp only [beq_iff_eq.mpr h3, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 3 pa addr v hValid hPg hOff (by decide) hPa h3).symm
  simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : addr = pa + 2#64
  · simp only [beq_iff_eq.mpr h2, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 2 pa addr v hValid hPg hOff (by decide) hPa h2).symm
  simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : addr = pa + 1#64
  · simp only [beq_iff_eq.mpr h1, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 1 pa addr v hValid hPg hOff (by decide) hPa h1).symm
  simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : addr = pa
  · simp only [beq_iff_eq.mpr h0, ↓reduceIte]
    exact (mkPageMem_hit_u64 ps pg off 0 pa addr v hValid hPg hOff (by decide) hPa (by simpa using h0)).symm
  simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
  refine (mkPageMem_miss_u64 ps pg off pa addr v hValid hPg hOff hPa ?_).symm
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

private theorem bv64_toNat_sub (a b : BitVec 64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  show (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = _
  have h1 : 2 ^ 64 - b.toNat + a.toNat = a.toNat - b.toNat + 2 ^ 64 := by
    rw [← Nat.sub_add_comm (Nat.le_of_lt b.isLt), Nat.add_comm, Nat.sub_add_comm h]
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)

private theorem loadWordListByte_none_of_lt (base addr : BitVec 64) (ws : List (BitVec 32))
    (h : addr.toNat < base.toNat) : loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  have hlt : (addr < base) = true := by simp [BitVec.lt_def, h]
  simp only [hlt, ↓reduceIte]

private theorem loadWordListByte_none_of_ge (base addr : BitVec 64) (ws : List (BitVec 32))
    (hGe : base.toNat ≤ addr.toNat) (hOut : ws.length ≤ (addr.toNat - base.toNat) / 4) :
    loadWordListByte base ws addr = none := by
  unfold loadWordListByte
  have hNotLt : ¬ (addr < base) := by simp [BitVec.lt_def]; exact hGe
  simp only [hNotLt, ↓reduceIte]
  have hDelta : (addr - base).toNat = addr.toNat - base.toNat := bv64_toNat_sub _ _ hGe
  rw [hDelta, getElem?_ge _ _ hOut]

private theorem loadWordListByte_eq_fastRomPage (base addr : BitVec 64) (ws : List (BitVec 32))
    (tree : WordTree) (hTree : ∀ idx, tree.get idx = ws[idx]?)
    (hLo : base.toNat ≤ addr.toNat) :
    (match loadWordListByte base ws addr with | some b => b | none => 0#8) =
      fastRomPage tree (addr.toNat - base.toNat) := by
  unfold loadWordListByte fastRomPage
  have hNotLt : ¬ (addr < base) := by simp [BitVec.lt_def]; exact hLo
  simp only [hNotLt, ↓reduceIte]
  have hDelta : (addr - base).toNat = addr.toNat - base.toNat := bv64_toNat_sub _ _ hLo
  rw [hDelta, hTree]
  cases ws[(addr.toNat - base.toNat) / 4]? <;> rfl

private def s3RomTree : WordTree := (.node 107 (.node 53 (.node 26 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x00008297#32) (.node 1 (.leaf 0x000013b7#32) (.leaf 0x00139313#32))) (.node 1 (.leaf 0x34131073#32) (.node 1 (.leaf 0x20002337#32) (.leaf 0x40130313#32)))) (.node 3 (.node 1 (.leaf 0x0062b023#32) (.node 1 (.leaf 0x007282b3#32) (.leaf 0x40030313#32))) (.node 2 (.node 1 (.leaf 0x0062b023#32) (.leaf 0x007282b3#32)) (.node 1 (.leaf 0x20001e37#32) (.leaf 0x8dbe0e13#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x01c2b823#32) (.node 1 (.leaf 0x3fce0e13#32) (.leaf 0x01c2bc23#32))) (.node 1 (.leaf 0x007282b3#32) (.node 1 (.leaf 0x00730333#32) (.leaf 0x80030313#32)))) (.node 3 (.node 1 (.leaf 0x0062b023#32) (.node 1 (.leaf 0x007282b3#32) (.leaf 0x40030313#32))) (.node 2 (.node 1 (.leaf 0x0062b023#32) (.leaf 0x007282b3#32)) (.node 1 (.leaf 0x404e0e13#32) (.leaf 0x03c2b023#32)))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x3fce0e13#32) (.node 1 (.leaf 0x03c2b423#32) (.leaf 0x407e0e33#32))) (.node 1 (.leaf 0x01c2b423#32) (.node 1 (.leaf 0x0002bc23#32) (.leaf 0x00001297#32)))) (.node 3 (.node 1 (.leaf 0x0a500313#32) (.node 1 (.leaf 0xf8628223#32) (.leaf 0x13370337#32))) (.node 2 (.node 1 (.leaf 0x02031313#32) (.leaf 0x5a536313#32)) (.node 1 (.leaf 0xfa62b223#32) (.leaf 0x0cafe337#32))))) (.node 7 (.node 3 (.node 1 (.leaf 0x02031313#32) (.node 1 (.leaf 0x3c336313#32) (.leaf 0xfa62b623#32))) (.node 2 (.node 1 (.leaf 0x00000297#32) (.leaf 0x0a028293#32)) (.node 1 (.leaf 0x30529073#32) (.leaf 0x200002b7#32)))) (.node 3 (.node 1 (.leaf 0x1ff28293#32) (.node 1 (.leaf 0x3b029073#32) (.leaf 0x40028293#32))) (.node 2 (.node 1 (.leaf 0x3b129073#32) (.leaf 0x40028293#32)) (.node 1 (.leaf 0x3b229073#32) (.leaf 0x40028293#32))))))) (.node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x3b329073#32) (.node 1 (.leaf 0x40028293#32) (.leaf 0x3b429073#32))) (.node 1 (.leaf 0x40028293#32) (.node 1 (.leaf 0x3b529073#32) (.leaf 0x200032b7#32)))) (.node 3 (.node 1 (.leaf 0xfff28293#32) (.node 1 (.leaf 0x3b629073#32) (.leaf 0x4dce92b7#32))) (.node 2 (.node 1 (.leaf 0xc0c28293#32) (.leaf 0x00129293#32)) (.node 1 (.leaf 0x3002b073#32) (.leaf 0x0099a337#32))))) (.node 7 (.node 3 (.node 1 (.leaf 0xb9d30313#32) (.node 1 (.leaf 0x02031313#32) (.leaf 0x0062e2b3#32))) (.node 2 (.node 1 (.leaf 0x3a029073#32) (.leaf 0x800012b7#32)) (.node 1 (.leaf 0x02029293#32) (.leaf 0x00080337#32)))) (.node 3 (.node 1 (.leaf 0x0062e2b3#32) (.node 1 (.leaf 0x0082e293#32) (.leaf 0x18029073#32))) (.node 2 (.node 1 (.leaf 0x12000073#32) (.leaf 0x00000293#32)) (.node 1 (.leaf 0x00000313#32) (.leaf 0x00000393#32)))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x00000e13#32) (.node 1 (.leaf 0x30200073#32) (.leaf 0x342022f3#32))) (.node 1 (.leaf 0xff828293#32) (.node 1 (.leaf 0x16029263#32) (.leaf 0x341023f3#32)))) (.node 3 (.node 1 (.leaf 0x00438393#32) (.node 1 (.leaf 0x34139073#32) (.leaf 0xffd88313#32))) (.node 2 (.node 1 (.leaf 0x180023f3#32) (.leaf 0x0013f393#32)) (.node 1 (.leaf 0x14731063#32) (.leaf 0x00001297#32))))) (.node 7 (.node 3 (.node 1 (.leaf 0xeb02be03#32) (.node 1 (.leaf 0xeb82be83#32) (.leaf 0x0a031e63#32))) (.node 2 (.node 1 (.leaf 0x00050f13#32) (.leaf 0x194000ef#32)) (.node 1 (.leaf 0xeca2b823#32) (.leaf 0xec62bc23#32)))) (.node 3 (.node 1 (.leaf 0x100002b7#32) (.node 1 (.leaf 0x04900313#32) (.leaf 0x00628023#32))) (.node 2 (.node 1 (.leaf 0x05000313#32) (.leaf 0x00628023#32)) (.node 1 (.leaf 0x04300313#32) (.leaf 0x00628023#32)))))))) (.node 53 (.node 26 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x05f00313#32) (.node 1 (.leaf 0x00628023#32) (.leaf 0x800022b7#32))) (.node 1 (.leaf 0x02029293#32) (.node 1 (.leaf 0x00080337#32) (.leaf 0x0062e2b3#32)))) (.node 3 (.node 1 (.leaf 0x00b2e293#32) (.node 1 (.leaf 0x18029073#32) (.leaf 0x12000073#32))) (.node 2 (.node 1 (.leaf 0x000042b7#32) (.leaf 0x34129073#32)) (.node 1 (.leaf 0x00000513#32) (.leaf 0x00000593#32))))) (.node 6 (.node 3 (.node 1 (.leaf 0x00000893#32) (.node 1 (.leaf 0x00000113#32) (.leaf 0x00000193#32))) (.node 1 (.leaf 0x00000213#32) (.node 1 (.leaf 0x00000413#32) (.leaf 0x00000493#32)))) (.node 3 (.node 1 (.leaf 0x00000613#32) (.node 1 (.leaf 0x00000693#32) (.leaf 0x00000713#32))) (.node 2 (.node 1 (.leaf 0x00000793#32) (.leaf 0x00000813#32)) (.node 1 (.leaf 0x00000913#32) (.leaf 0x00000993#32)))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x00000a13#32) (.node 1 (.leaf 0x00000a93#32) (.leaf 0x00000b13#32))) (.node 1 (.leaf 0x00000b93#32) (.node 1 (.leaf 0x00000c13#32) (.leaf 0x00000c93#32)))) (.node 3 (.node 1 (.leaf 0x00000d13#32) (.node 1 (.leaf 0x00000d93#32) (.leaf 0x0540006f#32))) (.node 2 (.node 1 (.leaf 0xed02bf03#32) (.leaf 0x00af4f33#32)) (.node 1 (.leaf 0xed82b283#32) (.leaf 0x0d4000ef#32))))) (.node 7 (.node 3 (.node 1 (.leaf 0x00531a63#32) (.node 1 (.leaf 0x00100513#32) (.leaf 0x5f4343b7#32))) (.node 2 (.node 1 (.leaf 0x14d38393#32) (.leaf 0x0100006f#32)) (.node 1 (.leaf 0x00000513#32) (.leaf 0x5f4a43b7#32)))) (.node 3 (.node 1 (.leaf 0x55238393#32) (.node 1 (.leaf 0x10000337#32) (.leaf 0x00730023#32))) (.node 2 (.node 1 (.leaf 0x0083d393#32) (.leaf 0x00730023#32)) (.node 1 (.leaf 0x0083d393#32) (.leaf 0x00730023#32))))))) (.node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x0083d393#32) (.node 1 (.leaf 0x00730023#32) (.leaf 0x00000e13#32))) (.node 1 (.leaf 0x00000e93#32) (.node 1 (.leaf 0x00000f13#32) (.leaf 0x00000f93#32)))) (.node 3 (.node 1 (.leaf 0x00000093#32) (.node 1 (.leaf 0x00000293#32) (.leaf 0x00000313#32))) (.node 2 (.node 1 (.leaf 0x00000393#32) (.leaf 0x30200073#32)) (.node 1 (.leaf 0xfff00513#32) (.leaf 0xfd9ff06f#32))))) (.node 7 (.node 3 (.node 1 (.leaf 0xffb28293#32) (.node 1 (.leaf 0x02029a63#32) (.leaf 0x341022f3#32))) (.node 2 (.node 1 (.leaf 0x00428293#32) (.leaf 0x34129073#32)) (.node 1 (.leaf 0x100002b7#32) (.leaf 0x04d00313#32)))) (.node 3 (.node 1 (.leaf 0x00628023#32) (.node 1 (.leaf 0x00628023#32) (.leaf 0x05500313#32))) (.node 2 (.node 1 (.leaf 0x00628023#32) (.leaf 0x05f00313#32)) (.node 1 (.leaf 0x00628023#32) (.leaf 0xfb1ff06f#32)))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf 0x00828293#32) (.node 1 (.leaf 0x02029063#32) (.leaf 0x10000337#32))) (.node 1 (.leaf 0x04f00393#32) (.node 1 (.leaf 0x00730023#32) (.leaf 0x04b00393#32)))) (.node 3 (.node 1 (.leaf 0x00730023#32) (.node 1 (.leaf 0x00a00393#32) (.leaf 0x00730023#32))) (.node 2 (.node 1 (.leaf 0x10500073#32) (.leaf 0xffdff06f#32)) (.node 1 (.leaf 0xfff00f93#32) (.leaf 0x003fdf93#32))))) (.node 7 (.node 3 (.node 1 (.leaf 0x03ee0333#32) (.node 1 (.leaf 0x03ee33b3#32) (.leaf 0x00339393#32))) (.node 2 (.node 1 (.leaf 0x03d35f13#32) (.leaf 0x01e3e3b3#32)) (.node 1 (.leaf 0x01f37333#32) (.leaf 0x00730333#32)))) (.node 3 (.node 1 (.leaf 0x01d30333#32) (.node 1 (.leaf 0x03d35393#32) (.leaf 0x01f37333#32))) (.node 2 (.node 1 (.leaf 0x00730333#32) (.leaf 0x01f36463#32)) (.node 1 (.leaf 0x41f30333#32) (.leaf 0x00008067#32)))))))))
private def s3DomATree : WordTree := (.node 4 (.node 2 (.node 1 (.leaf 0x5eedd537#32) (.leaf 0xafe50513#32)) (.node 1 (.leaf 0x000035b7#32) (.leaf 0x00a5b023#32))) (.node 2 (.node 1 (.leaf 0x0005b503#32) (.leaf 0x00300893#32)) (.node 1 (.leaf 0x00000073#32) (.leaf 0xffdff06f#32))))
private def s3DomBTree : WordTree := (.node 6 (.node 3 (.node 1 (.leaf 0x00400893#32) (.node 1 (.leaf 0x00000513#32) (.leaf 0x00000073#32))) (.node 1 (.leaf 0x000055b7#32) (.node 1 (.leaf 0x00a5b023#32) (.leaf 0x00100513#32)))) (.node 3 (.node 1 (.leaf 0x00000073#32) (.node 1 (.leaf 0x00003537#32) (.leaf 0x00053583#32))) (.node 1 (.leaf 0x00001537#32) (.node 1 (.leaf 0x00053583#32) (.leaf 0xffdff06f#32)))))
private def s3ProbeATree : WordTree := (.node 21 (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 0x10200113#32) (.leaf 0x10300193#32)) (.node 1 (.leaf 0x10400213#32) (.node 1 (.leaf 0x10800413#32) (.leaf 0x10900493#32)))) (.node 2 (.node 1 (.leaf 0x10b00593#32) (.leaf 0x10c00613#32)) (.node 1 (.leaf 0x10d00693#32) (.node 1 (.leaf 0x10e00713#32) (.leaf 0x10f00793#32))))) (.node 5 (.node 2 (.node 1 (.leaf 0x11000813#32) (.leaf 0x11200913#32)) (.node 1 (.leaf 0x11300993#32) (.node 1 (.leaf 0x11400a13#32) (.leaf 0x11500a93#32)))) (.node 3 (.node 1 (.leaf 0x11600b13#32) (.node 1 (.leaf 0x11700b93#32) (.leaf 0x11800c13#32))) (.node 1 (.leaf 0x11900c93#32) (.node 1 (.leaf 0x11a00d13#32) (.leaf 0x11b00d93#32)))))) (.node 10 (.node 5 (.node 2 (.node 1 (.leaf 0x00400893#32) (.leaf 0x00000073#32)) (.node 1 (.leaf 0x76763537#32) (.node 1 (.leaf 0x32650513#32) (.leaf 0x00c51513#32)))) (.node 2 (.node 1 (.leaf 0x2c950513#32) (.leaf 0x00c51513#32)) (.node 1 (.leaf 0xae250513#32) (.node 1 (.leaf 0x00651513#32) (.leaf 0x02450513#32))))) (.node 5 (.node 2 (.node 1 (.leaf 0x10100093#32) (.leaf 0x10500293#32)) (.node 1 (.leaf 0x10600313#32) (.node 1 (.leaf 0x10700393#32) (.leaf 0x11c00e13#32)))) (.node 3 (.node 1 (.leaf 0x11d00e93#32) (.node 1 (.leaf 0x11e00f13#32) (.leaf 0x11f00f93#32))) (.node 1 (.leaf 0x00300893#32) (.node 1 (.leaf 0x00000073#32) (.leaf 0xffdff06f#32)))))))
private def s3ProbeBTree : WordTree := (.node 6 (.node 3 (.node 1 (.leaf 0x00300893#32) (.node 1 (.leaf 0x00100513#32) (.leaf 0x00000073#32))) (.node 1 (.leaf 0x00500893#32) (.node 1 (.leaf 0x00000073#32) (.leaf 0x00400893#32)))) (.node 3 (.node 1 (.leaf 0x00000513#32) (.node 1 (.leaf 0x00000073#32) (.leaf 0x00100513#32))) (.node 1 (.leaf 0x00000073#32) (.node 1 (.leaf 0x00100073#32) (.leaf 0xffdff06f#32)))))

set_option maxRecDepth 2048 in
private theorem s3RomLen_eq : bootStage3SuperoptRom.length = 214 := by decide

set_option maxRecDepth 8192 in
private theorem s3RomTree_wf : s3RomTree.wellFormed = true := by decide

set_option maxRecDepth 8192 in
private theorem s3RomTree_toList : s3RomTree.toList = bootStage3SuperoptRom :=
  WordTree.toList_of_prepend rfl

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

set_option maxRecDepth 2048 in
private theorem s3ProbeATree_get (idx : Nat) : s3ProbeATree.get idx = probeDomAPayload[idx]? := by
  rw [WordTree.get_eq_toList s3ProbeATree (by decide) idx]
  have h : s3ProbeATree.toList = probeDomAPayload := by decide
  rw [h]

private theorem s3ProbeBTree_get (idx : Nat) : s3ProbeBTree.get idx = probeDomBPayload[idx]? := by
  rw [WordTree.get_eq_toList s3ProbeBTree (by decide) idx]
  have h : s3ProbeBTree.toList = probeDomBPayload := by decide
  rw [h]

/-- Memory at reset: the superoptimised ROM, one payload in each code page, zero elsewhere. -/
private def s3Pages0 (tA tB : WordTree) : Stage3Pages :=
  { p0 := fastRomPage s3RomTree
    p1 := zeroPage
    p2 := fastRomPage tA
    p3 := zeroPage
    p4 := fastRomPage tB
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

private theorem initStage3Mem_eq_mkPageMem (pA pB : List (BitVec 32)) (tA tB : WordTree)
    (hTA : ∀ idx, tA.get idx = pA[idx]?) (hTB : ∀ idx, tB.get idx = pB[idx]?)
    (hEndA : DOMA_CODE_BASE.toNat + 4 * pA.length ≤ 0x80003000)
    (hEndB : DOMB_CODE_BASE.toNat + 4 * pB.length ≤ 0x80005000) :
    initStage3Mem bootStage3SuperoptRom pA pB = mkPageMem (s3Pages0 tA tB) := by
  have hLenM : bootStage3SuperoptRom.length = 214 := s3RomLen_eq
  have hM0 : MROM_BASE.toNat = 0x80000000 := rfl
  have hA0 : DOMA_CODE_BASE.toNat = 0x80002000 := rfl
  have hB0 : DOMB_CODE_BASE.toNat = 0x80004000 := rfl
  funext addr
  unfold initStage3Mem mkPageMem
  by_cases hIn : 0x80000000 ≤ addr.toNat ∧ addr.toNat < 0x80010000
  · have hInB : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = true :=
      s3_inPageRange_of_bounds addr hIn.1 hIn.2
    simp only [hInB, ↓reduceIte]
    have hD : 4096 * ((addr.toNat - 0x80000000) / 4096) + (addr.toNat - 0x80000000) % 4096 = addr.toNat - 0x80000000 :=
      Nat.div_add_mod (addr.toNat - 0x80000000) 4096
    have hR : (addr.toNat - 0x80000000) % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have hAddrEq : addr.toNat = 0x80000000 + (4096 * ((addr.toNat - 0x80000000) / 4096) + (addr.toNat - 0x80000000) % 4096) := by
      rw [hD, Nat.add_sub_of_le hIn.1]
    by_cases hP0 : (addr.toNat - 0x80000000) / 4096 = 0
    · rw [hP0, Stage3Pages.get_0]
      have hAddr0 : addr.toNat = 0x80000000 + (addr.toNat - 0x80000000) % 4096 := by rw [hP0, Nat.mul_zero, Nat.zero_add] at hAddrEq; exact hAddrEq
      have hLtA : addr.toNat < DOMA_CODE_BASE.toNat := by
        rw [hA0, hAddr0]; exact Nat.lt_trans (Nat.add_lt_add_left hR 0x80000000) (by decide)
      have hLtB : addr.toNat < DOMB_CODE_BASE.toNat := Nat.lt_trans hLtA (by decide)
      have hOff : addr.toNat - MROM_BASE.toNat = (addr.toNat - 0x80000000) % 4096 := by
        conv => lhs; rw [hM0, hAddr0, Nat.add_sub_cancel_left]
      rw [loadWordListByte_none_of_lt _ _ _ hLtA, loadWordListByte_none_of_lt _ _ _ hLtB]
      dsimp only [s3Pages0]
      have hM := loadWordListByte_eq_fastRomPage MROM_BASE addr bootStage3SuperoptRom s3RomTree s3RomTree_get (hM0 ▸ hIn.1)
      rwa [hOff] at hM
    · by_cases hP2 : (addr.toNat - 0x80000000) / 4096 = 2
      · rw [hP2, Stage3Pages.get_2]
        have hAddr2 : addr.toNat = 0x80002000 + (addr.toNat - 0x80000000) % 4096 := by
          rw [hP2] at hAddrEq
          conv => lhs; rw [hAddrEq, ← Nat.add_assoc, show 0x80000000 + 4096 * 2 = 0x80002000 by decide]
        have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom (hM0 ▸ hIn.1)
          (s3_ge_div4_of_le addr.toNat MROM_BASE.toNat _ (by rw [hM0, hLenM, hAddr2]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)))
        have hLtB : addr.toNat < DOMB_CODE_BASE.toNat := by
          rw [hB0, hAddr2]; exact Nat.lt_trans (Nat.add_lt_add_left hR 0x80002000) (by decide)
        rw [hM, loadWordListByte_none_of_lt _ _ _ hLtB]
        dsimp only [s3Pages0]
        have hGeA : DOMA_CODE_BASE.toNat ≤ addr.toNat := by rw [hA0, hAddr2]; exact Nat.le_add_right _ _
        have hOff : addr.toNat - DOMA_CODE_BASE.toNat = (addr.toNat - 0x80000000) % 4096 := by
          conv => lhs; rw [hA0, hAddr2, Nat.add_sub_cancel_left]
        have hA := loadWordListByte_eq_fastRomPage DOMA_CODE_BASE addr pA tA hTA hGeA
        rwa [hOff] at hA
      · by_cases hP4 : (addr.toNat - 0x80000000) / 4096 = 4
        · rw [hP4, Stage3Pages.get_4]
          have hAddr4 : addr.toNat = 0x80004000 + (addr.toNat - 0x80000000) % 4096 := by
            rw [hP4] at hAddrEq
            conv => lhs; rw [hAddrEq, ← Nat.add_assoc, show 0x80000000 + 4096 * 4 = 0x80004000 by decide]
          have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom (hM0 ▸ hIn.1)
            (s3_ge_div4_of_le addr.toNat MROM_BASE.toNat _ (by rw [hM0, hLenM, hAddr4]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)))
          have hGeA : DOMA_CODE_BASE.toNat ≤ addr.toNat := by
            rw [hA0, hAddr4]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _)
          have hA := loadWordListByte_none_of_ge DOMA_CODE_BASE addr pA hGeA
            (s3_ge_div4_of_le addr.toNat DOMA_CODE_BASE.toNat _ (Nat.le_trans hEndA (by rw [hAddr4]; exact Nat.le_trans (by decide) (Nat.le_add_right _ _))))
          rw [hM, hA]
          dsimp only [s3Pages0]
          have hGeB : DOMB_CODE_BASE.toNat ≤ addr.toNat := by rw [hB0, hAddr4]; exact Nat.le_add_right _ _
          have hOff : addr.toNat - DOMB_CODE_BASE.toNat = (addr.toNat - 0x80000000) % 4096 := by
            conv => lhs; rw [hB0, hAddr4, Nat.add_sub_cancel_left]
          have hB := loadWordListByte_eq_fastRomPage DOMB_CODE_BASE addr pB tB hTB hGeB
          rwa [hOff] at hB
        · have hQ1 : 1 ≤ (addr.toNat - 0x80000000) / 4096 := Nat.pos_of_ne_zero hP0
          have hGe1 : 0x80001000 ≤ addr.toNat := by
            rw [hAddrEq]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 hQ1) 0x80000000)
              (Nat.add_le_add_left (Nat.le_add_right _ _) 0x80000000)
          have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom (hM0 ▸ hIn.1)
            (s3_ge_div4_of_le addr.toNat MROM_BASE.toNat _ (by rw [hM0, hLenM]; exact Nat.le_trans (by decide) hGe1))
          have hA : loadWordListByte DOMA_CODE_BASE pA addr = none := by
            by_cases hlt : addr.toNat < DOMA_CODE_BASE.toNat
            · exact loadWordListByte_none_of_lt _ _ _ hlt
            · have hGeA : DOMA_CODE_BASE.toNat ≤ addr.toNat := Nat.le_of_not_lt hlt
              have hQ2 : 2 ≤ (addr.toNat - 0x80000000) / 4096 := by
                have hA' : 0x80000000 + 2 * 4096 ≤ addr.toNat := by
                  rw [show 0x80000000 + 2 * 4096 = DOMA_CODE_BASE.toNat by decide]; exact hGeA
                exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_sub_of_add_le' hA')
              have hQ3 : 3 ≤ (addr.toNat - 0x80000000) / 4096 := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hQ2 (Ne.symm hP2))
              have hGe3 : 0x80003000 ≤ addr.toNat := by
                rw [hAddrEq]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 hQ3) 0x80000000)
                  (Nat.add_le_add_left (Nat.le_add_right _ _) 0x80000000)
              exact loadWordListByte_none_of_ge _ _ _ hGeA
                (s3_ge_div4_of_le addr.toNat DOMA_CODE_BASE.toNat _ (Nat.le_trans hEndA hGe3))
          have hB : loadWordListByte DOMB_CODE_BASE pB addr = none := by
            by_cases hlt : addr.toNat < DOMB_CODE_BASE.toNat
            · exact loadWordListByte_none_of_lt _ _ _ hlt
            · have hGeB : DOMB_CODE_BASE.toNat ≤ addr.toNat := Nat.le_of_not_lt hlt
              have hQ4 : 4 ≤ (addr.toNat - 0x80000000) / 4096 := by
                have hB' : 0x80000000 + 4 * 4096 ≤ addr.toNat := by
                  rw [show 0x80000000 + 4 * 4096 = DOMB_CODE_BASE.toNat by decide]; exact hGeB
                exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_sub_of_add_le' hB')
              have hQ5 : 5 ≤ (addr.toNat - 0x80000000) / 4096 := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hQ4 (Ne.symm hP4))
              have hGe5 : 0x80005000 ≤ addr.toNat := by
                rw [hAddrEq]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 hQ5) 0x80000000)
                  (Nat.add_le_add_left (Nat.le_add_right _ _) 0x80000000)
              exact loadWordListByte_none_of_ge _ _ _ hGeB
                (s3_ge_div4_of_le addr.toNat DOMB_CODE_BASE.toNat _ (Nat.le_trans hEndB hGe5))
          rw [hM, hA, hB]
          have hPgZero : (s3Pages0 tA tB).get ((addr.toNat - 0x80000000) / 4096) ((addr.toNat - 0x80000000) % 4096) = 0#8 := by
            unfold Stage3Pages.get s3RestPage s3Pages0 zeroPage
            simp only [beq_false_of_ne hP0, beq_false_of_ne hP2, beq_false_of_ne hP4, Bool.false_eq_true, ↓reduceIte, ite_self]
          exact hPgZero.symm
  · have hInB : ((0x80000000#64).ule addr && addr.ult 0x80010000#64) = false := by
      cases hC : ((0x80000000#64).ule addr && addr.ult 0x80010000#64)
      · rfl
      · exact False.elim (hIn ((s3_inPageRange_iff addr).mp hC))
    simp only [hInB, Bool.false_eq_true, ↓reduceIte]
    by_cases hLtM : addr.toNat < 0x80000000
    · have hLtA : addr.toNat < DOMA_CODE_BASE.toNat := Nat.lt_trans hLtM (by decide)
      have hLtB : addr.toNat < DOMB_CODE_BASE.toNat := Nat.lt_trans hLtM (by decide)
      rw [loadWordListByte_none_of_lt _ _ _ (hM0 ▸ hLtM),
          loadWordListByte_none_of_lt _ _ _ hLtA,
          loadWordListByte_none_of_lt _ _ _ hLtB]
      rfl
    · have hGeM : 0x80000000 ≤ addr.toNat := Nat.le_of_not_lt hLtM
      have hGeHi : 0x80010000 ≤ addr.toNat := Nat.le_of_not_lt (fun hLt => hIn ⟨hGeM, hLt⟩)
      have hM := loadWordListByte_none_of_ge MROM_BASE addr bootStage3SuperoptRom (hM0 ▸ hGeM)
        (s3_ge_div4_of_le addr.toNat MROM_BASE.toNat _ (by rw [hM0, hLenM]; exact Nat.le_trans (by decide) hGeHi))
      have hA := loadWordListByte_none_of_ge DOMA_CODE_BASE addr pA (Nat.le_trans (by decide) hGeHi)
        (s3_ge_div4_of_le addr.toNat DOMA_CODE_BASE.toNat _ (Nat.le_trans hEndA (Nat.le_trans (by decide) hGeHi)))
      have hB := loadWordListByte_none_of_ge DOMB_CODE_BASE addr pB (Nat.le_trans (by decide) hGeHi)
        (s3_ge_div4_of_le addr.toNat DOMB_CODE_BASE.toNat _ (Nat.le_trans hEndB (Nat.le_trans (by decide) hGeHi)))
      rw [hM, hA, hB]; rfl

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
    · exact s3_bv5_funext_aux f g n h.2 k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) heq)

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

/-- Memory at reset for any contents of the two code pages and of Domain B's level-0 page-table page. -/
private def s3PagesReset (p2 p4 pD : Nat → BitVec 8) : Stage3Pages :=
  { p0 := fastRomPage s3RomTree
    p1 := zeroPage
    p2 := p2
    p3 := zeroPage
    p4 := p4
    p5 := zeroPage
    p8 := zeroPage
    p9 := zeroPage
    pA := zeroPage
    pB := zeroPage
    pC := zeroPage
    pD := pD }

/-- Memory after the boot code (cycle 81), for any payload pages `p2`, `p4` and any former contents
    `pD` of Domain B's level-0 page-table page. -/
private def s3PagesBoot (p2 p4 pD : Nat → BitVec 8) : Stage3Pages :=
  { p0 := fastRomPage s3RomTree
    p1 := pageWriteU64
            (pageWriteU64
              (pageWriteByte zeroPage 0x000 0xA5#8)
              0x020 STAGE3_WC_K1)
            0x028 STAGE3_WC_K2
    p2 := p2
    p3 := zeroPage
    p4 := p4
    p5 := zeroPage
    p8 := pageWriteU64 zeroPage 0x000 PTE_DOMA_L2
    p9 := pageWriteU64 zeroPage 0x000 PTE_DOMA_L1
    pA := pageWriteU64 (pageWriteU64 zeroPage 0x010 PTE_DOMA_CODE) 0x018 PTE_DOMA_DATA
    pB := pageWriteU64 zeroPage 0x000 PTE_DOMB_L2
    pC := pageWriteU64 zeroPage 0x000 PTE_DOMB_L1
    pD := pageWriteU64
            (pageWriteU64
              (pageWriteU64
                (pageWriteU64 pD 0x020 PTE_DOMB_CODE)
                0x028 PTE_DOMB_DATA)
              0x008 PTE_DOMB_ADV_VAULT)
            0x018 0#64 }

private def s3Pages3 : Stage3Pages :=
  s3PagesBoot (fastRomPage s3DomATree) (fastRomPage s3DomBTree) zeroPage

private def s3Pages4 : Stage3Pages :=
  { s3Pages3 with
    p3 := pageWriteU64 zeroPage 0x000 STAGE3_IPC_MSG }

private def s3Pages5 : Stage3Pages :=
  { s3Pages4 with
    p1 := pageWriteU64 (pageWriteU64 s3Pages4.p1 0x040 STAGE3_IPC_MSG) 0x048 STAGE3_IPC_TAG }

private def s3Pages6 : Stage3Pages :=
  { s3Pages5 with
    p5 := pageWriteU64 zeroPage 0x000 1#64 }

/-! #### Sound M-Mode Fast Stepper for Low-Latency 1T `kernel.wasm` Verification -/

private structure RPair (α : Type) where
  lo : α
  hi : α
  deriving DecidableEq

private def RPair.get (b : Bool) (p : RPair α) : α :=
  if b then p.hi else p.lo

private def RPair.set (b : Bool) (p : RPair α) (v : α) : RPair α :=
  if b then { p with hi := v } else { p with lo := v }

private theorem RPair.get_set_eq (b : Bool) (p : RPair α) (v : α) :
    (p.set b v).get b = v := by
  cases b <;> rfl

private theorem RPair.get_set_ne (b1 b2 : Bool) (p : RPair α) (v : α) (h : b1 ≠ b2) :
    (p.set b1 v).get b2 = p.get b2 := by
  cases b1 <;> cases b2 <;> simp_all [RPair.get, RPair.set]

private abbrev RegFile32 := RPair (RPair (RPair (RPair (RPair (BitVec 64)))))

private def zeroRegFile : RegFile32 :=
  let z1 : RPair (BitVec 64) := ⟨0#64, 0#64⟩
  let z2 := RPair.mk z1 z1
  let z3 := RPair.mk z2 z2
  let z4 := RPair.mk z3 z3
  ⟨z4, z4⟩

private def RegFile32.getRaw (rf : RegFile32) (r : BitVec 5) : BitVec 64 :=
  RPair.get (r.getLsbD 0) (RPair.get (r.getLsbD 1) (RPair.get (r.getLsbD 2)
    (RPair.get (r.getLsbD 3) (RPair.get (r.getLsbD 4) rf))))

private def RegFile32.get (rf : RegFile32) (r : BitVec 5) : BitVec 64 :=
  if r == 0#5 then 0#64 else rf.getRaw r

private def RegFile32.setRaw (rf : RegFile32) (r : BitVec 5) (v : BitVec 64) : RegFile32 :=
  let b4 := r.getLsbD 4
  let b3 := r.getLsbD 3
  let b2 := r.getLsbD 2
  let b1 := r.getLsbD 1
  let b0 := r.getLsbD 0
  let p3 := RPair.get b4 rf
  let p2 := RPair.get b3 p3
  let p1 := RPair.get b2 p2
  let p0 := RPair.get b1 p1
  RPair.set b4 rf (RPair.set b3 p3 (RPair.set b2 p2 (RPair.set b1 p1 (RPair.set b0 p0 v))))

private def RegFile32.set (rf : RegFile32) (r : BitVec 5) (v : BitVec 64) : RegFile32 :=
  if r == 0#5 then rf else rf.setRaw r v

private theorem RegFile32.getRaw_setRaw_self (rf : RegFile32) (r : BitVec 5) (v : BitVec 64) :
    (rf.setRaw r v).getRaw r = v := by
  unfold RegFile32.getRaw RegFile32.setRaw
  simp only [RPair.get_set_eq]

/-- A register number is determined by its five bits. -/
private theorem bv5_ext (a b : BitVec 5) (h0 : a.getLsbD 0 = b.getLsbD 0) (h1 : a.getLsbD 1 = b.getLsbD 1)
    (h2 : a.getLsbD 2 = b.getLsbD 2) (h3 : a.getLsbD 3 = b.getLsbD 3) (h4 : a.getLsbD 4 = b.getLsbD 4) : a = b := by
  have key : ∀ x : Fin 32, x.val = (BitVec.ofFin (w := 5) x |>.getLsbD 0).toNat + 2 * ((BitVec.ofFin (w := 5) x |>.getLsbD 1).toNat +
      2 * ((BitVec.ofFin (w := 5) x |>.getLsbD 2).toNat + 2 * ((BitVec.ofFin (w := 5) x |>.getLsbD 3).toNat +
        2 * (BitVec.ofFin (w := 5) x |>.getLsbD 4).toNat))) := by decide
  apply BitVec.eq_of_toNat_eq
  refine (key a.toFin).trans (Eq.trans ?_ (key b.toFin).symm)
  show (a.getLsbD 0).toNat + 2 * ((a.getLsbD 1).toNat + 2 * ((a.getLsbD 2).toNat + 2 * ((a.getLsbD 3).toNat + 2 * (a.getLsbD 4).toNat))) = _
  rw [h0, h1, h2, h3, h4]

private theorem RegFile32.getRaw_setRaw_ne (rf : RegFile32) (r1 r2 : BitVec 5) (v : BitVec 64)
    (hne : r2 ≠ r1) : (rf.setRaw r1 v).getRaw r2 = rf.getRaw r2 := by
  unfold RegFile32.getRaw RegFile32.setRaw
  by_cases h4 : r1.getLsbD 4 = r2.getLsbD 4
  · rw [h4, RPair.get_set_eq]
    by_cases h3 : r1.getLsbD 3 = r2.getLsbD 3
    · rw [h3, RPair.get_set_eq]
      by_cases h2 : r1.getLsbD 2 = r2.getLsbD 2
      · rw [h2, RPair.get_set_eq]
        by_cases h1 : r1.getLsbD 1 = r2.getLsbD 1
        · rw [h1, RPair.get_set_eq]
          have h0 : r1.getLsbD 0 ≠ r2.getLsbD 0 := fun h0 => hne (bv5_ext r1 r2 h0 h1 h2 h3 h4).symm
          rw [RPair.get_set_ne _ _ _ _ h0]
        · rw [RPair.get_set_ne _ _ _ _ h1]
      · rw [RPair.get_set_ne _ _ _ _ h2]
    · rw [RPair.get_set_ne _ _ _ _ h3]
  · rw [RPair.get_set_ne _ _ _ _ h4]

private def readPageU64 (p : Nat → BitVec 8) (off : Nat) : BitVec 64 :=
  p (off + 7) ++ p (off + 6) ++ p (off + 5) ++ p (off + 4) ++
  p (off + 3) ++ p (off + 2) ++ p (off + 1) ++ p off

private structure S3FastState where
  pmpaddr7 : BitVec 64
  mtval    : BitVec 64
  mcause   : BitVec 64
  mmuWalks : Nat
  mcycle   : Nat
  uartTx   : List (BitVec 8)
  halted   : Bool
  pmpcfg0  : BitVec 64
  pmpaddr0 : BitVec 64
  pmpaddr1 : BitVec 64
  pmpaddr2 : BitVec 64
  pmpaddr3 : BitVec 64
  pmpaddr4 : BitVec 64
  pmpaddr5 : BitVec 64
  pmpaddr6 : BitVec 64
  mepc     : BitVec 64
  mtvec    : BitVec 64
  satp     : BitVec 64
  pages    : Stage3Pages
  mstatus  : BitVec 64
  pcIdx    : Nat
  regs     : RegFile32

private def S3FastState.toStage3State (f : S3FastState) : Stage3State :=
  { pc       := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)
  , regs     := f.regs.get
  , mem      := mkPageMem f.pages
  , pmpcfg0  := f.pmpcfg0
  , pmpaddr0 := f.pmpaddr0
  , pmpaddr1 := f.pmpaddr1
  , pmpaddr2 := f.pmpaddr2
  , pmpaddr3 := f.pmpaddr3
  , pmpaddr4 := f.pmpaddr4
  , pmpaddr5 := f.pmpaddr5
  , pmpaddr6 := f.pmpaddr6
  , pmpaddr7 := f.pmpaddr7
  , mstatus  := f.mstatus
  , mtvec    := f.mtvec
  , mepc     := f.mepc
  , mcause   := f.mcause
  , mtval    := f.mtval
  , satp     := f.satp
  , mcycle   := f.mcycle
  , mmuWalks := f.mmuWalks
  , privMode := PRIV_M
  , uartTx   := f.uartTx
  , halted   := f.halted
  , trapped  := false }

private def S3FastPmpOk (st : Stage3State) : Prop :=
  st.pmpcfg0 = 0#64 ∨ stage3PmpActive st

private def S3FastInv (f : S3FastState) : Prop :=
  f.pages.p0 = fastRomPage s3RomTree ∧ S3FastPmpOk f.toStage3State

/-- `decodeStage3` with a shorter path for the five instruction forms that make up two thirds of the ROM.
    It compares the opcode and `funct3` as numbers, which costs the kernel a fifth of what the chain of
    bit-vector comparisons in `decodeStage3` costs. All other words go to `decodeStage3`. -/
private def s3Decode (w : BitVec 32) : Stage3Instr :=
  let n  := w.toNat
  let op := n % 128
  let f3 := n / 4096 % 8
  bif op.beq 0x13 && f3.beq 0 then
    .base (.addi (w.extractLsb' 7 5) (w.extractLsb' 15 5) (w.extractLsb' 20 12))
  else bif op.beq 0x37 then
    .base (.lui (w.extractLsb' 7 5) (w.extractLsb' 12 20))
  else bif op.beq 0x73 && f3.beq 1 then
    .base (.csrrw (w.extractLsb' 7 5) (w.extractLsb' 15 5) (w.extractLsb' 20 12))
  else bif op.beq 0x23 && f3.beq 0 then
    .base (.sb (w.extractLsb' 15 5) (w.extractLsb' 20 5) (w.extractLsb' 25 7 ++ w.extractLsb' 7 5))
  else bif op.beq 0x23 && f3.beq 3 then
    .base (.sd (w.extractLsb' 15 5) (w.extractLsb' 20 5) (w.extractLsb' 25 7 ++ w.extractLsb' 7 5))
  else decodeStage3 w

private theorem s3Dec_op {w : BitVec 32} {k : Nat} (h : (w.toNat % 128).beq k = true) :
    w.extractLsb' 0 7 = BitVec.ofNat 7 k := by
  rw [← Nat.eq_of_beq_eq_true h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mod_mod]

private theorem s3Dec_f3 {w : BitVec 32} {k : Nat} (h : (w.toNat / 4096 % 8).beq k = true) :
    w.extractLsb' 12 3 = BitVec.ofNat 3 k := by
  rw [← Nat.eq_of_beq_eq_true h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_mod, Nat.shiftRight_eq_div_pow]

private theorem s3Dec_ne {w : BitVec 32} {i j : Nat} (c : BitVec 32) {k : BitVec j} (h : w.extractLsb' i j = k)
    (hc : (c.extractLsb' i j).toNat.beq k.toNat = false) : (w == c) = false := by
  apply beq_false_of_ne
  intro he
  rw [← h, he, Nat.beq_refl] at hc
  cases hc

/-- `decode` as a function of the parts that the proof below knows. A step of that proof then rewrites
    five arguments and not a copy of the whole decoder. -/
private def s3DecodeBaseBy (w : BitVec 32) (isWfi isMret isEcall : Bool) (opcode : BitVec 7) (funct3 : BitVec 3) : Instr :=
  let rd     := w.extractLsb' 7 5
  let rs1    := w.extractLsb' 15 5
  let rs2    := w.extractLsb' 20 5
  let funct7 := w.extractLsb' 25 7
  if isWfi then
    .wfi
  else if isMret then
    .mret
  else if isEcall then
    .ecall
  else if opcode == 0b0110111#7 then
    .lui rd (w.extractLsb' 12 20)
  else if opcode == 0b0010111#7 then
    .auipc rd (w.extractLsb' 12 20)
  else if opcode == 0b1101111#7 then
    let b20    := w.extractLsb' 31 1
    let b10_1  := w.extractLsb' 21 10
    let b11    := w.extractLsb' 20 1
    let b19_12 := w.extractLsb' 12 8
    let off : BitVec 21 := b20 ++ b19_12 ++ b11 ++ b10_1 ++ 0#1
    .jal rd off
  else if opcode == 0b1100111#7 && funct3 == 0b000#3 then
    .jalr rd rs1 (w.extractLsb' 20 12)
  else if opcode == 0b1100011#7 then
    let b12   := w.extractLsb' 31 1
    let b11   := w.extractLsb' 7 1
    let b10_5 := w.extractLsb' 25 6
    let b4_1  := w.extractLsb' 8 4
    let off : BitVec 13 := b12 ++ b11 ++ b10_5 ++ b4_1 ++ 0#1
    if funct3 == 0b000#3 then .beq rs1 rs2 off
    else if funct3 == 0b001#3 then .bne rs1 rs2 off
    else if funct3 == 0b100#3 then .blt rs1 rs2 off
    else if funct3 == 0b101#3 then .bge rs1 rs2 off
    else if funct3 == 0b110#3 then .bltu rs1 rs2 off
    else if funct3 == 0b111#3 then .bgeu rs1 rs2 off
    else .illegal w
  else if opcode == 0b0000011#7 then
    let imm12 := w.extractLsb' 20 12
    if funct3 == 0b000#3 then .lb rd rs1 imm12
    else if funct3 == 0b001#3 then .lh rd rs1 imm12
    else if funct3 == 0b010#3 then .lw rd rs1 imm12
    else if funct3 == 0b011#3 then .ld rd rs1 imm12
    else if funct3 == 0b100#3 then .lbu rd rs1 imm12
    else if funct3 == 0b101#3 then .lhu rd rs1 imm12
    else if funct3 == 0b110#3 then .lwu rd rs1 imm12
    else .illegal w
  else if opcode == 0b0100011#7 then
    let imm12 : BitVec 12 := w.extractLsb' 25 7 ++ w.extractLsb' 7 5
    if funct3 == 0b000#3 then .sb rs1 rs2 imm12
    else if funct3 == 0b001#3 then .sh rs1 rs2 imm12
    else if funct3 == 0b010#3 then .sw rs1 rs2 imm12
    else if funct3 == 0b011#3 then .sd rs1 rs2 imm12
    else .illegal w
  else if opcode == 0b0010011#7 then
    let imm12 := w.extractLsb' 20 12
    let shHi  := w.extractLsb' 26 6
    let shamt := w.extractLsb' 20 6
    if funct3 == 0b000#3 then .addi rd rs1 imm12
    else if funct3 == 0b010#3 then .slti rd rs1 imm12
    else if funct3 == 0b011#3 then .sltiu rd rs1 imm12
    else if funct3 == 0b100#3 then .xori rd rs1 imm12
    else if funct3 == 0b110#3 then .ori rd rs1 imm12
    else if funct3 == 0b111#3 then .andi rd rs1 imm12
    else if funct3 == 0b001#3 && shHi == 0#6 then .slli rd rs1 shamt
    else if funct3 == 0b101#3 && shHi == 0#6 then .srli rd rs1 shamt
    else if funct3 == 0b101#3 && shHi == 0b010000#6 then .srai rd rs1 shamt
    else .illegal w
  else if opcode == 0b0110011#7 then
    if funct7 == 0b0000000#7 then
      if funct3 == 0b000#3 then .add rd rs1 rs2
      else if funct3 == 0b001#3 then .sll rd rs1 rs2
      else if funct3 == 0b010#3 then .slt rd rs1 rs2
      else if funct3 == 0b011#3 then .sltu rd rs1 rs2
      else if funct3 == 0b100#3 then .xor rd rs1 rs2
      else if funct3 == 0b101#3 then .srl rd rs1 rs2
      else if funct3 == 0b110#3 then .or rd rs1 rs2
      else if funct3 == 0b111#3 then .and rd rs1 rs2
      else .illegal w
    else if funct7 == 0b0100000#7 then
      if funct3 == 0b000#3 then .sub rd rs1 rs2
      else if funct3 == 0b101#3 then .sra rd rs1 rs2
      else .illegal w
    else .illegal w
  else if opcode == 0b1110011#7 then
    let csr := w.extractLsb' 20 12
    if funct3 == 0b001#3 then .csrrw rd rs1 csr
    else if funct3 == 0b010#3 then .csrrs rd rs1 csr
    else if funct3 == 0b011#3 then .csrrc rd rs1 csr
    else if funct3 == 0b101#3 then .csrrwi rd rs1 csr
    else if funct3 == 0b110#3 then .csrrsi rd rs1 csr
    else if funct3 == 0b111#3 then .csrrci rd rs1 csr
    else if w == encEbreak then .ebreak
    else .illegal w
  else
    .illegal w

private def s3DecodeBy (w : BitVec 32) (isWfi isMret isEcall : Bool) (opcode : BitVec 7) (funct3 : BitVec 3) : Stage3Instr :=
  let rd     := w.extractLsb' 7 5
  let rs1    := w.extractLsb' 15 5
  let rs2    := w.extractLsb' 20 5
  let funct7 := w.extractLsb' 25 7
  if opcode == 0b0001111#7 then
    -- `fence` and `fence.i`; the other values of `funct3` are reserved or belong to absent extensions
    if funct3 == 0b000#3 || funct3 == 0b001#3 then .fence else .base (.illegal w)
  else if opcode == 0b1110011#7 && funct3 == 0#3 && funct7 == 0b0001001#7 && rd == 0#5 then
    .sfenceVma rs1 rs2
  else if opcode == 0b0110011#7 && funct7 == 0b0000001#7 then
    if funct3 == 0b000#3 then .mul rd rs1 rs2
    else if funct3 == 0b011#3 then .mulhu rd rs1 rs2
    else if funct3 == 0b101#3 then .divu rd rs1 rs2
    else if funct3 == 0b111#3 then .remu rd rs1 rs2
    else .base (.illegal w)
  else if opcode == 0b0011011#7 then
    let imm12 := w.extractLsb' 20 12
    let shamt := w.extractLsb' 20 5
    if funct3 == 0b000#3 then .addiw rd rs1 imm12
    else if funct3 == 0b001#3 && funct7 == 0b0000000#7 then .slliw rd rs1 shamt
    else if funct3 == 0b101#3 && funct7 == 0b0000000#7 then .srliw rd rs1 shamt
    else if funct3 == 0b101#3 && funct7 == 0b0100000#7 then .sraiw rd rs1 shamt
    else .base (.illegal w)
  else if opcode == 0b0111011#7 then
    if funct7 == 0b0000000#7 then
      if funct3 == 0b000#3 then .addw rd rs1 rs2
      else if funct3 == 0b001#3 then .sllw rd rs1 rs2
      else if funct3 == 0b101#3 then .srlw rd rs1 rs2
      else .base (.illegal w)
    else if funct7 == 0b0100000#7 then
      if funct3 == 0b000#3 then .subw rd rs1 rs2
      else if funct3 == 0b101#3 then .sraw rd rs1 rs2
      else .base (.illegal w)
    else .base (.illegal w)
  else
    .base (s3DecodeBaseBy w isWfi isMret isEcall opcode funct3)

private theorem decodeStage3_eq_by (w : BitVec 32) :
    decodeStage3 w = s3DecodeBy w (w == encWfi) (w == encMret) (w == encEcall) (w.extractLsb' 0 7) (w.extractLsb' 12 3) := rfl

private theorem s3Decode_eq (w : BitVec 32) : s3Decode w = decodeStage3 w := by
  have sys : ∀ {i j : Nat} {k : BitVec j}, w.extractLsb' i j = k →
      (encWfi.extractLsb' i j).toNat.beq k.toNat = false → (encMret.extractLsb' i j).toNat.beq k.toNat = false →
      (encEcall.extractLsb' i j).toNat.beq k.toNat = false →
      (w == encWfi) = false ∧ (w == encMret) = false ∧ (w == encEcall) = false :=
    fun h h1 h2 h3 => ⟨s3Dec_ne _ h h1, s3Dec_ne _ h h2, s3Dec_ne _ h h3⟩
  unfold s3Decode; dsimp only
  cases h1 : (w.toNat % 128).beq 0x13 && (w.toNat / 4096 % 8).beq 0 with
  | true =>
    have h := Bool.and_eq_true_iff.mp h1
    have ho := s3Dec_op h.1
    have hf := s3Dec_f3 h.2
    obtain ⟨a, b, c⟩ := sys ho rfl rfl rfl
    rw [decodeStage3_eq_by, a, b, c, ho, hf]; rfl
  | false =>
  cases h2 : (w.toNat % 128).beq 0x37 with
  | true =>
    have ho := s3Dec_op h2
    obtain ⟨a, b, c⟩ := sys ho rfl rfl rfl
    rw [decodeStage3_eq_by, a, b, c, ho]; rfl
  | false =>
  cases h3 : (w.toNat % 128).beq 0x73 && (w.toNat / 4096 % 8).beq 1 with
  | true =>
    have h := Bool.and_eq_true_iff.mp h3
    have ho := s3Dec_op h.1
    have hf := s3Dec_f3 h.2
    obtain ⟨a, b, c⟩ := sys hf rfl rfl rfl
    rw [decodeStage3_eq_by, a, b, c, ho, hf]; rfl
  | false =>
  cases h4 : (w.toNat % 128).beq 0x23 && (w.toNat / 4096 % 8).beq 0 with
  | true =>
    have h := Bool.and_eq_true_iff.mp h4
    have ho := s3Dec_op h.1
    have hf := s3Dec_f3 h.2
    obtain ⟨a, b, c⟩ := sys ho rfl rfl rfl
    rw [decodeStage3_eq_by, a, b, c, ho, hf]; rfl
  | false =>
  cases h5 : (w.toNat % 128).beq 0x23 && (w.toNat / 4096 % 8).beq 3 with
  | true =>
    have h := Bool.and_eq_true_iff.mp h5
    have ho := s3Dec_op h.1
    have hf := s3Dec_f3 h.2
    obtain ⟨a, b, c⟩ := sys ho rfl rfl rfl
    rw [decodeStage3_eq_by, a, b, c, ho, hf]; rfl
  | false => rfl

private def s3EvalAlu (pc64 : BitVec 64) (regs : RegFile32) : Stage3Instr → Option (BitVec 5 × BitVec 64)
  | .mul rd rs1 rs2            => some (rd, regs.get rs1 * regs.get rs2)
  | .mulhu rd rs1 rs2          => some (rd, BitVec.ofNat 64 (((regs.get rs1).toNat * (regs.get rs2).toNat) >>> 64))
  | .base (.lui rd imm20)      => some (rd, (imm20 ++ 0#12).signExtend 64)
  | .base (.auipc rd imm20)    => some (rd, pc64 + (imm20 ++ 0#12).signExtend 64)
  | .base (.addi rd rs1 imm12) => some (rd, regs.get rs1 + imm12.signExtend 64)
  | .base (.ori rd rs1 imm12)  => some (rd, regs.get rs1 ||| imm12.signExtend 64)
  | .base (.andi rd rs1 imm12) => some (rd, regs.get rs1 &&& imm12.signExtend 64)
  | .base (.slli rd rs1 shamt) => some (rd, regs.get rs1 <<< shamt.toNat)
  | .base (.srli rd rs1 shamt) => some (rd, regs.get rs1 >>> shamt.toNat)
  | .base (.add rd rs1 rs2)    => some (rd, regs.get rs1 + regs.get rs2)
  | .base (.sub rd rs1 rs2)    => some (rd, regs.get rs1 - regs.get rs2)
  | .base (.xor rd rs1 rs2)    => some (rd, regs.get rs1 ^^^ regs.get rs2)
  | .base (.or rd rs1 rs2)     => some (rd, regs.get rs1 ||| regs.get rs2)
  | .base (.and rd rs1 rs2)    => some (rd, regs.get rs1 &&& regs.get rs2)
  | _                          => none

private inductive S3CsrrwDst
  | mepc | mtvec | satp | pmp0 | pmp1 | pmp2 | pmp3 | pmp4 | pmp5 | pmp6 | pmpcfg0

private def S3CsrrwDst.toBv : S3CsrrwDst → BitVec 12
  | .mepc => CSR_MEPC | .mtvec => CSR_MTVEC | .satp => CSR_SATP
  | .pmp0 => CSR_PMPADDR0 | .pmp1 => CSR_PMPADDR1 | .pmp2 => CSR_PMPADDR2
  | .pmp3 => CSR_PMPADDR3 | .pmp4 => CSR_PMPADDR4 | .pmp5 => CSR_PMPADDR5
  | .pmp6 => CSR_PMPADDR6 | .pmpcfg0 => CSR_PMPCFG0

private def s3ClassifyCsrrw (csr : BitVec 12) : Option S3CsrrwDst :=
  if csr == CSR_MEPC then some .mepc
  else if csr == CSR_MTVEC then some .mtvec
  else if csr == CSR_SATP then some .satp
  else if csr == CSR_PMPADDR0 then some .pmp0
  else if csr == CSR_PMPADDR1 then some .pmp1
  else if csr == CSR_PMPADDR2 then some .pmp2
  else if csr == CSR_PMPADDR3 then some .pmp3
  else if csr == CSR_PMPADDR4 then some .pmp4
  else if csr == CSR_PMPADDR5 then some .pmp5
  else if csr == CSR_PMPADDR6 then some .pmp6
  else if csr == CSR_PMPCFG0 then some .pmpcfg0
  else none

private theorem s3ClassifyCsrrw_eq (csr : BitVec 12) (d : S3CsrrwDst)
    (h : s3ClassifyCsrrw csr = some d) : csr = d.toBv := by
  have step : ∀ {k : BitVec 12} {o : S3CsrrwDst} {r : Option S3CsrrwDst},
      (if csr == k then some o else r) = some d → k = o.toBv → (r = some d → csr = d.toBv) → csr = d.toBv := by
    intro k o r h hk hr
    cases hc : csr == k with
    | true => rw [hc] at h; exact (beq_iff_eq.mp hc).trans (hk.trans (congrArg S3CsrrwDst.toBv (Option.some.inj h)))
    | false => rw [hc] at h; exact hr h
  exact step h rfl fun h => step h rfl fun h => step h rfl fun h => step h rfl fun h => step h rfl fun h => step h rfl
    fun h => step h rfl fun h => step h rfl fun h => step h rfl fun h => step h rfl fun h => step h rfl fun h => nomatch h

private def s3StepCsrrw (f : S3FastState) (rd rs1 : BitVec 5) (csr : BitVec 12) : Option S3FastState :=
  if rd == 0#5 then
    let v := f.regs.get rs1
    let m := v &&& 0x003FFFFFFFFFFFFF#64
    match s3ClassifyCsrrw csr with
    | none => none
    | some .mepc  => some { f with pcIdx := f.pcIdx + 1, mepc := legalEpc v, mcycle := f.mcycle + 1 }
    | some .mtvec => some { f with pcIdx := f.pcIdx + 1, mtvec := legalTvec f.mtvec v, mcycle := f.mcycle + 1 }
    | some .satp  => some { f with pcIdx := f.pcIdx + 1, satp := legalSatp f.satp v, mcycle := f.mcycle + 1 }
    | some .pmp0  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr0 := m, mcycle := f.mcycle + 1 } else none
    | some .pmp1  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr1 := m, mcycle := f.mcycle + 1 } else none
    | some .pmp2  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr2 := m, mcycle := f.mcycle + 1 } else none
    | some .pmp3  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr3 := m, mcycle := f.mcycle + 1 } else none
    | some .pmp4  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr4 := m, mcycle := f.mcycle + 1 } else none
    | some .pmp5  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr5 := m, mcycle := f.mcycle + 1 } else none
    | some .pmp6  => if f.pmpcfg0 == 0#64 then some { f with pcIdx := f.pcIdx + 1, pmpaddr6 := m, mcycle := f.mcycle + 1 } else none
    | some .pmpcfg0 =>
      if f.pmpcfg0 == 0#64 && v == STAGE3_PMPCFG0 &&
         f.pmpaddr0 == STAGE3_PMPADDR0 && f.pmpaddr1 == STAGE3_PMPADDR1 &&
         f.pmpaddr2 == STAGE3_PMPADDR2 && f.pmpaddr3 == STAGE3_PMPADDR3 &&
         f.pmpaddr4 == STAGE3_PMPADDR4 && f.pmpaddr5 == STAGE3_PMPADDR5 &&
         f.pmpaddr6 == STAGE3_PMPADDR6 && f.pmpaddr7 == STAGE3_PMPADDR7 then
        some { f with pcIdx := f.pcIdx + 1, pmpcfg0 := STAGE3_PMPCFG0, mcycle := f.mcycle + 1 }
      else none
  else none

private def s3StepLd (f : S3FastState) (rd rs1 : BitVec 5) (imm : BitVec 12) : Option S3FastState :=
  let pa := f.regs.get rs1 + imm.signExtend 64
  if 0x80001000 ≤ pa.toNat && pa.toNat + 8 ≤ 0x80002000 then
    let v := readPageU64 f.pages.p1 (pa.toNat - 0x80001000)
    some { f with pcIdx := f.pcIdx + 1, regs := f.regs.set rd v, mcycle := f.mcycle + 1 }
  else none

private def s3StepSd (f : S3FastState) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : Option S3FastState :=
  let pa := f.regs.get rs1 + imm.signExtend 64
  let v := f.regs.get rs2
  let pg := (pa.toNat - 0x80000000) / 4096
  let off := (pa.toNat - 0x80000000) % 4096
  if 0x80000000 ≤ pa.toNat && pa.toNat + 8 ≤ 0x80010000 &&
     off + 8 ≤ 4096 && pg != 0 && isValidS3Page pg &&
     (f.pmpcfg0 == 0#64 || pg == 1) then
    some { f with pcIdx := f.pcIdx + 1,
                  pages := f.pages.set pg (pageWriteU64 (f.pages.get pg) off v),
                  mcycle := f.mcycle + 1 }
  else none

private def s3StepSb (f : S3FastState) (rs1 rs2 : BitVec 5) (imm : BitVec 12) : Option S3FastState :=
  let pa := f.regs.get rs1 + imm.signExtend 64
  let b := (f.regs.get rs2).extractLsb' 0 8
  match pa == UART0_BASE with
  | true =>
    some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, uartTx := f.uartTx ++ [b] }
  | false =>
    if 0x80001000 ≤ pa.toNat && pa.toNat < 0x80002000 then
      let off := pa.toNat - 0x80001000
      some { f with pcIdx := f.pcIdx + 1,
                    pages := f.pages.set 1 (pageWriteByte f.pages.p1 off b),
                    mcycle := f.mcycle + 1 }
    else none

private inductive S3MOp
  | sfenceVma (rs1 rs2 : BitVec 5)
  | bne (rs1 rs2 : BitVec 5) (off : BitVec 13)
  | bltu (rs1 rs2 : BitVec 5) (off : BitVec 13)
  | jal (rd : BitVec 5) (off : BitVec 21)
  | jalr (rd rs1 : BitVec 5) (imm : BitVec 12)
  | ld (rd rs1 : BitVec 5) (imm : BitVec 12)
  | sd (rs1 rs2 : BitVec 5) (imm : BitVec 12)
  | sb (rs1 rs2 : BitVec 5) (imm : BitVec 12)
  | csrrw (rd rs1 : BitVec 5) (csr : BitVec 12)
  | csrrs (rd rs1 : BitVec 5) (csr : BitVec 12)
  | csrrc (rd rs1 : BitVec 5) (csr : BitVec 12)
  | wfi

private def S3MOp.toInstr : S3MOp → Stage3Instr
  | .sfenceVma a b => .sfenceVma a b
  | .bne a b c     => .base (.bne a b c)
  | .bltu a b c    => .base (.bltu a b c)
  | .jal a b       => .base (.jal a b)
  | .jalr a b c    => .base (.jalr a b c)
  | .ld a b c      => .base (.ld a b c)
  | .sd a b c      => .base (.sd a b c)
  | .sb a b c      => .base (.sb a b c)
  | .csrrw a b c   => .base (.csrrw a b c)
  | .csrrs a b c   => .base (.csrrs a b c)
  | .csrrc a b c   => .base (.csrrc a b c)
  | .wfi           => .base .wfi

private def s3ClassifyMOp : Stage3Instr → Option S3MOp
  | .sfenceVma a b      => some (.sfenceVma a b)
  | .base (.bne a b c)  => some (.bne a b c)
  | .base (.bltu a b c) => some (.bltu a b c)
  | .base (.jal a b)    => some (.jal a b)
  | .base (.jalr a b c) => some (.jalr a b c)
  | .base (.ld a b c)   => some (.ld a b c)
  | .base (.sd a b c)   => some (.sd a b c)
  | .base (.sb a b c)   => some (.sb a b c)
  | .base (.csrrw a b c) => some (.csrrw a b c)
  | .base (.csrrs a b c) => some (.csrrs a b c)
  | .base (.csrrc a b c) => some (.csrrc a b c)
  | .base .wfi          => some .wfi
  | _                   => none

private theorem s3ClassifyMOp_eq (ins : Stage3Instr) (op : S3MOp)
    (h : s3ClassifyMOp ins = some op) : ins = op.toInstr := by
  have key : ∀ ins : Stage3Instr, match s3ClassifyMOp ins with | none => True | some op => ins = op.toInstr := by
    intro ins
    cases ins with
    | base b => cases b <;> first | exact trivial | exact rfl
    | _ => first | exact trivial | exact rfl
  have k := key ins
  rw [h] at k; exact k

private def s3FastStepActive (f : S3FastState) : Option S3FastState :=
  match s3RomTree.get f.pcIdx with
  | none => none
  | some w =>
    let pc64 := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)
    let ins := s3Decode w
    match s3EvalAlu pc64 f.regs ins with
    | some (rd, v) =>
      some { f with pcIdx := f.pcIdx + 1, regs := f.regs.set rd v, mcycle := f.mcycle + 1 }
    | none =>
      match s3ClassifyMOp ins with
      | none => none
      | some (.sfenceVma _ _) =>
        some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1 }
      | some (.bne rs1 rs2 off) =>
        match f.regs.get rs1 != f.regs.get rs2 with
        | true =>
          let tgt := pc64 + off.signExtend 64
          if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
            some { f with pcIdx := (tgt.toNat - 0x80000000) / 4, mcycle := f.mcycle + 1 }
          else none
        | false =>
          some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1 }
      | some (.bltu rs1 rs2 off) =>
        match BitVec.ult (f.regs.get rs1) (f.regs.get rs2) with
        | true =>
          let tgt := pc64 + off.signExtend 64
          if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
            some { f with pcIdx := (tgt.toNat - 0x80000000) / 4, mcycle := f.mcycle + 1 }
          else none
        | false =>
          some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1 }
      | some (.jal rd off) =>
        let tgt := pc64 + off.signExtend 64
        if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
          some { f with pcIdx := (tgt.toNat - 0x80000000) / 4,
                        regs := f.regs.set rd (pc64 + 4#64),
                        mcycle := f.mcycle + 1 }
        else none
      | some (.jalr rd rs1 imm) =>
        let tgt := (f.regs.get rs1 + imm.signExtend 64) &&& ~~~1#64
        if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
          some { f with pcIdx := (tgt.toNat - 0x80000000) / 4,
                        regs := f.regs.set rd (pc64 + 4#64),
                        mcycle := f.mcycle + 1 }
        else none
      | some (.ld rd rs1 imm) => s3StepLd f rd rs1 imm
      | some (.sd rs1 rs2 imm) => s3StepSd f rs1 rs2 imm
      | some (.sb rs1 rs2 imm) => s3StepSb f rs1 rs2 imm
      | some (.csrrw rd rs1 csr) => s3StepCsrrw f rd rs1 csr
      | some (.csrrs rd rs1 csr) =>
        if rs1 == 0#5 then
          if csr == CSR_MCAUSE then
            some { f with pcIdx := f.pcIdx + 1, regs := f.regs.set rd f.mcause, mcycle := f.mcycle + 1 }
          else if csr == CSR_MEPC then
            some { f with pcIdx := f.pcIdx + 1, regs := f.regs.set rd f.mepc, mcycle := f.mcycle + 1 }
          else if csr == CSR_SATP then
            some { f with pcIdx := f.pcIdx + 1, regs := f.regs.set rd f.satp, mcycle := f.mcycle + 1 }
          else none
        else none
      | some (.csrrc rd rs1 csr) =>
        if rd == 0#5 && rs1 != 0#5 && csr == CSR_MSTATUS then
          let mask := f.regs.get rs1
          some { f with pcIdx := f.pcIdx + 1, mstatus := legalMstatus f.mstatus (f.mstatus &&& ~~~mask), mcycle := f.mcycle + 1 }
        else none
      | some .wfi =>
        some { f with pcIdx := f.pcIdx + 1, mcycle := f.mcycle + 1, halted := true }

private def s3FastStep (f : S3FastState) : Option S3FastState :=
  match f.halted with
  | true => some f
  | false => s3FastStepActive f

private def s3FastRun : Nat → S3FastState → Option S3FastState
  | 0, f => some f
  | n + 1, f =>
    match s3FastStep f with
    | some f' => s3FastRun n f'
    | none => none

/-! #### The same evaluator on decoded instructions

`s3TRun` returns what `s3FastRun` returns (`s3TRun_eq`), for less than half the work of the kernel. It
reads the ROM as a table of decoded instructions, so that each word is decoded once and not at every
visit. And it writes a new state in one place (`S3FastState.adv`), because the kernel copies all branches
of a function when it unfolds it. -/

private inductive InstrTree where
  | empty
  | leaf (ins : Stage3Instr)
  | node (mid : Nat) (l r : InstrTree)

private def InstrTree.get : InstrTree → Nat → Option Stage3Instr
  | .empty, _ => none
  | .leaf ins, idx => if idx == 0 then some ins else none
  | .node mid l r, idx =>
    if idx.blt mid then l.get idx else r.get (idx - mid)

private def WordTree.decoded : WordTree → InstrTree
  | .empty => .empty
  | .leaf w => .leaf (s3Decode w)
  | .node mid l r => .node mid l.decoded r.decoded

private theorem WordTree.get_decoded : ∀ (t : WordTree) (idx : Nat), t.decoded.get idx = (t.get idx).map decodeStage3
  | .empty, _ => rfl
  | .leaf w, idx => by
    unfold WordTree.decoded InstrTree.get WordTree.get
    rw [s3Decode_eq]
    cases idx == 0 <;> rfl
  | .node mid l r, idx => by
    unfold WordTree.decoded InstrTree.get WordTree.get
    cases idx.blt mid
    · exact WordTree.get_decoded r (idx - mid)
    · exact WordTree.get_decoded l idx

/-- `s3RomTree`, decoded. If the ROM changes, print `s3RomTree.decoded` and put it here. -/
private def s3RomInstrs : InstrTree := (.node 107 (.node 53 (.node 26 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.auipc 5#5 0x00008#20))) (.node 1 (.leaf (.base (.lui 7#5 0x00001#20))) (.leaf (.base (.slli 6#5 7#5 0x01#6))))) (.node 1 (.leaf (.base (.csrrw 0#5 6#5 0x341#12))) (.node 1 (.leaf (.base (.lui 6#5 0x20002#20))) (.leaf (.base (.addi 6#5 6#5 0x401#12)))))) (.node 3 (.node 1 (.leaf (.base (.sd 5#5 6#5 0x000#12))) (.node 1 (.leaf (.base (.add 5#5 5#5 7#5))) (.leaf (.base (.addi 6#5 6#5 0x400#12))))) (.node 2 (.node 1 (.leaf (.base (.sd 5#5 6#5 0x000#12))) (.leaf (.base (.add 5#5 5#5 7#5)))) (.node 1 (.leaf (.base (.lui 28#5 0x20001#20))) (.leaf (.base (.addi 28#5 28#5 0x8db#12))))))) (.node 6 (.node 3 (.node 1 (.leaf (.base (.sd 5#5 28#5 0x010#12))) (.node 1 (.leaf (.base (.addi 28#5 28#5 0x3fc#12))) (.leaf (.base (.sd 5#5 28#5 0x018#12))))) (.node 1 (.leaf (.base (.add 5#5 5#5 7#5))) (.node 1 (.leaf (.base (.add 6#5 6#5 7#5))) (.leaf (.base (.addi 6#5 6#5 0x800#12)))))) (.node 3 (.node 1 (.leaf (.base (.sd 5#5 6#5 0x000#12))) (.node 1 (.leaf (.base (.add 5#5 5#5 7#5))) (.leaf (.base (.addi 6#5 6#5 0x400#12))))) (.node 2 (.node 1 (.leaf (.base (.sd 5#5 6#5 0x000#12))) (.leaf (.base (.add 5#5 5#5 7#5)))) (.node 1 (.leaf (.base (.addi 28#5 28#5 0x404#12))) (.leaf (.base (.sd 5#5 28#5 0x020#12)))))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.addi 28#5 28#5 0x3fc#12))) (.node 1 (.leaf (.base (.sd 5#5 28#5 0x028#12))) (.leaf (.base (.sub 28#5 28#5 7#5))))) (.node 1 (.leaf (.base (.sd 5#5 28#5 0x008#12))) (.node 1 (.leaf (.base (.sd 5#5 0#5 0x018#12))) (.leaf (.base (.auipc 5#5 0x00001#20)))))) (.node 3 (.node 1 (.leaf (.base (.addi 6#5 0#5 0x0a5#12))) (.node 1 (.leaf (.base (.sb 5#5 6#5 0xf84#12))) (.leaf (.base (.lui 6#5 0x13370#20))))) (.node 2 (.node 1 (.leaf (.base (.slli 6#5 6#5 0x20#6))) (.leaf (.base (.ori 6#5 6#5 0x5a5#12)))) (.node 1 (.leaf (.base (.sd 5#5 6#5 0xfa4#12))) (.leaf (.base (.lui 6#5 0x0cafe#20))))))) (.node 7 (.node 3 (.node 1 (.leaf (.base (.slli 6#5 6#5 0x20#6))) (.node 1 (.leaf (.base (.ori 6#5 6#5 0x3c3#12))) (.leaf (.base (.sd 5#5 6#5 0xfac#12))))) (.node 2 (.node 1 (.leaf (.base (.auipc 5#5 0x00000#20))) (.leaf (.base (.addi 5#5 5#5 0x0a0#12)))) (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x305#12))) (.leaf (.base (.lui 5#5 0x20000#20)))))) (.node 3 (.node 1 (.leaf (.base (.addi 5#5 5#5 0x1ff#12))) (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3b0#12))) (.leaf (.base (.addi 5#5 5#5 0x400#12))))) (.node 2 (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3b1#12))) (.leaf (.base (.addi 5#5 5#5 0x400#12)))) (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3b2#12))) (.leaf (.base (.addi 5#5 5#5 0x400#12))))))))) (.node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3b3#12))) (.node 1 (.leaf (.base (.addi 5#5 5#5 0x400#12))) (.leaf (.base (.csrrw 0#5 5#5 0x3b4#12))))) (.node 1 (.leaf (.base (.addi 5#5 5#5 0x400#12))) (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3b5#12))) (.leaf (.base (.lui 5#5 0x20003#20)))))) (.node 3 (.node 1 (.leaf (.base (.addi 5#5 5#5 0xfff#12))) (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3b6#12))) (.leaf (.base (.lui 5#5 0x4dce9#20))))) (.node 2 (.node 1 (.leaf (.base (.addi 5#5 5#5 0xc0c#12))) (.leaf (.base (.slli 5#5 5#5 0x01#6)))) (.node 1 (.leaf (.base (.csrrc 0#5 5#5 0x300#12))) (.leaf (.base (.lui 6#5 0x0099a#20))))))) (.node 7 (.node 3 (.node 1 (.leaf (.base (.addi 6#5 6#5 0xb9d#12))) (.node 1 (.leaf (.base (.slli 6#5 6#5 0x20#6))) (.leaf (.base (.or 5#5 5#5 6#5))))) (.node 2 (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x3a0#12))) (.leaf (.base (.lui 5#5 0x80001#20)))) (.node 1 (.leaf (.base (.slli 5#5 5#5 0x20#6))) (.leaf (.base (.lui 6#5 0x00080#20)))))) (.node 3 (.node 1 (.leaf (.base (.or 5#5 5#5 6#5))) (.node 1 (.leaf (.base (.ori 5#5 5#5 0x008#12))) (.leaf (.base (.csrrw 0#5 5#5 0x180#12))))) (.node 2 (.node 1 (.leaf (.sfenceVma 0#5 0#5)) (.leaf (.base (.addi 5#5 0#5 0x000#12)))) (.node 1 (.leaf (.base (.addi 6#5 0#5 0x000#12))) (.leaf (.base (.addi 7#5 0#5 0x000#12)))))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.addi 28#5 0#5 0x000#12))) (.node 1 (.leaf (.base .mret)) (.leaf (.base (.csrrs 5#5 0#5 0x342#12))))) (.node 1 (.leaf (.base (.addi 5#5 5#5 0xff8#12))) (.node 1 (.leaf (.base (.bne 5#5 0#5 0x0164#13))) (.leaf (.base (.csrrs 7#5 0#5 0x341#12)))))) (.node 3 (.node 1 (.leaf (.base (.addi 7#5 7#5 0x004#12))) (.node 1 (.leaf (.base (.csrrw 0#5 7#5 0x341#12))) (.leaf (.base (.addi 6#5 17#5 0xffd#12))))) (.node 2 (.node 1 (.leaf (.base (.csrrs 7#5 0#5 0x180#12))) (.leaf (.base (.andi 7#5 7#5 0x001#12)))) (.node 1 (.leaf (.base (.bne 6#5 7#5 0x0140#13))) (.leaf (.base (.auipc 5#5 0x00001#20))))))) (.node 7 (.node 3 (.node 1 (.leaf (.base (.ld 28#5 5#5 0xeb0#12))) (.node 1 (.leaf (.base (.ld 29#5 5#5 0xeb8#12))) (.leaf (.base (.bne 6#5 0#5 0x00bc#13))))) (.node 2 (.node 1 (.leaf (.base (.addi 30#5 10#5 0x000#12))) (.leaf (.base (.jal 1#5 0x000194#21)))) (.node 1 (.leaf (.base (.sd 5#5 10#5 0xed0#12))) (.leaf (.base (.sd 5#5 6#5 0xed8#12)))))) (.node 3 (.node 1 (.leaf (.base (.lui 5#5 0x10000#20))) (.node 1 (.leaf (.base (.addi 6#5 0#5 0x049#12))) (.leaf (.base (.sb 5#5 6#5 0x000#12))))) (.node 2 (.node 1 (.leaf (.base (.addi 6#5 0#5 0x050#12))) (.leaf (.base (.sb 5#5 6#5 0x000#12)))) (.node 1 (.leaf (.base (.addi 6#5 0#5 0x043#12))) (.leaf (.base (.sb 5#5 6#5 0x000#12)))))))))) (.node 53 (.node 26 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.addi 6#5 0#5 0x05f#12))) (.node 1 (.leaf (.base (.sb 5#5 6#5 0x000#12))) (.leaf (.base (.lui 5#5 0x80002#20))))) (.node 1 (.leaf (.base (.slli 5#5 5#5 0x20#6))) (.node 1 (.leaf (.base (.lui 6#5 0x00080#20))) (.leaf (.base (.or 5#5 5#5 6#5)))))) (.node 3 (.node 1 (.leaf (.base (.ori 5#5 5#5 0x00b#12))) (.node 1 (.leaf (.base (.csrrw 0#5 5#5 0x180#12))) (.leaf (.sfenceVma 0#5 0#5)))) (.node 2 (.node 1 (.leaf (.base (.lui 5#5 0x00004#20))) (.leaf (.base (.csrrw 0#5 5#5 0x341#12)))) (.node 1 (.leaf (.base (.addi 10#5 0#5 0x000#12))) (.leaf (.base (.addi 11#5 0#5 0x000#12))))))) (.node 6 (.node 3 (.node 1 (.leaf (.base (.addi 17#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 2#5 0#5 0x000#12))) (.leaf (.base (.addi 3#5 0#5 0x000#12))))) (.node 1 (.leaf (.base (.addi 4#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 8#5 0#5 0x000#12))) (.leaf (.base (.addi 9#5 0#5 0x000#12)))))) (.node 3 (.node 1 (.leaf (.base (.addi 12#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 13#5 0#5 0x000#12))) (.leaf (.base (.addi 14#5 0#5 0x000#12))))) (.node 2 (.node 1 (.leaf (.base (.addi 15#5 0#5 0x000#12))) (.leaf (.base (.addi 16#5 0#5 0x000#12)))) (.node 1 (.leaf (.base (.addi 18#5 0#5 0x000#12))) (.leaf (.base (.addi 19#5 0#5 0x000#12)))))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.addi 20#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 21#5 0#5 0x000#12))) (.leaf (.base (.addi 22#5 0#5 0x000#12))))) (.node 1 (.leaf (.base (.addi 23#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 24#5 0#5 0x000#12))) (.leaf (.base (.addi 25#5 0#5 0x000#12)))))) (.node 3 (.node 1 (.leaf (.base (.addi 26#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 27#5 0#5 0x000#12))) (.leaf (.base (.jal 0#5 0x000054#21))))) (.node 2 (.node 1 (.leaf (.base (.ld 30#5 5#5 0xed0#12))) (.leaf (.base (.xor 30#5 30#5 10#5)))) (.node 1 (.leaf (.base (.ld 5#5 5#5 0xed8#12))) (.leaf (.base (.jal 1#5 0x0000d4#21))))))) (.node 7 (.node 3 (.node 1 (.leaf (.base (.bne 6#5 5#5 0x0014#13))) (.node 1 (.leaf (.base (.addi 10#5 0#5 0x001#12))) (.leaf (.base (.lui 7#5 0x5f434#20))))) (.node 2 (.node 1 (.leaf (.base (.addi 7#5 7#5 0x14d#12))) (.leaf (.base (.jal 0#5 0x000010#21)))) (.node 1 (.leaf (.base (.addi 10#5 0#5 0x000#12))) (.leaf (.base (.lui 7#5 0x5f4a4#20)))))) (.node 3 (.node 1 (.leaf (.base (.addi 7#5 7#5 0x552#12))) (.node 1 (.leaf (.base (.lui 6#5 0x10000#20))) (.leaf (.base (.sb 6#5 7#5 0x000#12))))) (.node 2 (.node 1 (.leaf (.base (.srli 7#5 7#5 0x08#6))) (.leaf (.base (.sb 6#5 7#5 0x000#12)))) (.node 1 (.leaf (.base (.srli 7#5 7#5 0x08#6))) (.leaf (.base (.sb 6#5 7#5 0x000#12))))))))) (.node 27 (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.srli 7#5 7#5 0x08#6))) (.node 1 (.leaf (.base (.sb 6#5 7#5 0x000#12))) (.leaf (.base (.addi 28#5 0#5 0x000#12))))) (.node 1 (.leaf (.base (.addi 29#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 30#5 0#5 0x000#12))) (.leaf (.base (.addi 31#5 0#5 0x000#12)))))) (.node 3 (.node 1 (.leaf (.base (.addi 1#5 0#5 0x000#12))) (.node 1 (.leaf (.base (.addi 5#5 0#5 0x000#12))) (.leaf (.base (.addi 6#5 0#5 0x000#12))))) (.node 2 (.node 1 (.leaf (.base (.addi 7#5 0#5 0x000#12))) (.leaf (.base .mret))) (.node 1 (.leaf (.base (.addi 10#5 0#5 0xfff#12))) (.leaf (.base (.jal 0#5 0x1fffd8#21))))))) (.node 7 (.node 3 (.node 1 (.leaf (.base (.addi 5#5 5#5 0xffb#12))) (.node 1 (.leaf (.base (.bne 5#5 0#5 0x0034#13))) (.leaf (.base (.csrrs 5#5 0#5 0x341#12))))) (.node 2 (.node 1 (.leaf (.base (.addi 5#5 5#5 0x004#12))) (.leaf (.base (.csrrw 0#5 5#5 0x341#12)))) (.node 1 (.leaf (.base (.lui 5#5 0x10000#20))) (.leaf (.base (.addi 6#5 0#5 0x04d#12)))))) (.node 3 (.node 1 (.leaf (.base (.sb 5#5 6#5 0x000#12))) (.node 1 (.leaf (.base (.sb 5#5 6#5 0x000#12))) (.leaf (.base (.addi 6#5 0#5 0x055#12))))) (.node 2 (.node 1 (.leaf (.base (.sb 5#5 6#5 0x000#12))) (.leaf (.base (.addi 6#5 0#5 0x05f#12)))) (.node 1 (.leaf (.base (.sb 5#5 6#5 0x000#12))) (.leaf (.base (.jal 0#5 0x1fffb0#21)))))))) (.node 13 (.node 6 (.node 3 (.node 1 (.leaf (.base (.addi 5#5 5#5 0x008#12))) (.node 1 (.leaf (.base (.bne 5#5 0#5 0x0020#13))) (.leaf (.base (.lui 6#5 0x10000#20))))) (.node 1 (.leaf (.base (.addi 7#5 0#5 0x04f#12))) (.node 1 (.leaf (.base (.sb 6#5 7#5 0x000#12))) (.leaf (.base (.addi 7#5 0#5 0x04b#12)))))) (.node 3 (.node 1 (.leaf (.base (.sb 6#5 7#5 0x000#12))) (.node 1 (.leaf (.base (.addi 7#5 0#5 0x00a#12))) (.leaf (.base (.sb 6#5 7#5 0x000#12))))) (.node 2 (.node 1 (.leaf (.base .wfi)) (.leaf (.base (.jal 0#5 0x1ffffc#21)))) (.node 1 (.leaf (.base (.addi 31#5 0#5 0xfff#12))) (.leaf (.base (.srli 31#5 31#5 0x03#6))))))) (.node 7 (.node 3 (.node 1 (.leaf (.mul 6#5 28#5 30#5)) (.node 1 (.leaf (.mulhu 7#5 28#5 30#5)) (.leaf (.base (.slli 7#5 7#5 0x03#6))))) (.node 2 (.node 1 (.leaf (.base (.srli 30#5 6#5 0x3d#6))) (.leaf (.base (.or 7#5 7#5 30#5)))) (.node 1 (.leaf (.base (.and 6#5 6#5 31#5))) (.leaf (.base (.add 6#5 6#5 7#5)))))) (.node 3 (.node 1 (.leaf (.base (.add 6#5 6#5 29#5))) (.node 1 (.leaf (.base (.srli 7#5 6#5 0x3d#6))) (.leaf (.base (.and 6#5 6#5 31#5))))) (.node 2 (.node 1 (.leaf (.base (.add 6#5 6#5 7#5))) (.leaf (.base (.bltu 6#5 31#5 0x0008#13)))) (.node 1 (.leaf (.base (.sub 6#5 6#5 31#5))) (.leaf (.base (.jalr 0#5 1#5 0x000#12)))))))))))

set_option maxRecDepth 8192 in
private theorem s3RomInstrs_eq : s3RomTree.decoded = s3RomInstrs := rfl

private def S3FastState.adv (f : S3FastState) (pcIdx : Nat) (regs : RegFile32) : S3FastState :=
  { f with pcIdx := pcIdx, regs := regs, mcycle := f.mcycle + 1 }

private def s3TJump (f : S3FastState) (tgt : BitVec 64) (regs : RegFile32) : Option S3FastState :=
  if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
    some (f.adv ((tgt.toNat - 0x80000000) / 4) regs)
  else none

private def s3TExecM (f : S3FastState) (pc64 : BitVec 64) : S3MOp → Option S3FastState
  | .sfenceVma _ _ => some (f.adv (f.pcIdx + 1) f.regs)
  | .bne rs1 rs2 off =>
    match f.regs.get rs1 != f.regs.get rs2 with
    | true => s3TJump f (pc64 + off.signExtend 64) f.regs
    | false => some (f.adv (f.pcIdx + 1) f.regs)
  | .bltu rs1 rs2 off =>
    match BitVec.ult (f.regs.get rs1) (f.regs.get rs2) with
    | true => s3TJump f (pc64 + off.signExtend 64) f.regs
    | false => some (f.adv (f.pcIdx + 1) f.regs)
  | .jal rd off => s3TJump f (pc64 + off.signExtend 64) (f.regs.set rd (pc64 + 4#64))
  | .jalr rd rs1 imm => s3TJump f ((f.regs.get rs1 + imm.signExtend 64) &&& ~~~1#64) (f.regs.set rd (pc64 + 4#64))
  | .ld rd rs1 imm => s3StepLd f rd rs1 imm
  | .sd rs1 rs2 imm => s3StepSd f rs1 rs2 imm
  | .sb rs1 rs2 imm => s3StepSb f rs1 rs2 imm
  | .csrrw rd rs1 csr => s3StepCsrrw f rd rs1 csr
  | .csrrs rd rs1 csr =>
    if rs1 == 0#5 then
      if csr == CSR_MCAUSE then some (f.adv (f.pcIdx + 1) (f.regs.set rd f.mcause))
      else if csr == CSR_MEPC then some (f.adv (f.pcIdx + 1) (f.regs.set rd f.mepc))
      else if csr == CSR_SATP then some (f.adv (f.pcIdx + 1) (f.regs.set rd f.satp))
      else none
    else none
  | .csrrc rd rs1 csr =>
    if rd == 0#5 && rs1 != 0#5 && csr == CSR_MSTATUS then
      some { f.adv (f.pcIdx + 1) f.regs with mstatus := legalMstatus f.mstatus (f.mstatus &&& ~~~(f.regs.get rs1)) }
    else none
  | .wfi => some { f.adv (f.pcIdx + 1) f.regs with halted := true }

private def s3TStepActive (f : S3FastState) : Option S3FastState :=
  match s3RomInstrs.get f.pcIdx with
  | none => none
  | some ins =>
    let pc64 := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)
    match s3EvalAlu pc64 f.regs ins with
    | some (rd, v) => some (f.adv (f.pcIdx + 1) (f.regs.set rd v))
    | none =>
      match s3ClassifyMOp ins with
      | none => none
      | some op => s3TExecM f pc64 op

private def s3TStep (f : S3FastState) : Option S3FastState :=
  match f.halted with
  | true => some f
  | false => s3TStepActive f

private theorem s3TStepActive_eq (f : S3FastState) : s3TStepActive f = s3FastStepActive f := by
  unfold s3TStepActive s3FastStepActive
  rw [← s3RomInstrs_eq, WordTree.get_decoded]
  cases s3RomTree.get f.pcIdx with
  | none => rfl
  | some w =>
    dsimp only [Option.map]; rw [s3Decode_eq]
    cases s3EvalAlu (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)) f.regs (decodeStage3 w) with
    | some p => rfl
    | none =>
      cases s3ClassifyMOp (decodeStage3 w) with
      | none => rfl
      | some op => cases op <;> rfl

private theorem s3TStep_eq (f : S3FastState) : s3TStep f = s3FastStep f := by
  unfold s3TStep s3FastStep
  rw [s3TStepActive_eq]

private def s3TRun : Nat → S3FastState → Option S3FastState
  | 0, f => some f
  | n + 1, f =>
    match s3TStep f with
    | some f' => s3TRun n f'
    | none => none

private theorem s3TRun_eq : ∀ (n : Nat) (f : S3FastState), s3TRun n f = s3FastRun n f
  | 0, _ => rfl
  | n + 1, f => by
    unfold s3TRun s3FastRun
    rw [s3TStep_eq]
    cases s3FastStep f with
    | none => rfl
    | some f' => exact s3TRun_eq n f'

private theorem readReg3_toStage3State (f : S3FastState) (r : BitVec 5) :
    readReg3 f.toStage3State r = f.regs.get r := by
  unfold readReg3 S3FastState.toStage3State RegFile32.get
  by_cases h0 : (r == 0#5) = true <;> simp [h0]

private theorem writeReg3_toStage3State (f : S3FastState) (rd : BitVec 5) (v : BitVec 64) :
    writeReg3 f.toStage3State rd v = { f with regs := f.regs.set rd v }.toStage3State := by
  unfold writeReg3 S3FastState.toStage3State
  by_cases hrd0 : rd = 0#5
  · subst hrd0; simp [RegFile32.set]
  · have hrd0b : (rd == 0#5) = false := beq_false_of_ne hrd0
    simp only [hrd0b, Bool.false_eq_true, ↓reduceIte, RegFile32.set]
    congr 1
    funext k
    unfold RegFile32.get
    by_cases hk0 : k = 0#5
    · subst hk0
      have hne : (0#5 == rd) = false := beq_false_of_ne (Ne.symm hrd0)
      simp [hne]
    · have hk0b : (k == 0#5) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hkr : k = rd
      · subst hkr; simp [RegFile32.getRaw_setRaw_self]
      · have hkrb : (k == rd) = false := beq_false_of_ne hkr
        simp only [hkrb, Bool.false_eq_true, ↓reduceIte]
        exact (RegFile32.getRaw_setRaw_ne f.regs rd k v hkr).symm

private theorem pmpAllow8_mmode_of_cfg0 (st : Stage3State) (hCfg : st.pmpcfg0 = 0#64)
    (a : BitVec 64) (acc : BitVec 8) :
    pmpAllow8 st PRIV_M a acc = true := by
  unfold pmpAllow8 pmpAllow8Raw
  rw [hCfg]
  have h0 : pmpEntryMatch ((0#64).extractLsb' 0 8) 0#64 st.pmpaddr0 a = false := rfl
  have h1 : pmpEntryMatch ((0#64).extractLsb' 8 8) st.pmpaddr0 st.pmpaddr1 a = false := rfl
  have h2 : pmpEntryMatch ((0#64).extractLsb' 16 8) st.pmpaddr1 st.pmpaddr2 a = false := rfl
  have h3 : pmpEntryMatch ((0#64).extractLsb' 24 8) st.pmpaddr2 st.pmpaddr3 a = false := rfl
  have h4 : pmpEntryMatch ((0#64).extractLsb' 32 8) st.pmpaddr3 st.pmpaddr4 a = false := rfl
  have h5 : pmpEntryMatch ((0#64).extractLsb' 40 8) st.pmpaddr4 st.pmpaddr5 a = false := rfl
  have h6 : pmpEntryMatch ((0#64).extractLsb' 48 8) st.pmpaddr5 st.pmpaddr6 a = false := rfl
  have h7 : pmpEntryMatch ((0#64).extractLsb' 56 8) st.pmpaddr6 st.pmpaddr7 a = false := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem pmpAllow8_mmode_rom_of_ok (st : Stage3State) (hOk : S3FastPmpOk st)
    (a : BitVec 64) (hRom : inMModeRom a = true) (acc : BitVec 8) :
    pmpAllow8 st PRIV_M a acc = true := by
  rcases hOk with hCfg | hAct
  · exact pmpAllow8_mmode_of_cfg0 st hCfg a acc
  · rcases hAct with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    unfold pmpAllow8 pmpAllow8Raw
    rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    dsimp only
    have h0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = inMModeRom a := by
      change napotMatch STAGE1_PMPADDR0 a = inMModeRom a
      exact stage1_napot0_iff a
    rw [h0, hRom]
    simp only [↓reduceIte]
    unfold pmpCheckCfg
    have hUnl : (PRIV_M == PRIV_M && ((STAGE3_PMPCFG0.extractLsb' 0 8) &&& PMP_L) == 0#8) = true := by decide
    simp only [hUnl, ↓reduceIte]

private theorem pmpAllow8_mmode_vault_of_ok (st : Stage3State) (hOk : S3FastPmpOk st)
    (a : BitVec 64) (hV : inVault a = true) (acc : BitVec 8) :
    pmpAllow8 st PRIV_M a acc = true := by
  rcases hOk with hCfg | hAct
  · exact pmpAllow8_mmode_of_cfg0 st hCfg a acc
  · rcases hAct with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    unfold pmpAllow8 pmpAllow8Raw
    rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    dsimp only
    have hVNat : 0x80001000 ≤ a.toNat ∧ a.toNat ≤ 0x80001FFF := by
      unfold inVault at hV
      have h0 : (0x80001000#64).toNat = 0x80001000 := rfl
      have h1 : (0x80001FFF#64).toNat = 0x80001FFF := rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, h0, h1] at hV
      exact hV
    have hRomF : inMModeRom a = false := by
      unfold inMModeRom
      have h0 : (0x80000000#64).toNat = 0x80000000 := rfl
      have h1 : (0x80000FFF#64).toNat = 0x80000FFF := rfl
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, h0, h1]
      exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hVNat.1))
    have h0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
      change napotMatch STAGE1_PMPADDR0 a = false
      rw [stage1_napot0_iff, hRomF]
    have h1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = true := by
      change napotMatch STAGE1_PMPADDR1 a = true
      rw [stage1_napot1_iff, hV]
    rw [h0, h1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold pmpCheckCfg
    have hUnl : (PRIV_M == PRIV_M && ((STAGE3_PMPCFG0.extractLsb' 8 8) &&& PMP_L) == 0#8) = true := by decide
    simp only [hUnl, ↓reduceIte]

private theorem pmpAllow8_mmode_uart_of_ok (st : Stage3State) (hOk : S3FastPmpOk st) :
    pmpAllow8 st PRIV_M UART0_BASE PMP_W = true := by
  rcases hOk with hCfg | hAct
  · exact pmpAllow8_mmode_of_cfg0 st hCfg UART0_BASE PMP_W
  · rcases hAct with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    unfold pmpAllow8 pmpAllow8Raw
    rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]
    decide

private theorem translateStage3_mmode_eq (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hPriv : st.privMode = PRIV_M)
    (hPmp : pmpAllow8Range st PRIV_M va width (accessToPmpMask acc) = true) :
    translateStage3 st va width acc = .ok va := by
  cases st with
  | mk pc regs mem p0 a0 a1 a2 a3 a4 a5 a6 a7 ms mt me mc mv sa cy wk pm ux ha tr =>
    dsimp only at hPriv hPmp
    subst hPriv
    change (if pmpAllow8Range _ PRIV_M va width (accessToPmpMask acc) then TransResult.ok va else TransResult.accessFault) = .ok va
    rw [hPmp]; rfl

private theorem inDram_of_bounds (a : BitVec 64) (hLo : 0x80000000 ≤ a.toNat) (hHi : a.toNat < 0x80010000) :
    inDram a = true := by
  unfold inDram
  have h0 : DRAM_BASE.toNat = 0x80000000 := rfl
  have h1 : (DRAM_BASE + DRAM_SIZE).toNat = 0x80010000 := by decide
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, h0, h1]
  exact ⟨hLo, hHi⟩

private theorem inMModeRom_of_bounds (a : BitVec 64) (hLo : 0x80000000 ≤ a.toNat) (hHi : a.toNat < 0x80001000) :
    inMModeRom a = true := by
  unfold inMModeRom
  have h0 : (0x80000000#64).toNat = 0x80000000 := rfl
  have h1 : (0x80000FFF#64).toNat = 0x80000FFF := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, h0, h1]
  exact ⟨hLo, Nat.le_of_lt_succ hHi⟩

private theorem inVault_of_bounds (a : BitVec 64) (hLo : 0x80001000 ≤ a.toNat) (hHi : a.toNat < 0x80002000) :
    inVault a = true := by
  unfold inVault
  have h0 : (0x80001000#64).toNat = 0x80001000 := rfl
  have h1 : (0x80001FFF#64).toNat = 0x80001FFF := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, h0, h1]
  exact ⟨hLo, Nat.le_of_lt_succ hHi⟩

private theorem add_bv64_toNat_small (a : BitVec 64) (k : Nat)
    (ha : a.toNat < 0x100000000) (hk : k < 0x100000000) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
  bv64_add_toNat_small a k ha hk

/-- Two neighbouring byte fields of `v` are one field of `v`. -/
private theorem mod_mul_pow (x M : Nat) (hM : 0 < M) : x % (256 * M) = 256 * (x / 256 % M) + x % 256 := by
  have h1 : x = 256 * M * (x / 256 / M) + (256 * (x / 256 % M) + x % 256) := by
    rw [Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add, Nat.div_add_mod, Nat.div_add_mod]
  have h2 : 256 * (x / 256 % M) + x % 256 < 256 * M := by
    have h3 : 256 * (x / 256 % M + 1) ≤ 256 * M := Nat.mul_le_mul_left 256 (Nat.mod_lt _ hM)
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _) h3
  conv => lhs; rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

private theorem bv_byte_append {w : Nat} (v : BitVec w) (s n : Nat) :
    v.extractLsb' (s + 8) n ++ v.extractLsb' s 8 = v.extractLsb' s (n + 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_add,
    Nat.shiftLeft_eq, Nat.mul_comm, PhysProofISA.Bits.mul_or 8 _ _ (Nat.mod_lt _ (by decide)), Nat.shiftRight_eq_div_pow _ 8,
    Nat.pow_add, Nat.mul_comm (2 ^ n)]
  exact (mod_mul_pow _ _ (Nat.pow_pos (by decide))).symm

private theorem bv32_bytes_reassemble (w : BitVec 32) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w :=
  (congrArg (fun x : BitVec 24 => x ++ w.extractLsb' 0 8)
    ((congrArg (fun x : BitVec 16 => x ++ w.extractLsb' 8 8) (bv_byte_append w 16 8)).trans
      (bv_byte_append w 8 16))).trans ((bv_byte_append w 0 24).trans BitVec.extractLsb'_eq_self)

private theorem bv64_bytes_reassemble (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  rw [show v.extractLsb' 56 8 ++ v.extractLsb' 48 8 = v.extractLsb' 48 16 from bv_byte_append v 48 8,
      show v.extractLsb' 48 16 ++ v.extractLsb' 40 8 = v.extractLsb' 40 24 from bv_byte_append v 40 16,
      show v.extractLsb' 40 24 ++ v.extractLsb' 32 8 = v.extractLsb' 32 32 from bv_byte_append v 32 24,
      show v.extractLsb' 32 32 ++ v.extractLsb' 24 8 = v.extractLsb' 24 40 from bv_byte_append v 24 32,
      show v.extractLsb' 24 40 ++ v.extractLsb' 16 8 = v.extractLsb' 16 48 from bv_byte_append v 16 40,
      show v.extractLsb' 16 48 ++ v.extractLsb' 8 8 = v.extractLsb' 8 56 from bv_byte_append v 8 48]
  exact (bv_byte_append v 0 56).trans BitVec.extractLsb'_eq_self

private theorem mkPageMem_p0_byte (ps : Stage3Pages) (idx k : Nat) (w : BitVec 32)
    (hp0 : ps.p0 = fastRomPage s3RomTree) (hIdx : idx < 214) (hk : k < 4)
    (hw : s3RomTree.get idx = some w) :
    mkPageMem ps (MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) = w.extractLsb' (k * 8) 8 := by
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hIdx1k : idx < 1024 := Nat.lt_trans hIdx (by decide)
  have hOff : 4 * idx + k < 4096 := s3_fetch_byte_lt idx k hIdx1k hk
  have h4iLt : 4 * idx < 4096 := Nat.lt_of_le_of_lt (Nat.le_add_right _ k) hOff
  have hPc : (MROM_BASE + BitVec.ofNat 64 (4 * idx)).toNat = 0x80000000 + 4 * idx := by
    rw [bv64_add_toNat_small MROM_BASE (4 * idx) (hM ▸ by decide) (Nat.lt_trans h4iLt (by decide)), hM]
  have hPcLt : (MROM_BASE + BitVec.ofNat 64 (4 * idx)).toNat < 0x100000000 :=
    s3_inDram_lt_u32 _ (hPc ▸ Nat.lt_trans (Nat.add_lt_add_left h4iLt 0x80000000) (by decide))
  have hA : (MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).toNat = 0x80000000 + 4096 * 0 + (4 * idx + k) := by
    rw [bv64_add_toNat_small _ k hPcLt (Nat.lt_trans hk (by decide)), hPc, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]
  have hIn : ((0x80000000#64).ule (MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) &&
              (MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).ult 0x80010000#64) = true :=
    s3_inPageRange_of_bounds _ (hA ▸ s3_pg_lo 0 _) (hA ▸ s3_pg_hi 0 _ (by decide) hOff)
  have hDiv : ((MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).toNat - 0x80000000) / 4096 = 0 :=
    hA ▸ s3_pg_div 0 _ hOff
  have hMod : ((MROM_BASE + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).toNat - 0x80000000) % 4096 = 4 * idx + k :=
    hA ▸ s3_pg_mod 0 _ hOff
  unfold mkPageMem
  simp only [hIn, ↓reduceIte, hDiv, hMod, Stage3Pages.get_0, hp0, fastRomPage]
  rw [s3_word_div idx k hk, s3_word_mod idx k hk, hw]

private theorem append2_congr {m n : Nat} {a1 b1 : BitVec m} {a2 b2 : BitVec n}
    (h1 : a1 = b1) (h2 : a2 = b2) : a1 ++ a2 = b1 ++ b2 := by
  subst h1; subst h2; rfl

private theorem readU32_mkPageMem_p0 (ps : Stage3Pages) (idx : Nat) (w : BitVec 32)
    (hp0 : ps.p0 = fastRomPage s3RomTree) (hIdx : idx < 214)
    (hw : s3RomTree.get idx = some w) :
    readU32 (mkPageMem ps) (MROM_BASE + BitVec.ofNat 64 (4 * idx)) = w := by
  unfold readU32
  have h0 := mkPageMem_p0_byte ps idx 0 w hp0 hIdx (by decide) hw
  have h1 := mkPageMem_p0_byte ps idx 1 w hp0 hIdx (by decide) hw
  have h2 := mkPageMem_p0_byte ps idx 2 w hp0 hIdx (by decide) hw
  have h3 := mkPageMem_p0_byte ps idx 3 w hp0 hIdx (by decide) hw
  simp only [BitVec.add_zero] at h0
  exact (append2_congr (append2_congr (append2_congr h3 h2) h1) h0).trans (bv32_bytes_reassemble w)

private theorem mkPageMem_p1_byte (ps : Stage3Pages) (pa : BitVec 64) (k : Nat)
    (hLo : 0x80001000 ≤ pa.toNat) (hHi : pa.toNat + k < 0x80002000) :
    mkPageMem ps (pa + BitVec.ofNat 64 k) = ps.p1 (pa.toNat - 0x80001000 + k) := by
  have hPaLt : pa.toNat < 0x80002000 := Nat.lt_of_le_of_lt (Nat.le_add_right _ k) hHi
  have hkLt : k < 0x80002000 := Nat.lt_of_le_of_lt (Nat.le_add_left k _) hHi
  have hOff : pa.toNat - 0x80001000 + k < 4096 := by
    have h1 : 0x80001000 + (pa.toNat - 0x80001000 + k) < 0x80001000 + 4096 := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hLo]; exact hHi
    exact Nat.lt_of_add_lt_add_left h1
  have hA : (pa + BitVec.ofNat 64 k).toNat = 0x80000000 + 4096 * 1 + (pa.toNat - 0x80001000 + k) := by
    rw [bv64_add_toNat_small pa k (Nat.lt_trans hPaLt (by decide)) (Nat.lt_trans hkLt (by decide)),
        show 0x80000000 + 4096 * 1 = 0x80001000 by decide, ← Nat.add_assoc, Nat.add_sub_of_le hLo]
  have hIn : ((0x80000000#64).ule (pa + BitVec.ofNat 64 k) &&
              (pa + BitVec.ofNat 64 k).ult 0x80010000#64) = true :=
    s3_inPageRange_of_bounds _ (by rw [hA]; exact s3_pg_lo 1 _) (by rw [hA]; exact s3_pg_hi 1 _ (by decide) hOff)
  have hDiv : ((pa + BitVec.ofNat 64 k).toNat - 0x80000000) / 4096 = 1 := by rw [hA]; exact s3_pg_div 1 _ hOff
  have hMod : ((pa + BitVec.ofNat 64 k).toNat - 0x80000000) % 4096 = pa.toNat - 0x80001000 + k := by rw [hA]; exact s3_pg_mod 1 _ hOff
  unfold mkPageMem
  simp only [hIn, ↓reduceIte, hDiv, hMod]
  rfl

private theorem readU64_eq_readPageU64 (m : BitVec 64 → BitVec 8) (p : Nat → BitVec 8)
    (pa : BitVec 64) (off : Nat)
    (h0 : m pa = p off)
    (h1 : m (pa + 1#64) = p (off + 1))
    (h2 : m (pa + 2#64) = p (off + 2))
    (h3 : m (pa + 3#64) = p (off + 3))
    (h4 : m (pa + 4#64) = p (off + 4))
    (h5 : m (pa + 5#64) = p (off + 5))
    (h6 : m (pa + 6#64) = p (off + 6))
    (h7 : m (pa + 7#64) = p (off + 7)) :
    readU64 m pa = readPageU64 p off := by
  unfold readU64 readPageU64
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readU64_mkPageMem_p1 (ps : Stage3Pages) (pa : BitVec 64)
    (hLo : 0x80001000 ≤ pa.toNat) (hHi : pa.toNat + 8 ≤ 0x80002000) :
    readU64 (mkPageMem ps) pa = readPageU64 ps.p1 (pa.toNat - 0x80001000) := by
  have hk : ∀ k : Nat, k < 8 → pa.toNat + k < 0x80002000 := fun k h =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left h pa.toNat) hHi
  have h0 : mkPageMem ps pa = ps.p1 (pa.toNat - 0x80001000) := by
    have h := mkPageMem_p1_byte ps pa 0 hLo (hk 0 (by decide))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h
    exact h
  exact readU64_eq_readPageU64 (mkPageMem ps) ps.p1 pa (pa.toNat - 0x80001000)
    h0
    (mkPageMem_p1_byte ps pa 1 hLo (hk 1 (by decide)))
    (mkPageMem_p1_byte ps pa 2 hLo (hk 2 (by decide)))
    (mkPageMem_p1_byte ps pa 3 hLo (hk 3 (by decide)))
    (mkPageMem_p1_byte ps pa 4 hLo (hk 4 (by decide)))
    (mkPageMem_p1_byte ps pa 5 hLo (hk 5 (by decide)))
    (mkPageMem_p1_byte ps pa 6 hLo (hk 6 (by decide)))
    (mkPageMem_p1_byte ps pa 7 hLo (hk 7 (by decide)))

private theorem s3RomTree_get_some_lt (idx : Nat) (w : BitVec 32)
    (hw : s3RomTree.get idx = some w) : idx < 214 := by
  rw [s3RomTree_get] at hw
  have hlt := (List.getElem?_eq_some_iff.mp hw).1
  rw [s3RomLen_eq] at hlt
  exact hlt

private theorem s3_nextPc_eq (idx : Nat) (hIdx : idx < 214) :
    MROM_BASE + BitVec.ofNat 64 (4 * idx) + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have h4i : 4 * idx < 0x100000000 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) (by decide)
  have h4i1 : 4 * (idx + 1) < 0x100000000 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hIdx) (by decide)) (by decide)
  have h1 : (MROM_BASE + BitVec.ofNat 64 (4 * idx)).toNat = 0x80000000 + 4 * idx := by
    rw [bv64_add_toNat_small MROM_BASE (4 * idx) (hM ▸ by decide) h4i, hM]
  have h1Lt : (MROM_BASE + BitVec.ofNat 64 (4 * idx)).toNat < 0x100000000 :=
    h1 ▸ Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) 0x80000000) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat_small _ 4 h1Lt (by decide), h1,
      bv64_add_toNat_small MROM_BASE (4 * (idx + 1)) (hM ▸ by decide) h4i1, hM,
      Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private theorem s3_romTarget_eq (tgt : BitVec 64)
    (hLo : 0x80000000 ≤ tgt.toNat) (hHi : tgt.toNat < 0x80001000)
    (hMod : (tgt.toNat - 0x80000000) % 4 = 0) :
    MROM_BASE + BitVec.ofNat 64 (4 * ((tgt.toNat - 0x80000000) / 4)) = tgt := by
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have hDivMod : 4 * ((tgt.toNat - 0x80000000) / 4) = tgt.toNat - 0x80000000 := by
    have h := Nat.div_add_mod (tgt.toNat - 0x80000000) 4
    rw [hMod, Nat.add_zero] at h; exact h
  have hSubLt : tgt.toNat - 0x80000000 < 0x100000000 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hHi) (by decide)
  have hMLt : MROM_BASE.toNat < 0x100000000 := by decide
  have h4dLt : 4 * ((tgt.toNat - 0x80000000) / 4) < 0x100000000 := by rw [hDivMod]; exact hSubLt
  apply BitVec.eq_of_toNat_eq
  rw [bv64_add_toNat_small MROM_BASE _ hMLt h4dLt, hM, hDivMod, Nat.add_sub_of_le hLo]

/-- A target that the fast evaluator accepts is a multiple of 4, so the jump does not trap. -/
private theorem s3_romTarget_aligned (tgt : BitVec 64) (hLo : 0x80000000 ≤ tgt.toNat)
    (hMod : (tgt.toNat - 0x80000000) % 4 = 0) : jumpMisaligned tgt = false :=
  (jumpMisaligned_eq_false_iff tgt).mpr (Nat.mod_eq_zero_of_dvd
    (Nat.sub_add_cancel hLo ▸ Nat.dvd_add (Nat.dvd_of_mod_eq_zero hMod) ⟨0x20000000, rfl⟩))

private theorem s3Fast_fetch_ready (f : S3FastState) (w : BitVec 32)
    (_hH : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w) :
    let st := f.toStage3State
    let stf := { st with mcycle := st.mcycle + 1 }
    bumpWalk stf = stf ∧
    translateStage3 stf st.pc 4 .exec = .ok st.pc ∧
    inDramRange st.pc 4 = true ∧
    readU32 stf.mem st.pc = w := by
  have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
  have hIdx1k : f.pcIdx < 1024 := Nat.lt_trans hIdx (by decide)
  have hM : MROM_BASE.toNat = 0x80000000 := rfl
  have h4iLt : 4 * f.pcIdx < 4096 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) (by decide)
  have hPcNat : f.toStage3State.pc.toNat = 0x80000000 + 4 * f.pcIdx := by
    change (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)).toNat = 0x80000000 + 4 * f.pcIdx
    rw [bv64_add_toNat_small MROM_BASE (4 * f.pcIdx) (hM ▸ by decide) (Nat.lt_trans h4iLt (by decide)), hM]
  have hPcLt : f.toStage3State.pc.toNat < 0x100000000 :=
    s3_inDram_lt_u32 _ (hPcNat ▸ Nat.lt_trans (Nat.add_lt_add_left h4iLt 0x80000000) (by decide))
  have hByteBnd : ∀ k : Nat, k < 4 →
      0x80000000 ≤ (f.toStage3State.pc + BitVec.ofNat 64 k).toNat ∧
      (f.toStage3State.pc + BitVec.ofNat 64 k).toNat < 0x80001000 := by
    intro k hk
    rw [bv64_add_toNat_small _ k hPcLt (Nat.lt_trans hk (by decide)), hPcNat, Nat.add_assoc]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (s3_fetch_byte_lt f.pcIdx k hIdx1k hk) 0x80000000⟩
  have hb : bumpWalk { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } =
      { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } := by
    unfold bumpWalk S3FastState.toStage3State; rfl
  have hPmpOk1 : S3FastPmpOk { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } := hInv.2
  have hPmp4 : pmpAllow8Range { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 }
      PRIV_M f.toStage3State.pc 4 PMP_X = true := by
    have hB : ∀ k : Nat, k < 4 →
        pmpAllow8 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } PRIV_M
          (f.toStage3State.pc + BitVec.ofNat 64 k) PMP_X = true := fun k hk =>
      pmpAllow8_mmode_rom_of_ok _ hPmpOk1 _ (inMModeRom_of_bounds _ (hByteBnd k hk).1 (hByteBnd k hk).2) PMP_X
    unfold pmpAllow8Range
    have hb0 := hB 0 (by decide); simp only [BitVec.add_zero] at hb0
    simp only [hb0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide), Bool.and_true]
  have ht : translateStage3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 }
      f.toStage3State.pc 4 .exec = .ok f.toStage3State.pc :=
    translateStage3_mmode_eq _ _ 4 .exec rfl hPmp4
  have hd : inDramRange f.toStage3State.pc 4 = true := by
    have hD : ∀ k : Nat, k < 4 → inDram (f.toStage3State.pc + BitVec.ofNat 64 k) = true := fun k hk =>
      inDram_of_bounds _ (hByteBnd k hk).1 (Nat.lt_trans (hByteBnd k hk).2 (by decide))
    unfold inDramRange
    have hd0 := hD 0 (by decide); simp only [BitVec.add_zero] at hd0
    simp only [hd0, hD 1 (by decide), hD 2 (by decide), hD 3 (by decide), Bool.and_true]
  have hW : readU32 (mkPageMem f.pages) (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)) = w :=
    readU32_mkPageMem_p0 f.pages f.pcIdx w hInv.1 hIdx hw
  exact ⟨hb, ht, hd, hW⟩

private theorem ite_true_s3 {α : Sort u} {a b : α} : (if true = true then a else b) = a := rfl
private theorem ite_false_s3 {α : Sort u} {a b : α} : (if false = true then a else b) = b := rfl

private theorem writeCsr3_mepc (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MEPC v = { st with mepc := legalEpc v } := rfl
private theorem writeCsr3_mtvec (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MTVEC v = { st with mtvec := legalTvec st.mtvec v } := rfl
private theorem writeCsr3_satp (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_SATP v = { st with satp := legalSatp st.satp v } := rfl
private theorem writeCsr3_mstatus (st : Stage3State) (v : BitVec 64) :
    writeCsr3 st CSR_MSTATUS v = { st with mstatus := legalMstatus st.mstatus v } := rfl
private theorem readCsr3_mcause (st : Stage3State) : readCsr3 st CSR_MCAUSE = st.mcause := rfl
private theorem readCsr3_mepc (st : Stage3State) : readCsr3 st CSR_MEPC = st.mepc := rfl
private theorem readCsr3_mstatus (st : Stage3State) : readCsr3 st CSR_MSTATUS = st.mstatus := rfl

private theorem writeCsr3_pmp0 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR0 v = { st with pmpaddr0 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨0, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmp1 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR1 v = { st with pmpaddr1 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨1, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmp2 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR2 v = { st with pmpaddr2 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨2, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmp3 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR3 v = { st with pmpaddr3 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨3, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmp4 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR4 v = { st with pmpaddr4 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨4, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmp5 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR5 v = { st with pmpaddr5 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨5, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmp6 (st : Stage3State) (h : st.pmpcfg0 = 0#64) (v : BitVec 64) :
    writeCsr3 st CSR_PMPADDR6 v = { st with pmpaddr6 := v &&& 0x003FFFFFFFFFFFFF#64 } := by
  have hL : pmpAddrLocked8 0#64 ⟨6, by decide⟩ = false := by decide
  unfold writeCsr3; dsimp only; rw [h, hL]; rfl
private theorem writeCsr3_pmpcfg0_lock (st : Stage3State) (h : st.pmpcfg0 = 0#64) :
    writeCsr3 st CSR_PMPCFG0 STAGE3_PMPCFG0 = { st with pmpcfg0 := STAGE3_PMPCFG0 } := by
  change { st with pmpcfg0 := writePmpCfg0Locked st.pmpcfg0 STAGE3_PMPCFG0 } = _
  rw [h, show writePmpCfg0Locked 0#64 STAGE3_PMPCFG0 = STAGE3_PMPCFG0 by decide]

private def s3LoadBytePhys (st : Stage3State) (pa : BitVec 64) : Option (BitVec 8) :=
  if UART0_BASE <= pa && pa < UART0_BASE + 8#64 then
    some (if pa == UART0_BASE + 5#64 then 0x60#8 else 0#8)
  else if inDram pa then
    some (st.mem pa)
  else none

private def s3StoreBytePhys (st : Stage3State) (pa : BitVec 64) (v : BitVec 8) : Option Stage3State :=
  if pa == UART0_BASE then
    some { st with uartTx := st.uartTx ++ [v] }
  else if UART0_BASE < pa && pa < UART0_BASE + 8#64 then
    some st
  else if inDram pa then
    some { st with mem := writeByte st.mem pa v }
  else none

private def s3DoLoad (st1 : Stage3State) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : Stage3State :=
  let stw := bumpWalk st1
  match translateStage3 stw va width .read with
  | .pageFault   => trap3 stw CAUSE_LOAD_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_LOAD_FAULT va
  | .misaligned  => trap3 stw CAUSE_LOAD_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match s3LoadBytePhys stw pa with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      | none => trap3 stw CAUSE_LOAD_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        let u := readU16 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        let u := readU32 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { writeReg3 stw rd v with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { writeReg3 stw rd (readU64 stw.mem pa) with pc := nextPc }
      else trap3 stw CAUSE_LOAD_FAULT va
    | _ => trap3 stw CAUSE_LOAD_FAULT va

private def s3DoStore (st1 : Stage3State) (nextPc : BitVec 64)
    (va : BitVec 64) (val : BitVec 64) (width : Nat) : Stage3State :=
  let stw := bumpWalk st1
  match translateStage3 stw va width .write with
  | .pageFault   => trap3 stw CAUSE_STORE_PAGE_FAULT va
  | .accessFault => trap3 stw CAUSE_STORE_FAULT va
  | .misaligned  => trap3 stw CAUSE_STORE_MISALIGNED va
  | .ok pa =>
    match width with
    | 1 =>
      match s3StoreBytePhys stw pa (val.extractLsb' 0 8) with
      | some st2 => { st2 with pc := nextPc }
      | none     => trap3 stw CAUSE_STORE_FAULT va
    | 2 =>
      if inDramRange pa 2 then
        { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 4 =>
      if inDramRange pa 4 then
        { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | 8 =>
      if inDramRange pa 8 then
        { stw with mem := writeU64 stw.mem pa val, pc := nextPc }
      else trap3 stw CAUSE_STORE_FAULT va
    | _ => trap3 stw CAUSE_STORE_FAULT va

private def s3ExecBody (st stf : Stage3State) (word : BitVec 32) (ins : Stage3Instr) : Stage3State :=
  let nextPc := st.pc + 4#64
  match ins with
  | .fence => { stf with pc := nextPc }
  | .sfenceVma _ _ =>
    if stf.privMode == PRIV_U then
      trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
    else
      { stf with pc := nextPc }
  | .mul rd rs1 rs2 =>
    let val := readReg3 stf rs1 * readReg3 stf rs2
    { writeReg3 stf rd val with pc := nextPc }
  | .mulhu rd rs1 rs2 =>
    let a : Nat := (readReg3 stf rs1).toNat
    let b : Nat := (readReg3 stf rs2).toNat
    let val := BitVec.ofNat 64 ((a * b) >>> 64)
    { writeReg3 stf rd val with pc := nextPc }
  | .divu rd rs1 rs2 =>
    let a := readReg3 stf rs1
    let b := readReg3 stf rs2
    let val := if b == 0#64 then 0xFFFFFFFFFFFFFFFF#64 else BitVec.ofNat 64 (a.toNat / b.toNat)
    { writeReg3 stf rd val with pc := nextPc }
  | .remu rd rs1 rs2 =>
    let a := readReg3 stf rs1
    let b := readReg3 stf rs2
    let val := if b == 0#64 then a else BitVec.ofNat 64 (a.toNat % b.toNat)
    { writeReg3 stf rd val with pc := nextPc }
  | .addiw rd rs1 imm12 =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 + imm12.signExtend 32
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .slliw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 <<< shamt.toNat
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .srliw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := a32 >>> shamt.toNat
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .sraiw rd rs1 shamt =>
    let a32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32
    let r32 : BitVec 32 := BitVec.sshiftRight a32 shamt.toNat
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .addw rd rs1 rs2 =>
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 + (readReg3 stf rs2).extractLsb' 0 32
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .subw rd rs1 rs2 =>
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 - (readReg3 stf rs2).extractLsb' 0 32
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .sllw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 <<< sh
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .srlw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := (readReg3 stf rs1).extractLsb' 0 32 >>> sh
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .sraw rd rs1 rs2 =>
    let sh := ((readReg3 stf rs2).extractLsb' 0 5).toNat
    let r32 : BitVec 32 := BitVec.sshiftRight ((readReg3 stf rs1).extractLsb' 0 32) sh
    { writeReg3 stf rd (r32.signExtend 64) with pc := nextPc }
  | .base insn =>
    match insn with
    | .lui rd imm20 =>
      { writeReg3 stf rd ((imm20 ++ 0#12).signExtend 64) with pc := nextPc }
    | .auipc rd imm20 =>
      { writeReg3 stf rd (st.pc + (imm20 ++ 0#12).signExtend 64) with pc := nextPc }
    | .jal rd off =>
      let target := st.pc + off.signExtend 64
      if jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { writeReg3 stf rd nextPc with pc := target }
    | .jalr rd rs1 imm12 =>
      let target := (readReg3 stf rs1 + imm12.signExtend 64) &&& ~~~1#64
      if jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { writeReg3 stf rd nextPc with pc := target }
    | .beq rs1 rs2 off =>
      let take := readReg3 stf rs1 == readReg3 stf rs2
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bne rs1 rs2 off =>
      let take := readReg3 stf rs1 != readReg3 stf rs2
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .blt rs1 rs2 off =>
      let take := BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bge rs1 rs2 off =>
      let take := !BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bltu rs1 rs2 off =>
      let take := BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .bgeu rs1 rs2 off =>
      let take := !BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2)
      let target := st.pc + off.signExtend 64
      if take && jumpMisaligned target then trap3 stf CAUSE_FETCH_MISALIGNED target
      else { stf with pc := if take then target else nextPc }
    | .lb  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 true
    | .lbu rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 false
    | .lh  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 true
    | .lhu rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 false
    | .lw  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 true
    | .lwu rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 false
    | .ld  rd rs1 imm12 => s3DoLoad stf nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 8 false
    | .sb rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 1
    | .sh rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 2
    | .sw rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 4
    | .sd rs1 rs2 imm12 => s3DoStore stf nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
    | .addi rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 + imm12.signExtend 64) with pc := nextPc }
    | .slti rd rs1 imm12 =>
      let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .sltiu rd rs1 imm12 =>
      let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (imm12.signExtend 64) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .xori rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 ^^^ imm12.signExtend 64) with pc := nextPc }
    | .ori rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 ||| imm12.signExtend 64) with pc := nextPc }
    | .andi rd rs1 imm12 =>
      { writeReg3 stf rd (readReg3 stf rs1 &&& imm12.signExtend 64) with pc := nextPc }
    | .slli rd rs1 shamt =>
      { writeReg3 stf rd (readReg3 stf rs1 <<< shamt.toNat) with pc := nextPc }
    | .srli rd rs1 shamt =>
      { writeReg3 stf rd (readReg3 stf rs1 >>> shamt.toNat) with pc := nextPc }
    | .srai rd rs1 shamt =>
      { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) shamt.toNat) with pc := nextPc }
    | .add rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 + readReg3 stf rs2) with pc := nextPc }
    | .sub rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 - readReg3 stf rs2) with pc := nextPc }
    | .sll rd rs1 rs2 =>
      let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
      { writeReg3 stf rd (readReg3 stf rs1 <<< sh) with pc := nextPc }
    | .slt rd rs1 rs2 =>
      let v : BitVec 64 := if BitVec.slt (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .sltu rd rs1 rs2 =>
      let v : BitVec 64 := if BitVec.ult (readReg3 stf rs1) (readReg3 stf rs2) then 1#64 else 0#64
      { writeReg3 stf rd v with pc := nextPc }
    | .xor rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 ^^^ readReg3 stf rs2) with pc := nextPc }
    | .srl rd rs1 rs2 =>
      let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
      { writeReg3 stf rd (readReg3 stf rs1 >>> sh) with pc := nextPc }
    | .sra rd rs1 rs2 =>
      let sh := ((readReg3 stf rs2).extractLsb' 0 6).toNat
      { writeReg3 stf rd (BitVec.sshiftRight (readReg3 stf rs1) sh) with pc := nextPc }
    | .or rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 ||| readReg3 stf rs2) with pc := nextPc }
    | .and rd rs1 rs2 =>
      { writeReg3 stf rd (readReg3 stf rs1 &&& readReg3 stf rs2) with pc := nextPc }
    | .csrrw rd rs1 csr =>
      if stf.privMode < csrMinPriv csr || csrReadOnly csr || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        let nw  := readReg3 stf rs1
        { writeCsr3 (writeReg3 stf rd old) csr nw with pc := nextPc }
    | .csrrs rd rs1 csr =>
      if stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsr3 stf csr
        let mask := readReg3 stf rs1
        let st2  := writeReg3 stf rd old
        let st3  := if rs1 != 0#5 then writeCsr3 st2 csr (old ||| mask) else st2
        { st3 with pc := nextPc }
    | .csrrc rd rs1 csr =>
      if stf.privMode < csrMinPriv csr || (rs1 != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old  := readCsr3 stf csr
        let mask := readReg3 stf rs1
        let st2  := writeReg3 stf rd old
        let st3  := if rs1 != 0#5 then writeCsr3 st2 csr (old &&& ~~~mask) else st2
        { st3 with pc := nextPc }
    | .csrrwi rd zimm csr =>
      if stf.privMode < csrMinPriv csr || csrReadOnly csr || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        { writeCsr3 (writeReg3 stf rd old) csr (zimm.zeroExtend 64) with pc := nextPc }
    | .csrrsi rd zimm csr =>
      if stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        let st2 := writeReg3 stf rd old
        let st3 := if zimm != 0#5 then writeCsr3 st2 csr (old ||| zimm.zeroExtend 64) else st2
        { st3 with pc := nextPc }
    | .csrrci rd zimm csr =>
      if stf.privMode < csrMinPriv csr || (zimm != 0#5 && csrReadOnly csr) || !csrExists csr then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let old := readCsr3 stf csr
        let st2 := writeReg3 stf rd old
        let st3 := if zimm != 0#5 then writeCsr3 st2 csr (old &&& ~~~(zimm.zeroExtend 64)) else st2
        { st3 with pc := nextPc }
    | .ecall =>
      let cause :=
        if stf.privMode == PRIV_U then CAUSE_ECALL_U
        else if stf.privMode == PRIV_S then CAUSE_ECALL_S
        else CAUSE_ECALL_M
      trap3 stf cause 0#64
    | .ebreak =>
      trap3 stf CAUSE_BREAKPOINT 0#64
    | .wfi =>
      if stf.privMode == PRIV_U then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        { stf with halted := true, pc := nextPc }
    | .mret =>
      if stf.privMode != PRIV_M then
        trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)
      else
        let mpp : BitVec 2 := stf.mstatus.extractLsb' 11 2
        { stf with privMode := mpp, mstatus := mstatusMret stf.mstatus, pc := legalEpc stf.mepc }
    | .illegal _ =>
      trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64)

private theorem stepStage3_eq_execBody (st stf : Stage3State) (pcPa : BitVec 64) (w : BitVec 32)
    (hCond : (st.halted || st.trapped) = false)
    (hStf : bumpWalk { st with mcycle := st.mcycle + 1 } = stf)
    (hTr : translateStage3 stf st.pc 4 .exec = .ok pcPa)
    (hDr : inDramRange pcPa 4 = true)
    (hW : readU32 stf.mem pcPa = w) :
    stepStage3 st = s3ExecBody st stf w (decodeStage3 w) := by
  have hShape : stepStage3 st =
      if st.halted || st.trapped then st
      else
        match translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec with
        | .pageFault   => trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_PAGE_FAULT st.pc
        | .accessFault => trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_FAULT st.pc
        | .misaligned  => trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_MISALIGNED st.pc
        | .ok pa =>
          if !inDramRange pa 4 then trap3 (bumpWalk { st with mcycle := st.mcycle + 1 }) CAUSE_FETCH_FAULT st.pc
          else s3ExecBody st (bumpWalk { st with mcycle := st.mcycle + 1 })
            (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pa)
            (decodeStage3 (readU32 (bumpWalk { st with mcycle := st.mcycle + 1 }).mem pa)) := rfl
  rw [hShape, hCond, ite_false_s3, hStf, hTr]; dsimp only
  rw [hDr, Bool.not_true, ite_false_s3, hW]

private theorem if_none_elim {α : Type} {b : Bool} {x : Option α} {z : α}
    (h : (if b then x else none) = some z) :
    b = true ∧ x = some z := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

private theorem if_some_elim {α : Type} {b : Bool} {x : α} {y : Option α} {z : α}
    (h : (if b then some x else y) = some z) :
    (b = true ∧ x = z) ∨ (b = false ∧ y = some z) := by
  cases b
  · exact Or.inr ⟨rfl, h⟩
  · cases h; exact Or.inl ⟨rfl, rfl⟩

private def s3EvalAluF (pc64 : BitVec 64) (get : BitVec 5 → BitVec 64) : Stage3Instr → Option (BitVec 5 × BitVec 64)
  | .mul rd rs1 rs2            => some (rd, get rs1 * get rs2)
  | .mulhu rd rs1 rs2          => some (rd, BitVec.ofNat 64 (((get rs1).toNat * (get rs2).toNat) >>> 64))
  | .base (.lui rd imm20)      => some (rd, (imm20 ++ 0#12).signExtend 64)
  | .base (.auipc rd imm20)    => some (rd, pc64 + (imm20 ++ 0#12).signExtend 64)
  | .base (.addi rd rs1 imm12) => some (rd, get rs1 + imm12.signExtend 64)
  | .base (.ori rd rs1 imm12)  => some (rd, get rs1 ||| imm12.signExtend 64)
  | .base (.andi rd rs1 imm12) => some (rd, get rs1 &&& imm12.signExtend 64)
  | .base (.slli rd rs1 shamt) => some (rd, get rs1 <<< shamt.toNat)
  | .base (.srli rd rs1 shamt) => some (rd, get rs1 >>> shamt.toNat)
  | .base (.add rd rs1 rs2)    => some (rd, get rs1 + get rs2)
  | .base (.sub rd rs1 rs2)    => some (rd, get rs1 - get rs2)
  | .base (.xor rd rs1 rs2)    => some (rd, get rs1 ^^^ get rs2)
  | .base (.or rd rs1 rs2)     => some (rd, get rs1 ||| get rs2)
  | .base (.and rd rs1 rs2)    => some (rd, get rs1 &&& get rs2)
  | _                          => none

private theorem s3EvalAluF_eq_execBody (st stf : Stage3State) (w : BitVec 32) (ins : Stage3Instr) :
    match s3EvalAluF st.pc (readReg3 stf) ins with
    | none => True
    | some (rd, v) => s3ExecBody st stf w ins = { writeReg3 stf rd v with pc := st.pc + 4#64 } := by
  cases ins with
  | base b => cases b <;> first | exact trivial | exact rfl
  | _ => first | exact trivial | exact rfl

private theorem s3EvalAlu_eq_execBody (st stf : Stage3State) (w : BitVec 32)
    (ins : Stage3Instr) (regs : RegFile32) (rd : BitVec 5) (v : BitVec 64)
    (hRd : ∀ r, readReg3 stf r = regs.get r)
    (hAlu : s3EvalAlu st.pc regs ins = some (rd, v)) :
    s3ExecBody st stf w ins = { writeReg3 stf rd v with pc := st.pc + 4#64 } := by
  have k := s3EvalAluF_eq_execBody st stf w ins
  have h : s3EvalAluF st.pc regs.get ins = some (rd, v) := hAlu
  rw [show readReg3 stf = regs.get from funext hRd, h] at k
  exact k

private theorem s3Fast_alu_step (f : S3FastState) (w : BitVec 32) (rd : BitVec 5) (v : BitVec 64)
    (hH : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w)
    (hAlu : s3EvalAlu (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)) f.regs (decodeStage3 w) = some (rd, v)) :
    stepStage3 f.toStage3State = { f with pcIdx := f.pcIdx + 1, regs := f.regs.set rd v, mcycle := f.mcycle + 1 }.toStage3State := by
  have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
  have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f w hH hInv hw
  have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
    simp [S3FastState.toStage3State, hH]
  have hNext : f.toStage3State.pc + 4#64 = MROM_BASE + BitVec.ofNat 64 (4 * (f.pcIdx + 1)) :=
    s3_nextPc_eq f.pcIdx hIdx
  have hRd : ∀ r, readReg3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } r = f.regs.get r :=
    fun r => readReg3_toStage3State { f with mcycle := f.mcycle + 1 } r
  rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW,
      s3EvalAlu_eq_execBody _ _ w (decodeStage3 w) f.regs rd v hRd hAlu]
  have h1 := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd v
  change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd v with
           pc := f.toStage3State.pc + 4#64 } = _
  rw [h1, hNext]; rfl

private theorem pmpAllow8Range8_mmode_of_ok (st : Stage3State) (hOk : S3FastPmpOk st)
    (pa : BitVec 64) (acc : BitVec 8)
    (hAllow : st.pmpcfg0 = 0#64 ∨ (0x80001000 ≤ pa.toNat ∧ pa.toNat + 8 ≤ 0x80002000)) :
    pmpAllow8Range st PRIV_M pa 8 acc = true := by
  have hByte : ∀ k : Nat, k < 8 → pmpAllow8 st PRIV_M (pa + BitVec.ofNat 64 k) acc = true := by
    intro k hk
    rcases hAllow with hCfg | ⟨hLo, hHi⟩
    · exact pmpAllow8_mmode_of_cfg0 st hCfg _ acc
    · have hPaLt : pa.toNat < 0x100000000 :=
        Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hHi) (by decide)
      have hAdd := add_bv64_toNat_small pa k hPaLt (Nat.lt_trans hk (by decide))
      exact pmpAllow8_mmode_vault_of_ok st hOk _
        (inVault_of_bounds _
          (hAdd ▸ Nat.le_trans hLo (Nat.le_add_right _ k))
          (hAdd ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk pa.toNat) hHi)) acc
  have hNapot : PmpNapotOnly st.pmpcfg0 := by
    rcases hOk with h | h
    · rw [h]; unfold PmpNapotOnly; decide
    · exact stage3Pmp_napotOnly st h
  unfold pmpAllow8Range
  have h0 := hByte 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
             hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide),
             pmpSplitsDword8_of_napotOnly st hNapot, Bool.not_false, Bool.and_true]

private theorem inDramRange8_of_bounds (pa : BitVec 64)
    (hLo : 0x80000000 ≤ pa.toNat) (hHi : pa.toNat + 8 ≤ 0x80010000) :
    inDramRange pa 8 = true := by
  have hPaLt : pa.toNat < 0x100000000 :=
    s3_inDram_lt_u32 _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hHi)
  have hByte : ∀ k : Nat, k < 8 → inDram (pa + BitVec.ofNat 64 k) = true := by
    intro k hk
    have hAdd := add_bv64_toNat_small pa k hPaLt (Nat.lt_trans hk (by decide))
    exact inDram_of_bounds _
      (hAdd ▸ Nat.le_trans hLo (Nat.le_add_right _ k))
      (hAdd ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk pa.toNat) hHi)
  unfold inDramRange
  have h0 := hByte 0 (by decide); simp only [BitVec.add_zero] at h0
  simp only [h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
             hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide),
             Bool.and_true]

private theorem s3Fast_csrrw0_step (f : S3FastState) (w : BitVec 32) (rs1 : BitVec 5) (csr : BitVec 12)
    (hH : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w)
    (hDec : decodeStage3 w = .base (.csrrw 0#5 rs1 csr))
    (hPriv : (PRIV_M < csrMinPriv csr || csrReadOnly csr || !csrExists csr) = false) :
    stepStage3 f.toStage3State =
      { writeCsr3 { f with mcycle := f.mcycle + 1 }.toStage3State csr (f.regs.get rs1) with
        pc := MROM_BASE + BitVec.ofNat 64 (4 * (f.pcIdx + 1)) } := by
  have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
  have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f w hH hInv hw
  have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
    simp [S3FastState.toStage3State, hH]
  have hNext := s3_nextPc_eq f.pcIdx hIdx
  have hRd := readReg3_toStage3State { f with mcycle := f.mcycle + 1 } rs1
  rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [s3ExecBody]
  change (if (PRIV_M < csrMinPriv csr || csrReadOnly csr || !csrExists csr) = true then _ else _) = _
  rw [hPriv, ite_false_s3]
  change { writeCsr3 { f with mcycle := f.mcycle + 1 }.toStage3State csr
             (readReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rs1) with
           pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
  rw [hRd, hNext]

private theorem s3Fast_csrrw_refines (f f' : S3FastState) (w : BitVec 32)
    (rd rs1 : BitVec 5) (csr : BitVec 12)
    (hHf : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w)
    (hDec : decodeStage3 w = .base (.csrrw rd rs1 csr))
    (hStep : s3StepCsrrw f rd rs1 csr = some f') :
    stepStage3 f.toStage3State = f'.toStage3State ∧ S3FastInv f' := by
  unfold s3StepCsrrw at hStep
  rcases if_none_elim hStep with ⟨hrd0, hStep⟩
  have hrdEq : rd = 0#5 := beq_iff_eq.mp hrd0; subst hrdEq
  cases hCls : s3ClassifyCsrrw csr with
  | none => rw [hCls] at hStep; cases hStep
  | some dst =>
    have hCsrEq := s3ClassifyCsrrw_eq csr dst hCls
    rw [hCls] at hStep; clear hCls
    cases dst with
    | mepc =>
      dsimp only at hStep; cases hStep; subst hCsrEq
      exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_MEPC hHf hInv hw hDec rfl, writeCsr3_mepc]; rfl, hInv⟩
    | mtvec =>
      dsimp only at hStep; cases hStep; subst hCsrEq
      exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_MTVEC hHf hInv hw hDec rfl, writeCsr3_mtvec]; rfl, hInv⟩
    | satp =>
      dsimp only at hStep; cases hStep; subst hCsrEq
      exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_SATP hHf hInv hw hDec rfl, writeCsr3_satp]; rfl, hInv⟩
    | pmp0 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR0 hHf hInv hw hDec rfl, writeCsr3_pmp0 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmp1 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR1 hHf hInv hw hDec rfl, writeCsr3_pmp1 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmp2 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR2 hHf hInv hw hDec rfl, writeCsr3_pmp2 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmp3 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR3 hHf hInv hw hDec rfl, writeCsr3_pmp3 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmp4 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR4 hHf hInv hw hDec rfl, writeCsr3_pmp4 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmp5 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR5 hHf hInv hw hDec rfl, writeCsr3_pmp5 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmp6 =>
      dsimp only at hStep
      cases hCfg0 : (f.pmpcfg0 == 0#64) with
      | false => rw [hCfg0, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hCfg0, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        have hCfgEq : f.pmpcfg0 = 0#64 := beq_iff_eq.mp hCfg0
        exact ⟨by rw [s3Fast_csrrw0_step f w rs1 CSR_PMPADDR6 hHf hInv hw hDec rfl, writeCsr3_pmp6 _ hCfgEq]; rfl, ⟨hInv.1, Or.inl hCfgEq⟩⟩
    | pmpcfg0 =>
      dsimp only at hStep
      cases hLock : (f.pmpcfg0 == 0#64 && f.regs.get rs1 == STAGE3_PMPCFG0 &&
         f.pmpaddr0 == STAGE3_PMPADDR0 && f.pmpaddr1 == STAGE3_PMPADDR1 &&
         f.pmpaddr2 == STAGE3_PMPADDR2 && f.pmpaddr3 == STAGE3_PMPADDR3 &&
         f.pmpaddr4 == STAGE3_PMPADDR4 && f.pmpaddr5 == STAGE3_PMPADDR5 &&
         f.pmpaddr6 == STAGE3_PMPADDR6 && f.pmpaddr7 == STAGE3_PMPADDR7) with
      | false => rw [hLock, ite_false_s3] at hStep; cases hStep
      | true =>
        rw [hLock, ite_true_s3] at hStep; cases hStep; subst hCsrEq
        simp only [Bool.and_eq_true, beq_iff_eq] at hLock
        rcases hLock with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hCfgEq, hVal⟩, ha0⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩
        refine ⟨?_, ⟨hInv.1, Or.inr ⟨rfl, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩⟩⟩
        rw [s3Fast_csrrw0_step f w rs1 CSR_PMPCFG0 hHf hInv hw hDec rfl, hVal, writeCsr3_pmpcfg0_lock _ hCfgEq]; rfl

private theorem s3Fast_ld_refines (f f' : S3FastState) (w : BitVec 32)
    (rd rs1 : BitVec 5) (imm : BitVec 12)
    (hH : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w)
    (hDec : decodeStage3 w = .base (.ld rd rs1 imm))
    (hStep : s3StepLd f rd rs1 imm = some f') :
    stepStage3 f.toStage3State = f'.toStage3State ∧ S3FastInv f' := by
  unfold s3StepLd at hStep; dsimp only at hStep
  rcases if_none_elim hStep with ⟨hV, hEqF⟩; cases hEqF
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
  refine ⟨?_, hInv⟩
  have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
  have hNext := s3_nextPc_eq f.pcIdx hIdx
  have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
    simp [S3FastState.toStage3State, hH]
  have hRd : ∀ r, readReg3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } r = f.regs.get r :=
    fun r => readReg3_toStage3State { f with mcycle := f.mcycle + 1 } r
  have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f w hH hInv hw
  have hV1 : 0x80001000 ≤ (f.regs.get rs1 + imm.signExtend 64).toNat := hV.1
  have hV2 : (f.regs.get rs1 + imm.signExtend 64).toNat + 8 ≤ 0x80002000 := hV.2
  let stf := { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 }
  have hTr := translateStage3_mmode_eq stf (f.regs.get rs1 + imm.signExtend 64) 8 .read rfl
    (pmpAllow8Range8_mmode_of_ok stf hInv.2 (f.regs.get rs1 + imm.signExtend 64) PMP_R (Or.inr ⟨hV1, hV2⟩))
  have hDr := inDramRange8_of_bounds (f.regs.get rs1 + imm.signExtend 64)
    (Nat.le_trans (by decide) hV1) (Nat.le_trans hV2 (by decide))
  have hRead := readU64_mkPageMem_p1 f.pages (f.regs.get rs1 + imm.signExtend 64) hV1 hV2
  have hWr := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd
    (readPageU64 f.pages.p1 ((f.regs.get rs1 + imm.signExtend 64).toNat - 0x80001000))
  rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [s3ExecBody, s3DoLoad]
  rw [hRd rs1, hb, hTr]; dsimp only; rw [hDr, ite_true_s3]
  change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd (readU64 (mkPageMem f.pages) (f.regs.get rs1 + imm.signExtend 64)) with
           pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
  rw [hRead, hWr, hNext]; rfl

private theorem s3_sd_arith (n : Nat) (hLo : 0x80000000 ≤ n) (hHi : n + 8 ≤ 0x80010000) :
    n = 0x80000000 + 4096 * ((n - 0x80000000) / 4096) + (n - 0x80000000) % 4096 ∧
    (n - 0x80000000) / 4096 < 16 ∧
    ((n - 0x80000000) / 4096 = 1 → (n - 0x80000000) % 4096 + 8 ≤ 4096 → 0x80001000 ≤ n ∧ n + 8 ≤ 0x80002000) := by
  have hdm := Nat.div_add_mod (n - 0x80000000) 4096
  have hEq : n = 0x80000000 + 4096 * ((n - 0x80000000) / 4096) + (n - 0x80000000) % 4096 := by
    rw [Nat.add_assoc, hdm, Nat.add_sub_of_le hLo]
  have hLt64k : n - 0x80000000 < 16 * 4096 :=
    Nat.sub_lt_left_of_lt_add hLo (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hHi)
  have hPgLt : (n - 0x80000000) / 4096 < 16 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hLt64k
  refine ⟨hEq, hPgLt, fun h1 h2 => ?_⟩
  have hN1 : n = 0x80001000 + (n - 0x80000000) % 4096 := by
    conv => lhs; rw [hEq, h1, show 0x80000000 + 4096 * 1 = 0x80001000 by decide]
  exact ⟨hN1 ▸ Nat.le_add_right _ _, by rw [hN1, Nat.add_assoc]; exact Nat.add_le_add_left h2 0x80001000⟩

private theorem s3_mem_update_eq (f : S3FastState) (pages' : Stage3Pages)
    (mem' : BitVec 64 → BitVec 8) (pc' : BitVec 64)
    (hMem : mem' = mkPageMem pages')
    (hPc : pc' = MROM_BASE + BitVec.ofNat 64 (4 * (f.pcIdx + 1))) :
    { f.toStage3State with mcycle := f.mcycle + 1, mem := mem', pc := pc' } =
    { f with pcIdx := f.pcIdx + 1, pages := pages', mcycle := f.mcycle + 1 }.toStage3State := by
  subst hMem; subst hPc; rfl

private theorem Stage3Pages.p0_set_ne (ps : Stage3Pages) (pg : Nat) (p : Nat → BitVec 8)
    (hNe : pg ≠ 0) : (ps.set pg p).p0 = ps.p0 :=
  Stage3Pages.get_set_ne ps pg 0 p (Ne.symm hNe)

private theorem S3FastInv.with_pc (f : S3FastState) (idx : Nat) (hInv : S3FastInv f) :
    S3FastInv { f with pcIdx := idx, mcycle := f.mcycle + 1 } :=
  hInv

private theorem S3FastInv.with_pc_regs (f : S3FastState) (idx : Nat) (regs' : RegFile32)
    (hInv : S3FastInv f) :
    S3FastInv { f with pcIdx := idx, regs := regs', mcycle := f.mcycle + 1 } :=
  hInv

private theorem s3_pc_only_update_eq (f : S3FastState) (idx : Nat) (pc' : BitVec 64)
    (hPc : MROM_BASE + BitVec.ofNat 64 (4 * idx) = pc') :
    { f.toStage3State with mcycle := f.mcycle + 1, pc := pc' } =
    { f with pcIdx := idx, mcycle := f.mcycle + 1 }.toStage3State := by
  unfold S3FastState.toStage3State; rw [hPc]

private theorem s3_pc_update_eq (f : S3FastState) (regs' : RegFile32) (idx : Nat) (pc' : BitVec 64)
    (hPc : MROM_BASE + BitVec.ofNat 64 (4 * idx) = pc') :
    { f.toStage3State with regs := regs'.get, mcycle := f.mcycle + 1, pc := pc' } =
    { f with pcIdx := idx, regs := regs', mcycle := f.mcycle + 1 }.toStage3State := by
  unfold S3FastState.toStage3State; rw [hPc]

private theorem s3Fast_sd_refines (f f' : S3FastState) (w : BitVec 32)
    (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (hH : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w)
    (hDec : decodeStage3 w = .base (.sd rs1 rs2 imm))
    (hStep : s3StepSd f rs1 rs2 imm = some f') :
    stepStage3 f.toStage3State = f'.toStage3State ∧ S3FastInv f' := by
  unfold s3StepSd at hStep; dsimp only at hStep
  split at hStep
  · rename_i hOk; cases hStep
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨⟨hLo, hHi⟩, hOff⟩, hPgNe0⟩, hValid⟩, hPmpCase⟩
    have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
    have hNext := s3_nextPc_eq f.pcIdx hIdx
    have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
      simp [S3FastState.toStage3State, hH]
    have hRd : ∀ r, readReg3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } r = f.regs.get r :=
      fun r => readReg3_toStage3State { f with mcycle := f.mcycle + 1 } r
    have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f w hH hInv hw
    have ⟨hPaEq, hPgLt, hPg1Imp⟩ := s3_sd_arith (f.regs.get rs1 + imm.signExtend 64).toNat hLo hHi
    have hAllow : f.toStage3State.pmpcfg0 = 0#64 ∨
        (0x80001000 ≤ (f.regs.get rs1 + imm.signExtend 64).toNat ∧
         (f.regs.get rs1 + imm.signExtend 64).toNat + 8 ≤ 0x80002000) := by
      rcases hPmpCase with hCfg0 | hPg1
      · exact Or.inl hCfg0
      · exact Or.inr (hPg1Imp hPg1 hOff)
    refine ⟨?_, ⟨(Stage3Pages.p0_set_ne f.pages _ _ hPgNe0).trans hInv.1, hInv.2⟩⟩
    let stf := { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 }
    have hTr := translateStage3_mmode_eq stf (f.regs.get rs1 + imm.signExtend 64) 8 .write rfl
      (pmpAllow8Range8_mmode_of_ok stf hInv.2 (f.regs.get rs1 + imm.signExtend 64) PMP_W hAllow)
    have hDr := inDramRange8_of_bounds (f.regs.get rs1 + imm.signExtend 64) hLo hHi
    have hMem := mkPageMem_writeU64 f.pages (f.regs.get rs1 + imm.signExtend 64)
      (((f.regs.get rs1 + imm.signExtend 64).toNat - 0x80000000) / 4096)
      (((f.regs.get rs1 + imm.signExtend 64).toNat - 0x80000000) % 4096)
      (f.regs.get rs2) hValid hPgLt hOff hPaEq
    rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [s3ExecBody, s3DoStore]
    rw [hRd rs1, hRd rs2, hb, hTr]; dsimp only; rw [hDr, ite_true_s3]
    exact s3_mem_update_eq f _ _ _ hMem hNext
  · cases hStep

private theorem s3Fast_sb_refines (f f' : S3FastState) (w : BitVec 32)
    (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (hH : f.halted = false) (hInv : S3FastInv f) (hw : s3RomTree.get f.pcIdx = some w)
    (hDec : decodeStage3 w = .base (.sb rs1 rs2 imm))
    (hStep : s3StepSb f rs1 rs2 imm = some f') :
    stepStage3 f.toStage3State = f'.toStage3State ∧ S3FastInv f' := by
  unfold s3StepSb at hStep; dsimp only at hStep
  have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
  have hNext := s3_nextPc_eq f.pcIdx hIdx
  have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
    simp [S3FastState.toStage3State, hH]
  have hRd : ∀ r, readReg3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } r = f.regs.get r :=
    fun r => readReg3_toStage3State { f with mcycle := f.mcycle + 1 } r
  have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f w hH hInv hw
  cases hUart : (f.regs.get rs1 + imm.signExtend 64 == UART0_BASE) with
  | true =>
    rw [hUart] at hStep; dsimp only at hStep; cases hStep
    have hPaEq : f.regs.get rs1 + imm.signExtend 64 = UART0_BASE := beq_iff_eq.mp hUart
    refine ⟨?_, hInv⟩
    let stf := { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 }
    have hTr := translateStage3_mmode_eq stf UART0_BASE 1 .write rfl
      (pmpAllow8_mmode_uart_of_ok stf hInv.2)
    rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [s3ExecBody, s3DoStore, s3StoreBytePhys]
    rw [hRd rs1, hRd rs2, hb, hPaEq, hTr]; dsimp only
    change { f.toStage3State with mcycle := f.mcycle + 1, uartTx := f.uartTx ++ [(f.regs.get rs2).extractLsb' 0 8], pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
    rw [hNext]; rfl
  | false =>
    rw [hUart] at hStep; dsimp only at hStep
    rcases if_none_elim hStep with ⟨hV, hEqF⟩; cases hEqF
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
    have hV1 : 0x80001000 ≤ (f.regs.get rs1 + imm.signExtend 64).toNat := hV.1
    have hV2 : (f.regs.get rs1 + imm.signExtend 64).toNat < 0x80002000 := hV.2
    have hPaEq : (f.regs.get rs1 + imm.signExtend 64).toNat =
        0x80000000 + 4096 * 1 + ((f.regs.get rs1 + imm.signExtend 64).toNat - 0x80001000) :=
      (Nat.add_sub_of_le hV1).symm
    have hP0 : (f.pages.set 1 (pageWriteByte f.pages.p1 ((f.regs.get rs1 + imm.signExtend 64).toNat - 0x80001000) ((f.regs.get rs2).extractLsb' 0 8))).p0 = fastRomPage s3RomTree :=
      hInv.1
    refine ⟨?_, ⟨hP0, hInv.2⟩⟩
    let stf := { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 }
    have hTr := translateStage3_mmode_eq stf (f.regs.get rs1 + imm.signExtend 64) 1 .write rfl
      (pmpAllow8_mmode_vault_of_ok stf hInv.2 (f.regs.get rs1 + imm.signExtend 64) (inVault_of_bounds _ hV1 hV2) PMP_W)
    have hNotUartRng : (UART0_BASE < (f.regs.get rs1 + imm.signExtend 64) &&
        (f.regs.get rs1 + imm.signExtend 64) < UART0_BASE + 8#64) = false := by
      have hU0 : UART0_BASE.toNat = 0x10000000 := rfl
      have hU8 : (UART0_BASE + 8#64).toNat = 0x10000008 := by decide
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.lt_def, hU0, hU8]
      exact Or.inr (Nat.not_lt.mpr (Nat.le_trans (by decide) hV1))
    have hInD := inDram_of_bounds (f.regs.get rs1 + imm.signExtend 64)
      (Nat.le_trans (by decide) hV1) (Nat.lt_trans hV2 (by decide))
    have hOffLt : (f.regs.get rs1 + imm.signExtend 64).toNat - 0x80001000 < 4096 :=
      Nat.sub_lt_left_of_lt_add hV1 hV2
    have hMem := mkPageMem_writeByte f.pages (f.regs.get rs1 + imm.signExtend 64) 1
      ((f.regs.get rs1 + imm.signExtend 64).toNat - 0x80001000) ((f.regs.get rs2).extractLsb' 0 8)
      rfl (by decide) hOffLt hPaEq
    rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [s3ExecBody, s3DoStore, s3StoreBytePhys]
    rw [hRd rs1, hRd rs2, hb, hTr]; dsimp only
    rw [hUart, ite_false_s3, hNotUartRng, ite_false_s3, hInD, ite_true_s3]; dsimp only
    change { f.toStage3State with mcycle := f.mcycle + 1, mem := writeByte (mkPageMem f.pages) (f.regs.get rs1 + imm.signExtend 64) ((f.regs.get rs2).extractLsb' 0 8), pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
    rw [hMem, hNext]; rfl

private theorem s3FastStep_refines (f f' : S3FastState)
    (hInv : S3FastInv f) (hStep : s3FastStep f = some f') :
    stepStage3 f.toStage3State = f'.toStage3State ∧ S3FastInv f' := by
  unfold s3FastStep at hStep
  cases hH : f.halted with
  | true =>
    rw [hH] at hStep; dsimp only at hStep
    cases hStep
    exact ⟨stepStage3_of_halted f.toStage3State hH, hInv⟩
  | false =>
    rw [hH] at hStep; dsimp only at hStep
    unfold s3FastStepActive at hStep
    cases hw : s3RomTree.get f.pcIdx with
    | none => rw [hw] at hStep; cases hStep
    | some w =>
      rw [hw] at hStep; dsimp only at hStep; rw [s3Decode_eq] at hStep
      have hIdx := s3RomTree_get_some_lt f.pcIdx w hw
      have hNext := s3_nextPc_eq f.pcIdx hIdx
      have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
        simp [S3FastState.toStage3State, hH]
      have hRd : ∀ r, readReg3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } r = f.regs.get r :=
        fun r => readReg3_toStage3State { f with mcycle := f.mcycle + 1 } r
      cases hAlu : s3EvalAlu (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx)) f.regs (decodeStage3 w) with
      | some p =>
        rcases p with ⟨rd, v⟩
        rw [hAlu] at hStep; cases hStep
        exact ⟨s3Fast_alu_step f w rd v hH hInv hw hAlu, hInv⟩
      | none =>
        rw [hAlu] at hStep
        have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f w hH hInv hw
        cases hCls : s3ClassifyMOp (decodeStage3 w) with
        | none => rw [hCls] at hStep; cases hStep
        | some op =>
          have hDec : decodeStage3 w = op.toInstr := s3ClassifyMOp_eq (decodeStage3 w) op hCls
          rw [hCls] at hStep; clear hCls
          cases op with
          | sfenceVma rs1 rs2 =>
            dsimp only at hStep; cases hStep; refine ⟨?_, hInv⟩
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
            change { f.toStage3State with mcycle := f.mcycle + 1, pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
            rw [hNext]; rfl
          | bne rs1 rs2 off =>
            dsimp only at hStep
            cases hTake : (f.regs.get rs1 != f.regs.get rs2) with
            | true =>
              rw [hTake] at hStep; dsimp only at hStep
              rcases if_none_elim hStep with ⟨hTgt, hEqF⟩; cases hEqF
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTgt
              have hTgtEq := s3_romTarget_eq (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + off.signExtend 64) hTgt.1.1 hTgt.1.2 hTgt.2
              have hAl : jumpMisaligned (f.toStage3State.pc + off.signExtend 64) = false := s3_romTarget_aligned _ hTgt.1.1 hTgt.2
              refine ⟨?_, S3FastInv.with_pc f _ hInv⟩
              rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
              rw [hRd rs1, hRd rs2, hTake, Bool.true_and, hAl, ite_false_s3, ite_true_s3]
              exact s3_pc_only_update_eq f _ _ hTgtEq
            | false =>
              rw [hTake] at hStep; dsimp only at hStep; cases hStep
              refine ⟨?_, hInv⟩
              rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
              rw [hRd rs1, hRd rs2, hTake, Bool.false_and, ite_false_s3, ite_false_s3]
              change { f.toStage3State with mcycle := f.mcycle + 1, pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
              rw [hNext]; rfl
          | bltu rs1 rs2 off =>
            dsimp only at hStep
            cases hTake : BitVec.ult (f.regs.get rs1) (f.regs.get rs2) with
            | true =>
              rw [hTake] at hStep; dsimp only at hStep
              rcases if_none_elim hStep with ⟨hTgt, hEqF⟩; cases hEqF
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTgt
              have hTgtEq := s3_romTarget_eq (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + off.signExtend 64) hTgt.1.1 hTgt.1.2 hTgt.2
              have hAl : jumpMisaligned (f.toStage3State.pc + off.signExtend 64) = false := s3_romTarget_aligned _ hTgt.1.1 hTgt.2
              refine ⟨?_, S3FastInv.with_pc f _ hInv⟩
              rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
              rw [hRd rs1, hRd rs2, hTake, Bool.true_and, hAl, ite_false_s3, ite_true_s3]
              exact s3_pc_only_update_eq f _ _ hTgtEq
            | false =>
              rw [hTake] at hStep; dsimp only at hStep; cases hStep
              refine ⟨?_, hInv⟩
              rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
              rw [hRd rs1, hRd rs2, hTake, Bool.false_and, ite_false_s3, ite_false_s3]
              change { f.toStage3State with mcycle := f.mcycle + 1, pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
              rw [hNext]; rfl
          | jal rd off =>
            dsimp only at hStep; rcases if_none_elim hStep with ⟨hTgt, hEqF⟩; cases hEqF
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTgt
            have hTgtEq := s3_romTarget_eq (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + off.signExtend 64) hTgt.1.1 hTgt.1.2 hTgt.2
            have hAl : jumpMisaligned (f.toStage3State.pc + off.signExtend 64) = false := s3_romTarget_aligned _ hTgt.1.1 hTgt.2
            refine ⟨?_, S3FastInv.with_pc_regs f _ _ hInv⟩
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
            rw [hAl, ite_false_s3]
            have hWr := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64)
            change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64) with
                     pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + off.signExtend 64 } = _
            rw [hWr]
            exact s3_pc_update_eq f (f.regs.set rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64)) _ _ hTgtEq
          | jalr rd rs1 imm =>
            dsimp only at hStep; rcases if_none_elim hStep with ⟨hTgt, hEqF⟩; cases hEqF
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTgt
            have hTgtEq := s3_romTarget_eq ((f.regs.get rs1 + imm.signExtend 64) &&& ~~~1#64) hTgt.1.1 hTgt.1.2 hTgt.2
            refine ⟨?_, S3FastInv.with_pc_regs f _ _ hInv⟩
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
            rw [hRd rs1, s3_romTarget_aligned _ hTgt.1.1 hTgt.2, ite_false_s3]
            have hWr := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64)
            change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64) with
                     pc := (f.regs.get rs1 + imm.signExtend 64) &&& ~~~1#64 } = _
            rw [hWr]
            exact s3_pc_update_eq f (f.regs.set rd (MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64)) _ _ hTgtEq
          | ld rd rs1 imm =>
            exact s3Fast_ld_refines f f' w rd rs1 imm hH hInv hw hDec hStep
          | sd rs1 rs2 imm =>
            exact s3Fast_sd_refines f f' w rs1 rs2 imm hH hInv hw hDec hStep
          | sb rs1 rs2 imm =>
            exact s3Fast_sb_refines f f' w rs1 rs2 imm hH hInv hw hDec hStep
          | csrrw rd rs1 csr =>
            exact s3Fast_csrrw_refines f f' w rd rs1 csr hH hInv hw hDec hStep
          | csrrs rd rs1 csr =>
            dsimp only at hStep; rcases if_none_elim hStep with ⟨hrs1, hStep⟩
            have hrsEq : rs1 = 0#5 := beq_iff_eq.mp hrs1; subst hrsEq
            rcases if_some_elim hStep with ⟨hcCause, rfl⟩ | ⟨_, hStep⟩
            · have hEq : csr = CSR_MCAUSE := beq_iff_eq.mp hcCause; subst hEq
              refine ⟨?_, hInv⟩
              rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
              have hWr := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd f.mcause
              change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd f.mcause with
                       pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
              rw [hWr, hNext]; rfl
            · rcases if_some_elim hStep with ⟨hcMepc, rfl⟩ | ⟨_, hStep⟩
              · have hEq : csr = CSR_MEPC := beq_iff_eq.mp hcMepc; subst hEq
                refine ⟨?_, hInv⟩
                rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
                have hWr := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd f.mepc
                change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd f.mepc with
                         pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
                rw [hWr, hNext]; rfl
              · rcases if_none_elim hStep with ⟨hcSatp, hEqF⟩; cases hEqF
                have hEq : csr = CSR_SATP := beq_iff_eq.mp hcSatp; subst hEq
                refine ⟨?_, hInv⟩
                rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
                have hWr := writeReg3_toStage3State { f with mcycle := f.mcycle + 1 } rd f.satp
                change { writeReg3 { f with mcycle := f.mcycle + 1 }.toStage3State rd f.satp with
                         pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
                rw [hWr, hNext]; rfl
          | csrrc rd rs1 csr =>
            dsimp only at hStep; rcases if_none_elim hStep with ⟨hPre, hEqF⟩; cases hEqF
            simp only [Bool.and_eq_true, beq_iff_eq] at hPre
            rcases hPre with ⟨⟨rfl, hRsNe⟩, rfl⟩
            refine ⟨?_, hInv⟩
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
            have hPrivOk : (PRIV_M < csrMinPriv CSR_MSTATUS || ((rs1 != 0#5) && csrReadOnly CSR_MSTATUS) ||
                !csrExists CSR_MSTATUS) = false := by
              change ((false || ((rs1 != 0#5) && false)) || false) = false
              rw [Bool.and_false]; rfl
            change (if (PRIV_M < csrMinPriv CSR_MSTATUS || ((rs1 != 0#5) && csrReadOnly CSR_MSTATUS) ||
                !csrExists CSR_MSTATUS) = true then _ else _) = _
            rw [hPrivOk, ite_false_s3, hRd rs1, hRsNe, ite_true_s3, readCsr3_mstatus]
            change { writeCsr3 { f.toStage3State with mcycle := f.toStage3State.mcycle + 1 } CSR_MSTATUS
                       (f.mstatus &&& ~~~f.regs.get rs1) with
                     pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
            rw [writeCsr3_mstatus, hNext]; rfl
          | wfi =>
            dsimp only at hStep; cases hStep
            refine ⟨?_, hInv⟩
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3MOp.toInstr, s3ExecBody]
            change { f.toStage3State with mcycle := f.mcycle + 1, halted := true, pc := MROM_BASE + BitVec.ofNat 64 (4 * f.pcIdx) + 4#64 } = _
            rw [hNext]; rfl

private theorem s3FastRun_verifyTrace :
    ∀ (n : Nat) (f f' : S3FastState) (ok : Bool) (c : Nat),
      S3FastInv f → s3FastRun n f = some f' →
      verifyStage3Trace n f.toStage3State ok c = (ok, c, f'.toStage3State)
  | 0, f, f', ok, c, _, hRun => by
    simp only [s3FastRun, Option.some.injEq] at hRun
    subst hRun; rfl
  | n + 1, f, f', ok, c, hInv, hRun => by
    simp only [s3FastRun] at hRun
    cases hs : s3FastStep f with
    | none => rw [hs] at hRun; cases hRun
    | some f1 =>
      rw [hs] at hRun
      have ⟨hSt, hInv1⟩ := s3FastStep_refines f f1 hInv hs
      unfold verifyStage3Trace
      rw [hSt]
      have hCond : (f.toStage3State.privMode == PRIV_M && f1.toStage3State.privMode == PRIV_U) = false := rfl
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact s3FastRun_verifyTrace n f1 f' ok c hInv1 hRun

private theorem s3TRun_verifyTrace (n : Nat) (f f' : S3FastState) (ok : Bool) (c : Nat)
    (hInv : S3FastInv f) (hRun : s3TRun n f = some f') :
    verifyStage3Trace n f.toStage3State ok c = (ok, c, f'.toStage3State) :=
  s3FastRun_verifyTrace n f f' ok c hInv (s3TRun_eq n f ▸ hRun)

private structure S3UState where
  isDomB   : Bool
  pcIdx    : Nat
  regs     : RegFile32
  pages    : Stage3Pages
  mepc     : BitVec 64
  mcause   : BitVec 64
  mtval    : BitVec 64
  mcycle   : Nat
  mmuWalks : Nat
  uartTx   : List (BitVec 8)

private def S3UState.pc64 (u : S3UState) : BitVec 64 :=
  (if u.isDomB then 0x4000#64 else 0x2000#64) + BitVec.ofNat 64 (4 * u.pcIdx)

/-- The machine state of `u`. In `mstatus`, `MPIE` is 1: that is what `mret` leaves. The next trap copies
    `MIE = 0` into it, so in M-mode the field is 0 again (`trapToM`). -/
private def S3UState.toStage3State (u : S3UState) : Stage3State :=
  { pc       := u.pc64
  , regs     := u.regs.get
  , mem      := mkPageMem u.pages
  , pmpcfg0  := STAGE3_PMPCFG0
  , pmpaddr0 := STAGE3_PMPADDR0
  , pmpaddr1 := STAGE3_PMPADDR1
  , pmpaddr2 := STAGE3_PMPADDR2
  , pmpaddr3 := STAGE3_PMPADDR3
  , pmpaddr4 := STAGE3_PMPADDR4
  , pmpaddr5 := STAGE3_PMPADDR5
  , pmpaddr6 := STAGE3_PMPADDR6
  , pmpaddr7 := STAGE3_PMPADDR7
  , mstatus  := 0x0000000A00000080#64
  , mtvec    := 0x80000148#64
  , mepc     := u.mepc
  , mcause   := u.mcause
  , mtval    := u.mtval
  , satp     := if u.isDomB then SATP_DOMB else SATP_DOMA
  , mcycle   := u.mcycle
  , mmuWalks := u.mmuWalks
  , privMode := PRIV_U
  , uartTx   := u.uartTx
  , halted   := false
  , trapped  := false }

private def S3UState.trapToM (u : S3UState) (cause tval : BitVec 64) (walks : Nat) : S3FastState :=
  { pcIdx    := 82
  , regs     := u.regs
  , pages    := u.pages
  , pmpcfg0  := STAGE3_PMPCFG0
  , pmpaddr0 := STAGE3_PMPADDR0
  , pmpaddr1 := STAGE3_PMPADDR1
  , pmpaddr2 := STAGE3_PMPADDR2
  , pmpaddr3 := STAGE3_PMPADDR3
  , pmpaddr4 := STAGE3_PMPADDR4
  , pmpaddr5 := STAGE3_PMPADDR5
  , pmpaddr6 := STAGE3_PMPADDR6
  , pmpaddr7 := STAGE3_PMPADDR7
  , mstatus  := 0x0000000A00000000#64
  , mtvec    := 0x80000148#64
  , mepc     := u.pc64
  , mcause   := cause
  , mtval    := tval
  , satp     := if u.isDomB then SATP_DOMB else SATP_DOMA
  , mcycle   := u.mcycle + 1
  , mmuWalks := walks
  , uartTx   := u.uartTx
  , halted   := false }

/-- The page-table entries that the U-mode walks read. The rest of these six pages is not constrained. -/
private structure S3PtOk (p8 p9 pA pB pC pD : Nat → BitVec 8) : Prop where
  l2A    : readPageU64 p8 0 = PTE_DOMA_L2
  l1A    : readPageU64 p9 0 = PTE_DOMA_L1
  codeA  : readPageU64 pA 0x10 = PTE_DOMA_CODE
  dataA  : readPageU64 pA 0x18 = PTE_DOMA_DATA
  l2B    : readPageU64 pB 0 = PTE_DOMB_L2
  l1B    : readPageU64 pC 0 = PTE_DOMB_L1
  codeB  : readPageU64 pD 0x20 = PTE_DOMB_CODE
  dataB  : readPageU64 pD 0x28 = PTE_DOMB_DATA
  vaultB : readPageU64 pD 0x08 = PTE_DOMB_ADV_VAULT
  hole   : readPageU64 pD 0x18 = 0#64

/-- `tA` and `tB` are the payloads on the two code pages. -/
private structure S3UInv (tA tB : WordTree) (u : S3UState) : Prop where
  p2 : u.pages.p2 = fastRomPage tA
  p4 : u.pages.p4 = fastRomPage tB
  pt : S3PtOk u.pages.p8 u.pages.p9 u.pages.pA u.pages.pB u.pages.pC u.pages.pD

private theorem s3Fast_mret_general (f : S3FastState) (hH : f.halted = false) (hInv : S3FastInv f)
    (hw : s3RomTree.get f.pcIdx = some encMret) (hMs : f.mstatus = 0x0000000A00000000#64) :
    stepStage3 f.toStage3State =
      { f.toStage3State with
          pc := legalEpc f.mepc, privMode := PRIV_U, mstatus := 0x0000000A00000080#64, mcycle := f.mcycle + 1 } := by
  have hCond : (f.toStage3State.halted || f.toStage3State.trapped) = false := by
    simp [S3FastState.toStage3State, hH]
  have ⟨hb, ht, hd, hW⟩ := s3Fast_fetch_ready f encMret hH hInv hw
  have hDec : decodeStage3 encMret = .base .mret := rfl
  rw [stepStage3_eq_execBody _ _ _ encMret hCond hb ht hd hW, hDec]; dsimp only [s3ExecBody]
  change { f.toStage3State with
             mcycle := f.mcycle + 1,
             privMode := f.mstatus.extractLsb' 11 2,
             mstatus := mstatusMret f.mstatus,
             pc := legalEpc f.mepc } = _
  rw [hMs, show mstatusMret 0x0000000A00000000#64 = 0x0000000A00000080#64 by decide,
      show (0x0000000A00000000#64).extractLsb' 11 2 = PRIV_U by decide]

private theorem s3Fast_mret_step (f : S3FastState) (u : S3UState)
    (hH : f.halted = false) (hInv : S3FastInv f)
    (hw : s3RomTree.get f.pcIdx = some encMret)
    (hMs : f.mstatus = 0x0000000A00000000#64)
    (hU : { f.toStage3State with
              pc := legalEpc f.mepc, privMode := PRIV_U, mstatus := 0x0000000A00000080#64, mcycle := f.mcycle + 1 } =
            u.toStage3State) :
    stepStage3 f.toStage3State = u.toStage3State :=
  (s3Fast_mret_general f hH hInv hw hMs).trans hU

private theorem s3Fast_mret_verifyTrace (f : S3FastState) (u : S3UState) (c : Nat)
    (hH : f.halted = false) (hInv : S3FastInv f)
    (hw : s3RomTree.get f.pcIdx = some encMret)
    (hMs : f.mstatus = 0x0000000A00000000#64)
    (hU : { f.toStage3State with
              pc := legalEpc f.mepc, privMode := PRIV_U, mstatus := 0x0000000A00000080#64, mcycle := f.mcycle + 1 } =
            u.toStage3State)
    (hScrub : (if u.toStage3State.pc == DOMA_VA_CODE || u.toStage3State.pc == DOMB_VA_CODE then
                 allRegsZero3 u.toStage3State else scratchRegsZero3 u.toStage3State) = true) :
    verifyStage3Trace 1 f.toStage3State true c = (true, c + 1, u.toStage3State) := by
  unfold verifyStage3Trace; dsimp only; rw [s3Fast_mret_step f u hH hInv hw hMs hU]
  have hM2U : (f.toStage3State.privMode == PRIV_M && u.toStage3State.privMode == PRIV_U) = true := rfl
  rw [hM2U, ite_true_s3, hScrub]; rfl

private theorem translateStage3_sv39_l0_step (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (pte2 pte1 pte0 : BitVec 64)
    (hPriv : st.privMode = PRIV_U)
    (hSatpMode : satpMode st.satp = SATP_MODE_SV39)
    (hCan : isCanonicalSv39 va = true)
    (hPtw2 : (pmpAllow8Range st PRIV_S (((satpPpn st.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) 8 PMP_R &&
              inDramRange (((satpPpn st.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) 8) = true)
    (hRead2 : readU64 st.mem (((satpPpn st.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) = pte2)
    (h2v : (!pteValid pte2 || pteReserved pte2) = false)
    (h2l : pteIsLeaf pte2 = false)
    (hPtw1 : (pmpAllow8Range st PRIV_S (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) 8 PMP_R &&
              inDramRange (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) 8) = true)
    (hRead1 : readU64 st.mem (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) = pte1)
    (h1v : (!pteValid pte1 || pteReserved pte1) = false)
    (h1l : pteIsLeaf pte1 = false)
    (hPtw0 : (pmpAllow8Range st PRIV_S (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) 8 PMP_R &&
              inDramRange (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) 8) = true)
    (hRead0 : readU64 st.mem (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) = pte0) :
    translateStage3 st va width acc =
      (match
        (if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 then TransResult.pageFault
         else if !pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) pte0 acc then TransResult.pageFault
         else TransResult.ok ((((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
      with
      | TransResult.ok pa' =>
        if crossesPageSv39 st va width then
          if pmpAllow8 st PRIV_U pa' (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
        else if pmpAllow8Range st PRIV_U pa' width (accessToPmpMask acc) then TransResult.ok pa' else TransResult.accessFault
      | TransResult.pageFault => TransResult.pageFault
      | TransResult.accessFault => TransResult.accessFault
      | TransResult.misaligned  => TransResult.misaligned) := by
  change (match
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
        let pte2' := readU64 st.mem pteAddr2
        if !pteValid pte2' || pteReserved pte2' then TransResult.pageFault
        else if pteIsLeaf pte2' then
          if (ptePpn pte2').extractLsb' 0 18 != 0#18 then TransResult.pageFault
          else if !pteAllowsHw st.privMode mstatusSum pte2' acc then TransResult.pageFault
          else
            let ppn64 : BitVec 64 := (ptePpn pte2').zeroExtend 64 <<< 12
            TransResult.ok ((ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64))
        else
          let l1Base   : BitVec 64 := (ptePpn pte2').zeroExtend 64 <<< 12
          let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
          let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
          if !(pmpAllow8Range st PRIV_S pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
            TransResult.accessFault
          else
            let pte1' := readU64 st.mem pteAddr1
            if !pteValid pte1' || pteReserved pte1' then TransResult.pageFault
            else if pteIsLeaf pte1' then
              if (ptePpn pte1').extractLsb' 0 9 != 0#9 then TransResult.pageFault
              else if !pteAllowsHw st.privMode mstatusSum pte1' acc then TransResult.pageFault
              else
                let ppn64 : BitVec 64 := (ptePpn pte1').zeroExtend 64 <<< 12
                TransResult.ok ((ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64))
            else
              let l0Base   : BitVec 64 := (ptePpn pte1').zeroExtend 64 <<< 12
              let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
              let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
              if !(pmpAllow8Range st PRIV_S pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
                TransResult.accessFault
              else
                let pte0' := readU64 st.mem pteAddr0
                if !pteValid pte0' || pteReserved pte0' || !pteIsLeaf pte0' then TransResult.pageFault
                else if !pteAllowsHw st.privMode mstatusSum pte0' acc then TransResult.pageFault
                else
                  let ppn64 : BitVec 64 := (ptePpn pte0').zeroExtend 64 <<< 12
                  TransResult.ok ((ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)))
  with
  | TransResult.ok pa' =>
        if crossesPageSv39 st va width then
          if pmpAllow8 st st.privMode pa' (accessToPmpMask acc) then TransResult.misaligned else TransResult.accessFault
        else if pmpAllow8Range st st.privMode pa' width (accessToPmpMask acc) then TransResult.ok pa' else TransResult.accessFault
  | TransResult.pageFault => TransResult.pageFault
  | TransResult.accessFault => TransResult.accessFault
  | TransResult.misaligned  => TransResult.misaligned) = _
  rw [hPriv, hSatpMode, hCan]
  have hB1 : (PRIV_U == PRIV_M || SATP_MODE_SV39 == SATP_MODE_BARE) = false := rfl
  have hB2 : (SATP_MODE_SV39 != SATP_MODE_SV39) = false := rfl
  rw [hB1, ite_false_s3, hB2, ite_false_s3, Bool.not_true, ite_false_s3]
  dsimp only
  rw [hPtw2, Bool.not_true, ite_false_s3, hRead2, h2v, ite_false_s3, h2l, ite_false_s3]
  rw [hPtw1, Bool.not_true, ite_false_s3, hRead1, h1v, ite_false_s3, h1l, ite_false_s3]
  rw [hPtw0, Bool.not_true, ite_false_s3, hRead0]

private theorem translateStage3_sv39_leaf0 (st : Stage3State) (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (pte2 pte1 pte0 pa : BitVec 64)
    (hPriv : st.privMode = PRIV_U)
    (hSatpMode : satpMode st.satp = SATP_MODE_SV39)
    (hCan : isCanonicalSv39 va = true)
    (hPtw2 : (pmpAllow8Range st PRIV_S (((satpPpn st.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) 8 PMP_R &&
              inDramRange (((satpPpn st.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) 8) = true)
    (hRead2 : readU64 st.mem (((satpPpn st.satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) = pte2)
    (h2v : (!pteValid pte2 || pteReserved pte2) = false)
    (h2l : pteIsLeaf pte2 = false)
    (hPtw1 : (pmpAllow8Range st PRIV_S (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) 8 PMP_R &&
              inDramRange (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) 8) = true)
    (hRead1 : readU64 st.mem (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) = pte1)
    (h1v : (!pteValid pte1 || pteReserved pte1) = false)
    (h1l : pteIsLeaf pte1 = false)
    (hPtw0 : (pmpAllow8Range st PRIV_S (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) 8 PMP_R &&
              inDramRange (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) 8) = true)
    (hRead0 : readU64 st.mem (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3)) = pte0)
    (h0v : (!pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0) = false)
    (h0all : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) pte0 acc = true)
    (hPa : (((ptePpn pte0).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64) = pa)
    (hPmp : pmpAllow8Range st PRIV_U pa width (accessToPmpMask acc) = true)
    (hIn : va.toNat % 4096 + width ≤ 4096) :
    translateStage3 st va width acc = .ok pa := by
  have hX : crossesPageSv39 st va width = false := by
    unfold crossesPageSv39; rw [decide_eq_false (Nat.not_lt.mpr hIn), Bool.and_false]
  rw [translateStage3_sv39_l0_step st va width acc pte2 pte1 pte0 hPriv hSatpMode hCan
        hPtw2 hRead2 h2v h2l hPtw1 hRead1 h1v h1l hPtw0 hRead0]
  rw [h0v, ite_false_s3, h0all, Bool.not_true, ite_false_s3, hPa]; dsimp only; rw [hX, ite_false_s3, hPmp, ite_true_s3]

private theorem readU64_mkPageMem_aligned (ps : Stage3Pages) (pg off : Nat) (pa : BitVec 64)
    (hPg : pg < 16) (hOff : off + 8 ≤ 4096) (hPa : pa.toNat = 0x80000000 + 4096 * pg + off) :
    readU64 (mkPageMem ps) pa = readPageU64 (ps.get pg) off := by
  have hOffLt : off < 4096 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hOff
  have hPaLt : pa.toNat < 0x100000000 := s3_inDram_lt_u32 _ (hPa ▸ s3_pg_hi pg off hPg hOffLt)
  have hByte : ∀ k : Nat, k < 8 → mkPageMem ps (pa + BitVec.ofNat 64 k) = ps.get pg (off + k) := by
    intro k hk
    have hOffK : off + k < 4096 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hOff
    have hA : (pa + BitVec.ofNat 64 k).toNat = 0x80000000 + 4096 * pg + (off + k) := by
      rw [bv64_add_toNat_small pa k hPaLt (Nat.lt_trans hk (by decide)), hPa, Nat.add_assoc]
    have hIn := s3_inPageRange_of_bounds (pa + BitVec.ofNat 64 k) (hA ▸ s3_pg_lo pg (off + k)) (hA ▸ s3_pg_hi pg (off + k) hPg hOffK)
    have hDiv : ((pa + BitVec.ofNat 64 k).toNat - 0x80000000) / 4096 = pg := hA ▸ s3_pg_div pg (off + k) hOffK
    have hMod : ((pa + BitVec.ofNat 64 k).toNat - 0x80000000) % 4096 = off + k := hA ▸ s3_pg_mod pg (off + k) hOffK
    unfold mkPageMem; simp only [hIn, ↓reduceIte, hDiv, hMod]
  have h0 : mkPageMem ps pa = ps.get pg off := by
    have h := hByte 0 (by decide); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  exact readU64_eq_readPageU64 (mkPageMem ps) (ps.get pg) pa off h0
    (hByte 1 (by decide)) (hByte 2 (by decide)) (hByte 3 (by decide))
    (hByte 4 (by decide)) (hByte 5 (by decide)) (hByte 6 (by decide)) (hByte 7 (by decide))

private theorem pmpAllow8Range_of_stage3PmpActive (st : Stage3State) (hPmp : stage3PmpActive st)
    (priv : BitVec 2) (pa : BitVec 64) (w : Nat) (acc : BitVec 8)
    (h : pmpAllow8Range { pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
                          pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4,
                          pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 } priv pa w acc = true) :
    pmpAllow8Range st priv pa w acc = true := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8Range pmpAllow8 pmpSplitsDword8 at h ⊢
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; exact h

private theorem pmpAllow8Range_false_of_stage3PmpActive (st : Stage3State) (hPmp : stage3PmpActive st)
    (priv : BitVec 2) (pa : BitVec 64) (w : Nat) (acc : BitVec 8)
    (h : pmpAllow8Range { pmpcfg0 := STAGE3_PMPCFG0, pmpaddr0 := STAGE3_PMPADDR0, pmpaddr1 := STAGE3_PMPADDR1,
                          pmpaddr2 := STAGE3_PMPADDR2, pmpaddr3 := STAGE3_PMPADDR3, pmpaddr4 := STAGE3_PMPADDR4,
                          pmpaddr5 := STAGE3_PMPADDR5, pmpaddr6 := STAGE3_PMPADDR6, pmpaddr7 := STAGE3_PMPADDR7 } priv pa w acc = false) :
    pmpAllow8Range st priv pa w acc = false := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8Range pmpAllow8 pmpSplitsDword8 at h ⊢
  rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; exact h

private theorem s3u_readU64_p8 (ps : Stage3Pages) (h : readPageU64 ps.p8 0 = PTE_DOMA_L2) :
    readU64 (mkPageMem ps) 0x80008000#64 = PTE_DOMA_L2 :=
  (readU64_mkPageMem_aligned ps 8 0 0x80008000#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_p9 (ps : Stage3Pages) (h : readPageU64 ps.p9 0 = PTE_DOMA_L1) :
    readU64 (mkPageMem ps) 0x80009000#64 = PTE_DOMA_L1 :=
  (readU64_mkPageMem_aligned ps 9 0 0x80009000#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pA10 (ps : Stage3Pages) (h : readPageU64 ps.pA 0x10 = PTE_DOMA_CODE) :
    readU64 (mkPageMem ps) 0x8000A010#64 = PTE_DOMA_CODE :=
  (readU64_mkPageMem_aligned ps 10 0x10 0x8000A010#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pA18 (ps : Stage3Pages) (h : readPageU64 ps.pA 0x18 = PTE_DOMA_DATA) :
    readU64 (mkPageMem ps) 0x8000A018#64 = PTE_DOMA_DATA :=
  (readU64_mkPageMem_aligned ps 10 0x18 0x8000A018#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pB (ps : Stage3Pages) (h : readPageU64 ps.pB 0 = PTE_DOMB_L2) :
    readU64 (mkPageMem ps) 0x8000B000#64 = PTE_DOMB_L2 :=
  (readU64_mkPageMem_aligned ps 11 0 0x8000B000#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pC (ps : Stage3Pages) (h : readPageU64 ps.pC 0 = PTE_DOMB_L1) :
    readU64 (mkPageMem ps) 0x8000C000#64 = PTE_DOMB_L1 :=
  (readU64_mkPageMem_aligned ps 12 0 0x8000C000#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pD20 (ps : Stage3Pages) (h : readPageU64 ps.pD 0x20 = PTE_DOMB_CODE) :
    readU64 (mkPageMem ps) 0x8000D020#64 = PTE_DOMB_CODE :=
  (readU64_mkPageMem_aligned ps 13 0x20 0x8000D020#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pD28 (ps : Stage3Pages) (h : readPageU64 ps.pD 0x28 = PTE_DOMB_DATA) :
    readU64 (mkPageMem ps) 0x8000D028#64 = PTE_DOMB_DATA :=
  (readU64_mkPageMem_aligned ps 13 0x28 0x8000D028#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pD08 (ps : Stage3Pages) (h : readPageU64 ps.pD 0x08 = PTE_DOMB_ADV_VAULT) :
    readU64 (mkPageMem ps) 0x8000D008#64 = PTE_DOMB_ADV_VAULT :=
  (readU64_mkPageMem_aligned ps 13 0x08 0x8000D008#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_pD18 (ps : Stage3Pages) (h : readPageU64 ps.pD 0x18 = 0#64) :
    readU64 (mkPageMem ps) 0x8000D018#64 = 0#64 :=
  (readU64_mkPageMem_aligned ps 13 0x18 0x8000D018#64 (by decide) (by decide) rfl).trans h
private theorem s3u_readU64_p3 (ps : Stage3Pages) :
    readU64 (mkPageMem ps) 0x80003000#64 = readPageU64 ps.p3 0 :=
  readU64_mkPageMem_aligned ps 3 0 0x80003000#64 (by decide) (by decide) rfl

private theorem pmpAllow8_s3_domACode (st : Stage3State) (hPmp : stage3PmpActive st)
    (a : BitVec 64) (hLo : 0x80002000 ≤ a.toNat) (hHi : a.toNat < 0x80003000) :
    pmpAllow8 st PRIV_U a PMP_X = true := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw; rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; dsimp only
  have hR0 : (0x80000000#64).toNat = 0x80000000 := rfl
  have hR1 : (0x80000FFF#64).toNat = 0x80000FFF := rfl
  have hV0 : (0x80001000#64).toNat = 0x80001000 := rfl
  have hV1 : (0x80001FFF#64).toNat = 0x80001FFF := rfl
  have hC0 : (0x80002000#64).toNat = 0x80002000 := rfl
  have hC1 : (0x80002FFF#64).toNat = 0x80002FFF := rfl
  have h0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
    change napotMatch STAGE1_PMPADDR0 a = false; rw [stage1_napot0_iff]; unfold inMModeRom
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, hR0, hR1]
    exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hLo))
  have h1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = false := by
    change napotMatch STAGE1_PMPADDR1 a = false; rw [stage1_napot1_iff]; unfold inVault
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, hV0, hV1]
    exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hLo))
  have h2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = true := by
    change napotMatch STAGE1_PMPADDR2 a = true; rw [stage1_napot2_iff]; unfold inUCode
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hC0, hC1]
    exact ⟨hLo, Nat.le_of_lt_succ hHi⟩
  rw [h0, ite_false_s3, h1, ite_false_s3, h2, ite_true_s3]; decide

private theorem pmpAllow8_s3_domBCode (st : Stage3State) (hPmp : stage3PmpActive st)
    (a : BitVec 64) (hLo : 0x80004000 ≤ a.toNat) (hHi : a.toNat < 0x80005000) :
    pmpAllow8 st PRIV_U a PMP_X = true := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  unfold pmpAllow8 pmpAllow8Raw; rw [hcfg, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; dsimp only
  have hR0 : (0x80000000#64).toNat = 0x80000000 := rfl
  have hR1 : (0x80000FFF#64).toNat = 0x80000FFF := rfl
  have hV0 : (0x80001000#64).toNat = 0x80001000 := rfl
  have hV1 : (0x80001FFF#64).toNat = 0x80001FFF := rfl
  have hC0 : (0x80002000#64).toNat = 0x80002000 := rfl
  have hC1 : (0x80002FFF#64).toNat = 0x80002FFF := rfl
  have hD0 : (0x80003000#64).toNat = 0x80003000 := rfl
  have hD1 : (0x80003FFF#64).toNat = 0x80003FFF := rfl
  have hB0 : (0x80004000#64).toNat = 0x80004000 := rfl
  have hB1 : (0x80004FFF#64).toNat = 0x80004FFF := rfl
  have h0 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 0 8) 0#64 STAGE3_PMPADDR0 a = false := by
    change napotMatch STAGE1_PMPADDR0 a = false; rw [stage1_napot0_iff]; unfold inMModeRom
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, hR0, hR1]
    exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hLo))
  have h1 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 8 8) STAGE3_PMPADDR0 STAGE3_PMPADDR1 a = false := by
    change napotMatch STAGE1_PMPADDR1 a = false; rw [stage1_napot1_iff]; unfold inVault
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, hV0, hV1]
    exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hLo))
  have h2 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 16 8) STAGE3_PMPADDR1 STAGE3_PMPADDR2 a = false := by
    change napotMatch STAGE1_PMPADDR2 a = false; rw [stage1_napot2_iff]; unfold inUCode
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, hC0, hC1]
    exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hLo))
  have h3 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 24 8) STAGE3_PMPADDR2 STAGE3_PMPADDR3 a = false := by
    change napotMatch STAGE1_PMPADDR3 a = false; rw [stage1_napot3_iff]; unfold inUData
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, hD0, hD1]
    exact Or.inr (Nat.not_le.mpr (Nat.lt_of_lt_of_le (by decide) hLo))
  have h4 : pmpEntryMatch (STAGE3_PMPCFG0.extractLsb' 32 8) STAGE3_PMPADDR3 STAGE3_PMPADDR4 a = true := by
    change napotMatch STAGE3_PMPADDR4 a = true; rw [stage3_napot4_iff]; unfold inDomBCode
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, hB0, hB1]
    exact ⟨hLo, Nat.le_of_lt_succ hHi⟩
  rw [h0, ite_false_s3, h1, ite_false_s3, h2, ite_false_s3, h3, ite_false_s3, h4, ite_true_s3]; decide

private theorem bumpWalk_s3u (u : S3UState) (c m : Nat) :
    bumpWalk { u.toStage3State with mcycle := c, mmuWalks := m } =
    { u.toStage3State with mcycle := c, mmuWalks := m + 1 } := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    cases isB <;> unfold bumpWalk S3UState.toStage3State <;> dsimp only
    · rw [ite_false_s3, show (PRIV_U != PRIV_M && satpMode SATP_DOMA == SATP_MODE_SV39) = true by decide, ite_true_s3]
    · rw [ite_true_s3, show (PRIV_U != PRIV_M && satpMode SATP_DOMB == SATP_MODE_SV39) = true by decide, ite_true_s3]

private theorem trap3_s3u (u : S3UState) (cause tval : BitVec 64) (walks : Nat) :
    trap3 { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := walks } cause tval =
    (u.trapToM cause tval walks).toStage3State := by
  unfold trap3 S3UState.toStage3State S3UState.trapToM S3FastState.toStage3State
  dsimp only
  rw [show (0x80000148#64 != 0#64) = true by decide, ite_true_s3,
      show mstatusTrap 0x0000000A00000080#64 PRIV_U = 0x0000000A00000000#64 by decide,
      show (0x80000148#64 &&& ~~~3#64) = MROM_BASE + BitVec.ofNat 64 (4 * 82) by decide]

private theorem readU32_mkPageMem_rom (ps : Stage3Pages) (pg : Nat) (base : BitVec 64)
    (t : WordTree) (idx : Nat) (w : BitVec 32)
    (hPg : pg < 16) (hBase : base.toNat = 0x80000000 + 4096 * pg)
    (hPage : ps.get pg = fastRomPage t) (hIdx : idx < 48) (hw : t.get idx = some w) :
    readU32 (mkPageMem ps) (base + BitVec.ofNat 64 (4 * idx)) = w := by
  have hBaseLt : base.toNat < 0x100000000 :=
    s3_inDram_lt_u32 _ (hBase ▸ s3_pg_base_hi pg hPg)
  have hIdx1k : idx < 1024 := Nat.lt_trans hIdx (by decide)
  have h4iLt : 4 * idx < 4096 := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) (by decide)
  have hPc : (base + BitVec.ofNat 64 (4 * idx)).toNat = 0x80000000 + 4096 * pg + 4 * idx := by
    rw [bv64_add_toNat_small base (4 * idx) hBaseLt (Nat.lt_trans h4iLt (by decide)), hBase]
  have hPcLt : (base + BitVec.ofNat 64 (4 * idx)).toNat < 0x100000000 :=
    s3_inDram_lt_u32 _ (hPc ▸ s3_pg_hi pg (4 * idx) hPg h4iLt)
  have hByte : ∀ k : Nat, k < 4 →
      mkPageMem ps (base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) = w.extractLsb' (k * 8) 8 := by
    intro k hk
    have hOff : 4 * idx + k < 4096 := s3_fetch_byte_lt idx k hIdx1k hk
    have hA : (base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).toNat = 0x80000000 + 4096 * pg + (4 * idx + k) := by
      rw [bv64_add_toNat_small _ k hPcLt (Nat.lt_trans hk (by decide)), hPc, Nat.add_assoc]
    have hIn := s3_inPageRange_of_bounds (base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k)
      (hA ▸ s3_pg_lo pg _) (hA ▸ s3_pg_hi pg _ hPg hOff)
    have hDiv : ((base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).toNat - 0x80000000) / 4096 = pg :=
      hA ▸ s3_pg_div pg _ hOff
    have hMod : ((base + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k).toNat - 0x80000000) % 4096 = 4 * idx + k :=
      hA ▸ s3_pg_mod pg _ hOff
    unfold mkPageMem
    simp only [hIn, ↓reduceIte, hDiv, hMod, hPage, fastRomPage]
    rw [s3_word_div idx k hk, s3_word_mod idx k hk, hw]
  unfold readU32
  have h0 := hByte 0 (by decide); simp only [BitVec.add_zero] at h0
  exact (append2_congr (append2_congr (append2_congr (hByte 3 (by decide)) (hByte 2 (by decide))) (hByte 1 (by decide))) h0).trans (bv32_bytes_reassemble w)

private theorem s3u_pc_inPage2 : ∀ idx : Fin 48, (0x2000#64 + BitVec.ofNat 64 (4 * idx.val)).toNat % 4096 + 4 ≤ 4096 := by
  decide +kernel

private theorem s3u_pc_inPage4 : ∀ idx : Fin 48, (0x4000#64 + BitVec.ofNat 64 (4 * idx.val)).toNat % 4096 + 4 ≤ 4096 := by
  decide +kernel

private theorem s3u_domA_pc_facts : ∀ idx : Fin 48,
    isCanonicalSv39 (0x2000#64 + BitVec.ofNat 64 (4 * idx.val)) = true ∧
    (0x2000#64 + BitVec.ofNat 64 (4 * idx.val)).extractLsb' 30 9 = 0#9 ∧
    (0x2000#64 + BitVec.ofNat 64 (4 * idx.val)).extractLsb' 21 9 = 0#9 ∧
    (0x2000#64 + BitVec.ofNat 64 (4 * idx.val)).extractLsb' 12 9 = 2#9 ∧
    ((((ptePpn PTE_DOMA_CODE).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) |||
      ((0x2000#64 + BitVec.ofNat 64 (4 * idx.val)) &&& 0xFFF#64)) =
      0x80002000#64 + BitVec.ofNat 64 (4 * idx.val) ∧
    inDramRange (0x80002000#64 + BitVec.ofNat 64 (4 * idx.val)) 4 = true := by
  decide +kernel

private theorem s3u_domA_fetch_ready (tA tB : WordTree) (u : S3UState) (w : BitVec 32)
    (hB : u.isDomB = false) (hInv : S3UInv tA tB u) (hIdx : u.pcIdx < 48)
    (hw : tA.get u.pcIdx = some w) :
    let stf := bumpWalk { u.toStage3State with mcycle := u.toStage3State.mcycle + 1 }
    stf = { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } ∧
    translateStage3 stf u.pc64 4 .exec = .ok (0x80002000#64 + BitVec.ofNat 64 (4 * u.pcIdx)) ∧
    inDramRange (0x80002000#64 + BitVec.ofNat 64 (4 * u.pcIdx)) 4 = true ∧
    readU32 stf.mem (0x80002000#64 + BitVec.ofNat 64 (4 * u.pcIdx)) = w := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    dsimp only at hB hIdx hw; subst hB
    have hBump : bumpWalk { S3UState.toStage3State ⟨false, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with
                            mcycle := (S3UState.toStage3State ⟨false, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩).mcycle + 1 } =
        { S3UState.toStage3State ⟨false, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := mcycle + 1, mmuWalks := mmuWalks + 1 } :=
      bumpWalk_s3u ⟨false, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ (mcycle + 1) mmuWalks
    have hVaF : isCanonicalSv39 (0x2000#64 + BitVec.ofNat 64 (4 * idx)) = true ∧
        (0x2000#64 + BitVec.ofNat 64 (4 * idx)).extractLsb' 30 9 = 0#9 ∧
        (0x2000#64 + BitVec.ofNat 64 (4 * idx)).extractLsb' 21 9 = 0#9 ∧
        (0x2000#64 + BitVec.ofNat 64 (4 * idx)).extractLsb' 12 9 = 2#9 ∧
        ((((ptePpn PTE_DOMA_CODE).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) |||
          ((0x2000#64 + BitVec.ofNat 64 (4 * idx)) &&& 0xFFF#64)) =
          0x80002000#64 + BitVec.ofNat 64 (4 * idx) ∧
        inDramRange (0x80002000#64 + BitVec.ofNat 64 (4 * idx)) 4 = true :=
      s3u_domA_pc_facts ⟨idx, hIdx⟩
    let stf := { S3UState.toStage3State ⟨false, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := mcycle + 1, mmuWalks := mmuWalks + 1 }
    have hPmpAct : stage3PmpActive stf := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hPaNat : (0x80002000#64 + BitVec.ofNat 64 (4 * idx)).toNat = 0x80002000 + 4 * idx :=
      bv64_add_toNat_small 0x80002000#64 (4 * idx) (by decide) (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) (by decide))
    have hPaLt : (0x80002000#64 + BitVec.ofNat 64 (4 * idx)).toNat < 0x100000000 :=
      hPaNat ▸ Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) 0x80002000) (by decide)
    have hIdx1k : idx < 1024 := Nat.lt_trans hIdx (by decide)
    have hPmp4 : pmpAllow8Range stf PRIV_U (0x80002000#64 + BitVec.ofNat 64 (4 * idx)) 4 PMP_X = true := by
      have hB : ∀ k : Nat, k < 4 → pmpAllow8 stf PRIV_U (0x80002000#64 + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) PMP_X = true := by
        intro k hk
        have hAdd := add_bv64_toNat_small (0x80002000#64 + BitVec.ofNat 64 (4 * idx)) k hPaLt (Nat.lt_trans hk (by decide))
        rw [hPaNat, Nat.add_assoc] at hAdd
        exact pmpAllow8_s3_domACode stf hPmpAct _ (hAdd ▸ Nat.le_add_right _ _)
          (hAdd ▸ Nat.add_lt_add_left (s3_fetch_byte_lt idx k hIdx1k hk) 0x80002000)
      unfold pmpAllow8Range
      have b0 := hB 0 (by decide); simp only [BitVec.add_zero] at b0
      simp only [b0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide), Bool.and_true]
    have ha2 : ((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x80008000#64 := by decide
    have ha1 : ((ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x80009000#64 := by decide
    have ha0 : ((ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12) + ((2#9).zeroExtend 64 <<< 3) = 0x8000A010#64 := by decide
    have hInPg : (0x2000#64 + BitVec.ofNat 64 (4 * idx)).toNat % 4096 + 4 ≤ 4096 := s3u_pc_inPage2 ⟨idx, hIdx⟩
    have hTr : translateStage3 stf (0x2000#64 + BitVec.ofNat 64 (4 * idx)) 4 .exec =
        .ok (0x80002000#64 + BitVec.ofNat 64 (4 * idx)) := by
      refine translateStage3_sv39_leaf0 stf _ 4 .exec PTE_DOMA_L2 PTE_DOMA_L1 PTE_DOMA_CODE _
        rfl (by change satpMode SATP_DOMA = _; decide) hVaF.1 ?_ ?_ (by decide) (by decide)
        ?_ ?_ (by decide) (by decide)
        ?_ ?_ (by decide) (by change pteAllowsHw PRIV_U ((0x0000000A00000080#64).getLsbD 18) PTE_DOMA_CODE .exec = true; decide)
        hVaF.2.2.2.2.1 hPmp4 hInPg
      · change (pmpAllow8Range stf PRIV_S (((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + _) 8 PMP_R &&
                inDramRange (((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + _) 8) = true
        rw [hVaF.2.1, ha2]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive stf hPmpAct PRIV_S 0x80008000#64 8 PMP_R (by decide), by decide⟩
      · change readU64 (mkPageMem pages) (((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + _) = PTE_DOMA_L2
        rw [hVaF.2.1, ha2]; exact s3u_readU64_p8 pages hInv.pt.l2A
      · rw [hVaF.2.2.1, ha1]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive stf hPmpAct PRIV_S 0x80009000#64 8 PMP_R (by decide), by decide⟩
      · change readU64 (mkPageMem pages) _ = PTE_DOMA_L1
        rw [hVaF.2.2.1, ha1]; exact s3u_readU64_p9 pages hInv.pt.l1A
      · rw [hVaF.2.2.2.1, ha0]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive stf hPmpAct PRIV_S 0x8000A010#64 8 PMP_R (by decide), by decide⟩
      · change readU64 (mkPageMem pages) _ = PTE_DOMA_CODE
        rw [hVaF.2.2.2.1, ha0]; exact s3u_readU64_pA10 pages hInv.pt.codeA
    have hDr : inDramRange (0x80002000#64 + BitVec.ofNat 64 (4 * idx)) 4 = true := hVaF.2.2.2.2.2
    have hW : readU32 (mkPageMem pages) (0x80002000#64 + BitVec.ofNat 64 (4 * idx)) = w :=
      readU32_mkPageMem_rom pages 2 0x80002000#64 tA idx w (by decide) rfl hInv.p2 hIdx hw
    exact ⟨hBump, by rw [hBump]; exact hTr, hDr, by rw [hBump]; exact hW⟩

private theorem s3u_domB_pc_facts : ∀ idx : Fin 48,
    isCanonicalSv39 (0x4000#64 + BitVec.ofNat 64 (4 * idx.val)) = true ∧
    (0x4000#64 + BitVec.ofNat 64 (4 * idx.val)).extractLsb' 30 9 = 0#9 ∧
    (0x4000#64 + BitVec.ofNat 64 (4 * idx.val)).extractLsb' 21 9 = 0#9 ∧
    (0x4000#64 + BitVec.ofNat 64 (4 * idx.val)).extractLsb' 12 9 = 4#9 ∧
    ((((ptePpn PTE_DOMB_CODE).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) |||
      ((0x4000#64 + BitVec.ofNat 64 (4 * idx.val)) &&& 0xFFF#64)) =
      0x80004000#64 + BitVec.ofNat 64 (4 * idx.val) ∧
    inDramRange (0x80004000#64 + BitVec.ofNat 64 (4 * idx.val)) 4 = true := by
  decide +kernel

private theorem s3u_domB_fetch_ready (tA tB : WordTree) (u : S3UState) (w : BitVec 32)
    (hB : u.isDomB = true) (hInv : S3UInv tA tB u) (hIdx : u.pcIdx < 48)
    (hw : tB.get u.pcIdx = some w) :
    let stf := bumpWalk { u.toStage3State with mcycle := u.toStage3State.mcycle + 1 }
    stf = { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } ∧
    translateStage3 stf u.pc64 4 .exec = .ok (0x80004000#64 + BitVec.ofNat 64 (4 * u.pcIdx)) ∧
    inDramRange (0x80004000#64 + BitVec.ofNat 64 (4 * u.pcIdx)) 4 = true ∧
    readU32 stf.mem (0x80004000#64 + BitVec.ofNat 64 (4 * u.pcIdx)) = w := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    dsimp only at hB hIdx hw; subst hB
    have hBump : bumpWalk { S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with
                            mcycle := (S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩).mcycle + 1 } =
        { S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := mcycle + 1, mmuWalks := mmuWalks + 1 } :=
      bumpWalk_s3u ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ (mcycle + 1) mmuWalks
    have hVaF : isCanonicalSv39 (0x4000#64 + BitVec.ofNat 64 (4 * idx)) = true ∧
        (0x4000#64 + BitVec.ofNat 64 (4 * idx)).extractLsb' 30 9 = 0#9 ∧
        (0x4000#64 + BitVec.ofNat 64 (4 * idx)).extractLsb' 21 9 = 0#9 ∧
        (0x4000#64 + BitVec.ofNat 64 (4 * idx)).extractLsb' 12 9 = 4#9 ∧
        ((((ptePpn PTE_DOMB_CODE).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) |||
          ((0x4000#64 + BitVec.ofNat 64 (4 * idx)) &&& 0xFFF#64)) =
          0x80004000#64 + BitVec.ofNat 64 (4 * idx) ∧
        inDramRange (0x80004000#64 + BitVec.ofNat 64 (4 * idx)) 4 = true :=
      s3u_domB_pc_facts ⟨idx, hIdx⟩
    let stf := { S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := mcycle + 1, mmuWalks := mmuWalks + 1 }
    have hPmpAct : stage3PmpActive stf := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hPaNat : (0x80004000#64 + BitVec.ofNat 64 (4 * idx)).toNat = 0x80004000 + 4 * idx :=
      bv64_add_toNat_small 0x80004000#64 (4 * idx) (by decide) (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) (by decide))
    have hPaLt : (0x80004000#64 + BitVec.ofNat 64 (4 * idx)).toNat < 0x100000000 :=
      hPaNat ▸ Nat.lt_trans (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hIdx (by decide)) 0x80004000) (by decide)
    have hIdx1k : idx < 1024 := Nat.lt_trans hIdx (by decide)
    have hPmp4 : pmpAllow8Range stf PRIV_U (0x80004000#64 + BitVec.ofNat 64 (4 * idx)) 4 PMP_X = true := by
      have hB : ∀ k : Nat, k < 4 → pmpAllow8 stf PRIV_U (0x80004000#64 + BitVec.ofNat 64 (4 * idx) + BitVec.ofNat 64 k) PMP_X = true := by
        intro k hk
        have hAdd := add_bv64_toNat_small (0x80004000#64 + BitVec.ofNat 64 (4 * idx)) k hPaLt (Nat.lt_trans hk (by decide))
        rw [hPaNat, Nat.add_assoc] at hAdd
        exact pmpAllow8_s3_domBCode stf hPmpAct _ (hAdd ▸ Nat.le_add_right _ _)
          (hAdd ▸ Nat.add_lt_add_left (s3_fetch_byte_lt idx k hIdx1k hk) 0x80004000)
      unfold pmpAllow8Range
      have b0 := hB 0 (by decide); simp only [BitVec.add_zero] at b0
      simp only [b0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide), Bool.and_true]
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + ((0#9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    have ha0 : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + ((4#9).zeroExtend 64 <<< 3) = 0x8000D020#64 := by decide
    have hInPg : (0x4000#64 + BitVec.ofNat 64 (4 * idx)).toNat % 4096 + 4 ≤ 4096 := s3u_pc_inPage4 ⟨idx, hIdx⟩
    have hTr : translateStage3 stf (0x4000#64 + BitVec.ofNat 64 (4 * idx)) 4 .exec =
        .ok (0x80004000#64 + BitVec.ofNat 64 (4 * idx)) := by
      refine translateStage3_sv39_leaf0 stf _ 4 .exec PTE_DOMB_L2 PTE_DOMB_L1 PTE_DOMB_CODE _
        rfl (by change satpMode SATP_DOMB = _; decide) hVaF.1 ?_ ?_ (by decide) (by decide)
        ?_ ?_ (by decide) (by decide)
        ?_ ?_ (by decide) (by change pteAllowsHw PRIV_U ((0x0000000A00000080#64).getLsbD 18) PTE_DOMB_CODE .exec = true; decide)
        hVaF.2.2.2.2.1 hPmp4 hInPg
      · change (pmpAllow8Range stf PRIV_S (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8 PMP_R &&
                inDramRange (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8) = true
        rw [hVaF.2.1, ha2]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive stf hPmpAct PRIV_S 0x8000B000#64 8 PMP_R (by decide), by decide⟩
      · change readU64 (mkPageMem pages) (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) = PTE_DOMB_L2
        rw [hVaF.2.1, ha2]; exact s3u_readU64_pB pages hInv.pt.l2B
      · rw [hVaF.2.2.1, ha1]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive stf hPmpAct PRIV_S 0x8000C000#64 8 PMP_R (by decide), by decide⟩
      · change readU64 (mkPageMem pages) _ = PTE_DOMB_L1
        rw [hVaF.2.2.1, ha1]; exact s3u_readU64_pC pages hInv.pt.l1B
      · rw [hVaF.2.2.2.1, ha0]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive stf hPmpAct PRIV_S 0x8000D020#64 8 PMP_R (by decide), by decide⟩
      · change readU64 (mkPageMem pages) _ = PTE_DOMB_CODE
        rw [hVaF.2.2.2.1, ha0]; exact s3u_readU64_pD20 pages hInv.pt.codeB
    have hDr : inDramRange (0x80004000#64 + BitVec.ofNat 64 (4 * idx)) 4 = true := hVaF.2.2.2.2.2
    have hW : readU32 (mkPageMem pages) (0x80004000#64 + BitVec.ofNat 64 (4 * idx)) = w :=
      readU32_mkPageMem_rom pages 4 0x80004000#64 tB idx w (by decide) rfl hInv.p4 hIdx hw
    exact ⟨hBump, by rw [hBump]; exact hTr, hDr, by rw [hBump]; exact hW⟩

private theorem s3u_translate_domA_data (u : S3UState) (hB : u.isDomB = false) (tA tB : WordTree) (hInv : S3UInv tA tB u)
    (acc : MemAccess) (hAcc : acc = .read ∨ acc = .write) (c m : Nat) :
    translateStage3 { u.toStage3State with mcycle := c, mmuWalks := m } 0x3000#64 8 acc = .ok 0x80003000#64 := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    dsimp only at hB; subst hB
    let st := { S3UState.toStage3State ⟨false, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := c, mmuWalks := m }
    have hPmpAct : stage3PmpActive st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ha2 : ((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + (((0x3000#64).extractLsb' 30 9).zeroExtend 64 <<< 3) = 0x80008000#64 := by decide
    have ha1 : ((ptePpn PTE_DOMA_L2).zeroExtend 64 <<< 12) + (((0x3000#64).extractLsb' 21 9).zeroExtend 64 <<< 3) = 0x80009000#64 := by decide
    have ha0 : ((ptePpn PTE_DOMA_L1).zeroExtend 64 <<< 12) + (((0x3000#64).extractLsb' 12 9).zeroExtend 64 <<< 3) = 0x8000A018#64 := by decide
    refine translateStage3_sv39_leaf0 st 0x3000#64 8 acc PTE_DOMA_L2 PTE_DOMA_L1 PTE_DOMA_DATA 0x80003000#64
      rfl (by change satpMode SATP_DOMA = _; decide) (by decide) ?_ ?_ (by decide) (by decide)
      ?_ ?_ (by decide) (by decide)
      ?_ ?_ (by decide) ?_ (by decide) ?_ (by decide)
    · change (pmpAllow8Range st PRIV_S (((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + _) 8 PMP_R &&
              inDramRange (((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + _) 8) = true
      rw [ha2]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x80008000#64 8 PMP_R (by decide), by decide⟩
    · change readU64 (mkPageMem pages) (((satpPpn SATP_DOMA).zeroExtend 64 <<< 12) + _) = PTE_DOMA_L2
      rw [ha2]; exact s3u_readU64_p8 pages hInv.pt.l2A
    · rw [ha1]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x80009000#64 8 PMP_R (by decide), by decide⟩
    · change readU64 (mkPageMem pages) _ = PTE_DOMA_L1; rw [ha1]; exact s3u_readU64_p9 pages hInv.pt.l1A
    · rw [ha0]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000A018#64 8 PMP_R (by decide), by decide⟩
    · change readU64 (mkPageMem pages) _ = PTE_DOMA_DATA; rw [ha0]; exact s3u_readU64_pA18 pages hInv.pt.dataA
    · rcases hAcc with rfl | rfl <;> (change pteAllowsHw PRIV_U ((0x0000000A00000080#64).getLsbD 18) PTE_DOMA_DATA _ = true; decide)
    · rcases hAcc with rfl | rfl
      · exact pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_U 0x80003000#64 8 PMP_R (by decide)
      · exact pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_U 0x80003000#64 8 PMP_W (by decide)

private theorem s3u_translate_domB_data_w (u : S3UState) (hB : u.isDomB = true) (tA tB : WordTree) (hInv : S3UInv tA tB u) (c m : Nat) :
    translateStage3 { u.toStage3State with mcycle := c, mmuWalks := m } 0x5000#64 8 .write = .ok 0x80005000#64 := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    dsimp only at hB; subst hB
    let st := { S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := c, mmuWalks := m }
    have hPmpAct : stage3PmpActive st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + (((0x5000#64).extractLsb' 30 9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + (((0x5000#64).extractLsb' 21 9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    have ha0 : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + (((0x5000#64).extractLsb' 12 9).zeroExtend 64 <<< 3) = 0x8000D028#64 := by decide
    refine translateStage3_sv39_leaf0 st 0x5000#64 8 .write PTE_DOMB_L2 PTE_DOMB_L1 PTE_DOMB_DATA 0x80005000#64
      rfl (by change satpMode SATP_DOMB = _; decide) (by decide) ?_ ?_ (by decide) (by decide)
      ?_ ?_ (by decide) (by decide)
      ?_ ?_ (by decide) (by change pteAllowsHw PRIV_U ((0x0000000A00000080#64).getLsbD 18) PTE_DOMB_DATA .write = true; decide) (by decide)
      (pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_U 0x80005000#64 8 PMP_W (by decide)) (by decide)
    · change (pmpAllow8Range st PRIV_S (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8 PMP_R &&
              inDramRange (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8) = true
      rw [ha2]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000B000#64 8 PMP_R (by decide), by decide⟩
    · change readU64 (mkPageMem pages) (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) = PTE_DOMB_L2
      rw [ha2]; exact s3u_readU64_pB pages hInv.pt.l2B
    · rw [ha1]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000C000#64 8 PMP_R (by decide), by decide⟩
    · change readU64 (mkPageMem pages) _ = PTE_DOMB_L1; rw [ha1]; exact s3u_readU64_pC pages hInv.pt.l1B
    · rw [ha0]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000D028#64 8 PMP_R (by decide), by decide⟩
    · change readU64 (mkPageMem pages) _ = PTE_DOMB_DATA; rw [ha0]; exact s3u_readU64_pD28 pages hInv.pt.dataB

private theorem s3u_translate_domB_cross (u : S3UState) (hB : u.isDomB = true) (tA tB : WordTree) (hInv : S3UInv tA tB u) (c m : Nat) :
    translateStage3 { u.toStage3State with mcycle := c, mmuWalks := m } 0x3000#64 8 .read = .pageFault := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    dsimp only at hB; subst hB
    let st := { S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := c, mmuWalks := m }
    have hPmpAct : stage3PmpActive st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + (((0x3000#64).extractLsb' 30 9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + (((0x3000#64).extractLsb' 21 9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    have ha0 : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + (((0x3000#64).extractLsb' 12 9).zeroExtend 64 <<< 3) = 0x8000D018#64 := by decide
    have hStep := translateStage3_sv39_l0_step st 0x3000#64 8 .read PTE_DOMB_L2 PTE_DOMB_L1 0#64
      rfl (by change satpMode SATP_DOMB = _; decide) (by decide)
      (by change (pmpAllow8Range st PRIV_S (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8 PMP_R &&
                  inDramRange (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8) = true
          rw [ha2]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000B000#64 8 PMP_R (by decide), by decide⟩)
      (by change readU64 (mkPageMem pages) (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) = PTE_DOMB_L2
          rw [ha2]; exact s3u_readU64_pB pages hInv.pt.l2B)
      (by decide) (by decide)
      (by rw [ha1]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000C000#64 8 PMP_R (by decide), by decide⟩)
      (by change readU64 (mkPageMem pages) _ = PTE_DOMB_L1; rw [ha1]; exact s3u_readU64_pC pages hInv.pt.l1B)
      (by decide) (by decide)
      (by rw [ha0]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000D018#64 8 PMP_R (by decide), by decide⟩)
      (by change readU64 (mkPageMem pages) _ = 0#64; rw [ha0]; exact s3u_readU64_pD18 pages hInv.pt.hole)
    rw [hStep, show (!pteValid 0#64 || pteReserved 0#64 || !pteIsLeaf 0#64) = true by decide, ite_true_s3]

private theorem s3u_translate_domB_vault (u : S3UState) (hB : u.isDomB = true) (tA tB : WordTree) (hInv : S3UInv tA tB u) (c m : Nat) :
    translateStage3 { u.toStage3State with mcycle := c, mmuWalks := m } 0x1000#64 8 .read = .accessFault := by
  cases u with
  | mk isB idx regs pages mepc mcause mtval mcycle mmuWalks uartTx =>
    dsimp only at hB; subst hB
    let st := { S3UState.toStage3State ⟨true, idx, regs, pages, mepc, mcause, mtval, mcycle, mmuWalks, uartTx⟩ with mcycle := c, mmuWalks := m }
    have hPmpAct : stage3PmpActive st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have ha2 : ((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + (((0x1000#64).extractLsb' 30 9).zeroExtend 64 <<< 3) = 0x8000B000#64 := by decide
    have ha1 : ((ptePpn PTE_DOMB_L2).zeroExtend 64 <<< 12) + (((0x1000#64).extractLsb' 21 9).zeroExtend 64 <<< 3) = 0x8000C000#64 := by decide
    have ha0 : ((ptePpn PTE_DOMB_L1).zeroExtend 64 <<< 12) + (((0x1000#64).extractLsb' 12 9).zeroExtend 64 <<< 3) = 0x8000D008#64 := by decide
    have hStep := translateStage3_sv39_l0_step st 0x1000#64 8 .read PTE_DOMB_L2 PTE_DOMB_L1 PTE_DOMB_ADV_VAULT
      rfl (by change satpMode SATP_DOMB = _; decide) (by decide)
      (by change (pmpAllow8Range st PRIV_S (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8 PMP_R &&
                  inDramRange (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) 8) = true
          rw [ha2]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000B000#64 8 PMP_R (by decide), by decide⟩)
      (by change readU64 (mkPageMem pages) (((satpPpn SATP_DOMB).zeroExtend 64 <<< 12) + _) = PTE_DOMB_L2
          rw [ha2]; exact s3u_readU64_pB pages hInv.pt.l2B)
      (by decide) (by decide)
      (by rw [ha1]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000C000#64 8 PMP_R (by decide), by decide⟩)
      (by change readU64 (mkPageMem pages) _ = PTE_DOMB_L1; rw [ha1]; exact s3u_readU64_pC pages hInv.pt.l1B)
      (by decide) (by decide)
      (by rw [ha0]; exact Bool.and_eq_true _ _ |>.mpr ⟨pmpAllow8Range_of_stage3PmpActive st hPmpAct PRIV_S 0x8000D008#64 8 PMP_R (by decide), by decide⟩)
      (by change readU64 (mkPageMem pages) _ = PTE_DOMB_ADV_VAULT; rw [ha0]; exact s3u_readU64_pD08 pages hInv.pt.vaultB)
    have hPa : (((ptePpn PTE_DOMB_ADV_VAULT).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (0x1000#64 &&& 0xFFF#64) = 0x80001000#64 := by decide
    have hDeny : pmpAllow8Range st PRIV_U 0x80001000#64 8 (accessToPmpMask .read) = false :=
      pmpAllow8Range_false_of_stage3PmpActive st hPmpAct PRIV_U 0x80001000#64 8 PMP_R (by decide)
    have hAll : pteAllowsHw PRIV_U (st.mstatus.getLsbD 18) PTE_DOMB_ADV_VAULT .read = true := by
      change pteAllowsHw PRIV_U ((0x0000000A00000080#64).getLsbD 18) PTE_DOMB_ADV_VAULT .read = true
      decide
    rw [hStep, show (!pteValid PTE_DOMB_ADV_VAULT || pteReserved PTE_DOMB_ADV_VAULT || !pteIsLeaf PTE_DOMB_ADV_VAULT) = false by decide,
        ite_false_s3, hAll, Bool.not_true, ite_false_s3, hPa]; dsimp only
    have hX : crossesPageSv39 st 0x1000#64 8 = false := by
      unfold crossesPageSv39
      rw [show decide (4096 < (0x1000#64).toNat % 4096 + 8) = false by decide, Bool.and_false]
    rw [hX, ite_false_s3, hDeny, ite_false_s3]

private inductive S3UOp
  | sd (rs1 rs2 : BitVec 5) (imm12 : BitVec 12)
  | ld (rd rs1 : BitVec 5) (imm12 : BitVec 12)
  | ecall
  | ebreak

private def S3UOp.toInstr : S3UOp → Stage3Instr
  | .sd a b c   => .base (.sd a b c)
  | .ld a b c   => .base (.ld a b c)
  | .ecall      => .base .ecall
  | .ebreak     => .base .ebreak

private def s3ClassifyUOp : Stage3Instr → Option S3UOp
  | .base (.sd a b c)   => some (.sd a b c)
  | .base (.ld a b c)   => some (.ld a b c)
  | .base .ecall        => some .ecall
  | .base .ebreak       => some .ebreak
  | _                   => none

private theorem s3ClassifyUOp_eq (ins : Stage3Instr) (op : S3UOp)
    (h : s3ClassifyUOp ins = some op) : ins = op.toInstr := by
  have key : ∀ ins : Stage3Instr, match s3ClassifyUOp ins with | none => True | some op => ins = op.toInstr := by
    intro ins
    cases ins with
    | base b => cases b <;> first | exact trivial | exact rfl
    | _ => first | exact trivial | exact rfl
  have k := key ins
  rw [h] at k; exact k

/-- One U-mode cycle with the payloads `tA` and `tB`: a register instruction, one of the four memory
    accesses that the payloads make, `ecall` or `ebreak`. The result is a U-mode state, or the M-mode
    state after a trap. -/
private def s3UStep (tA tB : WordTree) (u : S3UState) : Option (Sum S3UState S3FastState) :=
  match (if u.pcIdx < 48 then (if u.isDomB then tB else tA).get u.pcIdx else none) with
  | none => none
  | some w =>
    match s3EvalAlu u.pc64 u.regs (s3Decode w) with
    | some (rd, v) =>
      some (.inl { u with pcIdx := u.pcIdx + 1, regs := u.regs.set rd v,
                          mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 })
    | none =>
      match s3ClassifyUOp (s3Decode w) with
      | none => none
      | some (.sd rs1 rs2 imm12) =>
        let va := u.regs.get rs1 + imm12.signExtend 64
        if !u.isDomB && va == 0x3000#64 then
          some (.inl { u with pcIdx := u.pcIdx + 1, pages := u.pages.set 3 (pageWriteU64 u.pages.p3 0 (u.regs.get rs2)),
                              mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 2 })
        else if u.isDomB && va == 0x5000#64 then
          some (.inl { u with pcIdx := u.pcIdx + 1, pages := u.pages.set 5 (pageWriteU64 u.pages.p5 0 (u.regs.get rs2)),
                              mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 2 })
        else none
      | some (.ld rd rs1 imm12) =>
        let va := u.regs.get rs1 + imm12.signExtend 64
        if !u.isDomB && va == 0x3000#64 then
          some (.inl { u with pcIdx := u.pcIdx + 1, regs := u.regs.set rd (readPageU64 u.pages.p3 0),
                              mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 2 })
        else if u.isDomB && va == 0x3000#64 then
          some (.inr (u.trapToM CAUSE_LOAD_PAGE_FAULT 0x3000#64 (u.mmuWalks + 2)))
        else if u.isDomB && va == 0x1000#64 then
          some (.inr (u.trapToM CAUSE_LOAD_FAULT 0x1000#64 (u.mmuWalks + 2)))
        else none
      | some .ecall =>
        some (.inr (u.trapToM CAUSE_ECALL_U 0#64 (u.mmuWalks + 1)))
      | some .ebreak =>
        some (.inr (u.trapToM CAUSE_BREAKPOINT 0#64 (u.mmuWalks + 1)))

private def s3URun (tA tB : WordTree) : Nat → S3UState → Option S3FastState
  | 0, _ => none
  | 1, u =>
    match s3UStep tA tB u with
    | some (.inr f) => some f
    | _ => none
  | n + 2, u =>
    match s3UStep tA tB u with
    | some (.inl u') => s3URun tA tB (n + 1) u'
    | _ => none

private theorem s3u_nextPc_eq (isB : Bool) (idx : Nat) :
    (if isB then 0x4000#64 else 0x2000#64) + BitVec.ofNat 64 (4 * idx) + 4#64 =
    (if isB then 0x4000#64 else 0x2000#64) + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]

private theorem s3u_writeReg_eq (u : S3UState) (rd : BitVec 5) (v : BitVec 64) (idx' : Nat)
    (hPc : u.pc64 + 4#64 = (if u.isDomB then 0x4000#64 else 0x2000#64) + BitVec.ofNat 64 (4 * idx')) :
    { writeReg3 { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } rd v with
      pc := u.pc64 + 4#64 } =
    { u with pcIdx := idx', regs := u.regs.set rd v, mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 }.toStage3State := by
  have hWr : writeReg3 { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } rd v =
      { u.toStage3State with regs := (u.regs.set rd v).get, mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } := by
    unfold writeReg3 S3UState.toStage3State
    by_cases hrd0 : rd = 0#5
    · subst hrd0; simp [RegFile32.set]
    · have hrd0b : (rd == 0#5) = false := beq_false_of_ne hrd0
      simp only [hrd0b, Bool.false_eq_true, ↓reduceIte, RegFile32.set]
      congr 1; funext k; unfold RegFile32.get
      by_cases hk0 : k = 0#5
      · subst hk0; simp [beq_false_of_ne (Ne.symm hrd0)]
      · have hk0b : (k == 0#5) = false := beq_false_of_ne hk0
        simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hkr : k = rd
        · subst hkr; simp [RegFile32.getRaw_setRaw_self]
        · simp only [beq_false_of_ne hkr, Bool.false_eq_true, ↓reduceIte]
          exact (RegFile32.getRaw_setRaw_ne u.regs rd k v hkr).symm
  rw [hWr]; change { u.toStage3State with regs := (u.regs.set rd v).get, mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1, pc := u.pc64 + 4#64 } = _
  rw [hPc]; rfl

private theorem s3u_readReg_eq (u : S3UState) (r : BitVec 5) (c m : Nat) :
    readReg3 { u.toStage3State with mcycle := c, mmuWalks := m } r = u.regs.get r := by
  unfold readReg3 S3UState.toStage3State RegFile32.get
  by_cases h0 : (r == 0#5) = true <;> simp [h0]

private theorem s3UStep_refines (tA tB : WordTree) (u : S3UState) (res : Sum S3UState S3FastState)
    (hInv : S3UInv tA tB u) (hStep : s3UStep tA tB u = some res) :
    match res with
    | .inl u' => stepStage3 u.toStage3State = u'.toStage3State ∧ S3UInv tA tB u'
    | .inr f' => stepStage3 u.toStage3State = f'.toStage3State ∧ f'.pages = u.pages := by
  unfold s3UStep at hStep
  have hFetch : ∃ w pcPa,
      (if u.pcIdx < 48 then (if u.isDomB then tB else tA).get u.pcIdx else none) = some w ∧
      bumpWalk { u.toStage3State with mcycle := u.toStage3State.mcycle + 1 } =
        { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } ∧
      translateStage3 { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } u.toStage3State.pc 4 .exec = .ok pcPa ∧
      inDramRange pcPa 4 = true ∧
      readU32 { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 }.mem pcPa = w := by
    by_cases hLt : u.pcIdx < 48
    · rw [ite_eq_left_iff.mpr (fun h => absurd hLt h)] at hStep ⊢
      cases hw : (if u.isDomB then tB else tA).get u.pcIdx with
      | none => rw [hw] at hStep; cases hStep
      | some w =>
        cases hB : u.isDomB with
        | false =>
          rw [hB, ite_false_s3] at hw
          have ⟨hb, ht, hd, hW⟩ := s3u_domA_fetch_ready tA tB u w hB hInv hLt hw
          exact ⟨w, 0x80002000#64 + BitVec.ofNat 64 (4 * u.pcIdx), rfl, hb, hb ▸ ht, hd, hb ▸ hW⟩
        | true =>
          rw [hB, ite_true_s3] at hw
          have ⟨hb, ht, hd, hW⟩ := s3u_domB_fetch_ready tA tB u w hB hInv hLt hw
          exact ⟨w, 0x80004000#64 + BitVec.ofNat 64 (4 * u.pcIdx), rfl, hb, hb ▸ ht, hd, hb ▸ hW⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hLt)] at hStep; cases hStep
  rcases hFetch with ⟨w, pcPa, hwOpt, hb, ht, hd, hW⟩
  rw [hwOpt] at hStep; dsimp only at hStep; rw [s3Decode_eq] at hStep
  have hCond : (u.toStage3State.halted || u.toStage3State.trapped) = false := rfl
  have hNext : u.pc64 + 4#64 = (if u.isDomB then 0x4000#64 else 0x2000#64) + BitVec.ofNat 64 (4 * (u.pcIdx + 1)) :=
    s3u_nextPc_eq u.isDomB u.pcIdx
  have hBump2 : bumpWalk { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 1 } =
      { u.toStage3State with mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 2 } :=
    bumpWalk_s3u u (u.mcycle + 1) (u.mmuWalks + 1)
  cases hAlu : s3EvalAlu u.pc64 u.regs (decodeStage3 w) with
  | some rv =>
    rcases rv with ⟨rd, v⟩
    rw [hAlu] at hStep; dsimp only at hStep; cases hStep
    refine ⟨?_, ⟨hInv.p2, hInv.p4, hInv.pt⟩⟩
    rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW,
        s3EvalAlu_eq_execBody _ _ w (decodeStage3 w) u.regs rd v (fun r => s3u_readReg_eq u r _ _) hAlu]
    exact s3u_writeReg_eq u rd v (u.pcIdx + 1) hNext
  | none =>
    rw [hAlu] at hStep; dsimp only at hStep; clear hAlu
    cases hCls : s3ClassifyUOp (decodeStage3 w) with
    | none => rw [hCls] at hStep; cases hStep
    | some op =>
      have hDec : decodeStage3 w = op.toInstr := s3ClassifyUOp_eq (decodeStage3 w) op hCls
      rw [hCls] at hStep; clear hCls
      cases op with
      | sd rs1 rs2 imm12 =>
        dsimp only at hStep; rcases if_some_elim hStep with ⟨hC1, rfl⟩ | ⟨_, hStep⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC1
          rcases hC1 with ⟨hB, hVa⟩
          refine ⟨?_, ⟨hInv.p2, hInv.p4, hInv.pt⟩⟩
          have hTr := s3u_translate_domA_data u hB tA tB hInv .write (Or.inr rfl) (u.mcycle + 1) (u.mmuWalks + 2)
          have hMem := mkPageMem_writeU64 u.pages 0x80003000#64 3 0 (u.regs.get rs2) rfl (by decide) (by decide) rfl
          rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody, s3DoStore]
          rw [s3u_readReg_eq u rs1, s3u_readReg_eq u rs2, hVa, hBump2, hTr]; dsimp only
          have hD8 : inDramRange 0x80003000#64 8 = true := rfl
          rw [hD8, ite_true_s3]
          change { u.toStage3State with mem := writeU64 (mkPageMem u.pages) 0x80003000#64 (u.regs.get rs2),
                                        mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 2, pc := u.pc64 + 4#64 } = _
          rw [hMem, hNext]; rfl
        · rcases if_none_elim hStep with ⟨hC2, hEqRes⟩; cases hEqRes
          simp only [Bool.and_eq_true, beq_iff_eq] at hC2
          rcases hC2 with ⟨hB, hVa⟩
          refine ⟨?_, ⟨hInv.p2, hInv.p4, hInv.pt⟩⟩
          have hTr := s3u_translate_domB_data_w u hB tA tB hInv (u.mcycle + 1) (u.mmuWalks + 2)
          have hMem := mkPageMem_writeU64 u.pages 0x80005000#64 5 0 (u.regs.get rs2) rfl (by decide) (by decide) rfl
          rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody, s3DoStore]
          rw [s3u_readReg_eq u rs1, s3u_readReg_eq u rs2, hVa, hBump2, hTr]; dsimp only
          have hD8 : inDramRange 0x80005000#64 8 = true := rfl
          rw [hD8, ite_true_s3]
          change { u.toStage3State with mem := writeU64 (mkPageMem u.pages) 0x80005000#64 (u.regs.get rs2),
                                        mcycle := u.mcycle + 1, mmuWalks := u.mmuWalks + 2, pc := u.pc64 + 4#64 } = _
          rw [hMem, hNext]; rfl
      | ld rd rs1 imm12 =>
        dsimp only at hStep; rcases if_some_elim hStep with ⟨hC1, rfl⟩ | ⟨_, hStep⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hC1
          rcases hC1 with ⟨hB, hVa⟩
          refine ⟨?_, ⟨hInv.p2, hInv.p4, hInv.pt⟩⟩
          have hTr := s3u_translate_domA_data u hB tA tB hInv .read (Or.inl rfl) (u.mcycle + 1) (u.mmuWalks + 2)
          rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody, s3DoLoad]
          rw [s3u_readReg_eq u rs1, hVa, hBump2, hTr]; dsimp only
          have hD8 : inDramRange 0x80003000#64 8 = true := rfl
          rw [hD8, ite_true_s3]
          have hRd3 : readU64 (mkPageMem u.pages) 0x80003000#64 = readPageU64 u.pages.p3 0 := s3u_readU64_p3 u.pages
          change { writeReg3 { { u with mmuWalks := u.mmuWalks + 1 }.toStage3State with mcycle := u.mcycle + 1, mmuWalks := (u.mmuWalks + 1) + 1 } rd
                     (readU64 (mkPageMem u.pages) 0x80003000#64) with pc := u.pc64 + 4#64 } = _
          rw [hRd3]
          exact s3u_writeReg_eq { u with mmuWalks := u.mmuWalks + 1 } rd (readPageU64 u.pages.p3 0) (u.pcIdx + 1) hNext
        · rcases if_some_elim hStep with ⟨hC2, rfl⟩ | ⟨_, hStep⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hC2
            rcases hC2 with ⟨hB, hVa⟩
            have hTr := s3u_translate_domB_cross u hB tA tB hInv (u.mcycle + 1) (u.mmuWalks + 2)
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody, s3DoLoad]
            rw [s3u_readReg_eq u rs1, hVa, hBump2, hTr]; exact ⟨trap3_s3u u CAUSE_LOAD_PAGE_FAULT 0x3000#64 (u.mmuWalks + 2), rfl⟩
          · rcases if_none_elim hStep with ⟨hC3, hEqRes⟩; cases hEqRes
            simp only [Bool.and_eq_true, beq_iff_eq] at hC3
            rcases hC3 with ⟨hB, hVa⟩
            have hTr := s3u_translate_domB_vault u hB tA tB hInv (u.mcycle + 1) (u.mmuWalks + 2)
            rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody, s3DoLoad]
            rw [s3u_readReg_eq u rs1, hVa, hBump2, hTr]; exact ⟨trap3_s3u u CAUSE_LOAD_FAULT 0x1000#64 (u.mmuWalks + 2), rfl⟩
      | ecall =>
        dsimp only at hStep; cases hStep
        rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody]
        exact ⟨trap3_s3u u CAUSE_ECALL_U 0#64 (u.mmuWalks + 1), rfl⟩
      | ebreak =>
        dsimp only at hStep; cases hStep
        rw [stepStage3_eq_execBody _ _ _ w hCond hb ht hd hW, hDec]; dsimp only [S3UOp.toInstr, s3ExecBody]
        exact ⟨trap3_s3u u CAUSE_BREAKPOINT 0#64 (u.mmuWalks + 1), rfl⟩

private theorem s3URun_verifyTrace (tA tB : WordTree) :
    ∀ (n : Nat) (u : S3UState) (f' : S3FastState) (ok : Bool) (c : Nat),
      S3UInv tA tB u → s3URun tA tB n u = some f' →
      verifyStage3Trace n u.toStage3State ok c = (ok, c, f'.toStage3State)
  | 0, _, _, _, _, _, hRun => by cases hRun
  | 1, u, f', ok, c, hInv, hRun => by
    unfold s3URun at hRun
    cases hs : s3UStep tA tB u with
    | none => rw [hs] at hRun; cases hRun
    | some r =>
      rw [hs] at hRun
      cases r with
      | inl _ => cases hRun
      | inr f1 =>
        cases hRun
        have ⟨hSt, _⟩ := s3UStep_refines tA tB u (.inr f') hInv hs
        unfold verifyStage3Trace; dsimp only; rw [hSt]
        have hCond : (u.toStage3State.privMode == PRIV_M && f'.toStage3State.privMode == PRIV_U) = false := rfl
        rw [hCond, ite_false_s3]; rfl
  | n + 2, u, f', ok, c, hInv, hRun => by
    unfold s3URun at hRun
    cases hs : s3UStep tA tB u with
    | none => rw [hs] at hRun; cases hRun
    | some r =>
      rw [hs] at hRun
      cases r with
      | inr _ => cases hRun
      | inl u1 =>
        have ⟨hSt, hInv1⟩ := s3UStep_refines tA tB u (.inl u1) hInv hs
        unfold verifyStage3Trace; dsimp only; rw [hSt]
        have hCond : (u.toStage3State.privMode == PRIV_M && u1.toStage3State.privMode == PRIV_U) = false := rfl
        rw [hCond, ite_false_s3]
        exact s3URun_verifyTrace tA tB (n + 1) u1 f' ok c hInv1 hRun

/-- Reset state of the fast evaluator. -/
private def s3ResetState (pages : Stage3Pages) : S3FastState :=
  { pcIdx    := 0
  , regs     := zeroRegFile
  , pages    := pages
  , pmpcfg0  := 0#64
  , pmpaddr0 := 0#64
  , pmpaddr1 := 0#64
  , pmpaddr2 := 0#64
  , pmpaddr3 := 0#64
  , pmpaddr4 := 0#64
  , pmpaddr5 := 0#64
  , pmpaddr6 := 0#64
  , pmpaddr7 := 0#64
  , mstatus  := 0x0000000A00001800#64
  , mtvec    := 0#64
  , mepc     := 0#64
  , mcause   := 0#64
  , mtval    := 0#64
  , satp     := 0#64
  , mcycle   := 0
  , mmuWalks := 0
  , uartTx   := []
  , halted   := false }

/-- At the first `mret`, after 81 cycles of boot code. -/
private def s3BootState (pages : Stage3Pages) : S3FastState :=
  { s3ResetState pages with
    pcIdx    := 81
    pmpcfg0  := STAGE3_PMPCFG0
    pmpaddr0 := STAGE3_PMPADDR0
    pmpaddr1 := STAGE3_PMPADDR1
    pmpaddr2 := STAGE3_PMPADDR2
    pmpaddr3 := STAGE3_PMPADDR3
    pmpaddr4 := STAGE3_PMPADDR4
    pmpaddr5 := STAGE3_PMPADDR5
    pmpaddr6 := STAGE3_PMPADDR6
    mstatus  := 0x0000000A00000000#64
    mtvec    := 0x80000148#64
    mepc     := 0x2000#64
    satp     := SATP_DOMA
    mcycle   := 81 }

/-- Domain A's first cycle. -/
private def s3EnterA (pages : Stage3Pages) : S3UState :=
  { isDomB := false, pcIdx := 0, regs := zeroRegFile, pages := pages
  , mepc := 0x2000#64, mcause := 0#64, mtval := 0#64, mcycle := 82, mmuWalks := 0, uartTx := [] }

private def s3M0 : S3FastState := s3ResetState (s3Pages0 s3DomATree s3DomBTree)

private def s3R1 : S3FastState := s3BootState s3Pages3

private def s3U1 : S3UState := s3EnterA s3Pages3

private def s3T1 : S3FastState :=
  { s3R1 with
    pcIdx    := 82
    regs     := ((zeroRegFile.set 10#5 0x5eedcafe#64).set 11#5 0x3000#64).set 17#5 3#64
    pages    := s3Pages4
    mepc     := 0x2018#64
    mcause   := 8#64
    mcycle   := 89
    mmuWalks := 9 }

private def s3R2 : S3FastState :=
  { s3T1 with
    pcIdx  := 170
    regs   := zeroRegFile
    pages  := s3Pages5
    mepc   := 0x4000#64
    satp   := SATP_DOMB
    mcycle := 172
    uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8] }

private def s3U2 : S3UState :=
  { isDomB := true, pcIdx := 0, regs := zeroRegFile, pages := s3Pages5
  , mepc := 0x4000#64, mcause := 8#64, mtval := 0#64, mcycle := 173, mmuWalks := 9
  , uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8] }

private def s3T2 : S3FastState :=
  { s3R2 with
    pcIdx    := 82
    regs     := zeroRegFile.set 17#5 4#64
    mepc     := 0x4008#64
    mcycle   := 176
    mmuWalks := 12 }

private def s3R3 : S3FastState :=
  { s3T2 with
    pcIdx  := 170
    regs   := (zeroRegFile.set 10#5 1#64).set 17#5 4#64
    mepc   := 0x400c#64
    mcycle := 230
    uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8] }

private def s3U3 : S3UState :=
  { isDomB := true, pcIdx := 3, regs := (zeroRegFile.set 10#5 1#64).set 17#5 4#64, pages := s3Pages5
  , mepc := 0x400c#64, mcause := 8#64, mtval := 0#64, mcycle := 231, mmuWalks := 12
  , uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8] }

private def s3T3 : S3FastState :=
  { s3R3 with
    pcIdx    := 82
    regs     := ((zeroRegFile.set 10#5 1#64).set 11#5 0x5000#64).set 17#5 4#64
    pages    := s3Pages6
    mepc     := 0x4018#64
    mcycle   := 235
    mmuWalks := 17 }

private def s3R4 : S3FastState :=
  { s3T3 with
    pcIdx  := 170
    regs   := (zeroRegFile.set 11#5 0x5000#64).set 17#5 4#64
    mepc   := 0x401c#64
    mcycle := 288
    uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8, 0x52#8, 0x45#8, 0x4a#8, 0x5f#8] }

private def s3U4 : S3UState :=
  { isDomB := true, pcIdx := 7, regs := (zeroRegFile.set 11#5 0x5000#64).set 17#5 4#64, pages := s3Pages6
  , mepc := 0x401c#64, mcause := 8#64, mtval := 0#64, mcycle := 289, mmuWalks := 17
  , uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8, 0x52#8, 0x45#8, 0x4a#8, 0x5f#8] }

private def s3T4 : S3FastState :=
  { s3R4 with
    pcIdx    := 82
    regs     := ((zeroRegFile.set 10#5 0x3000#64).set 11#5 0x5000#64).set 17#5 4#64
    mepc     := 0x4020#64
    mcause   := 0xd#64
    mtval    := 0x3000#64
    mcycle   := 291
    mmuWalks := 20 }

private def s3R5 : S3FastState :=
  { s3T4 with
    pcIdx  := 170
    mepc   := 0x4024#64
    mcycle := 312
    uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8, 0x52#8, 0x45#8, 0x4a#8, 0x5f#8, 0x4d#8, 0x4d#8, 0x55#8, 0x5f#8] }

private def s3U5 : S3UState :=
  { isDomB := true, pcIdx := 9, regs := ((zeroRegFile.set 10#5 0x3000#64).set 11#5 0x5000#64).set 17#5 4#64, pages := s3Pages6
  , mepc := 0x4024#64, mcause := 0xd#64, mtval := 0x3000#64, mcycle := 313, mmuWalks := 20
  , uartTx := [0x49#8, 0x50#8, 0x43#8, 0x5f#8, 0x4d#8, 0x41#8, 0x43#8, 0x5f#8, 0x52#8, 0x45#8, 0x4a#8, 0x5f#8, 0x4d#8, 0x4d#8, 0x55#8, 0x5f#8] }

private def s3T5 : S3FastState :=
  { s3R5 with
    pcIdx    := 82
    regs     := ((zeroRegFile.set 10#5 0x1000#64).set 11#5 0x5000#64).set 17#5 4#64
    mepc     := 0x4028#64
    mcause   := 5#64
    mtval    := 0x1000#64
    mcycle   := 315
    mmuWalks := 23 }

private def s3End : S3FastState :=
  { s3T5 with
    pcIdx  := 197
    regs   := ((((zeroRegFile.set 6#5 0x10000000#64).set 7#5 0xa#64).set 10#5 0x1000#64).set 11#5 0x5000#64).set 17#5 4#64
    mcycle := 330
    uartTx := expectedUartStage3
    halted := true }

private theorem readPageU64_write_ne (p : Nat → BitVec 8) (off off' : Nat) (v : BitVec 64)
    (h : off + 8 ≤ off' ∨ off' + 8 ≤ off) :
    readPageU64 (pageWriteU64 p off' v) off = readPageU64 p off := by
  have hb : ∀ k, k < 8 → pageWriteU64 p off' v (off + k) = p (off + k) := by
    intro k hk
    unfold pageWriteU64
    rw [show (off'.ble (off + k) && (off + k).blt (off' + 8)) = false by
      rw [Bool.and_eq_false_iff, ← Bool.not_eq_true, ← Bool.not_eq_true, Nat.ble_eq, Nat.blt_eq]
      exact h.elim (fun h => .inl (Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) h)))
        (fun h => .inr (Nat.not_lt.mpr (Nat.le_trans h (Nat.le_add_right off k))))]
    rfl
  unfold readPageU64
  rw [hb 7 (by decide), hb 6 (by decide), hb 5 (by decide), hb 4 (by decide), hb 3 (by decide),
      hb 2 (by decide), hb 1 (by decide), show p off = p (off + 0) from rfl, ← hb 0 (by decide)]
  rfl

private theorem readPageU64_write_self (p : Nat → BitVec 8) (off : Nat) (v : BitVec 64) :
    readPageU64 (pageWriteU64 p off v) off = v := by
  have hb : ∀ k, k < 8 → pageWriteU64 p off v (off + k) = v.extractLsb' (k * 8) 8 := by
    intro k hk
    unfold pageWriteU64
    rw [Nat.ble_eq.mpr (Nat.le_add_right off k), Nat.blt_eq.mpr (Nat.add_lt_add_left hk off), Nat.add_sub_cancel_left]
    rfl
  unfold readPageU64
  rw [hb 7 (by decide), hb 6 (by decide), hb 5 (by decide), hb 4 (by decide), hb 3 (by decide),
      hb 2 (by decide), hb 1 (by decide), show pageWriteU64 p off v off = _ from hb 0 (by decide)]
  exact bv64_bytes_reassemble v

private theorem s3PtOk_boot (p2 p4 pD : Nat → BitVec 8) :
    S3PtOk (s3PagesBoot p2 p4 pD).p8 (s3PagesBoot p2 p4 pD).p9 (s3PagesBoot p2 p4 pD).pA
      (s3PagesBoot p2 p4 pD).pB (s3PagesBoot p2 p4 pD).pC (s3PagesBoot p2 p4 pD).pD :=
  { l2A := readPageU64_write_self _ _ _
    l1A := readPageU64_write_self _ _ _
    codeA := (readPageU64_write_ne _ _ _ _ (by decide)).trans (readPageU64_write_self _ _ _)
    dataA := readPageU64_write_self _ _ _
    l2B := readPageU64_write_self _ _ _
    l1B := readPageU64_write_self _ _ _
    codeB := (readPageU64_write_ne _ _ _ _ (by decide)).trans ((readPageU64_write_ne _ _ _ _ (by decide)).trans
      ((readPageU64_write_ne _ _ _ _ (by decide)).trans (readPageU64_write_self _ _ _)))
    dataB := (readPageU64_write_ne _ _ _ _ (by decide)).trans ((readPageU64_write_ne _ _ _ _ (by decide)).trans
      (readPageU64_write_self _ _ _))
    vaultB := (readPageU64_write_ne _ _ _ _ (by decide)).trans (readPageU64_write_self _ _ _)
    hole := readPageU64_write_self _ _ _ }

private theorem s3UInv_boot (u : S3UState) (h2 : u.pages.p2 = fastRomPage s3DomATree)
    (h4 : u.pages.p4 = fastRomPage s3DomBTree) (h8 : u.pages.p8 = s3Pages3.p8) (h9 : u.pages.p9 = s3Pages3.p9)
    (hA : u.pages.pA = s3Pages3.pA) (hB : u.pages.pB = s3Pages3.pB) (hC : u.pages.pC = s3Pages3.pC)
    (hD : u.pages.pD = s3Pages3.pD) : S3UInv s3DomATree s3DomBTree u :=
  ⟨h2, h4, by rw [h8, h9, hA, hB, hC, hD]; exact s3PtOk_boot _ _ _⟩

set_option maxRecDepth 32768 in
private theorem s3_block_m1 :
    verifyStage3Trace 81 s3M0.toStage3State true 0 = (true, 0, s3R1.toStage3State) :=
  s3TRun_verifyTrace 81 s3M0 s3R1 true 0 ⟨rfl, Or.inl rfl⟩ rfl

private theorem s3_enterA_step (p2 p4 pD : Nat → BitVec 8) :
    stepStage3 (s3BootState (s3PagesBoot p2 p4 pD)).toStage3State =
      (s3EnterA (s3PagesBoot p2 p4 pD)).toStage3State :=
  s3Fast_mret_step _ _ rfl ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl
    (congrArg (fun p => { (s3EnterA (s3PagesBoot p2 p4 pD)).toStage3State with pc := p })
      (show legalEpc 0x2000#64 = 0x2000#64 + BitVec.ofNat 64 (4 * 0) by decide))

private theorem s3_mret1 :
    verifyStage3Trace 1 s3R1.toStage3State true 0 = (true, 1, s3U1.toStage3State) :=
  s3Fast_mret_verifyTrace s3R1 s3U1 0 rfl ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl rfl

private theorem s3_u1 :
    verifyStage3Trace 7 s3U1.toStage3State true 1 = (true, 1, s3T1.toStage3State) :=
  s3URun_verifyTrace s3DomATree s3DomBTree 7 s3U1 s3T1 true 1
    (s3UInv_boot _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl

set_option maxRecDepth 32768 in
private theorem s3_block_m2 :
    verifyStage3Trace 83 s3T1.toStage3State true 1 = (true, 1, s3R2.toStage3State) :=
  s3TRun_verifyTrace 83 s3T1 s3R2 true 1 ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

private theorem s3_mret2 :
    verifyStage3Trace 1 s3R2.toStage3State true 1 = (true, 2, s3U2.toStage3State) :=
  s3Fast_mret_verifyTrace s3R2 s3U2 1 rfl ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl rfl

private theorem s3_u2 :
    verifyStage3Trace 3 s3U2.toStage3State true 2 = (true, 2, s3T2.toStage3State) :=
  s3URun_verifyTrace s3DomATree s3DomBTree 3 s3U2 s3T2 true 2
    (s3UInv_boot _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl

set_option maxRecDepth 32768 in
private theorem s3_block_m3 :
    verifyStage3Trace 54 s3T2.toStage3State true 2 = (true, 2, s3R3.toStage3State) :=
  s3TRun_verifyTrace 54 s3T2 s3R3 true 2 ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

private theorem s3_mret3 :
    verifyStage3Trace 1 s3R3.toStage3State true 2 = (true, 3, s3U3.toStage3State) :=
  s3Fast_mret_verifyTrace s3R3 s3U3 2 rfl ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl rfl

private theorem s3_u3 :
    verifyStage3Trace 4 s3U3.toStage3State true 3 = (true, 3, s3T3.toStage3State) :=
  s3URun_verifyTrace s3DomATree s3DomBTree 4 s3U3 s3T3 true 3
    (s3UInv_boot _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl

set_option maxRecDepth 32768 in
private theorem s3_block_m4 :
    verifyStage3Trace 53 s3T3.toStage3State true 3 = (true, 3, s3R4.toStage3State) :=
  s3TRun_verifyTrace 53 s3T3 s3R4 true 3 ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

private theorem s3_mret4 :
    verifyStage3Trace 1 s3R4.toStage3State true 3 = (true, 4, s3U4.toStage3State) :=
  s3Fast_mret_verifyTrace s3R4 s3U4 3 rfl ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl rfl

private theorem s3_u4 :
    verifyStage3Trace 2 s3U4.toStage3State true 4 = (true, 4, s3T4.toStage3State) :=
  s3URun_verifyTrace s3DomATree s3DomBTree 2 s3U4 s3T4 true 4
    (s3UInv_boot _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl

set_option maxRecDepth 16384 in
private theorem s3_block_m5 :
    verifyStage3Trace 21 s3T4.toStage3State true 4 = (true, 4, s3R5.toStage3State) :=
  s3TRun_verifyTrace 21 s3T4 s3R5 true 4 ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

private theorem s3_mret5 :
    verifyStage3Trace 1 s3R5.toStage3State true 4 = (true, 5, s3U5.toStage3State) :=
  s3Fast_mret_verifyTrace s3R5 s3U5 4 rfl ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl rfl rfl rfl

private theorem s3_u5 :
    verifyStage3Trace 2 s3U5.toStage3State true 5 = (true, 5, s3T5.toStage3State) :=
  s3URun_verifyTrace s3DomATree s3DomBTree 2 s3U5 s3T5 true 5
    (s3UInv_boot _ rfl rfl rfl rfl rfl rfl rfl rfl) rfl

set_option maxRecDepth 16384 in
private theorem s3_block_m6 :
    verifyStage3Trace 15 s3T5.toStage3State true 5 = (true, 5, s3End.toStage3State) :=
  s3TRun_verifyTrace 15 s3T5 s3End true 5 ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ rfl

private theorem s3_chain {m n : Nat} {s0 s1 s2 : Stage3State} {ok0 ok1 ok2 : Bool} {c0 c1 c2 : Nat}
    (h1 : verifyStage3Trace m s0 ok0 c0 = (ok1, c1, s1))
    (h2 : verifyStage3Trace n s1 ok1 c1 = (ok2, c2, s2)) :
    verifyStage3Trace (m + n) s0 ok0 c0 = (ok2, c2, s2) := by
  rw [verifyStage3Trace_add, h1]
  exact h2

private theorem s3_boot_trace :
    verifyStage3Trace STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload) true 0 =
      (true, 5, s3End.toStage3State) := by
  have hInit : mkStage3State bootStage3SuperoptRom domAPayload domBPayload = s3M0.toStage3State := by
    refine stage3State_eq_of_check _ _ rfl ?_
    exact initStage3Mem_eq_mkPageMem domAPayload domBPayload s3DomATree s3DomBTree
      s3DomATree_get s3DomBTree_get (by decide) (by decide)
  rw [hInit]
  have hFuel : STAGE3_FUEL =
      81 + (1 + (7 + (83 + (1 + (3 + (54 + (1 + (4 + (53 + (1 + (2 + (21 + (1 + (2 + (15 + 25))))))))))))))) := rfl
  rw [hFuel]
  exact
    s3_chain s3_block_m1
    (s3_chain s3_mret1
    (s3_chain s3_u1
    (s3_chain s3_block_m2
    (s3_chain s3_mret2
    (s3_chain s3_u2
    (s3_chain s3_block_m3
    (s3_chain s3_mret3
    (s3_chain s3_u3
    (s3_chain s3_block_m4
    (s3_chain s3_mret4
    (s3_chain s3_u4
    (s3_chain s3_block_m5
    (s3_chain s3_mret5
    (s3_chain s3_u5
    (s3_chain s3_block_m6
      (verifyStage3Trace_halted 25 s3End.toStage3State true 5 rfl rfl))))))))))))))))

/-- A trap from U-mode enters M-mode with the locked Stage-3 PMP. -/
private theorem s3u_step_pmp (tA tB : WordTree) (u : S3UState) (f' : S3FastState)
    (hInv : S3UInv tA tB u) (h : s3UStep tA tB u = some (.inr f')) :
    (stepStage3 u.toStage3State).pmpcfg0 = STAGE3_PMPCFG0 ∧ stage3PmpActive (stepStage3 u.toStage3State) := by
  rw [(s3UStep_refines tA tB u (.inr f') hInv h).1]
  have hT : ∃ cause tval walks, f' = u.trapToM cause tval walks := by
    unfold s3UStep at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h
          rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
          · cases hEq
          · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq
        · dsimp only at h
          rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
          · cases hEq
          · rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
            · cases hEq; exact ⟨_, _, _, rfl⟩
            · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact ⟨_, _, _, rfl⟩
        · cases h; exact ⟨_, _, _, rfl⟩
        · cases h; exact ⟨_, _, _, rfl⟩
  rcases hT with ⟨c, t, w, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! #### Fast Run of the Isolation Probe -/

private theorem verifyStage3Trace_count_le (n : Nat) (st : Stage3State) (ok : Bool) (c : Nat) :
    c ≤ (verifyStage3Trace n st ok c).2.1 := by
  induction n generalizing st ok c with
  | zero => exact Nat.le_refl c
  | succ k ih =>
    unfold verifyStage3Trace; dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ c) (ih _ _ _)
    · exact ih _ _ _

/-- A block without an `M → U` transition adds no return. -/
private theorem traceStage3Returns_of_verify (n : Nat) (st st' : Stage3State) (ok ok' : Bool) (c : Nat)
    (seen : List Stage3Return) (h : verifyStage3Trace n st ok c = (ok', c, st')) :
    traceStage3Returns n st seen = (seen, st') := by
  induction n generalizing st ok with
  | zero =>
    simp only [verifyStage3Trace, Prod.mk.injEq] at h
    rw [← h.2.2]; rfl
  | succ k ih =>
    unfold verifyStage3Trace at h; unfold traceStage3Returns; dsimp only at h ⊢
    split at h
    · have hLe := verifyStage3Trace_count_le k (stepStage3 st)
        (ok && (if (stepStage3 st).pc == DOMA_VA_CODE || (stepStage3 st).pc == DOMB_VA_CODE then
          allRegsZero3 (stepStage3 st) else scratchRegsZero3 (stepStage3 st))) (c + 1)
      rw [h] at hLe
      exact absurd hLe (Nat.not_succ_le_self c)
    · rename_i hC
      rw [ite_eq_right_iff.mpr (fun hT => absurd hT hC)]
      exact ih _ _ h

private theorem traceStage3Returns_add (m n : Nat) (st : Stage3State) (seen : List Stage3Return) :
    traceStage3Returns (m + n) st seen =
      traceStage3Returns n (traceStage3Returns m st seen).2 (traceStage3Returns m st seen).1 := by
  induction m generalizing st seen with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [traceStage3Returns]
    split <;> exact ih _ _

/-- The U-mode state that `mret` enters, if `f` is at an `mret` with the Stage-3 configuration. -/
private def s3Enter (f : S3FastState) : Option S3UState :=
  let isB := f.satp == SATP_DOMB
  let u : S3UState :=
    { isDomB := isB
    , pcIdx := (f.mepc - (if isB then 0x4000#64 else 0x2000#64)).toNat / 4
    , regs := f.regs, pages := f.pages, mepc := f.mepc, mcause := f.mcause, mtval := f.mtval
    , mcycle := f.mcycle + 1, mmuWalks := f.mmuWalks, uartTx := f.uartTx }
  if !f.halted && s3RomTree.get f.pcIdx == some encMret && f.mstatus == 0x0000000A00000000#64 &&
     f.mtvec == 0x80000148#64 && legalEpc f.mepc == u.pc64 && f.satp == (if isB then SATP_DOMB else SATP_DOMA) &&
     f.pmpcfg0 == STAGE3_PMPCFG0 && f.pmpaddr0 == STAGE3_PMPADDR0 && f.pmpaddr1 == STAGE3_PMPADDR1 &&
     f.pmpaddr2 == STAGE3_PMPADDR2 && f.pmpaddr3 == STAGE3_PMPADDR3 && f.pmpaddr4 == STAGE3_PMPADDR4 &&
     f.pmpaddr5 == STAGE3_PMPADDR5 && f.pmpaddr6 == STAGE3_PMPADDR6 && f.pmpaddr7 == STAGE3_PMPADDR7 then
    some u
  else none

private theorem s3Enter_refines (f : S3FastState) (u : S3UState) (hInv : S3FastInv f)
    (h : s3Enter f = some u) :
    stepStage3 f.toStage3State = u.toStage3State ∧ u.pages = f.pages := by
  unfold s3Enter at h
  rcases if_none_elim h with ⟨hC, hEq⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
  rcases hC with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hH, hw⟩, hMs⟩, hTv⟩, hPc⟩, hSatp⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  cases hEq
  refine ⟨s3Fast_mret_step f _ hH hInv (eq_of_beq hw) (eq_of_beq hMs) ?_, rfl⟩
  exact (Stage3State.mk.injEq ..).mpr
    ⟨eq_of_beq hPc, rfl, rfl, eq_of_beq h0, eq_of_beq h1, eq_of_beq h2, eq_of_beq h3, eq_of_beq h4,
      eq_of_beq h5, eq_of_beq h6, eq_of_beq h7, eq_of_beq h8, rfl, eq_of_beq hTv, rfl, rfl, rfl,
      eq_of_beq hSatp, rfl, rfl, rfl, rfl, hH, rfl⟩

/-- Once the PMP is locked, the kernel's stores reach only the Vault page and the UART. -/
private def S3Frame (f f' : S3FastState) : Prop :=
  f'.pmpcfg0 ≠ 0#64 ∧ f'.pages.p2 = f.pages.p2 ∧ f'.pages.p4 = f.pages.p4 ∧
  f'.pages.p8 = f.pages.p8 ∧ f'.pages.p9 = f.pages.p9 ∧ f'.pages.pA = f.pages.pA ∧
  f'.pages.pB = f.pages.pB ∧ f'.pages.pC = f.pages.pC ∧ f'.pages.pD = f.pages.pD

private theorem Stage3Pages.set_vault_frame (ps : Stage3Pages) (pg : Nat) (g : Nat → BitVec 8) (h : pg = 1) :
    (ps.set pg g).p2 = ps.p2 ∧ (ps.set pg g).p4 = ps.p4 ∧ (ps.set pg g).p8 = ps.p8 ∧
    (ps.set pg g).p9 = ps.p9 ∧ (ps.set pg g).pA = ps.pA ∧ (ps.set pg g).pB = ps.pB ∧
    (ps.set pg g).pC = ps.pC ∧ (ps.set pg g).pD = ps.pD := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s3StepSd_frame (f f' : S3FastState) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (hL : f.pmpcfg0 ≠ 0#64) (h : s3StepSd f rs1 rs2 imm = some f') : S3Frame f f' := by
  unfold s3StepSd at h
  rcases if_none_elim h with ⟨hC, hEq⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hC
  have hPg := hC.2.resolve_left hL
  cases hEq
  exact ⟨hL, Stage3Pages.set_vault_frame _ _ _ hPg⟩

private theorem s3StepSb_frame (f f' : S3FastState) (rs1 rs2 : BitVec 5) (imm : BitVec 12)
    (hL : f.pmpcfg0 ≠ 0#64) (h : s3StepSb f rs1 rs2 imm = some f') : S3Frame f f' := by
  unfold s3StepSb at h
  dsimp only at h
  split at h
  · cases h; exact ⟨hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases if_none_elim h with ⟨_, hEq⟩
    cases hEq; exact ⟨hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem s3StepCsrrw_frame (f f' : S3FastState) (rd rs1 : BitVec 5) (csr : BitVec 12)
    (hL : f.pmpcfg0 ≠ 0#64) (h : s3StepCsrrw f rd rs1 csr = some f') : S3Frame f f' := by
  have hL' : (f.pmpcfg0 == 0#64) = false := beq_false_of_ne hL
  unfold s3StepCsrrw at h
  rcases if_none_elim h with ⟨_, h⟩
  dsimp only at h
  split at h <;>
    first
    | cases h; exact ⟨hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | (simp only [hL', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h; cases h)
    | cases h

private theorem s3FastStep_frame (f f' : S3FastState) (hL : f.pmpcfg0 ≠ 0#64)
    (h : s3FastStep f = some f') : S3Frame f f' := by
  have hSame : ∀ g : S3FastState, g.pmpcfg0 = f.pmpcfg0 → g.pages = f.pages → S3Frame f g := by
    intro g hg hp
    exact ⟨hg ▸ hL, by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp], by rw [hp]⟩
  unfold s3FastStep at h
  split at h
  · cases h; exact hSame f rfl rfl
  · unfold s3FastStepActive at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; exact hSame _ rfl rfl
      · split at h
        · cases h
        · cases h; exact hSame _ rfl rfl
        · split at h
          · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
          · cases h; exact hSame _ rfl rfl
        · split at h
          · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
          · cases h; exact hSame _ rfl rfl
        · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
        · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
        · unfold s3StepLd at h
          rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
        · exact s3StepSd_frame f f' _ _ _ hL h
        · exact s3StepSb_frame f f' _ _ _ hL h
        · exact s3StepCsrrw_frame f f' _ _ _ hL h
        · rcases if_none_elim h with ⟨_, h⟩
          rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
          · cases hEq; exact hSame _ rfl rfl
          · rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
            · cases hEq; exact hSame _ rfl rfl
            · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
        · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; exact hSame _ rfl rfl
        · cases h; exact hSame _ rfl rfl

/-- A block of the probe run: the returns seen so far, and a state in either mode. -/
private abbrev S3Probe := List Stage3Return × Sum S3UState S3FastState

/-- `n` cycles in either mode, collecting the returns to U-mode. -/
private def s3ProbeRun (tA tB : WordTree) : Nat → S3Probe → Option S3Probe
  | 0, r => some r
  | n + 1, (seen, .inl u) =>
    match s3UStep tA tB u with
    | some s => s3ProbeRun tA tB n (seen, s)
    | none => none
  | n + 1, (seen, .inr f) =>
    match s3FastStep f with
    | some f' => s3ProbeRun tA tB n (seen, .inr f')
    | none =>
      match s3Enter f with
      | some u => s3ProbeRun tA tB n (seen ++ [observeStage3Return u.toStage3State], .inl u)
      | none => none

/-- `s3ProbeRun` with the cheaper M-mode step. -/
private def s3TProbeRun (tA tB : WordTree) : Nat → S3Probe → Option S3Probe
  | 0, r => some r
  | n + 1, (seen, .inl u) =>
    match s3UStep tA tB u with
    | some s => s3TProbeRun tA tB n (seen, s)
    | none => none
  | n + 1, (seen, .inr f) =>
    match s3TStep f with
    | some f' => s3TProbeRun tA tB n (seen, .inr f')
    | none =>
      match s3Enter f with
      | some u => s3TProbeRun tA tB n (seen ++ [observeStage3Return u.toStage3State], .inl u)
      | none => none

private theorem s3TProbeRun_eq (tA tB : WordTree) :
    ∀ (n : Nat) (r : S3Probe), s3TProbeRun tA tB n r = s3ProbeRun tA tB n r
  | 0, _ => rfl
  | n + 1, (seen, .inl u) => by
    unfold s3TProbeRun s3ProbeRun
    cases s3UStep tA tB u with
    | none => rfl
    | some s => exact s3TProbeRun_eq tA tB n _
  | n + 1, (seen, .inr f) => by
    unfold s3TProbeRun s3ProbeRun
    rw [s3TStep_eq]
    cases s3FastStep f with
    | some f' => exact s3TProbeRun_eq tA tB n _
    | none =>
      cases s3Enter f with
      | none => rfl
      | some u => exact s3TProbeRun_eq tA tB n _

private theorem s3ProbeRun_of_table {tA tB : WordTree} {n : Nat} {r : S3Probe} {r' : Option S3Probe}
    (h : s3TProbeRun tA tB n r = r') : s3ProbeRun tA tB n r = r' :=
  (s3TProbeRun_eq tA tB n r).symm.trans h

private def s3ProbeInv (tA tB : WordTree) : Sum S3UState S3FastState → Prop
  | .inl u => S3UInv tA tB u ∧ u.pages.p0 = fastRomPage s3RomTree
  | .inr f => S3FastInv f ∧ f.pmpcfg0 ≠ 0#64 ∧ f.pages.p2 = fastRomPage tA ∧ f.pages.p4 = fastRomPage tB ∧
      S3PtOk f.pages.p8 f.pages.p9 f.pages.pA f.pages.pB f.pages.pC f.pages.pD

private def s3ProbeState : Sum S3UState S3FastState → Stage3State
  | .inl u => u.toStage3State
  | .inr f => f.toStage3State

private theorem s3UStep_keeps_rom (tA tB : WordTree) (u u' : S3UState)
    (h : s3UStep tA tB u = some (.inl u')) : u'.pages.p0 = u.pages.p0 := by
  unfold s3UStep at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · dsimp only at h
        rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
        · cases hEq; rfl
        · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq; rfl
      · dsimp only at h
        rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
        · cases hEq; rfl
        · rcases if_some_elim h with ⟨_, hEq⟩ | ⟨_, h⟩
          · cases hEq
          · rcases if_none_elim h with ⟨_, hEq⟩; cases hEq
      · cases h
      · cases h

private theorem s3ProbeRun_sound (tA tB : WordTree) :
    ∀ (n : Nat) (s : Sum S3UState S3FastState) (seen : List Stage3Return) (r : S3Probe),
      s3ProbeInv tA tB s → s3ProbeRun tA tB n (seen, s) = some r →
      traceStage3Returns n (s3ProbeState s) seen = (r.1, s3ProbeState r.2) ∧ s3ProbeInv tA tB r.2
  | 0, _, _, _, hInv, h => by cases h; exact ⟨rfl, hInv⟩
  | n + 1, .inl u, seen, r, hInv, h => by
    simp only [s3ProbeRun] at h
    cases hs : s3UStep tA tB u with
    | none => rw [hs] at h; cases h
    | some res =>
      rw [hs] at h
      have hRef := s3UStep_refines tA tB u res hInv.1 hs
      have hState : stepStage3 u.toStage3State = s3ProbeState res ∧ s3ProbeInv tA tB res := by
        cases res with
        | inl u' => exact ⟨hRef.1, hRef.2, (s3UStep_keeps_rom tA tB u u' hs).trans hInv.2⟩
        | inr f' =>
          have hP := hRef.2
          have hCfg : f'.toStage3State.pmpcfg0 = STAGE3_PMPCFG0 ∧ stage3PmpActive f'.toStage3State := by
            rw [← hRef.1]; exact s3u_step_pmp tA tB u f' hInv.1 hs
          refine ⟨hRef.1, ⟨hP ▸ hInv.2, Or.inr hCfg.2⟩, ?_, hP ▸ hInv.1.p2, hP ▸ hInv.1.p4, hP ▸ hInv.1.pt⟩
          rw [show f'.pmpcfg0 = STAGE3_PMPCFG0 from hCfg.1]; decide
      have hTr : traceStage3Returns (n + 1) (s3ProbeState (.inl u)) seen =
          traceStage3Returns n (s3ProbeState res) seen := by
        rw [← hState.1]; rfl
      rw [hTr]
      exact s3ProbeRun_sound tA tB n res seen r hState.2 h
  | n + 1, .inr f, seen, r, hInv, h => by
    simp only [s3ProbeRun] at h
    cases hs : s3FastStep f with
    | some f' =>
      rw [hs] at h
      have ⟨hSt, hInv'⟩ := s3FastStep_refines f f' hInv.1 hs
      have ⟨hL, h2, h4, h8, h9, hA, hB, hC, hD⟩ := s3FastStep_frame f f' hInv.2.1 hs
      have hTr : traceStage3Returns (n + 1) (s3ProbeState (.inr f)) seen =
          traceStage3Returns n (s3ProbeState (.inr f')) seen := by
        change traceStage3Returns (n + 1) f.toStage3State seen = traceStage3Returns n f'.toStage3State seen
        conv => lhs; unfold traceStage3Returns
        dsimp only; rw [hSt]; rfl
      rw [hTr]
      refine s3ProbeRun_sound tA tB n (.inr f') seen r
        ⟨hInv', hL, h2.trans hInv.2.2.1, h4.trans hInv.2.2.2.1, ?_⟩ h
      rw [h8, h9, hA, hB, hC, hD]; exact hInv.2.2.2.2
    | none =>
      rw [hs] at h; dsimp only at h
      cases he : s3Enter f with
      | none => rw [he] at h; cases h
      | some u =>
        rw [he] at h
        have ⟨hSt, hP⟩ := s3Enter_refines f u hInv.1 he
        have hTr : traceStage3Returns (n + 1) (s3ProbeState (.inr f)) seen =
            traceStage3Returns n (s3ProbeState (.inl u)) (seen ++ [observeStage3Return u.toStage3State]) := by
          change traceStage3Returns (n + 1) f.toStage3State seen = traceStage3Returns n u.toStage3State _
          conv => lhs; unfold traceStage3Returns
          dsimp only; rw [hSt]; rfl
        rw [hTr]
        exact s3ProbeRun_sound tA tB n (.inl u) _ r
          ⟨⟨hP ▸ hInv.2.2.1, hP ▸ hInv.2.2.2.1, hP ▸ hInv.2.2.2.2⟩, hP ▸ hInv.1.1⟩ h

/-- Memory of the isolation probe at reset and after the boot code. -/
private def s3ProbePages0 : Stage3Pages :=
  s3PagesReset (fastRomPage s3ProbeATree) (fastRomPage s3ProbeBTree)
    (pageWriteU64 zeroPage 0x018 PTE_DOMA_DATA)

private def s3ProbePages : Stage3Pages :=
  s3PagesBoot (fastRomPage s3ProbeATree) (fastRomPage s3ProbeBTree)
    (pageWriteU64 zeroPage 0x018 PTE_DOMA_DATA)

private theorem stage3ProbeState_eq :
    stage3ProbeState bootStage3SuperoptRom = (s3ResetState s3ProbePages0).toStage3State := by
  refine stage3State_eq_of_check _ _ rfl ?_
  change writeU64 (initStage3Mem bootStage3SuperoptRom probeDomAPayload probeDomBPayload)
    (DOMB_L0_ADDR + 24#64) PTE_DOMA_DATA = _
  rw [initStage3Mem_eq_mkPageMem probeDomAPayload probeDomBPayload s3ProbeATree s3ProbeBTree
      s3ProbeATree_get s3ProbeBTree_get (by decide) (by decide)]
  exact mkPageMem_writeU64 (s3Pages0 s3ProbeATree s3ProbeBTree) (DOMB_L0_ADDR + 24#64) 13 0x018
    PTE_DOMA_DATA rfl (by decide) (by decide) rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_boot :
    verifyStage3Trace 81 (s3ResetState s3ProbePages0).toStage3State true 0 =
      (true, 0, (s3BootState s3ProbePages).toStage3State) :=
  s3TRun_verifyTrace 81 _ _ true 0 ⟨rfl, Or.inl rfl⟩ rfl

private theorem s3_probe_enter :
    traceStage3Returns 1 (s3BootState s3ProbePages).toStage3State [] =
      ([⟨0x2000#64, SATP_DOMA, []⟩], (s3EnterA s3ProbePages).toStage3State) := by
  unfold traceStage3Returns; dsimp only
  rw [show stepStage3 (s3BootState s3ProbePages).toStage3State = (s3EnterA s3ProbePages).toStage3State from
    s3_enterA_step _ _ _]
  rfl

private theorem s3_probe_chain {m n : Nat} {seen seen1 : List Stage3Return}
    {s s1 : Sum S3UState S3FastState} {r : List Stage3Return × Stage3State}
    (h1 : s3ProbeRun s3ProbeATree s3ProbeBTree m (seen, s) = some (seen1, s1))
    (h2 : s3ProbeInv s3ProbeATree s3ProbeBTree s1 → traceStage3Returns n (s3ProbeState s1) seen1 = r)
    (hInv : s3ProbeInv s3ProbeATree s3ProbeBTree s) :
    traceStage3Returns (m + n) (s3ProbeState s) seen = r := by
  have h := s3ProbeRun_sound s3ProbeATree s3ProbeBTree m s seen (seen1, s1) hInv h1
  rw [traceStage3Returns_add, h.1]
  exact h2 h.2

/-- Checkpoints of the probe run: Domain A after its refused call, the trap of its `ecall` with every
    register in use, the five entries into Domain B, and the halted machine. -/
private def s3P1 : S3UState :=
  { isDomB := false, pcIdx := 23
  , regs     :=
                  ⟨⟨⟨⟨⟨0#64, 0#64⟩, ⟨0x102#64, 0x103#64⟩⟩,
                  ⟨⟨0x104#64, 0#64⟩, ⟨0#64, 0#64⟩⟩⟩,
                  ⟨⟨⟨0x108#64, 0x109#64⟩, ⟨0xFFFFFFFFFFFFFFFF#64, 0x10B#64⟩⟩,
                  ⟨⟨0x10C#64, 0x10D#64⟩, ⟨0x10E#64, 0x10F#64⟩⟩⟩⟩,
                  ⟨⟨⟨⟨0x110#64, 4#64⟩, ⟨0x112#64, 0x113#64⟩⟩,
                  ⟨⟨0x114#64, 0x115#64⟩, ⟨0x116#64, 0x117#64⟩⟩⟩,
                  ⟨⟨⟨0x118#64, 0x119#64⟩, ⟨0x11A#64, 0x11B#64⟩⟩,
                  ⟨⟨0#64, 0#64⟩, ⟨0#64, 0#64⟩⟩⟩⟩⟩
  , pages := s3ProbePages
  , mepc := 0x205C#64, mcause := 8#64, mtval := 0#64, mcycle := 126, mmuWalks := 23, uartTx := expectedUartStage3.take 0 }

private def s3P2T : S3FastState :=
  { s3BootState s3ProbePages with
    pcIdx    := 82
    regs     :=
                  ⟨⟨⟨⟨⟨0#64, 0x101#64⟩, ⟨0x102#64, 0x103#64⟩⟩,
                  ⟨⟨0x104#64, 0x105#64⟩, ⟨0x106#64, 0x107#64⟩⟩⟩,
                  ⟨⟨⟨0x108#64, 0x109#64⟩, ⟨STAGE3_PROBE_MSG, 0x10B#64⟩⟩,
                  ⟨⟨0x10C#64, 0x10D#64⟩, ⟨0x10E#64, 0x10F#64⟩⟩⟩⟩,
                  ⟨⟨⟨⟨0x110#64, 3#64⟩, ⟨0x112#64, 0x113#64⟩⟩,
                  ⟨⟨0x114#64, 0x115#64⟩, ⟨0x116#64, 0x117#64⟩⟩⟩,
                  ⟨⟨⟨0x118#64, 0x119#64⟩, ⟨0x11A#64, 0x11B#64⟩⟩,
                  ⟨⟨0x11C#64, 0x11D#64⟩, ⟨0x11E#64, 0x11F#64⟩⟩⟩⟩⟩
    mepc     := 0x20A0#64
    mcause   := 8#64
    mcycle   := 144
    mmuWalks := 41 }

private def s3ProbePages2 : Stage3Pages :=
  { s3ProbePages with
    p1 := pageWriteU64 (pageWriteU64 s3ProbePages.p1 0x040 STAGE3_PROBE_MSG) 0x048 0#64 }

private def s3P2 : S3UState :=
  { isDomB := true, pcIdx := 0, regs := zeroRegFile, pages := s3ProbePages2
  , mepc := 0x4000#64, mcause := 8#64, mtval := 0#64, mcycle := 229, mmuWalks := 41, uartTx := expectedUartStage3.take 4 }

private def s3P3 : S3UState :=
  { isDomB := true, pcIdx := 3, regs := ((zeroRegFile.set 10#5 0xFFFFFFFFFFFFFFFF#64).set 17#5 3#64), pages := s3ProbePages2
  , mepc := 0x400C#64, mcause := 8#64, mtval := 0#64, mcycle := 253, mmuWalks := 44, uartTx := expectedUartStage3.take 4 }

private def s3P4 : S3UState :=
  { isDomB := true, pcIdx := 5, regs := ((zeroRegFile.set 10#5 0xFFFFFFFFFFFFFFFF#64).set 17#5 5#64), pages := s3ProbePages2
  , mepc := 0x4014#64, mcause := 8#64, mtval := 0#64, mcycle := 276, mmuWalks := 46, uartTx := expectedUartStage3.take 4 }

private def s3P5 : S3UState :=
  { isDomB := true, pcIdx := 8, regs := ((zeroRegFile.set 10#5 1#64).set 17#5 4#64), pages := s3ProbePages2
  , mepc := 0x4020#64, mcause := 8#64, mtval := 0#64, mcycle := 335, mmuWalks := 49, uartTx := expectedUartStage3.take 8 }

private def s3P6 : S3UState :=
  { isDomB := true, pcIdx := 10, regs := (zeroRegFile.set 17#5 4#64), pages := s3ProbePages2
  , mepc := 0x4028#64, mcause := 8#64, mtval := 0#64, mcycle := 391, mmuWalks := 51, uartTx := expectedUartStage3.take 12 }

private def s3P7 : S3FastState :=
  { s3BootState s3ProbePages2 with
    pcIdx    := 197
    regs     := (zeroRegFile.set 5#5 0xFFFFFFFFFFFFFFFE#64).set 17#5 4#64
    mepc     := 0x4028#64
    mcause   := 3#64
    satp     := SATP_DOMB
    mcycle   := 400
    mmuWalks := 52
    uartTx   := expectedUartStage3.take 12
    halted   := true }

set_option maxRecDepth 32768 in
private theorem s3_probe_1 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 44 (expectedProbeReturns.take 1, .inl (s3EnterA s3ProbePages)) =
      some (expectedProbeReturns.take 2, .inl s3P1) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_2 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 18 (expectedProbeReturns.take 2, .inl s3P1) =
      some (expectedProbeReturns.take 2, .inr s3P2T) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_3 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 85 (expectedProbeReturns.take 2, .inr s3P2T) =
      some (expectedProbeReturns.take 3, .inl s3P2) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_4 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 24 (expectedProbeReturns.take 3, .inl s3P2) =
      some (expectedProbeReturns.take 4, .inl s3P3) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_5 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 23 (expectedProbeReturns.take 4, .inl s3P3) =
      some (expectedProbeReturns.take 5, .inl s3P4) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_6 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 59 (expectedProbeReturns.take 5, .inl s3P4) =
      some (expectedProbeReturns.take 6, .inl s3P5) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_7 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 56 (expectedProbeReturns.take 6, .inl s3P5) =
      some (expectedProbeReturns.take 7, .inl s3P6) :=
  s3ProbeRun_of_table rfl

set_option maxRecDepth 32768 in
private theorem s3_probe_8 :
    s3ProbeRun s3ProbeATree s3ProbeBTree 19 (expectedProbeReturns.take 7, .inl s3P6) =
      some (expectedProbeReturns.take 7, .inr s3P7) :=
  s3ProbeRun_of_table rfl

private theorem s3_probe_trace :
    traceStage3Returns (44 + (18 + (85 + (24 + (23 + (59 + (56 + (19 + 0))))))))
        (s3ProbeState (.inl (s3EnterA s3ProbePages))) (expectedProbeReturns.take 1) =
      (expectedProbeReturns.take 7, s3ProbeState (.inr s3P7)) := by
  refine s3_probe_chain s3_probe_1 (fun h1 => ?_) ⟨⟨rfl, rfl, s3PtOk_boot _ _ _⟩, rfl⟩
  refine s3_probe_chain s3_probe_2 (fun h2 => ?_) h1
  refine s3_probe_chain s3_probe_3 (fun h3 => ?_) h2
  refine s3_probe_chain s3_probe_4 (fun h4 => ?_) h3
  refine s3_probe_chain s3_probe_5 (fun h5 => ?_) h4
  refine s3_probe_chain s3_probe_6 (fun h6 => ?_) h5
  refine s3_probe_chain s3_probe_7 (fun h7 => ?_) h6
  exact s3_probe_chain s3_probe_8 (fun _ => rfl) h7

private theorem stage3_superopt_isolation_ok :
    passesStage3Isolation bootStage3SuperoptRom = true := by
  unfold passesStage3Isolation
  rw [stage3ProbeState_eq, show STAGE3_PROBE_FUEL = 81 + (1 + (44 + (18 + (85 + (24 + (23 + (59 + (56 + (19 + 0))))))))) from rfl,
      traceStage3Returns_add, traceStage3Returns_of_verify 81 _ _ true true 0 [] s3_probe_boot,
      traceStage3Returns_add, s3_probe_enter,
      show traceStage3Returns _ (s3EnterA s3ProbePages).toStage3State [⟨0x2000#64, SATP_DOMA, []⟩] = _ from
        s3_probe_trace]
  decide

private theorem stage3_superopt_boot_ok :
    passesStage3Boot bootStage3SuperoptRom 330 = true := by
  unfold passesStage3Boot
  dsimp only
  rw [s3_boot_trace]
  decide

/-- The facts about the booted machine that the two corollaries below use. They come from the boot
    run alone, so the proofs of the corollaries do not depend on the isolation probe. -/
private theorem stage3_superopt_booted :
    let st := runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)
    stage3PmpActive st ∧ stage3DomBPtValid st ∧ st.satp = SATP_DOMB :=
  have h := passesStage3Boot_unpack bootStage3SuperoptRom 330 stage3_superopt_boot_ok
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem stage3_superopt_contract_ok :
    passesStage3Contract bootStage3SuperoptRom 330 = true := by
  unfold passesStage3Contract
  rw [stage3_superopt_boot_ok, stage3_superopt_isolation_ok]; rfl

/-- Stage-3 Headline Theorem 1 (`stage3_baseline_boots_ok`):
    Baseline Stage-3 ROM (297 insns / 1188 B / 353 cycles) boots live 3-level Sv39 page tables
    before locking 7-entry PMP (`pmp6` read-only), runs Domain A (`ASID 1`) -> M-mode RV64M
    `F_{2^61 - 1}` Wegman–Carter MAC -> scrubbed ASID context switch -> Domain B (`ASID 2`),
    verifies authentic MAC (`"MAC_"`), rejects 1-bit tamper (`"REJ_"`), traps cross-domain Sv39
    Load Page Fault (`mcause = 13`, `"MMU_"`), traps adversarial Vault PTE at PMP1 (`mcause = 5`,
    `mtval = 0x1000`, `"OK\n"`), and halts cleanly at WFI with `mmuWalks = 23`, Vault canary `0xA5`,
    and stored mailbox tag matching `PhysProofISA.ItsCrypto.wcMac61`.

    `passesStage3Contract` also contains the isolation probe `passesStage3Isolation`: Domain B sees
    none of Domain A's registers, and a syscall that belongs to the other domain is refused. -/
theorem stage3_baseline_boots_ok :
    let st := runStage3 STAGE3_FUEL (mkStage3State bootStage3BaselineRom domAPayload domBPayload)
    passesStage3Contract bootStage3BaselineRom 353 = true ∧
    observeStage3 st = expectedStage3Obs ∧
    st.mcycle = 353 ∧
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
   passesStage3Boot_unpack bootStage3BaselineRom 353
     (Bool.and_eq_true _ _ ▸ stage3_baseline_contract_ok : _ ∧ _).1⟩

/-- Stage-3 Headline Theorem 2 (`stage3_superopt_boots_ok`):
    Superoptimized Stage-3 ROM (214 insns / 856 B / 330 cycles) satisfies the exact same full
    Stage-3 live Sv39 + ASID context-switch + `F_{2^61 - 1}` Wegman–Carter IPC contract, including
    the isolation probe. -/
theorem stage3_superopt_boots_ok :
    let st := runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)
    passesStage3Contract bootStage3SuperoptRom 330 = true ∧
    observeStage3 st = expectedStage3Obs ∧
    st.mcycle = 330 ∧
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
   passesStage3Boot_unpack bootStage3SuperoptRom 330 stage3_superopt_boot_ok⟩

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
    Strict ROM size reduction (`214 < 297` insns = `-27.9%` / `-332` B) AND strict execution
    cycle reduction (`330 < 353` cycles = `-6.5%` / `-23` cycles) of `bootStage3SuperoptRom`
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
    stage3_superopt_booted.1
    stage3_superopt_booted.2.1
    stage3_superopt_booted.2.2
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
    stage3_superopt_booted.1
    stage3_superopt_booted.2.1
    stage3_superopt_booted.2.2
    va width hWidth acc hLo hHi

/-! ### Section 7: Accesses That Cross a Page (Regression) -/

/-- The booted Stage-3 machine with Domain A resumed in U-mode at virtual address `pc`, `a1 = addr`
    and every other register zero. Domain A can reach such a state by itself: its code page holds
    `sd a0, 0(a1)` at `0x200C` and `ld a0, 0(a1)` at `0x2010`. -/
def bootedDomA (pc addr : BitVec 64) : Stage3State :=
  { runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload) with
    privMode := PRIV_U, satp := SATP_DOMA, halted := false, pc := pc,
    regs := fun r => if r == 11#5 then addr else 0#64 }

private theorem stage3_superopt_final_state :
    runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload) =
      s3End.toStage3State := by
  rw [← verifyStage3Trace_state STAGE3_FUEL _ true 0, s3_boot_trace]

set_option maxRecDepth 8192 in
/-- Domain A cannot reach Domain B's page through an access that starts in its own page. Domain A's
    data page ends at virtual address `0x3FFF`. Address `0x4000` is not mapped for Domain A, and in
    physical memory Domain B's code page comes next. An 8-byte load at `0x3FFC` raises load
    address-misaligned (4) and leaves `a0` alone; an 8-byte store there raises store
    address-misaligned (6) and leaves memory alone. Without the page-crossing check in
    `translateStage3` the load succeeds and returns the first four bytes of Domain B's code. -/
theorem stage3_booted_page_straddle_traps :
    translateStage3 (bootedDomA 0x2010#64 0x3FFC#64) 0x4000#64 4 .read = .pageFault ∧
    translateStage3 (bootedDomA 0x2010#64 0x3FFC#64) 0x3FFC#64 4 .read = .ok 0x80003FFC#64 ∧
    translateStage3 (bootedDomA 0x2010#64 0x3FFC#64) 0x3FFC#64 8 .read = .misaligned ∧
    (let s := stepStage3 (bootedDomA 0x2010#64 0x3FFC#64)
     s.mcause = CAUSE_LOAD_MISALIGNED ∧ s.mtval = 0x3FFC#64 ∧ s.mepc = 0x2010#64 ∧
     s.privMode = PRIV_M ∧ s.regs 10#5 = 0#64) ∧
    (let s := stepStage3 (bootedDomA 0x200C#64 0x3FFC#64)
     s.mcause = CAUSE_STORE_MISALIGNED ∧ s.mtval = 0x3FFC#64 ∧ s.mepc = 0x200C#64 ∧
     s.privMode = PRIV_M ∧ readU64 s.mem 0x80003FFC#64 = readU64 (bootedDomA 0#64 0#64).mem 0x80003FFC#64) := by
  unfold bootedDomA
  rw [stage3_superopt_final_state]
  decide

/-- On the booted machine, in either domain's address space and for every address, width and access
    kind, a U-mode access that succeeds stays inside one page. -/
theorem stage3_booted_no_page_cross (satp va pa : BitVec 64) (width : Nat) (acc : MemAccess)
    (hSatp : satp = SATP_DOMA ∨ satp = SATP_DOMB) :
    let stBoot := runStage3 STAGE3_FUEL (mkStage3State bootStage3SuperoptRom domAPayload domBPayload)
    translateStage3 { stBoot with privMode := PRIV_U, satp := satp } va width acc = .ok pa →
      va.toNat % 4096 + width ≤ 4096 :=
  translateStage3_ok_no_page_cross _ va pa width acc (show PRIV_U ≠ PRIV_M by decide)
    (show satpMode satp = SATP_MODE_SV39 by rcases hSatp with rfl | rfl <;> decide)

/-! ### Section 8: Every System Call, for Every Machine State

The runs in the sections above start from reset with fixed payloads. The theorems here are about
`bootStage3SuperoptRom` at the handler entry (`Stage3EcallEntry`), with arbitrary registers, memory and
history: what a domain gets back from an `ecall` does not depend on what the other domain left behind,
beyond what the call is meant to pass on. -/

/-- The register file that holds the values of `g`. -/
private def RegFile32.ofFun (g : BitVec 5 → BitVec 64) : RegFile32 :=
  ⟨⟨⟨⟨⟨g 0#5, g 1#5⟩, ⟨g 2#5, g 3#5⟩⟩, ⟨⟨g 4#5, g 5#5⟩, ⟨g 6#5, g 7#5⟩⟩⟩,
    ⟨⟨⟨g 8#5, g 9#5⟩, ⟨g 10#5, g 11#5⟩⟩, ⟨⟨g 12#5, g 13#5⟩, ⟨g 14#5, g 15#5⟩⟩⟩⟩,
    ⟨⟨⟨⟨g 16#5, g 17#5⟩, ⟨g 18#5, g 19#5⟩⟩, ⟨⟨g 20#5, g 21#5⟩, ⟨g 22#5, g 23#5⟩⟩⟩,
    ⟨⟨⟨g 24#5, g 25#5⟩, ⟨g 26#5, g 27#5⟩⟩, ⟨⟨g 28#5, g 29#5⟩, ⟨g 30#5, g 31#5⟩⟩⟩⟩⟩

private theorem RegFile32.get_ofFun (g : BitVec 5 → BitVec 64) (h0 : g 0#5 = 0#64) :
    (RegFile32.ofFun g).get = g := by
  funext r
  have h : ∀ i : Nat, i < 32 → (RegFile32.ofFun g).get (BitVec.ofNat 5 i) = g (BitVec.ofNat 5 i) := by
    intro i hi
    match i, hi with
    | 0, _ => exact h0.symm
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => rfl
    | 11, _ => rfl
    | 12, _ => rfl
    | 13, _ => rfl
    | 14, _ => rfl
    | 15, _ => rfl
    | 16, _ => rfl
    | 17, _ => rfl
    | 18, _ => rfl
    | 19, _ => rfl
    | 20, _ => rfl
    | 21, _ => rfl
    | 22, _ => rfl
    | 23, _ => rfl
    | 24, _ => rfl
    | 25, _ => rfl
    | 26, _ => rfl
    | 27, _ => rfl
    | 28, _ => rfl
    | 29, _ => rfl
    | 30, _ => rfl
    | 31, _ => rfl
    | n + 32, h => exact absurd h (by omega)
  have hr := h r.toNat r.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hr

/-- The pages of a memory `m` whose ROM page holds the superoptimised ROM. -/
private def s3PagesOf (m : BitVec 64 → BitVec 8) : Stage3Pages :=
  { p0 := fastRomPage s3RomTree
    p1 := s3RestPage m 1
    p2 := s3RestPage m 2
    p3 := s3RestPage m 3
    p4 := s3RestPage m 4
    p5 := s3RestPage m 5
    p8 := s3RestPage m 8
    p9 := s3RestPage m 9
    pA := s3RestPage m 10
    pB := s3RestPage m 11
    pC := s3RestPage m 12
    pD := s3RestPage m 13
    rest := m }

/-- The ROM page holds `bootStage3SuperoptRom`, followed by zeros. U-mode cannot change it: the locked
    PMP denies every access to it. -/
def stage3RomLoaded (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ off : Nat, off < 4096 →
    m (BitVec.ofNat 64 (0x80000000 + off)) =
      initStage3Mem bootStage3SuperoptRom [] [] (BitVec.ofNat 64 (0x80000000 + off))

private theorem mkPageMem_page0 (ps : Stage3Pages) (off : Nat) (hOff : off < 4096) :
    mkPageMem ps (BitVec.ofNat 64 (0x80000000 + off)) = ps.p0 off := by
  have hN : (BitVec.ofNat 64 (0x80000000 + off)).toNat = 0x80000000 + 4096 * 0 + off :=
    (bv64_toNat_ofNat_small _ (Nat.lt_trans (Nat.add_lt_add_left hOff _) (by decide))).trans
      (congrArg (· + off) (Nat.add_zero 0x80000000).symm)
  have hLo : 0x80000000 ≤ (BitVec.ofNat 64 (0x80000000 + off)).toNat := by rw [hN]; exact s3_pg_lo 0 off
  have hHi : (BitVec.ofNat 64 (0x80000000 + off)).toNat < 0x80010000 := by
    rw [hN]; exact s3_pg_hi 0 off (by decide) hOff
  unfold mkPageMem
  rw [s3_inPageRange_of_bounds _ hLo hHi, ite_true_s3, hN, s3_pg_div 0 off hOff, s3_pg_mod 0 off hOff,
      Stage3Pages.get_0]

private theorem mkPageMem_s3PagesOf (m : BitVec 64 → BitVec 8) (h : stage3RomLoaded m) :
    mkPageMem (s3PagesOf m) = m := by
  have hInit := initStage3Mem_eq_mkPageMem [] [] .empty .empty (fun _ => rfl) (fun _ => rfl) (by decide) (by decide)
  funext addr
  unfold mkPageMem
  split
  · rename_i hIn
    have hB := (s3_inPageRange_iff addr).mp hIn
    have hD := Nat.div_add_mod (addr.toNat - 0x80000000) 4096
    have hR : (addr.toNat - 0x80000000) % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have hP : (addr.toNat - 0x80000000) / 4096 < 16 := by omega
    have hA : addr = BitVec.ofNat 64 (0x80000000 + 4096 * ((addr.toNat - 0x80000000) / 4096) +
        (addr.toNat - 0x80000000) % 4096) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have key : ∀ pg off : Nat, pg < 16 → off < 4096 →
        (s3PagesOf m).get pg off = m (BitVec.ofNat 64 (0x80000000 + 4096 * pg + off)) := by
      intro pg off hpg hoff
      match pg, hpg with
      | 0, _ =>
        have h1 := h off hoff
        rw [hInit, mkPageMem_page0 _ off hoff] at h1
        exact h1.symm
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
      | 8, _ => rfl
      | 9, _ => rfl
      | 10, _ => rfl
      | 11, _ => rfl
      | 12, _ => rfl
      | 13, _ => rfl
      | 14, _ => rfl
      | 15, _ => rfl
      | n + 16, h => exact absurd h (by omega)
    rw [key _ _ hP hR, ← hA]
  · rfl

private theorem RegFile32.get_set (rf : RegFile32) (rd r : BitVec 5) (v : BitVec 64) :
    (rf.set rd v).get r = if (r == rd && rd != 0#5) = true then v else rf.get r := by
  unfold RegFile32.set
  by_cases h0 : rd = 0#5
  · subst h0; simp
  · have hb : (rd == 0#5) = false := beq_false_of_ne h0
    have hn : (rd != 0#5) = true := by simp [h0]
    rw [hb, hn, Bool.and_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold RegFile32.get
    by_cases hr : r = rd
    · subst hr
      simp only [hb, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, RegFile32.getRaw_setRaw_self]
    · have hrb : (r == rd) = false := beq_false_of_ne hr
      simp only [hrb, Bool.false_eq_true, ↓reduceIte, RegFile32.getRaw_setRaw_ne rf rd r v hr]

/-! #### What the handler does, for every value of the registers

An abstract run of the ROM. It knows a 64-bit value as a constant, as an initial value plus a constant,
or not at all, and follows both ways of a branch that it cannot decide. `s3AbsRun_sound` ties it to the
machine, so one closed computation covers all states with a given `mcause`, `satp` and syscall number. -/

/-- What is known about a value. `sym none k` is the initial `mepc` plus `k`, and `sym (some r) k` the
    initial value of register `r` plus `k`. -/
private inductive S3AV
  | top
  | const (v : BitVec 64)
  | sym (s : Option (BitVec 5)) (k : BitVec 64)
  deriving DecidableEq

private def S3AV.den (env : Option (BitVec 5) → BitVec 64) : S3AV → BitVec 64 → Prop
  | .top, _ => True
  | .const v, c => c = v
  | .sym s k, c => c = env s + k

private def S3AV.constD : S3AV → BitVec 64
  | .const v => v
  | _ => 0#64

private def S3AV.isConst : S3AV → Bool
  | .const _ => true
  | _ => false

private def S3AV.addImm : S3AV → BitVec 64 → S3AV
  | .top, _ => .top
  | .const v, i => .const (v + i)
  | .sym s k, i => .sym s (k + i)

private theorem S3AV.den_addImm {env : Option (BitVec 5) → BitVec 64} {a : S3AV} {c : BitVec 64}
    (i : BitVec 64) (h : a.den env c) : (a.addImm i).den env (c + i) := by
  cases a with
  | top => trivial
  | const v => exact congrArg (· + i) h
  | sym s k => exact (congrArg (· + i) h).trans (BitVec.add_assoc _ _ _)

private theorem S3AV.den_const {env : Option (BitVec 5) → BitVec 64} {a : S3AV} {c : BitVec 64}
    (hC : a.isConst = true) (h : a.den env c) : c = a.constD := by
  cases a with
  | const v => exact h
  | top => cases hC
  | sym s k => cases hC

/-- The registers that `s3EvalAlu` reads. -/
private def s3AluSrcs : Stage3Instr → List (BitVec 5)
  | .mul _ a b | .mulhu _ a b => [a, b]
  | .base (.addi _ a _) | .base (.ori _ a _) | .base (.andi _ a _)
  | .base (.slli _ a _) | .base (.srli _ a _) => [a]
  | .base (.add _ a b) | .base (.sub _ a b) | .base (.xor _ a b)
  | .base (.or _ a b) | .base (.and _ a b) => [a, b]
  | _ => []

private theorem s3EvalAlu_congr (pc64 : BitVec 64) (r1 r2 : RegFile32) (ins : Stage3Instr)
    (h : ∀ r ∈ s3AluSrcs ins, r1.get r = r2.get r) :
    s3EvalAlu pc64 r1 ins = s3EvalAlu pc64 r2 ins := by
  cases ins with
  | base b =>
    cases b <;>
      first
      | rfl
      | (simp only [s3AluSrcs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
         simp only [s3EvalAlu, h])
  | _ =>
    first
    | rfl
    | (simp only [s3AluSrcs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
       simp only [s3EvalAlu, h])

private theorem s3EvalAlu_shape (pc64 : BitVec 64) (r1 r2 : RegFile32) (ins : Stage3Instr) :
    (s3EvalAlu pc64 r1 ins).map (·.1) = (s3EvalAlu pc64 r2 ins).map (·.1) := by
  cases ins with
  | base b => cases b <;> rfl
  | _ => rfl

private def s3AbsAlu (pc64 : BitVec 64) (regs : BitVec 5 → S3AV) (ins : Stage3Instr) :
    Option (BitVec 5 × S3AV) :=
  match s3EvalAlu pc64 (RegFile32.ofFun fun r => (regs r).constD) ins with
  | none => none
  | some (rd, v) =>
    match ins with
    | .base (.addi _ rs1 imm) => some (rd, (regs rs1).addImm (imm.signExtend 64))
    | _ => some (rd, if (s3AluSrcs ins).all fun r => (regs r).isConst then .const v else .top)

private theorem s3AbsAlu_none {pc64 : BitVec 64} {regs : BitVec 5 → S3AV} (rf : RegFile32)
    {ins : Stage3Instr} (h : s3AbsAlu pc64 regs ins = none) : s3EvalAlu pc64 rf ins = none := by
  have hShape := s3EvalAlu_shape pc64 (RegFile32.ofFun fun r => (regs r).constD) rf ins
  unfold s3AbsAlu at h
  cases hE : s3EvalAlu pc64 (RegFile32.ofFun fun r => (regs r).constD) ins with
  | none =>
    rw [hE] at hShape
    cases hG : s3EvalAlu pc64 rf ins with
    | none => rfl
    | some p => rw [hG] at hShape; cases hShape
  | some p =>
    rw [hE] at h
    dsimp only at h
    split at h <;> cases h

private theorem s3AbsAlu_some {env : Option (BitVec 5) → BitVec 64} {pc64 : BitVec 64}
    {regs : BitVec 5 → S3AV} {rf : RegFile32} {ins : Stage3Instr} {rd : BitVec 5} {a : S3AV}
    (h0 : regs 0#5 = .const 0#64) (hR : ∀ r, (regs r).den env (rf.get r))
    (h : s3AbsAlu pc64 regs ins = some (rd, a)) :
    ∃ v, s3EvalAlu pc64 rf ins = some (rd, v) ∧ a.den env v := by
  have hShape := s3EvalAlu_shape pc64 (RegFile32.ofFun fun r => (regs r).constD) rf ins
  have hRep : (RegFile32.ofFun fun r => (regs r).constD).get = fun r => (regs r).constD :=
    RegFile32.get_ofFun _ (by rw [h0]; rfl)
  unfold s3AbsAlu at h
  cases hE : s3EvalAlu pc64 (RegFile32.ofFun fun r => (regs r).constD) ins with
  | none => rw [hE] at h; cases h
  | some p =>
    obtain ⟨rd', v⟩ := p
    rw [hE] at h hShape
    dsimp only at h
    split at h
    · rename_i rd'' rs1 imm
      cases h
      refine ⟨rf.get rs1 + imm.signExtend 64, ?_, S3AV.den_addImm _ (hR rs1)⟩
      have : rd'' = rd := by
        simp only [s3EvalAlu, Option.some.injEq, Prod.mk.injEq] at hE; exact hE.1
      subst this; rfl
    · cases h
      split
      · rename_i hAll
        refine ⟨v, ?_, rfl⟩
        rw [← hE]
        refine (s3EvalAlu_congr pc64 _ rf ins fun r hr => ?_).symm
        rw [hRep]
        exact (S3AV.den_const (List.all_eq_true.mp hAll r hr) (hR r)).symm
      · cases hG : s3EvalAlu pc64 rf ins with
        | none => rw [hG] at hShape; cases hShape
        | some q =>
          rw [hG] at hShape
          have hq : rd = q.1 := Option.some.inj hShape
          exact ⟨q.2, by rw [hq], trivial⟩

/-- The abstract machine state. `mepc` is the last value written to that register, before the machine makes
    it legal, and `none` if there was no write yet. `stores` lists the 8-byte writes to the Vault page, newest first, as
    offset and value; `uart` the bytes sent since the start. -/
private structure S3Abs where
  pcIdx  : Nat
  regs   : BitVec 5 → S3AV
  mepc   : Option S3AV
  mcause : BitVec 64
  satp   : BitVec 64
  stores : List (Nat × S3AV)
  uart   : List (BitVec 8)

private def s3AbsSet (regs : BitVec 5 → S3AV) (rd : BitVec 5) (v : S3AV) : BitVec 5 → S3AV :=
  fun r => if (r == rd && rd != 0#5) = true then v else regs r

/-- The instruction index of a jump target, if it is a word of the ROM page. -/
private def s3Target (tgt : BitVec 64) : Option Nat :=
  if 0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0 then
    some ((tgt.toNat - 0x80000000) / 4)
  else none

/-- Whether two values differ, if that is known. `ne` lists facts `x_r ≠ v` about initial registers. -/
private def s3AbsNe (ne : List (BitVec 5 × BitVec 64)) : S3AV → S3AV → Option Bool
  | .const u, .const v => some (u != v)
  | .sym (some r) k, .const v => if ne.any fun p => p.1 == r && p.2 + k == v then some true else none
  | _, _ => none

/-- All possible next states, or `none` if the step is outside what the abstract run covers. -/
private def s3AbsStep (ne : List (BitVec 5 × BitVec 64)) (a : S3Abs) : Option (List S3Abs) :=
  match s3RomTree.get a.pcIdx with
  | none => none
  | some w =>
    let pc64 := MROM_BASE + BitVec.ofNat 64 (4 * a.pcIdx)
    let ins := decodeStage3 w
    let nx : S3Abs := { a with pcIdx := a.pcIdx + 1 }
    match s3AbsAlu pc64 a.regs ins with
    | some (rd, v) => some [{ nx with regs := s3AbsSet a.regs rd v }]
    | none =>
      match s3ClassifyMOp ins with
      | some (.sfenceVma _ _) => some [nx]
      | some (.bne rs1 rs2 off) =>
        match s3Target (pc64 + off.signExtend 64) with
        | none => none
        | some t =>
          match s3AbsNe ne (a.regs rs1) (a.regs rs2) with
          | some true => some [{ a with pcIdx := t }]
          | some false => some [nx]
          | none => some [{ a with pcIdx := t }, nx]
      | some (.bltu _ _ off) =>
        match s3Target (pc64 + off.signExtend 64) with
        | none => none
        | some t => some [{ a with pcIdx := t }, nx]
      | some (.jal rd off) =>
        match s3Target (pc64 + off.signExtend 64) with
        | none => none
        | some t => some [{ a with pcIdx := t, regs := s3AbsSet a.regs rd (.const (pc64 + 4#64)) }]
      | some (.jalr rd rs1 imm) =>
        match (a.regs rs1).isConst with
        | false => none
        | true =>
          match s3Target (((a.regs rs1).constD + imm.signExtend 64) &&& ~~~1#64) with
          | none => none
          | some t => some [{ a with pcIdx := t, regs := s3AbsSet a.regs rd (.const (pc64 + 4#64)) }]
      | some (.ld rd rs1 imm) =>
        let pa := (a.regs rs1).constD + imm.signExtend 64
        if (a.regs rs1).isConst && (0x80001000 ≤ pa.toNat && pa.toNat + 8 ≤ 0x80002000) then
          some [{ nx with regs := s3AbsSet a.regs rd .top }]
        else none
      | some (.sd rs1 rs2 imm) =>
        let pa := (a.regs rs1).constD + imm.signExtend 64
        if (a.regs rs1).isConst && (0x80001000 ≤ pa.toNat && pa.toNat + 8 ≤ 0x80002000) then
          some [{ nx with stores := (pa.toNat - 0x80001000, a.regs rs2) :: a.stores }]
        else none
      | some (.sb rs1 rs2 imm) =>
        if (a.regs rs1).isConst && ((a.regs rs1).constD + imm.signExtend 64 == UART0_BASE) &&
            (a.regs rs2).isConst then
          some [{ nx with uart := a.uart ++ [(a.regs rs2).constD.extractLsb' 0 8] }]
        else none
      | some (.csrrw rd rs1 csr) =>
        if rd == 0#5 && csr == CSR_MEPC then some [{ nx with mepc := some (a.regs rs1) }]
        else if rd == 0#5 && csr == CSR_SATP && (a.regs rs1).isConst then
          some [{ nx with satp := legalSatp a.satp (a.regs rs1).constD }]
        else none
      | some (.csrrs rd rs1 csr) =>
        if rs1 == 0#5 && csr == CSR_MCAUSE then
          some [{ nx with regs := s3AbsSet a.regs rd (.const a.mcause) }]
        else if rs1 == 0#5 && csr == CSR_MEPC && a.mepc.isNone then
          some [{ nx with regs := s3AbsSet a.regs rd (.sym none 0#64) }]
        else if rs1 == 0#5 && csr == CSR_SATP then
          some [{ nx with regs := s3AbsSet a.regs rd (.const a.satp) }]
        else none
      | _ => none

/-- Every state in which the abstract run can reach an `mret`. `none` if it leaves what is covered or
    needs more than the given number of steps. -/
private def s3AbsRun (ne : List (BitVec 5 × BitVec 64)) : Nat → S3Abs → Option (List S3Abs)
  | n, a =>
    if s3RomTree.get a.pcIdx == some encMret then some [a]
    else
      match n with
      | 0 => none
      | n + 1 =>
        match s3AbsStep ne a with
        | some [b] => s3AbsRun ne n b
        | some [b, c] =>
          match s3AbsRun ne n b, s3AbsRun ne n c with
          | some l, some m => some (l ++ m)
          | _, _ => none
        | _ => none

/-- `p` is the page `p0` after the abstract `stores`. -/
private def S3StoresRel (env : Option (BitVec 5) → BitVec 64) (p0 : Nat → BitVec 8) :
    List (Nat × S3AV) → (Nat → BitVec 8) → Prop
  | [], p => p = p0
  | (off, a) :: l, p => ∃ q v, S3StoresRel env p0 l q ∧ a.den env v ∧ p = pageWriteU64 q off v

/-- `c` is the content of `mepc`: the initial one, or the legal value `legalEpc v` for the last write `v`. -/
private def S3EpcRel (env : Option (BitVec 5) → BitVec 64) : Option S3AV → BitVec 64 → Prop
  | none, c => c = env none
  | some a, c => ∃ v, a.den env v ∧ c = legalEpc v

/-- The kernel state `g` is one that `a` describes, in a run that began with the pages `ps` and the
    UART history `u0`. -/
private structure S3Rel (env : Option (BitVec 5) → BitVec 64) (ps : Stage3Pages) (u0 : List (BitVec 8))
    (a : S3Abs) (g : S3FastState) : Prop where
  pc     : g.pcIdx = a.pcIdx
  r0     : a.regs 0#5 = .const 0#64
  regs   : ∀ r, (a.regs r).den env (g.regs.get r)
  mepc   : S3EpcRel env a.mepc g.mepc
  mcause : g.mcause = a.mcause
  satp   : g.satp = a.satp
  stores : S3StoresRel env ps.p1 a.stores g.pages.p1
  frame  : g.pages = { ps with p1 := g.pages.p1 }
  uart   : g.uartTx = u0 ++ a.uart
  halted : g.halted = false
  mstat  : g.mstatus = 0x0000000A00000000#64
  pmp    : stage3PmpActive g.toStage3State

private theorem s3AbsSet_den {env : Option (BitVec 5) → BitVec 64} {regs : BitVec 5 → S3AV} {rf : RegFile32}
    {rd : BitVec 5} {a : S3AV} {v : BitVec 64} (hR : ∀ r, (regs r).den env (rf.get r)) (hv : a.den env v) :
    ∀ r, (s3AbsSet regs rd a r).den env ((rf.set rd v).get r) := by
  intro r
  unfold s3AbsSet
  rw [RegFile32.get_set]
  cases (r == rd && rd != 0#5)
  · exact hR r
  · exact hv

private theorem s3AbsSet_r0 {regs : BitVec 5 → S3AV} (rd : BitVec 5) (a : S3AV) (h : regs 0#5 = .const 0#64) :
    s3AbsSet regs rd a 0#5 = .const 0#64 := by
  unfold s3AbsSet
  cases hC : ((0#5 : BitVec 5) == rd && rd != 0#5)
  · exact h
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hC
    exact absurd hC.1.symm hC.2

private theorem s3Target_some {tgt : BitVec 64} {t : Nat} (h : s3Target tgt = some t) :
    (0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0) = true ∧
      t = (tgt.toNat - 0x80000000) / 4 := by
  have ⟨h1, h2⟩ := if_none_elim h
  exact ⟨h1, (Option.some.inj h2).symm⟩

private theorem s3AbsNe_sound {env : Option (BitVec 5) → BitVec 64} {ne : List (BitVec 5 × BitVec 64)}
    (hne : ∀ p ∈ ne, env (some p.1) ≠ p.2) {x y : S3AV} {u v : BitVec 64} {b : Bool}
    (hx : x.den env u) (hy : y.den env v) (h : s3AbsNe ne x y = some b) : (u != v) = b := by
  unfold s3AbsNe at h
  split at h
  · cases h; rw [show u = _ from hx, show v = _ from hy]
  · rename_i r k c
    split at h
    · rename_i hAny
      cases h
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hAny
      simp only [Bool.and_eq_true, beq_iff_eq] at hpe
      have hu : u = env (some r) + k := hx
      have hv : v = c := hy
      rw [bne_iff_ne, hu, hv, ← hpe.1, ← hpe.2]
      intro hc
      exact hne p hp (by have := congrArg (· - k) hc; simpa [BitVec.add_sub_cancel] using this)
    · cases h
  · cases h

private theorem Stage3Pages.set_1 (ps : Stage3Pages) (f : Nat → BitVec 8) :
    ps.set 1 f = { ps with p1 := f } := rfl

private theorem Stage3Pages.get_1 (ps : Stage3Pages) : ps.get 1 = ps.p1 := rfl

private theorem Stage3Pages.frame_p1 {q ps : Stage3Pages} (h : q = { ps with p1 := q.p1 })
    (f : Nat → BitVec 8) : ({ q with p1 := f } : Stage3Pages) = { ps with p1 := f } := by
  cases q; cases ps
  simp only [Stage3Pages.mk.injEq] at h ⊢
  exact ⟨h.1, trivial, h.2.2⟩

private theorem s3AbsStep_sound {env : Option (BitVec 5) → BitVec 64} {ne : List (BitVec 5 × BitVec 64)}
    (hne : ∀ p ∈ ne, env (some p.1) ≠ p.2) {ps : Stage3Pages} {u0 : List (BitVec 8)} {a : S3Abs}
    {g : S3FastState} {l : List S3Abs} (hR : S3Rel env ps u0 a g) (h : s3AbsStep ne a = some l) :
    ∃ b ∈ l, ∃ g', s3FastStep g = some g' ∧ S3Rel env ps u0 b g' := by
  unfold s3AbsStep at h
  unfold s3FastStep; rw [hR.halted]; dsimp only
  unfold s3FastStepActive; rw [hR.pc]
  cases hw : s3RomTree.get a.pcIdx with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h; dsimp only at h ⊢; rw [s3Decode_eq]
    generalize MROM_BASE + BitVec.ofNat 64 (4 * a.pcIdx) = pc64 at h ⊢
    generalize decodeStage3 w = ins at h ⊢
    cases hA : s3AbsAlu pc64 a.regs ins with
    | some p =>
      obtain ⟨rd, v⟩ := p
      rw [hA] at h; dsimp only at h
      obtain ⟨c, hc, hv⟩ := s3AbsAlu_some hR.r0 hR.regs hA
      rw [hc]; dsimp only
      cases h
      refine ⟨_, List.mem_singleton.mpr rfl, _, rfl, ?_⟩
      exact { hR with pc := rfl, r0 := s3AbsSet_r0 rd v hR.r0, regs := s3AbsSet_den hR.regs hv }
    | none =>
      rw [hA] at h; dsimp only at h
      rw [s3AbsAlu_none g.regs hA]; dsimp only
      cases hOp : s3ClassifyMOp ins with
      | none => rw [hOp] at h; cases h
      | some op =>
        rw [hOp] at h
        cases op with
        | sfenceVma r1 r2 =>
          cases h
          exact ⟨_, List.mem_singleton.mpr rfl, _, rfl, { hR with pc := rfl }⟩
        | bne r1 r2 off =>
          dsimp only at h ⊢
          cases hT : s3Target (pc64 + off.signExtend 64) with
          | none => rw [hT] at h; cases h
          | some t =>
            rw [hT] at h; dsimp only at h ⊢
            obtain ⟨hT1, hT2⟩ := s3Target_some hT
            rw [hT1, ite_true_s3, ← hT2]
            cases hB : (g.regs.get r1 != g.regs.get r2) with
            | true =>
              refine ⟨{ a with pcIdx := t }, ?_, _, rfl, { hR with pc := rfl }⟩
              cases hN : s3AbsNe ne (a.regs r1) (a.regs r2) with
              | none => rw [hN] at h; cases h; exact List.mem_cons_self
              | some b =>
                rw [hN] at h
                cases (s3AbsNe_sound hne (hR.regs r1) (hR.regs r2) hN).symm.trans hB
                cases h; exact List.mem_cons_self
            | false =>
              refine ⟨{ a with pcIdx := a.pcIdx + 1 }, ?_, _, rfl, { hR with pc := rfl }⟩
              cases hN : s3AbsNe ne (a.regs r1) (a.regs r2) with
              | none => rw [hN] at h; cases h; exact List.mem_cons_of_mem _ List.mem_cons_self
              | some b =>
                rw [hN] at h
                cases (s3AbsNe_sound hne (hR.regs r1) (hR.regs r2) hN).symm.trans hB
                cases h; exact List.mem_cons_self
        | bltu r1 r2 off =>
          dsimp only at h ⊢
          cases hT : s3Target (pc64 + off.signExtend 64) with
          | none => rw [hT] at h; cases h
          | some t =>
            rw [hT] at h; dsimp only at h ⊢; cases h
            obtain ⟨hT1, hT2⟩ := s3Target_some hT
            rw [hT1, ite_true_s3, ← hT2]
            cases (g.regs.get r1).ult (g.regs.get r2) with
            | true =>
              exact ⟨{ a with pcIdx := t }, List.mem_cons_self, _, rfl, { hR with pc := rfl }⟩
            | false =>
              exact ⟨{ a with pcIdx := a.pcIdx + 1 }, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl,
                { hR with pc := rfl }⟩
        | jal rd off =>
          dsimp only at h ⊢
          cases hT : s3Target (pc64 + off.signExtend 64) with
          | none => rw [hT] at h; cases h
          | some t =>
            rw [hT] at h; dsimp only at h ⊢; cases h
            obtain ⟨hT1, hT2⟩ := s3Target_some hT
            rw [hT1, ite_true_s3, ← hT2]
            exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
              { hR with pc := rfl, r0 := s3AbsSet_r0 rd _ hR.r0, regs := s3AbsSet_den hR.regs rfl }⟩
        | jalr rd rs1 imm =>
          dsimp only at h ⊢
          cases hC : (a.regs rs1).isConst with
          | false => rw [hC] at h; cases h
          | true =>
            rw [hC] at h; dsimp only at h
            cases hT : s3Target (((a.regs rs1).constD + imm.signExtend 64) &&& ~~~1#64) with
            | none => rw [hT] at h; cases h
            | some t =>
              rw [hT] at h; dsimp only at h ⊢; cases h
              obtain ⟨hT1, hT2⟩ := s3Target_some hT
              rw [S3AV.den_const hC (hR.regs rs1), hT1, ite_true_s3, ← hT2]
              exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
                { hR with pc := rfl, r0 := s3AbsSet_r0 rd _ hR.r0, regs := s3AbsSet_den hR.regs rfl }⟩
        | ld rd rs1 imm =>
          dsimp only at h ⊢
          have ⟨h1, h2⟩ := if_none_elim h
          cases h2
          obtain ⟨hC, hB⟩ := (Bool.and_eq_true _ _).mp h1
          unfold s3StepLd; dsimp only
          rw [S3AV.den_const hC (hR.regs rs1), hB, ite_true_s3]
          exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
            { hR with pc := congrArg (· + 1) hR.pc, r0 := s3AbsSet_r0 rd _ hR.r0, regs := s3AbsSet_den hR.regs trivial }⟩
        | sd rs1 rs2 imm =>
          dsimp only at h ⊢
          have ⟨h1, h2⟩ := if_none_elim h
          cases h2
          obtain ⟨hC, hB⟩ := (Bool.and_eq_true _ _).mp h1
          unfold s3StepSd; dsimp only
          rw [S3AV.den_const hC (hR.regs rs1)]
          generalize ((a.regs rs1).constD + imm.signExtend 64).toNat = pa at hB ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
          rw [show (pa - 0x80000000) / 4096 = 1 by omega, show (pa - 0x80000000) % 4096 = pa - 0x80001000 by omega,
              show (0x80000000 ≤ pa && pa + 8 ≤ 0x80010000 && pa - 0x80001000 + 8 ≤ 4096 && 1 != 0 && isValidS3Page 1 &&
                (g.pmpcfg0 == 0#64 || 1 == 1)) = true by
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
                exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩, rfl⟩, Or.inr rfl⟩,
              ite_true_s3, Stage3Pages.set_1, Stage3Pages.get_1]
          generalize pa - 0x80001000 = off
          exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
            { hR with pc := congrArg (· + 1) hR.pc, stores := ⟨g.pages.p1, g.regs.get rs2, hR.stores, hR.regs rs2, rfl⟩, frame := Stage3Pages.frame_p1 hR.frame _ }⟩
        | sb rs1 rs2 imm =>
          dsimp only at h ⊢
          have ⟨h1, h2⟩ := if_none_elim h
          cases h2
          simp only [Bool.and_eq_true] at h1
          obtain ⟨⟨hC, hU⟩, hC2⟩ := h1
          unfold s3StepSb; dsimp only
          rw [S3AV.den_const hC (hR.regs rs1), S3AV.den_const hC2 (hR.regs rs2), hU]
          exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
            { hR with pc := congrArg (· + 1) hR.pc, uart := (congrArg (· ++ _) hR.uart).trans (List.append_assoc _ _ _) }⟩
        | csrrw rd rs1 csr =>
          dsimp only at h ⊢
          split at h
          · rename_i hC
            obtain ⟨h0, hK⟩ := (Bool.and_eq_true _ _).mp hC
            cases h; cases eq_of_beq h0; cases eq_of_beq hK
            exact ⟨_, List.mem_singleton.mpr rfl, _, rfl, { hR with pc := congrArg (· + 1) hR.pc, mepc := ⟨_, hR.regs rs1, rfl⟩ }⟩
          · have ⟨h1, h2⟩ := if_none_elim h
            cases h2
            simp only [Bool.and_eq_true] at h1
            obtain ⟨⟨h0, hK⟩, hC⟩ := h1
            cases eq_of_beq h0; cases eq_of_beq hK
            have hS : legalSatp g.satp (g.regs.get rs1) = legalSatp a.satp (a.regs rs1).constD := by
              rw [hR.satp, S3AV.den_const hC (hR.regs rs1)]
            exact ⟨_, List.mem_singleton.mpr rfl, _, rfl, { hR with pc := congrArg (· + 1) hR.pc, satp := hS }⟩
        | csrrs rd rs1 csr =>
          dsimp only at h ⊢
          split at h
          · rename_i hC
            obtain ⟨h0, hK⟩ := (Bool.and_eq_true _ _).mp hC
            cases h; cases eq_of_beq h0; cases eq_of_beq hK
            exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
              { hR with pc := rfl, r0 := s3AbsSet_r0 rd _ hR.r0, regs := s3AbsSet_den hR.regs hR.mcause }⟩
          · split at h
            · rename_i hC
              simp only [Bool.and_eq_true] at hC
              obtain ⟨⟨h0, hK⟩, hN⟩ := hC
              have hE : g.mepc = env none := by
                have hM := hR.mepc
                rw [Option.isNone_iff_eq_none.mp hN] at hM; exact hM
              cases h; cases eq_of_beq h0; cases eq_of_beq hK
              exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
                { hR with pc := rfl, r0 := s3AbsSet_r0 rd _ hR.r0,
                          regs := s3AbsSet_den hR.regs (hE.trans (BitVec.add_zero _).symm) }⟩
            · have ⟨h1, h2⟩ := if_none_elim h
              cases h2
              obtain ⟨h0, hK⟩ := (Bool.and_eq_true _ _).mp h1
              cases eq_of_beq h0; cases eq_of_beq hK
              exact ⟨_, List.mem_singleton.mpr rfl, _, rfl,
                { hR with pc := rfl, r0 := s3AbsSet_r0 rd _ hR.r0, regs := s3AbsSet_den hR.regs hR.satp }⟩
        | csrrc rd rs1 csr => cases h
        | wfi => cases h

private theorem s3AbsRun_sound {env : Option (BitVec 5) → BitVec 64} {ne : List (BitVec 5 × BitVec 64)}
    (hne : ∀ p ∈ ne, env (some p.1) ≠ p.2) {ps : Stage3Pages} {u0 : List (BitVec 8)} :
    ∀ (n : Nat) (a : S3Abs) (g : S3FastState) (l : List S3Abs), S3Rel env ps u0 a g → s3AbsRun ne n a = some l →
      ∃ k, k ≤ n ∧ ∃ b ∈ l, ∃ g', s3FastRun k g = some g' ∧ s3RomTree.get g'.pcIdx = some encMret ∧
        S3Rel env ps u0 b g' := by
  intro n
  induction n with
  | zero =>
    intro a g l hR h
    unfold s3AbsRun at h
    split at h
    · rename_i hM; cases h
      exact ⟨0, Nat.le_refl _, a, List.mem_singleton.mpr rfl, g, rfl, hR.pc ▸ eq_of_beq hM, hR⟩
    · cases h
  | succ n ih =>
    intro a g l hR h
    unfold s3AbsRun at h
    split at h
    · rename_i hM; cases h
      exact ⟨0, Nat.zero_le _, a, List.mem_singleton.mpr rfl, g, rfl, hR.pc ▸ eq_of_beq hM, hR⟩
    · dsimp only at h
      split at h
      · rename_i b hS
        obtain ⟨b', hb, g', hg, hR'⟩ := s3AbsStep_sound hne hR hS
        cases List.mem_singleton.mp hb
        obtain ⟨k, hk, c, hc, g'', hg', hEnd, hR''⟩ := ih b g' l hR' h
        exact ⟨k + 1, Nat.succ_le_succ hk, c, hc, g'', by unfold s3FastRun; rw [hg]; exact hg', hEnd, hR''⟩
      · rename_i b c hS
        obtain ⟨b', hb, g', hg, hR'⟩ := s3AbsStep_sound hne hR hS
        split at h
        · rename_i l1 l2 h1 h2
          cases h
          have hSub : ∃ l', s3AbsRun ne n b' = some l' ∧ ∀ y ∈ l', y ∈ l1 ++ l2 := by
            rcases List.mem_cons.mp hb with hb1 | hb2
            · exact ⟨l1, hb1 ▸ h1, fun y hy => List.mem_append_left _ hy⟩
            · exact ⟨l2, List.mem_singleton.mp hb2 ▸ h2, fun y hy => List.mem_append_right _ hy⟩
          obtain ⟨l', hl, hIn⟩ := hSub
          obtain ⟨k, hk, y, hy, g'', hg', hEnd, hR''⟩ := ih b' g' l' hR' hl
          exact ⟨k + 1, Nat.succ_le_succ hk, y, hIn y hy, g'', by unfold s3FastRun; rw [hg]; exact hg', hEnd, hR''⟩
        · cases h
      · cases h

private theorem runStage3_succ_last (n : Nat) (st : Stage3State) :
    runStage3 (n + 1) st = stepStage3 (runStage3 n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => unfold runStage3; exact ih (stepStage3 st)

/-- The machine has just taken an `ecall` from U-mode into the kernel of `bootStage3SuperoptRom`.
    `mstatus` has the value that every trap from U-mode leaves behind this kernel: `MPP` is U-mode, and
    `MPIE` and `MIE` are 0, because U-mode runs with `MIE = 0`.
    Registers, `mepc`, `satp`, page tables, the Vault, the domains' pages, all other memory, UART
    history and counters are arbitrary. -/
structure Stage3EcallEntry (st : Stage3State) : Prop where
  pc      : st.pc = 0x80000148#64
  priv    : st.privMode = PRIV_M
  running : st.halted = false ∧ st.trapped = false
  x0      : st.regs 0#5 = 0#64
  rom     : stage3RomLoaded st.mem
  pmp     : stage3PmpActive st
  mstatus : st.mstatus = 0x0000000A00000000#64
  mcause  : st.mcause = CAUSE_ECALL_U

private def s3OfState (st : Stage3State) : S3FastState :=
  { pcIdx := 82, regs := .ofFun st.regs, pages := s3PagesOf st.mem
    pmpcfg0 := st.pmpcfg0, pmpaddr0 := st.pmpaddr0, pmpaddr1 := st.pmpaddr1, pmpaddr2 := st.pmpaddr2
    pmpaddr3 := st.pmpaddr3, pmpaddr4 := st.pmpaddr4, pmpaddr5 := st.pmpaddr5, pmpaddr6 := st.pmpaddr6
    pmpaddr7 := st.pmpaddr7, mstatus := st.mstatus, mtvec := st.mtvec, mepc := st.mepc, mcause := st.mcause
    mtval := st.mtval, satp := st.satp, mcycle := st.mcycle, mmuWalks := st.mmuWalks, uartTx := st.uartTx
    halted := st.halted }

private theorem s3OfState_toStage3State (st : Stage3State) (h : Stage3EcallEntry st) :
    (s3OfState st).toStage3State = st := by
  have h1 := h.pc
  have h2 := h.priv
  have h3 := h.running.2
  have h4 : (RegFile32.ofFun st.regs).get = st.regs := RegFile32.get_ofFun _ h.x0
  have h5 := mkPageMem_s3PagesOf st.mem h.rom
  unfold s3OfState S3FastState.toStage3State
  dsimp only
  rw [h4, h5, show MROM_BASE + BitVec.ofNat 64 (4 * 82) = 0x80000148#64 by decide, ← h1, ← h2, ← h3]

/-- `initial mepc` for `none`, the initial value of a register for `some r`. -/
private def s3Env (st : Stage3State) : Option (BitVec 5) → BitVec 64
  | none => st.mepc
  | some r => st.regs r

/-- The abstract state at the handler entry, for a given `satp` and knowledge about `a7`. -/
private def s3AbsEcall (satp : BitVec 64) (a7 : S3AV) : S3Abs :=
  { pcIdx := 82
    regs := fun r => if r == 0#5 then .const 0#64 else if r == 17#5 then a7 else .sym (some r) 0#64
    mepc := none, mcause := CAUSE_ECALL_U, satp := satp, stores := [], uart := [] }

private theorem s3Rel_entry (st : Stage3State) (h : Stage3EcallEntry st) (a7 : S3AV)
    (h7 : a7.den (s3Env st) (st.regs 17#5)) :
    S3Rel (s3Env st) (s3PagesOf st.mem) st.uartTx (s3AbsEcall st.satp a7) (s3OfState st) where
  pc := rfl
  r0 := rfl
  regs := by
    intro r
    change S3AV.den _ (if r == 0#5 then _ else if r == 17#5 then a7 else _) ((RegFile32.ofFun st.regs).get r)
    rw [RegFile32.get_ofFun _ h.x0]
    split
    · rename_i hr; rw [eq_of_beq hr]; exact h.x0
    · split
      · rename_i hr; rw [eq_of_beq hr]; exact h7
      · exact (BitVec.add_zero _).symm
  mepc := rfl
  mcause := h.mcause
  satp := rfl
  stores := rfl
  frame := rfl
  uart := (List.append_nil _).symm
  halted := h.running.1
  mstat := h.mstatus
  pmp := h.pmp

private theorem s3FastRun_runStage3 :
    ∀ (n : Nat) (f f' : S3FastState), S3FastInv f → s3FastRun n f = some f' →
      runStage3 n f.toStage3State = f'.toStage3State ∧
      ∀ k, k ≤ n → (runStage3 k f.toStage3State).privMode = PRIV_M
  | 0, f, f', _, h => by
    cases h
    exact ⟨rfl, fun k hk => by cases Nat.le_zero.mp hk; rfl⟩
  | n + 1, f, f', hInv, h => by
    unfold s3FastRun at h
    cases hs : s3FastStep f with
    | none => rw [hs] at h; cases h
    | some f1 =>
      rw [hs] at h
      have ⟨hSt, hInv1⟩ := s3FastStep_refines f f1 hInv hs
      have ⟨h1, h2⟩ := s3FastRun_runStage3 n f1 f' hInv1 h
      refine ⟨?_, fun k hk => ?_⟩
      · unfold runStage3; rw [hSt]; exact h1
      · cases k with
        | zero => rfl
        | succ k => unfold runStage3; rw [hSt]; exact h2 k (Nat.le_of_succ_le_succ hk)

/-- From the handler entry to U-mode. The kernel stays in M-mode until the `mret`, and one of the
    abstract end states describes the machine there. -/
private theorem s3_ecall_run (st : Stage3State) (h : Stage3EcallEntry st) (a7 : S3AV)
    (h7 : a7.den (s3Env st) (st.regs 17#5)) (ne : List (BitVec 5 × BitVec 64))
    (hne : ∀ p ∈ ne, st.regs p.1 ≠ p.2) {l : List S3Abs}
    (hRun : s3AbsRun ne 120 (s3AbsEcall st.satp a7) = some l) :
    ∃ n, n ≤ 121 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧ ∃ b ∈ l, ∃ g : S3FastState,
      S3Rel (s3Env st) (s3PagesOf st.mem) st.uartTx b g ∧
      runStage3 n st = { g.toStage3State with
        pc := legalEpc g.mepc, privMode := PRIV_U, mstatus := 0x0000000A00000080#64, mcycle := g.mcycle + 1 } := by
  have hR := s3Rel_entry st h a7 h7
  obtain ⟨k, hk, b, hb, g, hg, hMret, hRel⟩ :=
    s3AbsRun_sound (env := s3Env st) (fun p hp => hne p hp) 120 _ _ l hR hRun
  have hInv0 : S3FastInv (s3OfState st) := ⟨rfl, Or.inr hR.pmp⟩
  have hInv : S3FastInv g := ⟨by rw [hRel.frame]; rfl, Or.inr hRel.pmp⟩
  have ⟨h1, h2⟩ := s3FastRun_runStage3 k _ g hInv0 hg
  rw [s3OfState_toStage3State st h] at h1 h2
  refine ⟨k + 1, Nat.succ_le_succ hk, fun j hj => h2 j (Nat.le_of_lt_succ hj), b, hb, g, hRel, ?_⟩
  rw [runStage3_succ_last, h1]
  exact s3Fast_mret_general g hRel.halted hInv hMret hRel.mstat

/-! ##### The three kinds of call, as closed computations -/

/-- The kernel's scratch registers `ra`, `t0-t6`. -/
def stage3KernelScratch (r : BitVec 5) : Bool :=
  r == 1#5 || r == 5#5 || r == 6#5 || r == 7#5 || r == 28#5 || r == 29#5 || r == 30#5 || r == 31#5

/-- At the `mret` back to the caller `a0` holds `ret`, the kernel's scratch registers are zero and every
    other register has the value it had at the entry. -/
private def s3AbsRegsBack (a b : S3Abs) (ret : BitVec 64) : Bool :=
  (List.range 32).all fun i =>
    let r := BitVec.ofNat 5 i
    b.regs r == if r == 10#5 then .const ret else if stage3KernelScratch r then .const 0#64 else a.regs r

private def s3AbsReturns (a b : S3Abs) : Bool :=
  b.mepc == some (.sym none 4#64) && b.satp == a.satp && b.stores.isEmpty

private def uartIpc : List (BitVec 8) := [0x49#8, 0x50#8, 0x43#8, 0x5F#8]
private def uartMac : List (BitVec 8) := [0x4D#8, 0x41#8, 0x43#8, 0x5F#8]
private def uartRej : List (BitVec 8) := [0x52#8, 0x45#8, 0x4A#8, 0x5F#8]

private def s3AbsSendOk (b : S3Abs) : Bool :=
  b.mepc == some (.const 0x4000#64) && b.satp == SATP_DOMB && b.uart == uartIpc &&
  (List.range 32).all (fun i => b.regs (BitVec.ofNat 5 i) == .const 0#64) &&
  match b.stores with
  | [(0x48, _), (0x40, .sym (some r) k)] => r == 10#5 && k == 0#64
  | _ => false

private def s3AbsVerifyOk (a b : S3Abs) : Bool :=
  s3AbsReturns a b &&
    ((s3AbsRegsBack a b 1#64 && b.uart == uartMac) || (s3AbsRegsBack a b 0#64 && b.uart == uartRej))

private def s3AbsRefuseOk (a b : S3Abs) : Bool :=
  s3AbsReturns a b && s3AbsRegsBack a b 0xFFFFFFFFFFFFFFFF#64 && b.uart.isEmpty

private def s3AbsAll (ne : List (BitVec 5 × BitVec 64)) (a : S3Abs) (ok : S3Abs → Bool) : Bool :=
  match s3AbsRun ne 120 a with
  | some l => l.all ok
  | none => false

private theorem s3_abs_send : s3AbsAll [] (s3AbsEcall SATP_DOMA (.const 3#64)) s3AbsSendOk = true := by
  decide +kernel

private theorem s3_abs_verify :
    s3AbsAll [] (s3AbsEcall SATP_DOMB (.const 4#64)) (s3AbsVerifyOk (s3AbsEcall SATP_DOMB (.const 4#64))) = true := by
  decide +kernel

private theorem s3_abs_refuse_A :
    s3AbsAll [(17#5, 3#64)] (s3AbsEcall SATP_DOMA (.sym (some 17#5) 0#64))
      (s3AbsRefuseOk (s3AbsEcall SATP_DOMA (.sym (some 17#5) 0#64))) = true := by
  decide +kernel

private theorem s3_abs_refuse_B :
    s3AbsAll [(17#5, 4#64)] (s3AbsEcall SATP_DOMB (.sym (some 17#5) 0#64))
      (s3AbsRefuseOk (s3AbsEcall SATP_DOMB (.sym (some 17#5) 0#64))) = true := by
  decide +kernel

private theorem s3_all_regs {P : BitVec 5 → Bool} (h : ((List.range 32).all fun i => P (BitVec.ofNat 5 i)) = true)
    (r : BitVec 5) : P r = true := by
  have hr := List.all_eq_true.mp h r.toNat (List.mem_range.mpr r.isLt)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hr

private theorem s3AbsAll_elim {ne : List (BitVec 5 × BitVec 64)} {a : S3Abs} {ok : S3Abs → Bool}
    (h : s3AbsAll ne a ok = true) : ∃ l, s3AbsRun ne 120 a = some l ∧ ∀ b ∈ l, ok b = true := by
  unfold s3AbsAll at h
  split at h
  · rename_i l hl; exact ⟨l, hl, fun b hb => List.all_eq_true.mp h b hb⟩
  · cases h

private theorem s3Rel_mem_eq {st : Stage3State} (h : Stage3EcallEntry st) {b : S3Abs} {g : S3FastState}
    (hR : S3Rel (s3Env st) (s3PagesOf st.mem) st.uartTx b g) (hS : b.stores.isEmpty = true) :
    mkPageMem g.pages = st.mem := by
  have h1 := hR.stores
  rw [List.isEmpty_iff.mp hS] at h1
  have h2 : g.pages.p1 = (s3PagesOf st.mem).p1 := h1
  rw [hR.frame, h2]
  exact mkPageMem_s3PagesOf st.mem h.rom

/-- For an `ecall` at a multiple of 4, `legalEpc (pc + 4#64)` is the address of the next instruction. Every
    program counter of the machine is a multiple of 4 (`runStage3_pc_aligned`), and `mepc` holds one after
    a trap. The theorems below take any `mepc`, so they name the address that `mret` really goes to. -/
theorem legalEpc_next {pc : BitVec 64} (h : jumpMisaligned pc = false) : legalEpc (pc + 4#64) = pc + 4#64 := by
  have h3 : (pc + 4#64) &&& 3#64 = 0#64 := bne_eq_false_iff_eq.mp (jumpMisaligned_next h)
  have hx : (pc + 4#64) &&& (3#64 ||| ~~~3#64) = pc + 4#64 := by
    rw [show (3#64 ||| ~~~3#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  rw [BitVec.and_or_distrib_left, h3, BitVec.zero_or] at hx
  exact hx

private theorem legalEpc_idem (v : BitVec 64) : legalEpc (legalEpc v) = legalEpc v := by
  unfold legalEpc; rw [BitVec.and_assoc, BitVec.and_self]

/-- The end state after a call that goes back to its caller. -/
private theorem s3_back {st : Stage3State} (h : Stage3EcallEntry st) (a7 : S3AV) (ha : a7 ≠ .top) {b : S3Abs} {g : S3FastState}
    (h7 : a7.den (s3Env st) (st.regs 17#5)) (hR : S3Rel (s3Env st) (s3PagesOf st.mem) st.uartTx b g)
    (hRet : s3AbsReturns (s3AbsEcall st.satp a7) b = true) {ret : BitVec 64}
    (hRegs : s3AbsRegsBack (s3AbsEcall st.satp a7) b ret = true) :
    legalEpc g.mepc = legalEpc (st.mepc + 4#64) ∧ g.satp = st.satp ∧ mkPageMem g.pages = st.mem ∧
    ∀ r, g.regs.get r =
      if r == 10#5 then ret else if stage3KernelScratch r then 0#64 else st.regs r := by
  unfold s3AbsReturns at hRet
  simp only [Bool.and_eq_true, beq_iff_eq] at hRet
  obtain ⟨⟨hM, hS⟩, hSt⟩ := hRet
  refine ⟨?_, hR.satp.trans hS, s3Rel_mem_eq h hR hSt, fun r => ?_⟩
  · have hE := hR.mepc
    rw [hM] at hE
    obtain ⟨v, hv, hE⟩ := hE
    rw [hE, show v = st.mepc + 4#64 from hv, legalEpc_idem]
  · have hr := eq_of_beq (s3_all_regs (P := fun r => b.regs r == if r == 10#5 then .const ret else
        if stage3KernelScratch r then .const 0#64 else (s3AbsEcall st.satp a7).regs r) hRegs r)
    have hd := hR.regs r
    rw [hr] at hd
    split
    · rename_i h10; rw [h10, ite_true_s3] at hd; exact hd
    · rename_i h10
      rw [Bool.eq_false_iff.mpr h10, ite_false_s3] at hd
      split
      · rename_i hK; rw [hK, ite_true_s3] at hd; exact hd
      · rename_i hK
        rw [Bool.eq_false_iff.mpr hK, ite_false_s3] at hd
        have hE := (s3Rel_entry st h a7 h7).regs r
        have hG : (s3OfState st).regs.get r = st.regs r := congrFun (RegFile32.get_ofFun st.regs h.x0) r
        rw [hG] at hE
        have hNe : (s3AbsEcall st.satp a7).regs r ≠ .top := by
          change (if r == 0#5 then S3AV.const 0#64 else if r == 17#5 then a7 else .sym (some r) 0#64) ≠ .top
          split
          · nofun
          · split
            · exact ha
            · nofun
        cases hX : (s3AbsEcall st.satp a7).regs r with
        | top => exact absurd hX hNe
        | const v => rw [hX] at hd hE; exact hd.trans hE.symm
        | sym s k => rw [hX] at hd hE; exact hd.trans hE.symm

/-- **Domain A sends, for every machine state at the handler entry.** Whatever Domain A left in its
    registers and in memory, the kernel comes back to U-mode at Domain B's entry point, in Domain B's
    address space, with every register zero. In memory it has written the message (`a0`) and a tag to
    the mailbox and nothing else. -/
theorem stage3_send_all_states (st : Stage3State) (h : Stage3EcallEntry st)
    (hA : st.satp = SATP_DOMA) (h7 : st.regs 17#5 = SYS_IPC_SEND_MAC) :
    ∃ n, n ≤ 121 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧
      let st' := runStage3 n st
      st'.privMode = PRIV_U ∧ st'.pc = DOMB_VA_CODE ∧ st'.satp = SATP_DOMB ∧
      (∀ r, readReg3 st' r = 0#64) ∧ stage3PmpActive st' ∧
      st'.uartTx = st.uartTx ++ [0x49#8, 0x50#8, 0x43#8, 0x5F#8] ∧
      ∃ tag, st'.mem = writeU64 (writeU64 st.mem STAGE3_IPC_MSG_ADDR (st.regs 10#5)) STAGE3_IPC_TAG_ADDR tag := by
  obtain ⟨l, hl, hOk⟩ := s3AbsAll_elim s3_abs_send
  rw [← hA] at hl
  obtain ⟨n, hn, hM, b, hb, g, hR, hEnd⟩ := s3_ecall_run st h (.const 3#64) h7 [] (fun _ hp => nomatch hp) hl
  have hB := hOk b hb
  unfold s3AbsSendOk at hB
  simp only [Bool.and_eq_true] at hB
  obtain ⟨⟨⟨⟨hPc, hS⟩, hU⟩, hRegs⟩, hSt⟩ := hB
  refine ⟨n, hn, hM, ?_⟩
  dsimp only
  rw [hEnd]
  refine ⟨rfl, ?_, hR.satp.trans (eq_of_beq hS), fun r => ?_, hR.pmp, ?_, ?_⟩
  · have hE := hR.mepc
    rw [eq_of_beq hPc] at hE
    obtain ⟨v, hv, hE⟩ := hE
    change legalEpc g.mepc = _
    rw [hE, show v = 0x4000#64 from hv]; rfl
  · have hr := hR.regs r
    rw [eq_of_beq (s3_all_regs (P := fun r => b.regs r == .const 0#64) hRegs r)] at hr
    exact (readReg3_toStage3State g r).trans hr
  · rw [← show b.uart = [0x49#8, 0x50#8, 0x43#8, 0x5F#8] from eq_of_beq hU]; exact hR.uart
  · split at hSt
    · rename_i x r k hStores
      simp only [Bool.and_eq_true] at hSt
      have hP := hR.stores
      rw [hStores] at hP
      obtain ⟨q, tag, ⟨q0, msg, hq0, hMsg, hq⟩, _, hp1⟩ := hP
      have hMsg' : msg = st.regs 10#5 := by
        rw [eq_of_beq hSt.1, eq_of_beq hSt.2] at hMsg; exact hMsg.trans (BitVec.add_zero _)
      refine ⟨tag, ?_⟩
      change mkPageMem g.pages = _
      have hW1 := mkPageMem_writeU64 (s3PagesOf st.mem) STAGE3_IPC_MSG_ADDR 1 0x40 (st.regs 10#5) rfl (by decide)
        (by decide) rfl
      rw [mkPageMem_s3PagesOf st.mem h.rom, Stage3Pages.set_1, Stage3Pages.get_1] at hW1
      have hW2 := mkPageMem_writeU64 { s3PagesOf st.mem with p1 := pageWriteU64 (s3PagesOf st.mem).p1 0x40 (st.regs 10#5) }
        STAGE3_IPC_TAG_ADDR 1 0x48 tag rfl (by decide) (by decide) rfl
      rw [Stage3Pages.set_1, Stage3Pages.get_1] at hW2
      rw [hW1, hW2, hR.frame, hp1, hq, hq0, hMsg']
    · cases hSt

/-- **Refused calls, for every machine state at the handler entry.** Any call from Domain A that is not
    `SYS_IPC_SEND_MAC`, and any call from Domain B that is not `SYS_IPC_VERIFY_MAC`, returns to the
    instruction after the `ecall` (see `legalEpc_next`) in the same address space with `a0 = -1`. Memory, and with it the
    mailbox, is unchanged, nothing is sent to the UART, and the registers keep their values except for
    the kernel's scratch registers, which are zero. -/
theorem stage3_refused_all_states (st : Stage3State) (h : Stage3EcallEntry st)
    (hC : (st.satp = SATP_DOMA ∧ st.regs 17#5 ≠ SYS_IPC_SEND_MAC) ∨
          (st.satp = SATP_DOMB ∧ st.regs 17#5 ≠ SYS_IPC_VERIFY_MAC)) :
    ∃ n, n ≤ 121 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧
      let st' := runStage3 n st
      st'.privMode = PRIV_U ∧ st'.pc = legalEpc (st.mepc + 4#64) ∧ st'.satp = st.satp ∧
      st'.mem = st.mem ∧ st'.uartTx = st.uartTx ∧ stage3PmpActive st' ∧
      ∀ r, readReg3 st' r = if r == 10#5 then 0xFFFFFFFFFFFFFFFF#64
        else if stage3KernelScratch r then 0#64 else st.regs r := by
  have h7 : (S3AV.sym (some 17#5) 0#64).den (s3Env st) (st.regs 17#5) := (BitVec.add_zero _).symm
  have key : ∀ (s v : BitVec 64), st.satp = s → st.regs 17#5 ≠ v →
      s3AbsAll [(17#5, v)] (s3AbsEcall s (.sym (some 17#5) 0#64)) (s3AbsRefuseOk (s3AbsEcall s (.sym (some 17#5) 0#64))) = true →
      ∃ n, n ≤ 121 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧
        let st' := runStage3 n st
        st'.privMode = PRIV_U ∧ st'.pc = legalEpc (st.mepc + 4#64) ∧ st'.satp = st.satp ∧
        st'.mem = st.mem ∧ st'.uartTx = st.uartTx ∧ stage3PmpActive st' ∧
        ∀ r, readReg3 st' r = if r == 10#5 then 0xFFFFFFFFFFFFFFFF#64
          else if stage3KernelScratch r then 0#64 else st.regs r := by
    intro s v hs hv hAbs
    subst hs
    obtain ⟨l, hl, hOk⟩ := s3AbsAll_elim hAbs
    obtain ⟨n, hn, hM, b, hb, g, hR, hEnd⟩ := s3_ecall_run st h _ h7 [(17#5, v)]
      (fun p hp => by cases List.mem_singleton.mp hp; exact hv) hl
    have hB := hOk b hb
    unfold s3AbsRefuseOk at hB
    simp only [Bool.and_eq_true] at hB
    obtain ⟨h1, h2, h3, h4⟩ := s3_back h _ (by nofun) h7 hR hB.1.1 hB.1.2
    refine ⟨n, hn, hM, ?_⟩
    dsimp only
    rw [hEnd]
    refine ⟨rfl, h1, h2, h3, ?_, hR.pmp, fun r => (readReg3_toStage3State g r).trans (h4 r)⟩
    exact hR.uart.trans (by rw [List.isEmpty_iff.mp hB.2, List.append_nil])
  rcases hC with ⟨hs, hv⟩ | ⟨hs, hv⟩
  · exact key SATP_DOMA 3#64 hs hv s3_abs_refuse_A
  · exact key SATP_DOMB 4#64 hs hv s3_abs_refuse_B

/-- **Domain B verifies, for every machine state at the handler entry.** The call returns to the
    instruction after the `ecall` (see `legalEpc_next`) with `a0 = 1` and `"MAC_"`, or `a0 = 0` and `"REJ_"`, on the UART.
    Memory is unchanged, and so are the registers, except for the kernel's scratch registers, which are
    zero. Which of the two happens is not part of this statement; see `rv64m_mersenne61_mac_exact`
    for the arithmetic of the MAC. -/
theorem stage3_verify_all_states (st : Stage3State) (h : Stage3EcallEntry st)
    (hB : st.satp = SATP_DOMB) (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    ∃ n, n ≤ 121 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧
      let st' := runStage3 n st
      st'.privMode = PRIV_U ∧ st'.pc = legalEpc (st.mepc + 4#64) ∧ st'.satp = SATP_DOMB ∧
      st'.mem = st.mem ∧ stage3PmpActive st' ∧
      ∃ ok : Bool,
        st'.uartTx = st.uartTx ++ (if ok then [0x4D#8, 0x41#8, 0x43#8, 0x5F#8] else [0x52#8, 0x45#8, 0x4A#8, 0x5F#8]) ∧
        ∀ r, readReg3 st' r = if r == 10#5 then (if ok then 1#64 else 0#64)
          else if stage3KernelScratch r then 0#64 else st.regs r := by
  obtain ⟨l, hl, hOk⟩ := s3AbsAll_elim s3_abs_verify
  rw [← hB] at hl hOk
  obtain ⟨n, hn, hM, b, hb, g, hR, hEnd⟩ := s3_ecall_run st h (.const 4#64) h7 [] (fun _ hp => nomatch hp) hl
  have hV := hOk b hb
  unfold s3AbsVerifyOk at hV
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hV
  refine ⟨n, hn, hM, ?_⟩
  dsimp only
  rw [hEnd]
  rcases hV.2 with ⟨hRegs, hU⟩ | ⟨hRegs, hU⟩
  · obtain ⟨h1, h2, h3, h4⟩ := s3_back h (.const 4#64) (by nofun) h7 hR hV.1 hRegs
    exact ⟨rfl, h1, h2.trans hB, h3, hR.pmp, true, hR.uart.trans (congrArg (st.uartTx ++ ·) (eq_of_beq hU)),
      fun r => (readReg3_toStage3State g r).trans (h4 r)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := s3_back h (.const 4#64) (by nofun) h7 hR hV.1 hRegs
    exact ⟨rfl, h1, h2.trans hB, h3, hR.pmp, false, hR.uart.trans (congrArg (st.uartTx ++ ·) (eq_of_beq hU)),
      fun r => (readReg3_toStage3State g r).trans (h4 r)⟩

private theorem traceStage3Returns_state :
    ∀ (n : Nat) (st : Stage3State) (seen : List Stage3Return), (traceStage3Returns n st seen).2 = runStage3 n st
  | 0, _, _ => rfl
  | n + 1, st, seen => by
    unfold traceStage3Returns runStage3
    dsimp only
    split <;> exact traceStage3Returns_state n _ _

/-- The states of the three theorems exist: after 144 steps the isolation probe is at the handler entry
    with Domain A's `SYS_IPC_SEND_MAC`, and every register that Domain A could set is not zero. -/
theorem stage3_ecall_entry_reached :
    let st := runStage3 144 (stage3ProbeState bootStage3SuperoptRom)
    Stage3EcallEntry st ∧ st.satp = SATP_DOMA ∧ st.regs 17#5 = SYS_IPC_SEND_MAC ∧
      ∀ r, r ≠ 0#5 → st.regs r ≠ 0#64 := by
  have hSt : runStage3 144 (stage3ProbeState bootStage3SuperoptRom) = s3P2T.toStage3State := by
    have h1 := s3ProbeRun_sound s3ProbeATree s3ProbeBTree 44 (.inl (s3EnterA s3ProbePages)) _ _
      ⟨⟨rfl, rfl, s3PtOk_boot _ _ _⟩, rfl⟩ s3_probe_1
    have h2 := s3ProbeRun_sound s3ProbeATree s3ProbeBTree 18 _ _ _ h1.2 s3_probe_2
    rw [← traceStage3Returns_state 144 _ [], stage3ProbeState_eq, show 144 = 81 + (1 + (44 + 18)) from rfl,
        traceStage3Returns_add, traceStage3Returns_of_verify 81 _ _ true true 0 [] s3_probe_boot,
        traceStage3Returns_add, s3_probe_enter, traceStage3Returns_add,
        show traceStage3Returns 44 (s3EnterA s3ProbePages).toStage3State [⟨0x2000#64, SATP_DOMA, []⟩] = _ from h1.1]
    exact congrArg Prod.snd h2.1
  dsimp only
  rw [hSt]
  have hRom : stage3RomLoaded s3P2T.toStage3State.mem := by
    intro off hOff
    rw [initStage3Mem_eq_mkPageMem [] [] .empty .empty (fun _ => rfl) (fun _ => rfl) (by decide) (by decide),
        mkPageMem_page0 _ off hOff]
    exact mkPageMem_page0 s3P2T.pages off hOff
  refine ⟨⟨by decide, rfl, ⟨rfl, rfl⟩, rfl, hRom, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
    rfl, rfl, ?_⟩
  change ∀ r, r ≠ 0#5 → s3P2T.regs.get r ≠ 0#64
  decide

end PhysProofOS.Stage3Sv39Ipc
