import Aeneas
import PhysProofOS.Firmware
import PhysProofISA.Rv64Isa
import PhysProofISA.ItsCrypto

/-!
# PhysProofOS.FirmwareRefinement — Rust → Lean 4 Aeneas Functional Refinement Proofs

Mechanically closes the `#![no_std]` Rust (`firmware/src/lib.rs`) → Lean 4 specification
trust boundary by proving direct functional refinement theorems connecting the Charon + Aeneas
extracted definitions in `PhysProofOS.Firmware` (`lean_os_firmware.*`) to:
- `PhysProofISA.Rv64Isa` (`STAGE1_PMPCFG0`, `STAGE1_PMPADDR0..3`, hardware W^X + Lock contract), and
- `PhysProofISA.ItsCrypto` (`P61 = 2^61 - 1`, `otpEncrypt`, `wcMac61`),
plus Stage-2 microkernel capability & Sv39 PTE guards — with **0 `sorry`**, **0 custom axioms**,
and **0 `ofReduceBool`**.
-/

namespace PhysProofOS.FirmwareRefinement

open Aeneas Aeneas.Std Result
open PhysProofISA.Rv64
open PhysProofISA.ItsCrypto

set_option maxHeartbeats 400000

/-- Extracted `#![no_std]` Rust `stage1_pmpcfg0()` terminates with zero panic/UB and returns
    the exact Stage-1 hardware-locked `STAGE1_PMPCFG0 = 0x0000_0000_9B9D_1818`. -/
theorem rust_stage1_pmpcfg0_eq_spec :
    lean_os_firmware.stage1_pmpcfg0 ⦃ v => v.bv = STAGE1_PMPCFG0 ⦄ := by
  unfold lean_os_firmware.stage1_pmpcfg0 lean_os_firmware.encode_pmp_cfg
  simp only [lean_os_firmware.PMP_R, lean_os_firmware.PMP_W, lean_os_firmware.PMP_X,
             lean_os_firmware.PMP_A_NAPOT, lean_os_firmware.PMP_L,
             Bool.false_eq_true, ↓reduceIte]
  step*
  simp_all [STAGE1_PMPCFG0]

/-- Helper specification: extracted Rust `encode_pmp_napot_4k` computes exact 4 KB NAPOT address. -/
theorem rust_encode_pmp_napot_4k_spec (base : Std.U64) :
    lean_os_firmware.encode_pmp_napot_4k base ⦃ r =>
      r.bv = (((base.bv &&& ~~~4095#64) >>> 2) ||| 511#64) &&& 0x003FFFFFFFFFFFFF#64 ⦄ := by
  unfold lean_os_firmware.encode_pmp_napot_4k
  simp only [lean_os_firmware.PMP_NAPOT_4K_MASK, lean_os_firmware.PMP_ADDR_MASK_54]
  step*
  have h3 : i3.bv = ((base.bv &&& ~~~4095#64) >>> 2) ||| 511#64 :=
    i3_post1.trans (by
      have h2 : i2.bv = (base.bv &&& ~~~4095#64) >>> 2 :=
        i2_post1.trans (by
          have h1 : i1.bv = base.bv &&& ~~~4095#64 :=
            i1_post1.trans (by rw [i_post]; rfl)
          exact congrArg (fun (x : BitVec 64) => x >>> 2) h1)
      exact congrArg (fun (x : BitVec 64) => x ||| 511#64) h2)
  exact congrArg (fun (x : BitVec 64) => x &&& 0x003FFFFFFFFFFFFF#64) h3

/-- Extracted `#![no_std]` Rust `stage1_pmpaddrs()` terminates cleanly and yields the exact
    4-entry NAPOT `pmpaddr0..pmpaddr3` hardware contract (`0x2000_01FF..0x2000_0DFF`). -/
theorem rust_stage1_pmpaddrs_eq_spec :
    lean_os_firmware.stage1_pmpaddrs ⦃ arr =>
      arr.val.map (·.bv) = [STAGE1_PMPADDR0, STAGE1_PMPADDR1, STAGE1_PMPADDR2, STAGE1_PMPADDR3] ⦄ := by
  unfold lean_os_firmware.stage1_pmpaddrs
  simp only [lean_os_firmware.STAGE1_ROM_BASE, lean_os_firmware.STAGE1_VAULT_BASE,
             lean_os_firmware.STAGE1_UCODE_BASE, lean_os_firmware.STAGE1_UDATA_BASE]
  step with rust_encode_pmp_napot_4k_spec as ⟨a0, ha0⟩
  step with rust_encode_pmp_napot_4k_spec as ⟨a1, ha1⟩
  step with rust_encode_pmp_napot_4k_spec as ⟨a2, ha2⟩
  step with rust_encode_pmp_napot_4k_spec as ⟨a3, ha3⟩
  change [a0.bv, a1.bv, a2.bv, a3.bv] =
    [STAGE1_PMPADDR0, STAGE1_PMPADDR1, STAGE1_PMPADDR2, STAGE1_PMPADDR3]
  rw [ha0, ha1, ha2, ha3]
  decide

/-- Helper specification: extracted Rust `is_wx_safe` returns `true` iff `(cfg &&& 6) != 6`. -/
@[local step]
theorem rust_is_wx_safe_spec (cfg : Std.U8) :
    lean_os_firmware.is_wx_safe cfg ⦃ b => b = ((cfg.bv &&& 6#8) != 6#8) ⦄ := by
  unfold lean_os_firmware.is_wx_safe
  simp only [lean_os_firmware.PMP_W, lean_os_firmware.PMP_X]
  step*
  have hi : i.bv = 6#8 := i_post1
  have h1 : i1.bv = cfg.bv &&& 6#8 := i1_post1.trans (congrArg (cfg.bv &&& ·) hi)
  have h2 : i2.bv = 6#8 := i2_post1
  by_cases h : cfg.bv &&& 6#8 = 6#8
  · have heq : i1 = i2 := by
      cases i1; cases i2; simp only [UScalar.mk.injEq]; exact h1.trans (h.trans h2.symm)
    simp [heq, h]
  · have hne : i1 ≠ i2 := by
      intro heq; apply h; rw [← h1, ← h2, heq]
    have hbne : (i1 != i2) = true := bne_iff_ne.mpr hne
    have hbv : (cfg.bv &&& 6#8 != 6#8) = true := bne_iff_ne.mpr h
    rw [hbne, hbv]

/-- Extracted Rust W^X + Lock validator certifies `STAGE1_PMPCFG0` as `true`. -/
theorem rust_stage1_pmpcfg0_wx_locked :
    lean_os_firmware.stage1_pmpcfg0_is_wx_locked ⟨STAGE1_PMPCFG0⟩ ⦃ b => b = true ⦄ := by
  change lean_os_firmware.stage1_pmpcfg0_is_wx_locked 2610763800#u64 ⦃ b => b = true ⦄
  unfold lean_os_firmware.stage1_pmpcfg0_is_wx_locked
  simp only [lean_os_firmware.PMP_R, lean_os_firmware.PMP_W,
             lean_os_firmware.PMP_X, lean_os_firmware.PMP_L]
  step as ⟨i, _, hi_bv⟩
  step as ⟨cfg0, hcfg0⟩
  step as ⟨i1, _, hi1_bv⟩
  step as ⟨i2, _, hi2_bv⟩
  step as ⟨cfg1, hcfg1⟩
  step as ⟨i3, _, hi3_bv⟩
  step as ⟨i4, _, hi4_bv⟩
  step as ⟨cfg2, hcfg2⟩
  step as ⟨i5, _, hi5_bv⟩
  step as ⟨i6, _, hi6_bv⟩
  step as ⟨cfg3, hcfg3⟩
  have hi  : i  = 24#u64       := by cases i;  exact congrArg UScalar.mk (hi_bv.trans (by decide))
  have hi1 : i1 = 10198296#u64 := by cases i1; exact congrArg UScalar.mk (hi1_bv.trans (by decide))
  have hi2 : i2 = 24#u64       := by cases i2; exact congrArg UScalar.mk (hi2_bv.trans (by rw [hi1]; decide))
  have hi3 : i3 = 39837#u64    := by cases i3; exact congrArg UScalar.mk (hi3_bv.trans (by decide))
  have hi4 : i4 = 157#u64      := by cases i4; exact congrArg UScalar.mk (hi4_bv.trans (by rw [hi3]; decide))
  have hi5 : i5 = 155#u64      := by cases i5; exact congrArg UScalar.mk (hi5_bv.trans (by decide))
  have hi6 : i6 = 155#u64      := by cases i6; exact congrArg UScalar.mk (hi6_bv.trans (by rw [hi5]; decide))
  have hc0 : cfg0 = 24#u8      := hcfg0.trans (by rw [hi]; decide)
  have hc1 : cfg1 = 24#u8      := hcfg1.trans (by rw [hi2]; decide)
  have hc2 : cfg2 = 157#u8     := hcfg2.trans (by rw [hi4]; decide)
  have hc3 : cfg3 = 155#u8     := hcfg3.trans (by rw [hi6]; decide)
  subst hc0 hc1 hc2 hc3
  step*

/-- Extracted Rust `WC_PRIME` evaluates without overflow to `ItsCrypto.P61 = 2^61 - 1`. -/
theorem rust_wc_prime_eq_p61 :
    lean_os_firmware.WC_PRIME ⦃ p => p.val = P61 ⦄ := by
  unfold lean_os_firmware.WC_PRIME
  step*
  simp_all [P61, U64.size, U64.numBits]

/-- Extracted Rust `vault_otp_seal_byte(msg, key)` unconditionally zeroizes the key slot (`= 0`)
    and produces ciphertext matching `ItsCrypto.otpEncrypt msg.bv key.bv`. -/
theorem rust_vault_otp_seal_refines_otp (msg key : Std.U8) :
    lean_os_firmware.vault_otp_seal_byte msg key ⦃ res =>
      res.1.bv = otpEncrypt msg.bv key.bv ∧ res.2 = 0#u8 ⦄ := by
  unfold lean_os_firmware.vault_otp_seal_byte
  step*
  exact i_post1

/-- Extracted Rust `wc_mac_block(k1, k2, msg)` executes with zero 128-bit arithmetic overflow
    for ALL `k1, k2, msg : Std.U64` and matches `ItsCrypto.wcMac61` bit-for-bit. -/
theorem rust_wc_mac_block_refines_wcMac61 (k1 k2 msg : Std.U64) :
    lean_os_firmware.wc_mac_block k1 k2 msg ⦃ tag =>
      tag.val = (wcMac61
        ⟨k1.val % P61, Nat.mod_lt _ (by decide)⟩
        ⟨k2.val % P61, Nat.mod_lt _ (by decide)⟩
        ⟨msg.val % P61, Nat.mod_lt _ (by decide)⟩).val ⦄ := by
  unfold lean_os_firmware.wc_mac_block
  step with rust_wc_prime_eq_p61 as ⟨p64, hp64⟩
  have hp128 : (UScalar.cast .U128 p64).val = P61 := by
    simp [hp64]
  have hp_pos : 0 < P61 := by decide
  have hp_nz : (UScalar.cast .U128 p64).val ≠ 0 := by omega
  have hP61_lt : P61 < 2 ^ 61 := by decide
  have hU128_max : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  step*
  · -- Prove intermediate product a * m ≤ U128.max
    have ha : a.val < P61 := by
      rw [a_post, p_post, hp128]; exact Nat.mod_lt _ hp_pos
    have hm : m.val < P61 := by
      rw [m_post, p_post, hp128]; exact Nat.mod_lt _ hp_pos
    have hprod : a.val * m.val < 2 ^ 122 := by
      calc a.val * m.val < 2 ^ 61 * 2 ^ 61 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        _ = 2 ^ 122 := by decide
    have hbound : 2 ^ 122 ≤ 2 ^ 128 - 1 := by decide
    omega
  · -- Prove (a * m) + b ≤ U128.max
    have ha : a.val < P61 := by
      rw [a_post, p_post, hp128]; exact Nat.mod_lt _ hp_pos
    have hm : m.val < P61 := by
      rw [m_post, p_post, hp128]; exact Nat.mod_lt _ hp_pos
    have hb : b.val < P61 := by
      rw [b_post, p_post, hp128]; exact Nat.mod_lt _ hp_pos
    have hprod : a.val * m.val < 2 ^ 122 := by
      calc a.val * m.val < 2 ^ 61 * 2 ^ 61 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        _ = 2 ^ 122 := by decide
    have hbound : 2 ^ 122 + 2 ^ 61 ≤ 2 ^ 128 - 1 := by decide
    omega
  · -- Final exact equality with ItsCrypto.wcMac61
    simp only [wcMac61, wcMac, fpAdd, fpMul]
    have hi6_lt_p : i6.val < P61 := by
      rw [i6_post, p_post, hp128]; exact Nat.mod_lt _ hp_pos
    have hP61_u64 : P61 < 2 ^ 64 := by decide
    have hi6_lt_u64 : i6.val < 2 ^ 64 := Nat.lt_trans hi6_lt_p hP61_u64
    have hcast : (UScalar.cast .U64 i6).val = i6.val := by
      simp
      exact hi6_lt_u64
    have hk1_c : i1.val = k1.val := by simp [i1_post]
    have hk2_c : i2.val = k2.val := by simp [i2_post]
    have hmsg_c : i3.val = msg.val := by simp [i3_post]
    rw [hcast, i6_post, i5_post, i4_post, a_post, b_post, m_post,
        hk1_c, hk2_c, hmsg_c, p_post, hp128]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Extracted Rust Stage-2 capability checker denies all unrecognized syscall IDs (`id ∉ {1,2,3}`). -/
theorem rust_syscall_unknown_denied (caps : Std.U8) (sid : Std.U64)
    (h1 : sid ≠ lean_os_firmware.SYS_UART_PUTC)
    (h2 : sid ≠ lean_os_firmware.SYS_OTP_SEAL)
    (h3 : sid ≠ lean_os_firmware.SYS_IPC_SEND) :
    lean_os_firmware.syscall_authorized caps sid ⦃ b => b = false ⦄ := by
  unfold lean_os_firmware.syscall_authorized lean_os_firmware.syscall_required_cap
  simp only [h1, h2, h3, ↓reduceIte]
  step*

/-- Extracted Rust Stage-2 `STAGE2_DEFAULT_CAPS` authorizes `SYS_UART_PUTC` and `SYS_OTP_SEAL`,
    while denying `SYS_IPC_SEND`. -/
theorem rust_stage2_default_caps_exact :
    lean_os_firmware.syscall_authorized lean_os_firmware.STAGE2_DEFAULT_CAPS lean_os_firmware.SYS_UART_PUTC ⦃ b => b = true ⦄ ∧
    lean_os_firmware.syscall_authorized lean_os_firmware.STAGE2_DEFAULT_CAPS lean_os_firmware.SYS_OTP_SEAL ⦃ b => b = true ⦄ ∧
    lean_os_firmware.syscall_authorized lean_os_firmware.STAGE2_DEFAULT_CAPS lean_os_firmware.SYS_IPC_SEND ⦃ b => b = false ⦄ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lean_os_firmware.syscall_authorized lean_os_firmware.syscall_required_cap lean_os_firmware.cap_allows
    simp only [lean_os_firmware.STAGE2_DEFAULT_CAPS, lean_os_firmware.CAP_UART_PUTC,
               lean_os_firmware.CAP_OTP_SEAL, lean_os_firmware.SYS_UART_PUTC, ↓reduceIte]
    step*
  · unfold lean_os_firmware.syscall_authorized lean_os_firmware.syscall_required_cap lean_os_firmware.cap_allows
    simp only [lean_os_firmware.STAGE2_DEFAULT_CAPS, lean_os_firmware.CAP_UART_PUTC,
               lean_os_firmware.CAP_OTP_SEAL, lean_os_firmware.SYS_UART_PUTC,
               lean_os_firmware.SYS_OTP_SEAL]
    have h21 : (2#u64 : Std.U64) ≠ 1#u64 := by decide
    simp only [h21, ↓reduceIte]
    step*
  · unfold lean_os_firmware.syscall_authorized lean_os_firmware.syscall_required_cap lean_os_firmware.cap_allows
    simp only [lean_os_firmware.STAGE2_DEFAULT_CAPS, lean_os_firmware.CAP_UART_PUTC,
               lean_os_firmware.CAP_OTP_SEAL, lean_os_firmware.CAP_IPC_SEND,
               lean_os_firmware.SYS_UART_PUTC, lean_os_firmware.SYS_OTP_SEAL,
               lean_os_firmware.SYS_IPC_SEND]
    have h31 : (3#u64 : Std.U64) ≠ 1#u64 := by decide
    have h32 : (3#u64 : Std.U64) ≠ 2#u64 := by decide
    simp only [h31, h32, ↓reduceIte]
    step*

/-- Extracted Rust `sv39_pte_is_valid_leaf` is total (never panics or diverges). -/
theorem rust_sv39_pte_is_valid_leaf_total (pte : Std.U64) :
    lean_os_firmware.sv39_pte_is_valid_leaf pte ⦃ _ => True ⦄ := by
  unfold lean_os_firmware.sv39_pte_is_valid_leaf
  step*

/-- Extracted Rust `sv39_pte_is_valid_leaf` unconditionally rejects reserved `W=1, R=0` PTEs. -/
theorem rust_sv39_reserved_rw_rejected (pte : Std.U64)
    (hW : (pte &&& lean_os_firmware.SV39_PTE_W) ≠ 0#u64)
    (hR : (pte &&& lean_os_firmware.SV39_PTE_R) = 0#u64) :
    lean_os_firmware.sv39_pte_is_valid_leaf pte ⦃ b => b = false ⦄ := by
  unfold lean_os_firmware.sv39_pte_is_valid_leaf
  step*

/-- Extracted Rust `sv39_pte_allows` enforces hardware SMEP: S-mode (`priv_mode = 1`)
    can NEVER execute (`access_mask = PMP_X`) a user page (`SV39_PTE_U` set), even when `SUM = true`. -/
theorem rust_sv39_smep_enforced (sum : Bool) (pte : Std.U64)
    (hU : (pte &&& lean_os_firmware.SV39_PTE_U) ≠ 0#u64) :
    lean_os_firmware.sv39_pte_allows 1#u8 sum pte lean_os_firmware.PMP_X ⦃ b => b = false ⦄ := by
  unfold lean_os_firmware.sv39_pte_allows
  step with rust_sv39_pte_is_valid_leaf_total pte as ⟨b⟩
  cases b
  · step*
  · step*
    simp_all [lean_os_firmware.PMP_X]

end PhysProofOS.FirmwareRefinement
