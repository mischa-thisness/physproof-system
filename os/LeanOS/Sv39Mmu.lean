import LeanOS.Rv64Isa
import LeanOS.SecurityProof

/-!
# LeanOS.Sv39Mmu — Formal RISC-V Sv39 3-Level Virtual Memory MMU & PMP Defense-in-Depth

Mechanically verifies **Stage-2B RISC-V Sv39 3-Level Virtual Memory** (RISC-V Privileged Spec
v1.12 §4.4, matching `physproof-live/crates/physproof-riscv/src/lib.rs`), S-mode/U-mode hardware
permission enforcement (SMEP, SMAP, `mstatus.SUM`, W^X, reserved `R=0, W=1` fault), PMP
defense-in-depth layering against adversarial S-mode page tables, cross-address-space isolation,
and `SFENCE.VMA` TLB coherence — with **0 `sorry`**, **0 `Lean.ofReduceBool`**, and **0 custom
axioms** (strictly `⊆ [propext, Classical.choice, Quot.sound]`):

1. **Sv39 Bitfield, Canonical VA & PTE Semantics (§4.4.1–§4.4.2):**
   - `satp` bitfields (`satpMode`, `satpAsid`, `satpPpn`, `SATP_MODE_BARE`, `SATP_MODE_SV39`).
   - PTE flags (`PTE_V..PTE_D`), reserved encoding rejection (`pteReservedRW`), leaf classification
     (`pteIsLeaf`), W^X predicate (`pteWxSafe`), 44-bit PPN (`ptePpn`), and sign-extended
     canonical 39-bit virtual address validation (`isCanonicalSv39`).
   - Full 3-level walk (`sv39Lookup`, `sv39Walk`, `translateSv39`) supporting 1 GB gigapages (L2),
     2 MB megapages (L1), and 4 KB pages (L0), checking per-level PMP read permissions and 64 KB
     DRAM bounds before every `readU64` PTE fetch, superpage PPN alignment, leaf access rights
     (`pteAllowsAccess`), and mandatory final physical-address PMP defense-in-depth (`pmpAllow`).
2. **Universal MMU & Permission Security Theorems:**
   - `sv39_reserved_rw_faults`: reserved `R=0, W=1` PTEs unconditionally fault across all modes.
   - `sv39_wx_enforced`: W^X-compliant Sv39 page tables never allow both `.write` and `.exec` on
     the same virtual address (`sv39_wx_enforced_of_dram_ptes` & `sv39_wx_enforced_pmp_defense_in_depth`).
   - `sv39_umode_supervisor_page_denied`: U-mode cannot access supervisor pages (`U=0`).
   - `sv39_smode_user_exec_denied` & `sv39_smode_user_data_denied_without_sum`: hardware SMEP
     (S-mode never executes `U=1` pages even when `SUM=1`) and hardware SMAP (`SUM=0` denies
     S-mode data access to `U=1` pages).
   - `sv39_vault_unmapped_pmp_layered` & `sv39_vault_unmapped_stage2b_pmp_layered`: **Defense-in-Depth
     Headline Theorems** — under Stage-1 (and Stage-2B) PMP, for ANY non-M-mode privilege (`PRIV_S`
     or `PRIV_U`), ANY adversarial `satp`, ANY adversarial page tables in `mem`, ANY `va`, and ANY
     access type, NO translation can EVER target the Secret Vault (`0x8000_1000..0x8000_1FFF`) or
     M-mode ROM (`0x8000_0000..0x8000_0FFF`), `.exec` lands strictly in `UCode`, and `.write` lands
     strictly in `UData`.
   - `sv39_disjoint_pt_isolation`: disjoint writable physical leaf PPNs yield disjoint writable
     physical addresses across arbitrary 4 KB / 2 MB / 1 GB mappings.
3. **`SFENCE.VMA` Abstract TLB Coherence & Concrete 3-Level Witnesses:**
   - `tlb_coherent_after_sfence_all`, `tlb_coherent_after_sfence_active_asid`,
     `sfence_asid_preserves_other_asids`, and `tlb_hit_agrees_with_sv39Walk`.
   - `sv39_concrete_walk_witness` (3-level page table at L2 `0x8000_4000`, L1 `0x8000_5000`,
     L0 `0x8000_6000` under Stage-2B 4-entry locked PMP) and `sv39_stage1_nonvacuous_witness`
     (exact `stage1PmpActive` 3-level non-vacuity witness).
-/

namespace LeanOS.Sv39Mmu

open LeanOS.Rv64
open LeanOS.SecurityProof

/-! ### Section 1: Sv39 `satp`, PTE Bitfields, Canonical VA & Access Types -/

/-- RV64 `satp.MODE` encodings (RISC-V Privileged Spec v1.12 §4.1.11). -/
def SATP_MODE_BARE : BitVec 4 := 0#4
def SATP_MODE_SV39 : BitVec 4 := 8#4

/-- Extract `satp.MODE` (bits `[63:60]`). -/
def satpMode (satp : BitVec 64) : BitVec 4 :=
  satp.extractLsb' 60 4

/-- Extract `satp.ASID` (bits `[59:44]`). -/
def satpAsid (satp : BitVec 64) : BitVec 16 :=
  satp.extractLsb' 44 16

/-- Extract root page-table physical page number `satp.PPN` (bits `[43:0]`). -/
def satpPpn (satp : BitVec 64) : BitVec 44 :=
  satp.extractLsb' 0 44

/-- Standard RISC-V Sv39 PTE flag bit masks (Privileged Spec v1.12 §4.4.1). -/
def PTE_V : BitVec 64 := 0x01#64
def PTE_R : BitVec 64 := 0x02#64
def PTE_W : BitVec 64 := 0x04#64
def PTE_X : BitVec 64 := 0x08#64
def PTE_U : BitVec 64 := 0x10#64
def PTE_G : BitVec 64 := 0x20#64
def PTE_A : BitVec 64 := 0x40#64
def PTE_D : BitVec 64 := 0x80#64

/-- Individual Sv39 PTE flag predicates. -/
def pteValid (pte : BitVec 64) : Bool := (pte &&& PTE_V) != 0#64
def pteR     (pte : BitVec 64) : Bool := (pte &&& PTE_R) != 0#64
def pteW     (pte : BitVec 64) : Bool := (pte &&& PTE_W) != 0#64
def pteX     (pte : BitVec 64) : Bool := (pte &&& PTE_X) != 0#64
def pteU     (pte : BitVec 64) : Bool := (pte &&& PTE_U) != 0#64
def pteG     (pte : BitVec 64) : Bool := (pte &&& PTE_G) != 0#64
def pteA     (pte : BitVec 64) : Bool := (pte &&& PTE_A) != 0#64
def pteD     (pte : BitVec 64) : Bool := (pte &&& PTE_D) != 0#64

/-- Reserved RISC-V Sv39 PTE encoding: `R = 0` and `W = 1` (unconditional page fault). -/
def pteReservedRW (pte : BitVec 64) : Bool :=
  !pteR pte && pteW pte

/-- Valid leaf PTE classifier: `R = 1 ∨ X = 1`, rejecting reserved `R = 0 ∧ W = 1`. -/
def pteIsLeaf (pte : BitVec 64) : Bool :=
  (pteR pte || pteX pte) && !pteReservedRW pte

/-- Write-XOR-Execute (W^X) safety predicate on a PTE: never simultaneously writable and executable. -/
def pteWxSafe (pte : BitVec 64) : Bool :=
  !(pteW pte && pteX pte)

/-- Extract the 44-bit Physical Page Number (`PPN[2:0]`) from PTE bits `[53:10]`. -/
def ptePpn (pte : BitVec 64) : BitVec 44 :=
  pte.extractLsb' 10 44

/-- Extract the 44-bit physical 4 KB page number (bits `[55:12]`) from a 64-bit physical address. -/
def paPpn (pa : BitVec 64) : BitVec 44 :=
  pa.extractLsb' 12 44

/-- Canonical Sv39 virtual address check: bits `[63:39]` must all equal bit `38` (sign-extended 39-bit VA). -/
def isCanonicalSv39 (va : BitVec 64) : Bool :=
  let top : BitVec 25 := va.extractLsb' 39 25
  if va.getLsbD 38 then top == 0x1FFFFFF#25 else top == 0#25

/-- Extract the 27-bit composite virtual page number `VPN[2:0]` (`va[38:12]`). -/
def vaVpn (va : BitVec 64) : BitVec 27 :=
  va.extractLsb' 12 27

/-- Extract the 12-bit 4 KB page offset (`va[11:0]`). -/
def vaPageOff (va : BitVec 64) : BitVec 12 :=
  va.extractLsb' 0 12

/-- Memory access intent for MMU & PMP translation checks. -/
inductive MemAccess where
  | read
  | write
  | exec
  deriving DecidableEq, Repr

/-- Map `MemAccess` to its corresponding RISC-V PMP permission bit mask (`PMP_R`/`PMP_W`/`PMP_X`). -/
def accessToPmpMask : MemAccess → BitVec 8
  | .read  => PMP_R
  | .write => PMP_W
  | .exec  => PMP_X

/-! ### Section 2: Leaf Permission Enforcement & 3-Level Sv39 Page-Table Walk -/

/-- RISC-V Sv39 leaf PTE permission & privilege check (Priv Spec v1.12 §4.4.2):
    - Requires `V = 1` and non-reserved `¬(R = 0 ∧ W = 1)`.
    - Enforces `R` for `.read`, `R ∧ W` for `.write`, and `X` for `.exec`.
    - U-mode (`PRIV_U`): requires `U = 1` (denies all supervisor pages).
    - S-mode (`PRIV_S`): hardware SMEP (denies `.exec` on `U = 1` even if `mstatus.SUM = 1`)
      and hardware SMAP (denies `.read`/`.write` on `U = 1` unless `mstatus.SUM = 1`). -/
def pteAllowsAccess (priv : BitVec 2) (mstatusSum : Bool) (pte : BitVec 64) (acc : MemAccess) : Bool :=
  if !pteValid pte || pteReservedRW pte then
    false
  else
    let permOk :=
      match acc with
      | .read  => pteR pte
      | .write => pteR pte && pteW pte
      | .exec  => pteX pte
    let privOk :=
      if priv == PRIV_U then
        pteU pte
      else if priv == PRIV_S then
        match acc with
        | .exec => !pteU pte
        | .read | .write => mstatusSum || !pteU pte
      else
        false
    permOk && privOk

/-- Access-independent 3-level Sv39 page-table lookup:
    validates canonical VA and `satp.MODE = Sv39`, walks L2 (1 GB gigapage), L1 (2 MB megapage),
    and L0 (4 KB page), enforcing `pmpAllowRange st pteAddr 8 PMP_R && inDramRange pteAddr 8`
    before EVERY 8-byte PTE read (`readU64 st.mem pteAddr`), rejecting invalid/reserved PTEs and
    misaligned superpages, and returning `some (leafPte, pa)`. -/
def sv39Lookup (st : SecureState) (va : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if !isCanonicalSv39 va || satpMode st.satp != SATP_MODE_SV39 then
    none
  else
    -- Level 2: 1 GB gigapage (PPN[1:0] = bits [17:0] must be 0) or pointer to Level 1
    let l2Base   : BitVec 64 := (satpPpn st.satp).zeroExtend 64 <<< 12
    let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
    let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
    if !(pmpAllowRange st pteAddr2 8 PMP_R && inDramRange pteAddr2 8) then
      none
    else
      let pte2 := readU64 st.mem pteAddr2
      if !pteValid pte2 || pteReservedRW pte2 then
        none
      else if pteIsLeaf pte2 then
        if (ptePpn pte2).extractLsb' 0 18 != 0#18 then
          none
        else
          let ppn64 : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
          let pa    : BitVec 64 := (ppn64 &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64)
          some (pte2, pa)
      else
        -- Level 1: 2 MB megapage (PPN[0] = bits [8:0] must be 0) or pointer to Level 0
        let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
        let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
        let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
        if !(pmpAllowRange st pteAddr1 8 PMP_R && inDramRange pteAddr1 8) then
          none
        else
          let pte1 := readU64 st.mem pteAddr1
          if !pteValid pte1 || pteReservedRW pte1 then
            none
          else if pteIsLeaf pte1 then
            if (ptePpn pte1).extractLsb' 0 9 != 0#9 then
              none
            else
              let ppn64 : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
              let pa    : BitVec 64 := (ppn64 &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64)
              some (pte1, pa)
          else
            -- Level 0: 4 KB leaf page (non-leaf at L0 is a page fault)
            let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
            let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
            let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
            if !(pmpAllowRange st pteAddr0 8 PMP_R && inDramRange pteAddr0 8) then
              none
            else
              let pte0 := readU64 st.mem pteAddr0
              if !pteValid pte0 || pteReservedRW pte0 || !pteIsLeaf pte0 then
                none
              else
                let ppn64 : BitVec 64 := (ptePpn pte0).zeroExtend 64 <<< 12
                let pa    : BitVec 64 := (ppn64 &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)
                some (pte0, pa)

/-- Full 3-level Sv39 virtual-to-physical translation with leaf permission checking
    (`pteAllowsAccess`) and mandatory hardware PMP defense-in-depth (`pmpAllow`). -/
def sv39Walk (st : SecureState) (mstatusSum : Bool) (va : BitVec 64) (acc : MemAccess) :
    Option (BitVec 64) :=
  match sv39Lookup st va with
  | none => none
  | some (pte, pa) =>
    if pteAllowsAccess st.privMode mstatusSum pte acc && pmpAllow st pa (accessToPmpMask acc) then
      some pa
    else
      none

/-- Unified RV64 address translation (matching `physproof-riscv` `translate`):
    - In M-mode or `satp.MODE = Bare (0)`, identity-maps `va` subject to `pmpAllow`.
    - In S/U-mode with `satp.MODE = Sv39 (8)`, runs the full 3-level `sv39Walk`.
    - All other `satp.MODE` encodings fault (`none`). -/
def translateSv39 (st : SecureState) (mstatusSum : Bool) (va : BitVec 64) (acc : MemAccess) :
    Option (BitVec 64) :=
  if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
    if pmpAllow st va (accessToPmpMask acc) then some va else none
  else if satpMode st.satp == SATP_MODE_SV39 then
    sv39Walk st mstatusSum va acc
  else
    none

/-! ### Section 3: Stage-2B 4-Entry Locked PMP Layout (16 KB Read-Only Sv39 Page-Table Arena) -/

/-- Stage-2B 16 KB Sv39 Page-Table Arena (`0x8000_4000..0x8000_7FFF`: L2/L1/L0 + spare frame). -/
def SV39_PT_BASE : BitVec 64 := 0x80004000#64

def inSv39PtRegion (a : BitVec 64) : Bool :=
  0x80004000#64 <= a && a <= 0x80007FFF#64

/-- Stage-2B 4-Entry Locked PMP Contract:
    Coalesces the contiguous 4 KB M-mode ROM (`0x8000_0000..0x8000_0FFF`) and 4 KB Secret Vault
    (`0x8000_1000..0x8000_1FFF`) into a single 8 KB M-only NAPOT entry (`PMP0`), preserving exact
    Stage-1 hardware isolation on ROM/Vault/UCode/UData while dedicating `PMP3` to a locked
    Read-Only 16 KB Sv39 Page-Table Arena (`0x8000_4000..0x8000_7FFF`):
    - PMP0 (`0x8000_0000..0x8000_1FFF`,  8 KB): M-mode ROM + Secret Vault (`cfg0 = 0x18`, M-only)
    - PMP1 (`0x8000_2000..0x8000_2FFF`,  4 KB): Locked W^X U-mode Code (`cfg1 = 0x9D`, L+R+X)
    - PMP2 (`0x8000_3000..0x8000_3FFF`,  4 KB): Locked W^X U-mode Data (`cfg2 = 0x9B`, L+R+W)
    - PMP3 (`0x8000_4000..0x8000_7FFF`, 16 KB): Locked Read-Only Sv39 Page Tables (`cfg3 = 0x99`, L+R) -/
def STAGE2B_PMPADDR0 : BitVec 64 := 0x200003FF#64
def STAGE2B_PMPADDR1 : BitVec 64 := STAGE1_PMPADDR2
def STAGE2B_PMPADDR2 : BitVec 64 := STAGE1_PMPADDR3
def STAGE2B_PMPADDR3 : BitVec 64 := 0x200017FF#64
def STAGE2B_PMPCFG0  : BitVec 64 := 0x00000000999B9D18#64

/-- Stage-2B hardware PMP policy active predicate. -/
def stage2bPmpActive (st : SecureState) : Prop :=
  st.pmpcfg0  = STAGE2B_PMPCFG0 ∧
  st.pmpaddr0 = STAGE2B_PMPADDR0 ∧
  st.pmpaddr1 = STAGE2B_PMPADDR1 ∧
  st.pmpaddr2 = STAGE2B_PMPADDR2 ∧
  st.pmpaddr3 = STAGE2B_PMPADDR3

/-! ### Section 4: Pure Kernel Bit-Vector & Non-M-Mode PMP Lemmas -/

private theorem bv64_and_mask8k_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFE000#64).toNat = (x.toNat / 8192) * 8192 := by
  have hEq : (x &&& 0xFFFFFFFFFFFFE000#64) = (x >>> 13) <<< 13 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
    by_cases hlt : i < 13
    · have hmask : (0xFFFFFFFFFFFFE000#64).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
               i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hge : ¬ (13 ≤ i) := by omega
      simp [hmask, hge]
    · have hge : 13 ≤ i := by omega
      have hmask : (0xFFFFFFFFFFFFE000#64).getLsbD i = true := by
        have hnot : (0xFFFFFFFFFFFFE000#64) = ~~~(0x1FFF#64) := by decide
        rw [hnot, BitVec.getLsbD_not]
        have hpow : 8192 ≤ 2 ^ i := by
          have : 2 ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
          omega
        have hzero : (0x1FFF#64)[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow (by change 8191 < 2 ^ i; omega)
        simp [hi, hzero]
      simp [hmask, hge]
  rw [hEq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hmul : x.toNat / 2 ^ 13 * 2 ^ 13 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hmul]

private theorem bv64_and_mask16k_toNat (x : BitVec 64) :
    (x &&& 0xFFFFFFFFFFFFC000#64).toNat = (x.toNat / 16384) * 16384 := by
  have hEq : (x &&& 0xFFFFFFFFFFFFC000#64) = (x >>> 14) <<< 14 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi]
    by_cases hlt : i < 14
    · have hmask : (0xFFFFFFFFFFFFC000#64).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
               i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                         rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hge : ¬ (14 ≤ i) := by omega
      simp [hmask, hge]
    · have hge : 14 ≤ i := by omega
      have hmask : (0xFFFFFFFFFFFFC000#64).getLsbD i = true := by
        have hnot : (0xFFFFFFFFFFFFC000#64) = ~~~(0x3FFF#64) := by decide
        rw [hnot, BitVec.getLsbD_not]
        have hpow : 16384 ≤ 2 ^ i := by
          have : 2 ^ 14 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
          omega
        have hzero : (0x3FFF#64)[i] = false := by
          rw [BitVec.getElem_eq_testBit_toNat]
          exact Nat.testBit_lt_two_pow (by change 16383 < 2 ^ i; omega)
        simp [hi, hzero]
      simp [hmask, hge]
  rw [hEq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hmul : x.toNat / 2 ^ 14 * 2 ^ 14 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hmul]

private theorem xor_and_dist (a c m : BitVec 64) :
    (a ^^^ c) &&& m = (a &&& m) ^^^ (c &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases c.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem napot_8k_iff_toNat (a c : BitVec 64) :
    (((a ^^^ c) &&& 0xFFFFFFFFFFFFE000#64) == 0#64) =
      decide (a.toNat / 8192 = c.toNat / 8192) := by
  rw [xor_and_dist]
  cases h : ((a &&& 0xFFFFFFFFFFFFE000#64) ^^^ (c &&& 0xFFFFFFFFFFFFE000#64) == 0#64)
  · symm
    rw [decide_eq_false_iff_not]
    intro hdiv
    have htoNat : (a &&& 0xFFFFFFFFFFFFE000#64).toNat = (c &&& 0xFFFFFFFFFFFFE000#64).toNat := by
      rw [bv64_and_mask8k_toNat, bv64_and_mask8k_toNat, hdiv]
    have heq : (a &&& 0xFFFFFFFFFFFFE000#64) = (c &&& 0xFFFFFFFFFFFFE000#64) :=
      BitVec.eq_of_toNat_eq htoNat
    rw [heq, BitVec.xor_self] at h
    simp at h
  · symm
    rw [decide_eq_true_eq]
    have hzero : (a &&& 0xFFFFFFFFFFFFE000#64) ^^^ (c &&& 0xFFFFFFFFFFFFE000#64) = 0#64 :=
      beq_iff_eq.mp h
    have heq : (a &&& 0xFFFFFFFFFFFFE000#64) = (c &&& 0xFFFFFFFFFFFFE000#64) :=
      BitVec.xor_eq_zero_iff.mp hzero
    have htoNat : (a &&& 0xFFFFFFFFFFFFE000#64).toNat = (c &&& 0xFFFFFFFFFFFFE000#64).toNat :=
      congrArg BitVec.toNat heq
    rw [bv64_and_mask8k_toNat, bv64_and_mask8k_toNat] at htoNat
    omega

private theorem napot_16k_iff_toNat (a c : BitVec 64) :
    (((a ^^^ c) &&& 0xFFFFFFFFFFFFC000#64) == 0#64) =
      decide (a.toNat / 16384 = c.toNat / 16384) := by
  rw [xor_and_dist]
  cases h : ((a &&& 0xFFFFFFFFFFFFC000#64) ^^^ (c &&& 0xFFFFFFFFFFFFC000#64) == 0#64)
  · symm
    rw [decide_eq_false_iff_not]
    intro hdiv
    have htoNat : (a &&& 0xFFFFFFFFFFFFC000#64).toNat = (c &&& 0xFFFFFFFFFFFFC000#64).toNat := by
      rw [bv64_and_mask16k_toNat, bv64_and_mask16k_toNat, hdiv]
    have heq : (a &&& 0xFFFFFFFFFFFFC000#64) = (c &&& 0xFFFFFFFFFFFFC000#64) :=
      BitVec.eq_of_toNat_eq htoNat
    rw [heq, BitVec.xor_self] at h
    simp at h
  · symm
    rw [decide_eq_true_eq]
    have hzero : (a &&& 0xFFFFFFFFFFFFC000#64) ^^^ (c &&& 0xFFFFFFFFFFFFC000#64) = 0#64 :=
      beq_iff_eq.mp h
    have heq : (a &&& 0xFFFFFFFFFFFFC000#64) = (c &&& 0xFFFFFFFFFFFFC000#64) :=
      BitVec.xor_eq_zero_iff.mp hzero
    have htoNat : (a &&& 0xFFFFFFFFFFFFC000#64).toNat = (c &&& 0xFFFFFFFFFFFFC000#64).toNat :=
      congrArg BitVec.toNat heq
    rw [bv64_and_mask16k_toNat, bv64_and_mask16k_toNat] at htoNat
    omega

/-- Stage-2B PMP0 (`0x2000_03FF`, 8 KB NAPOT) matches exact union `inMModeRom a || inVault a`. -/
theorem stage2b_napot0_iff (a : BitVec 64) :
    napotMatch STAGE2B_PMPADDR0 a = (inMModeRom a || inVault a) := by
  change (((a ^^^ 0x80000FFC#64) &&& 0xFFFFFFFFFFFFE000#64) == 0#64) = (inMModeRom a || inVault a)
  rw [napot_8k_iff_toNat]
  unfold inMModeRom inVault
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  by_cases h : a.toNat / 8192 = 0x80000FFC % 2 ^ 64 / 8192
  · simp only [h, decide_true]
    by_cases h1 : 0x80000000 % 2 ^ 64 ≤ a.toNat ∧ a.toNat ≤ 0x80000FFF % 2 ^ 64
    · simp [h1.1, h1.2]
    · have h2 : 0x80001000 % 2 ^ 64 ≤ a.toNat ∧ a.toNat ≤ 0x80001FFF % 2 ^ 64 := by omega
      simp [h2.1, h2.2]
  · simp only [h, decide_false]
    have h1 : ¬ (0x80000000 % 2 ^ 64 ≤ a.toNat ∧ a.toNat ≤ 0x80000FFF % 2 ^ 64) := by omega
    have h2 : ¬ (0x80001000 % 2 ^ 64 ≤ a.toNat ∧ a.toNat ≤ 0x80001FFF % 2 ^ 64) := by omega
    by_cases ha : 0x80000000 % 2 ^ 64 ≤ a.toNat
    · by_cases hb : a.toNat ≤ 0x80000FFF % 2 ^ 64
      · exact absurd ⟨ha, hb⟩ h1
      · by_cases hc : 0x80001000 % 2 ^ 64 ≤ a.toNat
        · by_cases hd : a.toNat ≤ 0x80001FFF % 2 ^ 64
          · exact absurd ⟨hc, hd⟩ h2
          · simp [ha, hb, hc, hd]
        · simp [ha, hb, hc]
    · have hc : ¬ (0x80001000 % 2 ^ 64 ≤ a.toNat) := by omega
      simp [ha, hc]

/-- Stage-2B PMP3 (`0x2000_17FF`, 16 KB NAPOT) matches exact Sv39 Page-Table Arena `inSv39PtRegion a`. -/
theorem stage2b_napot3_iff (a : BitVec 64) :
    napotMatch STAGE2B_PMPADDR3 a = inSv39PtRegion a := by
  change (((a ^^^ 0x80005FFC#64) &&& 0xFFFFFFFFFFFFC000#64) == 0#64) = inSv39PtRegion a
  rw [napot_16k_iff_toNat]
  unfold inSv39PtRegion
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  by_cases h : a.toNat / 16384 = 0x80005FFC % 2 ^ 64 / 16384 <;> simp [h] <;> omega

theorem inSv39PtRegion_not_inVault (a : BitVec 64) (h : inSv39PtRegion a = true) :
    inVault a = false := by
  simp only [inSv39PtRegion, inVault, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inSv39PtRegion_not_inMModeRom (a : BitVec 64) (h : inSv39PtRegion a = true) :
    inMModeRom a = false := by
  simp only [inSv39PtRegion, inMModeRom, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inSv39PtRegion_not_inUCode (a : BitVec 64) (h : inSv39PtRegion a = true) :
    inUCode a = false := by
  simp only [inSv39PtRegion, inUCode, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

theorem inSv39PtRegion_not_inUData (a : BitVec 64) (h : inSv39PtRegion a = true) :
    inUData a = false := by
  simp only [inSv39PtRegion, inUData, Bool.and_eq_true, Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at h ⊢
  omega

/-- RISC-V PMP enforcement is identical for ALL non-M-mode privilege levels (`PRIV_S` and `PRIV_U`):
    every non-M privilege level has `(priv == PRIV_M) = false` identically to `PRIV_U`. -/
theorem pmpCheckCfg_eq_umode_of_ne_privM (priv : BitVec 2) (cfg accessMask : BitVec 8)
    (hNotM : priv ≠ PRIV_M) :
    pmpCheckCfg priv cfg accessMask = pmpCheckCfg PRIV_U cfg accessMask := by
  unfold pmpCheckCfg
  have h1 : (priv == PRIV_M) = false := beq_false_of_ne hNotM
  have h2 : (PRIV_U == PRIV_M) = false := by decide
  simp [h1, h2]

theorem pmpAllowRaw_eq_umode_of_ne_privM (priv : BitVec 2)
    (pmpcfg0 a0 a1 a2 a3 paddr : BitVec 64) (accessMask : BitVec 8)
    (hNotM : priv ≠ PRIV_M) :
    pmpAllowRaw priv pmpcfg0 a0 a1 a2 a3 paddr accessMask =
      pmpAllowRaw PRIV_U pmpcfg0 a0 a1 a2 a3 paddr accessMask := by
  unfold pmpAllowRaw
  have h1 : (priv == PRIV_M) = false := beq_false_of_ne hNotM
  have h2 : (PRIV_U == PRIV_M) = false := by decide
  simp only [pmpCheckCfg_eq_umode_of_ne_privM priv _ accessMask hNotM, h1, h2]

theorem pmpAllow_stage1_nonm_exec (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_X = inUCode a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_exec_iff a

theorem pmpAllow_stage1_nonm_read (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_R = (inUCode a || inUData a) := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_read_iff a

theorem pmpAllow_stage1_nonm_write (st : SecureState) (a : BitVec 64)
    (hPmp : stage1PmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_W = inUData a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage1_pmp_umode_write_iff a

/-- Stage-2B PMP exact access characterizations for all non-M-mode privileges (`PRIV_S` & `PRIV_U`). -/
theorem stage2b_pmp_umode_exec_iff (a : BitVec 64) :
    pmpAllowRaw PRIV_U STAGE2B_PMPCFG0 STAGE2B_PMPADDR0 STAGE2B_PMPADDR1 STAGE2B_PMPADDR2 STAGE2B_PMPADDR3 a PMP_X =
      inUCode a := by
  have hred : pmpAllowRaw PRIV_U STAGE2B_PMPCFG0 STAGE2B_PMPADDR0 STAGE2B_PMPADDR1 STAGE2B_PMPADDR2 STAGE2B_PMPADDR3 a PMP_X =
      (if napotMatch STAGE2B_PMPADDR0 a then false
       else if napotMatch STAGE1_PMPADDR2 a then true
       else if napotMatch STAGE1_PMPADDR3 a then false
       else if napotMatch STAGE2B_PMPADDR3 a then false
       else false) := rfl
  rw [hred, stage2b_napot0_iff, stage1_napot2_iff, stage1_napot3_iff, stage2b_napot3_iff]
  cases hc : inUCode a
  · cases inMModeRom a <;> cases inVault a <;> cases inUData a <;> cases inSv39PtRegion a <;> rfl
  · rw [inUCode_not_inMModeRom a hc, inUCode_not_inVault a hc]
    rfl

theorem stage2b_pmp_umode_write_iff (a : BitVec 64) :
    pmpAllowRaw PRIV_U STAGE2B_PMPCFG0 STAGE2B_PMPADDR0 STAGE2B_PMPADDR1 STAGE2B_PMPADDR2 STAGE2B_PMPADDR3 a PMP_W =
      inUData a := by
  have hred : pmpAllowRaw PRIV_U STAGE2B_PMPCFG0 STAGE2B_PMPADDR0 STAGE2B_PMPADDR1 STAGE2B_PMPADDR2 STAGE2B_PMPADDR3 a PMP_W =
      (if napotMatch STAGE2B_PMPADDR0 a then false
       else if napotMatch STAGE1_PMPADDR2 a then false
       else if napotMatch STAGE1_PMPADDR3 a then true
       else if napotMatch STAGE2B_PMPADDR3 a then false
       else false) := rfl
  rw [hred, stage2b_napot0_iff, stage1_napot2_iff, stage1_napot3_iff, stage2b_napot3_iff]
  cases hd : inUData a
  · cases inMModeRom a <;> cases inVault a <;> cases inUCode a <;> cases inSv39PtRegion a <;> rfl
  · rw [inUData_not_inMModeRom a hd, inUData_not_inVault a hd, inUData_not_inUCode a hd]
    rfl

theorem stage2b_pmp_umode_read_iff (a : BitVec 64) :
    pmpAllowRaw PRIV_U STAGE2B_PMPCFG0 STAGE2B_PMPADDR0 STAGE2B_PMPADDR1 STAGE2B_PMPADDR2 STAGE2B_PMPADDR3 a PMP_R =
      (inUCode a || inUData a || inSv39PtRegion a) := by
  have hred : pmpAllowRaw PRIV_U STAGE2B_PMPCFG0 STAGE2B_PMPADDR0 STAGE2B_PMPADDR1 STAGE2B_PMPADDR2 STAGE2B_PMPADDR3 a PMP_R =
      (if napotMatch STAGE2B_PMPADDR0 a then false
       else if napotMatch STAGE1_PMPADDR2 a then true
       else if napotMatch STAGE1_PMPADDR3 a then true
       else if napotMatch STAGE2B_PMPADDR3 a then true
       else false) := rfl
  rw [hred, stage2b_napot0_iff, stage1_napot2_iff, stage1_napot3_iff, stage2b_napot3_iff]
  cases hc : inUCode a
  · cases hd : inUData a
    · cases hp : inSv39PtRegion a
      · cases inMModeRom a <;> cases inVault a <;> rfl
      · rw [inSv39PtRegion_not_inMModeRom a hp, inSv39PtRegion_not_inVault a hp]
        rfl
    · rw [inUData_not_inMModeRom a hd, inUData_not_inVault a hd]
      rfl
  · rw [inUCode_not_inMModeRom a hc, inUCode_not_inVault a hc]
    rfl

theorem pmpAllow_stage2b_nonm_exec (st : SecureState) (a : BitVec 64)
    (hPmp : stage2bPmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_X = inUCode a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage2b_pmp_umode_exec_iff a

theorem pmpAllow_stage2b_nonm_write (st : SecureState) (a : BitVec 64)
    (hPmp : stage2bPmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_W = inUData a := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage2b_pmp_umode_write_iff a

theorem pmpAllow_stage2b_nonm_read (st : SecureState) (a : BitVec 64)
    (hPmp : stage2bPmpActive st) (hNotM : st.privMode ≠ PRIV_M) :
    pmpAllow st a PMP_R = (inUCode a || inUData a || inSv39PtRegion a) := by
  rcases hPmp with ⟨hcfg, ha0, ha1, ha2, ha3⟩
  unfold pmpAllow
  rw [pmpAllowRaw_eq_umode_of_ne_privM _ _ _ _ _ _ _ _ hNotM, hcfg, ha0, ha1, ha2, ha3]
  exact stage2b_pmp_umode_read_iff a

/-! ### Section 5: Core Universal Sv39 Security & Permission Theorems -/

/-- Non-canonical virtual address rejection: any VA violating Sv39 sign-extension (`bits [63:39] = bit 38`)
    unconditionally faults under `sv39Walk`. -/
theorem sv39_noncanonical_va_faults (st : SecureState) (sum : Bool) (va : BitVec 64) (acc : MemAccess)
    (hNonCan : isCanonicalSv39 va = false) :
    sv39Walk st sum va acc = none := by
  unfold sv39Walk sv39Lookup
  simp [hNonCan]

/-- Theorem 1 (`sv39_reserved_rw_faults`): Reserved RISC-V PTE encoding (`R = 0 ∧ W = 1`)
    unconditionally faults under `pteAllowsAccess` for ANY privilege mode, `SUM`, and access type. -/
theorem sv39_reserved_rw_faults (priv : BitVec 2) (sum : Bool) (pte : BitVec 64) (acc : MemAccess)
    (hRes : pteReservedRW pte = true) :
    pteAllowsAccess priv sum pte acc = false := by
  unfold pteAllowsAccess
  simp [hRes]

/-- Theorem 2 (`sv39_umode_supervisor_page_denied`): In U-mode (`PRIV_U`), any supervisor page
    (`U = 0`) is unconditionally denied for every access type (`.read`, `.write`, `.exec`). -/
theorem sv39_umode_supervisor_page_denied (sum : Bool) (pte : BitVec 64) (acc : MemAccess)
    (hSup : pteU pte = false) :
    pteAllowsAccess PRIV_U sum pte acc = false := by
  unfold pteAllowsAccess
  simp [hSup]

/-- Theorem 3 (`sv39_smode_user_exec_denied`): Hardware SMEP — in S-mode (`PRIV_S`), executing
    from a user page (`U = 1`) is unconditionally denied EVEN when `mstatus.SUM = true`. -/
theorem sv39_smode_user_exec_denied (sum : Bool) (pte : BitVec 64)
    (hUser : pteU pte = true) :
    pteAllowsAccess PRIV_S sum pte .exec = false := by
  unfold pteAllowsAccess
  have hSU : (PRIV_S == PRIV_U) = false := by decide
  simp [hSU, hUser]

/-- Hardware SMAP: in S-mode (`PRIV_S`) with `mstatus.SUM = false`, ALL accesses (`.read`, `.write`,
    `.exec`) to any user page (`U = 1`) are unconditionally denied. -/
theorem sv39_smode_user_data_denied_without_sum (pte : BitVec 64) (acc : MemAccess)
    (hUser : pteU pte = true) :
    pteAllowsAccess PRIV_S false pte acc = false := by
  unfold pteAllowsAccess
  have hSU : (PRIV_S == PRIV_U) = false := by decide
  cases acc <;> simp [hSU, hUser]

/-- Helper: every successful `sv39Walk` implies both `pteAllowsAccess` and final hardware `pmpAllow`. -/
theorem sv39Walk_spec (st : SecureState) (sum : Bool) (va pa : BitVec 64) (acc : MemAccess)
    (h : sv39Walk st sum va acc = some pa) :
    ∃ pte, sv39Lookup st va = some (pte, pa) ∧
           pteAllowsAccess st.privMode sum pte acc = true ∧
           pmpAllow st pa (accessToPmpMask acc) = true := by
  unfold sv39Walk at h
  cases hL : sv39Lookup st va with
  | none => rw [hL] at h; cases h
  | some res =>
    rcases res with ⟨pte, pa'⟩
    rw [hL] at h
    dsimp only at h
    split at h
    · rename_i hok
      cases h
      have hBoth := (Bool.and_eq_true _ _).mp hok
      exact ⟨pte, rfl, hBoth.1, hBoth.2⟩
    · cases h

/-- Helper: every successful `translateSv39` (Bare, M-mode, OR Sv39) unconditionally enforces
    hardware `pmpAllow st pa (accessToPmpMask acc) = true`. -/
theorem translateSv39_implies_pmpAllow (st : SecureState) (sum : Bool)
    (va pa : BitVec 64) (acc : MemAccess)
    (h : translateSv39 st sum va acc = some pa) :
    pmpAllow st pa (accessToPmpMask acc) = true := by
  unfold translateSv39 at h
  split at h
  · split at h
    · rename_i hok; cases h; exact hok
    · cases h
  · split at h
    · exact (sv39Walk_spec st sum va pa acc h).choose_spec.2.2
    · cases h

/-- Helper: in non-M-mode with `satp.MODE = Sv39`, `translateSv39` reduces identically to `sv39Walk`. -/
theorem translateSv39_eq_sv39Walk (st : SecureState) (sum : Bool) (va : BitVec 64) (acc : MemAccess)
    (hNotM : st.privMode ≠ PRIV_M) (hSv39 : satpMode st.satp = SATP_MODE_SV39) :
    translateSv39 st sum va acc = sv39Walk st sum va acc := by
  unfold translateSv39
  have h1 : (st.privMode == PRIV_M) = false := beq_false_of_ne hNotM
  have h2 : (satpMode st.satp == SATP_MODE_BARE) = false := by rw [hSv39]; decide
  have h3 : (satpMode st.satp == SATP_MODE_SV39) = true := by rw [hSv39]; decide
  simp [h1, h2, h3]

/-- Page-table W^X invariant: every leaf PTE reachable by `sv39Lookup st` satisfies `pteWxSafe`. -/
def sv39PageTableWxSafe (st : SecureState) : Prop :=
  ∀ va pte pa, sv39Lookup st va = some (pte, pa) → pteWxSafe pte = true

private theorem not_not_and_eq_true {a b : Bool} (h : ¬ (!(a && b)) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private theorem pteAddr_aligned8 (ppn : BitVec 44) (vpn : BitVec 9) :
    (((ppn.zeroExtend 64 <<< 12) + (vpn.zeroExtend 64 <<< 3)) &&& 7#64) = 0#64 := by
  have hMod : (((ppn.zeroExtend 64 <<< 12) + (vpn.zeroExtend 64 <<< 3)).toNat) % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.zeroExtend,
               BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h3 : i < 3
  · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hbit : (((ppn.zeroExtend 64 <<< 12) + (vpn.zeroExtend 64 <<< 3))).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
      rcases hi_cases with rfl | rfl | rfl <;> (simp only [decide_eq_false_iff_not]; omega)
    simp [hbit]
  · have hmask : (7#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      have hpow : 8 ≤ 2 ^ i := by
        have : 2 ^ 3 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact Nat.testBit_lt_two_pow (by change 7 < 2 ^ i; omega)
    simp [hmask]

/-- Every leaf PTE returned by `sv39Lookup st va` was fetched from an 8-byte-aligned DRAM address
    authorized for PMP read. -/
theorem sv39Lookup_leaf_from_aligned_dram (st : SecureState) (va pte pa : BitVec 64)
    (h : sv39Lookup st va = some (pte, pa)) :
    ∃ pteAddr, inDramRange pteAddr 8 = true ∧
               (pteAddr &&& 7#64) = 0#64 ∧
               pmpAllowRange st pteAddr 8 PMP_R = true ∧
               pte = readU64 st.mem pteAddr := by
  unfold sv39Lookup at h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  rename_i hGate2
  have hBoth2 := not_not_and_eq_true hGate2
  split at h; · cases h
  split at h
  · split at h; · cases h
    cases h
    exact ⟨_, hBoth2.2, pteAddr_aligned8 (satpPpn st.satp) (va.extractLsb' 30 9), hBoth2.1, rfl⟩
  · split at h; · cases h
    rename_i hGate1
    have hBoth1 := not_not_and_eq_true hGate1
    split at h; · cases h
    split at h
    · split at h; · cases h
      cases h
      exact ⟨_, hBoth1.2, pteAddr_aligned8 _ (va.extractLsb' 21 9), hBoth1.1, rfl⟩
    · split at h; · cases h
      rename_i hGate0
      have hBoth0 := not_not_and_eq_true hGate0
      split at h; · cases h
      cases h
      exact ⟨_, hBoth0.2, pteAddr_aligned8 _ (va.extractLsb' 12 9), hBoth0.1, rfl⟩

/-- Leaf-level W^X exclusion: a W^X-safe PTE cannot simultaneously authorize `.write` and `.exec`. -/
theorem pteAllowsAccess_wx_exclusive (priv : BitVec 2) (sum : Bool) (pte : BitVec 64)
    (hWx : pteWxSafe pte = true)
    (hW : pteAllowsAccess priv sum pte .write = true) :
    pteAllowsAccess priv sum pte .exec = false := by
  unfold pteAllowsAccess at hW ⊢
  split at hW
  · cases hW
  · rename_i hV
    simp only [hV]
    have hPteW : pteW pte = true := by
      have h1 := (Bool.and_eq_true _ _).mp hW |>.1
      exact (Bool.and_eq_true _ _).mp h1 |>.2
    unfold pteWxSafe at hWx
    have hPteX : pteX pte = false := by
      cases hx : pteX pte
      · rfl
      · simp [hPteW, hx] at hWx
    simp [hPteX]

/-- Theorem 4 (`sv39_wx_enforced`): For ANY state `st` in Sv39 mode satisfying page-table W^X
    (`sv39PageTableWxSafe st`), ANY `sum`, and ANY `va`, no virtual address can translate for
    BOTH `.write` and `.exec`. -/
theorem sv39_wx_enforced (st : SecureState) (sum : Bool) (va pa1 : BitVec 64)
    (hNotM : st.privMode ≠ PRIV_M)
    (hSv39 : satpMode st.satp = SATP_MODE_SV39)
    (hWx : sv39PageTableWxSafe st)
    (hWrite : translateSv39 st sum va .write = some pa1) :
    translateSv39 st sum va .exec = none := by
  rw [translateSv39_eq_sv39Walk st sum va .write hNotM hSv39] at hWrite
  rw [translateSv39_eq_sv39Walk st sum va .exec hNotM hSv39]
  rcases sv39Walk_spec st sum va pa1 .write hWrite with ⟨pte, hLookup, hAllowW, _⟩
  have hSafe : pteWxSafe pte = true := hWx va pte pa1 hLookup
  have hDenyX : pteAllowsAccess st.privMode sum pte .exec = false :=
    pteAllowsAccess_wx_exclusive st.privMode sum pte hSafe hAllowW
  unfold sv39Walk
  rw [hLookup]
  simp [hDenyX]

/-- Corollary (`sv39_wx_enforced_of_dram_ptes`): If every 8-byte-aligned DRAM word satisfies
    `pteWxSafe`, then `sv39PageTableWxSafe st` holds and no `va` translates for both `.write` and `.exec`. -/
theorem sv39_wx_enforced_of_dram_ptes (st : SecureState) (sum : Bool) (va pa1 : BitVec 64)
    (hNotM : st.privMode ≠ PRIV_M)
    (hSv39 : satpMode st.satp = SATP_MODE_SV39)
    (hAll : ∀ addr, inDramRange addr 8 = true → (addr &&& 7#64) = 0#64 →
            pteWxSafe (readU64 st.mem addr) = true)
    (hWrite : translateSv39 st sum va .write = some pa1) :
    translateSv39 st sum va .exec = none := by
  apply sv39_wx_enforced st sum va pa1 hNotM hSv39 _ hWrite
  intro v pte pa hL
  rcases sv39Lookup_leaf_from_aligned_dram st v pte pa hL with ⟨addr, hDram, hAlign, _, rfl⟩
  exact hAll addr hDram hAlign

/-- Hardware PMP Defense-in-Depth W^X: under `stage1PmpActive` (and even with adversarial `W=1, X=1`
    page-table entries or in Bare mode!), no `va` can translate for BOTH `.write` and `.exec`. -/
theorem sv39_wx_enforced_pmp_defense_in_depth (st : SecureState) (sum : Bool) (va pa1 : BitVec 64)
    (hPmp : stage1PmpActive st)
    (hNotM : st.privMode ≠ PRIV_M)
    (hWrite : translateSv39 st sum va .write = some pa1) :
    translateSv39 st sum va .exec = none := by
  cases hExec : translateSv39 st sum va .exec with
  | none => rfl
  | some pa2 =>
    exfalso
    have hSamePa : pa1 = pa2 := by
      unfold translateSv39 at hWrite hExec
      by_cases hMode : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true
      · simp only [hMode, ↓reduceIte] at hWrite hExec
        split at hWrite
        · cases hWrite
          split at hExec
          · cases hExec; rfl
          · cases hExec
        · cases hWrite
      · simp only [hMode] at hWrite hExec
        by_cases hSv : (satpMode st.satp == SATP_MODE_SV39) = true
        · simp only [hSv, ↓reduceIte] at hWrite hExec
          rcases sv39Walk_spec st sum va pa1 .write hWrite with ⟨pte1, hL1, _, _⟩
          rcases sv39Walk_spec st sum va pa2 .exec hExec with ⟨pte2, hL2, _, _⟩
          rw [hL1] at hL2
          cases hL2
          rfl
        · simp only [hSv] at hWrite
          cases hWrite
    subst hSamePa
    have hW := translateSv39_implies_pmpAllow st sum va pa1 .write hWrite
    have hX := translateSv39_implies_pmpAllow st sum va pa1 .exec hExec
    simp only [accessToPmpMask] at hW hX
    rw [pmpAllow_stage1_nonm_write st pa1 hPmp hNotM] at hW
    rw [pmpAllow_stage1_nonm_exec st pa1 hPmp hNotM] at hX
    have hDisj := inUData_not_inUCode pa1 hW
    rw [hX] at hDisj
    cases hDisj

/-- Theorem 5 (`sv39_vault_unmapped_pmp_layered`): **Defense-in-Depth Headline Theorem** —
    For ANY `SecureState` with `stage1PmpActive st`, ANY non-M-mode privilege (`PRIV_S` or `PRIV_U`),
    ANY adversarial `satp`, ANY adversarial memory/page tables, ANY `va : BitVec 64`, and ANY
    `acc : MemAccess`, if `translateSv39 st sum va acc = some pa`, then:
    - `inVault pa = false` (Secret Vault `0x8000_1000..0x8000_1FFF` is strictly unreachable),
    - `inMModeRom pa = false` (M-mode Firmware ROM `0x8000_0000..0x8000_0FFF` is strictly unreachable),
    - `acc = .exec → inUCode pa = true` (execution confined to locked Code Sandbox),
    - `acc = .write → inUData pa = true` (writes confined to locked Data Sandbox). -/
theorem sv39_vault_unmapped_pmp_layered (st : SecureState) (sum : Bool)
    (va pa : BitVec 64) (acc : MemAccess)
    (hPmp : stage1PmpActive st)
    (hNotM : st.privMode ≠ PRIV_M)
    (hTrans : translateSv39 st sum va acc = some pa) :
    inVault pa = false ∧
    inMModeRom pa = false ∧
    (acc = .exec → inUCode pa = true) ∧
    (acc = .write → inUData pa = true) := by
  have hAllow := translateSv39_implies_pmpAllow st sum va pa acc hTrans
  cases acc with
  | read =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage1_nonm_read st pa hPmp hNotM] at hAllow
    have hNV : inVault pa = false := inUCode_or_inUData_not_inVault pa hAllow
    have hNR : inMModeRom pa = false := by
      cases (Bool.or_eq_true _ _).mp hAllow with
      | inl hc => exact inUCode_not_inMModeRom pa hc
      | inr hd => exact inUData_not_inMModeRom pa hd
    exact ⟨hNV, hNR, (fun h => nomatch h), (fun h => nomatch h)⟩
  | write =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage1_nonm_write st pa hPmp hNotM] at hAllow
    exact ⟨inUData_not_inVault pa hAllow, inUData_not_inMModeRom pa hAllow,
           (fun h => nomatch h), (fun _ => hAllow)⟩
  | exec =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage1_nonm_exec st pa hPmp hNotM] at hAllow
    exact ⟨inUCode_not_inVault pa hAllow, inUCode_not_inMModeRom pa hAllow,
           (fun _ => hAllow), (fun h => nomatch h)⟩

/-- Stage-2B Defense-in-Depth Headline Theorem: identical guarantee under `stage2bPmpActive st`
    (with locked Read-Only 16 KB Sv39 Page-Table Arena at `0x8000_4000..0x8000_7FFF`). -/
theorem sv39_vault_unmapped_stage2b_pmp_layered (st : SecureState) (sum : Bool)
    (va pa : BitVec 64) (acc : MemAccess)
    (hPmp : stage2bPmpActive st)
    (hNotM : st.privMode ≠ PRIV_M)
    (hTrans : translateSv39 st sum va acc = some pa) :
    inVault pa = false ∧
    inMModeRom pa = false ∧
    (acc = .exec → inUCode pa = true) ∧
    (acc = .write → inUData pa = true) := by
  have hAllow := translateSv39_implies_pmpAllow st sum va pa acc hTrans
  cases acc with
  | read =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage2b_nonm_read st pa hPmp hNotM] at hAllow
    have hNV : inVault pa = false := by
      cases (Bool.or_eq_true _ _).mp hAllow with
      | inl hcd => exact inUCode_or_inUData_not_inVault pa hcd
      | inr hpt => exact inSv39PtRegion_not_inVault pa hpt
    have hNR : inMModeRom pa = false := by
      cases (Bool.or_eq_true _ _).mp hAllow with
      | inl hcd =>
        cases (Bool.or_eq_true _ _).mp hcd with
        | inl hc => exact inUCode_not_inMModeRom pa hc
        | inr hd => exact inUData_not_inMModeRom pa hd
      | inr hpt => exact inSv39PtRegion_not_inMModeRom pa hpt
    exact ⟨hNV, hNR, (fun h => nomatch h), (fun h => nomatch h)⟩
  | write =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage2b_nonm_write st pa hPmp hNotM] at hAllow
    exact ⟨inUData_not_inVault pa hAllow, inUData_not_inMModeRom pa hAllow,
           (fun h => nomatch h), (fun _ => hAllow)⟩
  | exec =>
    simp only [accessToPmpMask] at hAllow
    rw [pmpAllow_stage2b_nonm_exec st pa hPmp hNotM] at hAllow
    exact ⟨inUCode_not_inVault pa hAllow, inUCode_not_inMModeRom pa hAllow,
           (fun _ => hAllow), (fun h => nomatch h)⟩

/-! ### Section 6: Cross-Address-Space Disjoint Page-Table Isolation -/

/-- For a 4 KB leaf PTE, the translated physical address's 4 KB PPN (`paPpn`) equals `ptePpn pte`. -/
theorem paPpn_leaf4k (pte va : BitVec 64) :
    paPpn ((((ptePpn pte).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)) =
      ptePpn pte := by
  unfold paPpn
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  have hlt64 : 12 + i < 64 := by omega
  have hnotlt12 : ¬ (12 + i < 12) := by omega
  have hi64 : i < 64 := by omega
  have hsub : 12 + i - 12 = i := by omega
  have hzero : (0xFFF#64)[12 + i] = false := by
    rw [BitVec.getElem_eq_testBit_toNat]
    have hpow : 4096 ≤ 2 ^ (12 + i) := by
      have : 2 ^ 12 ≤ 2 ^ (12 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.testBit_lt_two_pow (by change 4095 < 2 ^ (12 + i); omega)
  simp [hlt64, hnotlt12, hi64, hsub, hzero]

/-- Physical 4 KB frame `ppn` is reachable for `.write` under `sv39Walk st sum`
    (uniformly capturing 4 KB pages, 2 MB megapages, and 1 GB gigapages). -/
def writableLeafPpn (st : SecureState) (sum : Bool) (ppn : BitVec 44) : Prop :=
  ∃ va pa, sv39Walk st sum va .write = some pa ∧ paPpn pa = ppn

/-- Two Sv39 address spaces `stA` and `stB` have disjoint writable leaf physical PPNs. -/
def disjointWritablePpns (stA stB : SecureState) (sumA sumB : Bool) : Prop :=
  ∀ ppn, ¬ (writableLeafPpn stA sumA ppn ∧ writableLeafPpn stB sumB ppn)

/-- Theorem 6 (`sv39_disjoint_pt_isolation`): If two states `stA`, `stB` have disjoint sets of
    writable leaf PPNs under `sv39Walk`, then NO physical address `pa` can be translated for
    `.write` in both `stA` and `stB` (for any virtual addresses `vaA`, `vaB`). -/
theorem sv39_disjoint_pt_isolation (stA stB : SecureState) (sumA sumB : Bool)
    (hDisj : disjointWritablePpns stA stB sumA sumB)
    (vaA vaB pa : BitVec 64)
    (hA : sv39Walk stA sumA vaA .write = some pa) :
    sv39Walk stB sumB vaB .write ≠ some pa := by
  intro hB
  exact hDisj (paPpn pa) ⟨⟨vaA, pa, hA, rfl⟩, ⟨vaB, pa, hB, rfl⟩⟩

/-! ### Section 7: Abstract TLB Model & `SFENCE.VMA` Coherence Theorems -/

/-- Abstract Sv39 TLB entry tagged with 16-bit ASID, 27-bit VPN, 44-bit PPN, and 8-bit PTE flags. -/
structure TlbEntry where
  asid   : BitVec 16
  vpn    : BitVec 27
  paPage : BitVec 44
  perms  : BitVec 8
  deriving DecidableEq, Repr

/-- Reconstruct a canonical 64-bit Sv39 virtual address from 27-bit `vpn` and 12-bit page offset. -/
def canonicalVaOfVpn (vpn : BitVec 27) (off : BitVec 12) : BitVec 64 :=
  (vpn ++ off).signExtend 64

/-- Check whether a cached TLB entry authorizes access `acc` under `(priv, mstatusSum)`. -/
def tlbEntryAllows (priv : BitVec 2) (mstatusSum : Bool) (e : TlbEntry) (acc : MemAccess) : Bool :=
  pteAllowsAccess priv mstatusSum (e.perms.zeroExtend 64) acc

/-- Global TLB shootdown (`SFENCE.VMA x0, x0`): flushes every cached TLB entry. -/
def sfenceVmaAll (_tlb : List TlbEntry) : List TlbEntry :=
  []

/-- ASID-scoped TLB shootdown (`SFENCE.VMA x0, rs2`): evicts all entries with matching `asid`. -/
def sfenceVmaAsid (asid : BitVec 16) (tlb : List TlbEntry) : List TlbEntry :=
  tlb.filter (·.asid != asid)

/-- ASID + VPN scoped TLB shootdown (`SFENCE.VMA rs1, rs2`). -/
def sfenceVmaAsidVpn (asid : BitVec 16) (vpn : BitVec 27) (tlb : List TlbEntry) : List TlbEntry :=
  tlb.filter fun e => (e.asid != asid) || (e.vpn != vpn)

/-- TLB coherence invariant: every cached entry tagged with the active `satp.ASID` agrees
    bit-for-bit with the architectural 3-level walk `sv39Walk st sum` across all 4096 byte
    offsets of the page and every authorized access type. -/
def tlbCoherent (st : SecureState) (sum : Bool) (tlb : List TlbEntry) : Prop :=
  ∀ e ∈ tlb, e.asid = satpAsid st.satp →
    ∀ (off : BitVec 12) (acc : MemAccess),
      tlbEntryAllows st.privMode sum e acc = true →
      sv39Walk st sum (canonicalVaOfVpn e.vpn off) acc =
        some ((e.paPage.zeroExtend 64 <<< 12) ||| off.zeroExtend 64)

/-- Fast-path TLB lookup: returns translated PA on matching `(satp.ASID, vaVpn va)` with
    canonical VA and valid permissions. -/
def tlbLookup (st : SecureState) (sum : Bool) (tlb : List TlbEntry)
    (va : BitVec 64) (acc : MemAccess) : Option (BitVec 64) :=
  if !isCanonicalSv39 va then
    none
  else
    match tlb.find? (fun e => e.asid == satpAsid st.satp && e.vpn == vaVpn va) with
    | none => none
    | some e =>
      if tlbEntryAllows st.privMode sum e acc then
        some ((e.paPage.zeroExtend 64 <<< 12) ||| (vaPageOff va).zeroExtend 64)
      else
        none

/-- Canonical Sv39 round-trip: `canonicalVaOfVpn (vaVpn va) (vaPageOff va) = va` whenever
    `isCanonicalSv39 va = true`. -/
theorem canonicalVaOfVpn_id (va : BitVec 64) (hCan : isCanonicalSv39 va = true) :
    canonicalVaOfVpn (vaVpn va) (vaPageOff va) = va := by
  unfold canonicalVaOfVpn vaVpn vaPageOff
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt39 : i < 39
  · simp only [hlt39, ↓reduceIte, BitVec.getLsbD_append]
    by_cases hlt12 : i < 12
    · simp only [hlt12, ↓reduceIte, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add]
    · have hsub : i - 12 < 27 := by omega
      have hadd : 12 + (i - 12) = i := by omega
      simp only [hlt12, ↓reduceIte, BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and, hadd]
  · simp only [hlt39, ↓reduceIte]
    have hmsb : (va.extractLsb' 12 27 ++ va.extractLsb' 0 12).msb = va.getLsbD 38 := by
      rw [BitVec.msb_eq_getLsbD_last]
      simp only [BitVec.getLsbD_append]
      have h1 : ¬ (38 < 12) := by omega
      simp [h1]
    rw [hmsb]
    unfold isCanonicalSv39 at hCan
    dsimp only at hCan
    have hge39 : 39 ≤ i := by omega
    have hsub : i - 39 < 25 := by omega
    have h39 : 39 + (i - 39) = i := by omega
    cases hb : va.getLsbD 38
    · rw [hb] at hCan
      simp only [Bool.false_eq_true, ↓reduceIte] at hCan
      have htop : va.extractLsb' 39 25 = 0#25 := beq_iff_eq.mp hCan
      have hbit : (va.extractLsb' 39 25).getLsbD (i - 39) = (0#25).getLsbD (i - 39) :=
        congrArg (fun x => x.getLsbD (i - 39)) htop
      simp only [BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and, h39,
                 BitVec.getLsbD_zero] at hbit
      exact hbit.symm
    · rw [hb] at hCan
      simp only [↓reduceIte] at hCan
      have htop : va.extractLsb' 39 25 = 0x1FFFFFF#25 := beq_iff_eq.mp hCan
      have hbit : (va.extractLsb' 39 25).getLsbD (i - 39) = (0x1FFFFFF#25).getLsbD (i - 39) :=
        congrArg (fun x => x.getLsbD (i - 39)) htop
      have hall1 : (0x1FFFFFF#25).getLsbD (i - 39) = true := by
        have hnot : (0x1FFFFFF#25) = ~~~(0#25) := by decide
        rw [hnot, BitVec.getLsbD_not]
        simp [hsub]
      simp only [BitVec.getLsbD_extractLsb', hsub, decide_true, Bool.true_and, h39, hall1] at hbit
      exact hbit.symm

/-- Theorem 7 (`tlb_coherent_after_sfence_all`): Global `SFENCE.VMA` (`sfenceVmaAll`)
    unconditionally establishes `tlbCoherent` for ANY post-update architectural state `(st, sum)`. -/
theorem tlb_coherent_after_sfence_all (st : SecureState) (sum : Bool) (tlb : List TlbEntry) :
    tlbCoherent st sum (sfenceVmaAll tlb) := by
  intro e he
  cases he

/-- Theorem 8 (`sfence_asid_preserves_other_asids`): `sfenceVmaAsid a` removes every entry with
    `asid = a` and preserves every entry with `asid ≠ a`. -/
theorem sfence_asid_preserves_other_asids (asid : BitVec 16) (tlb : List TlbEntry) (e : TlbEntry) :
    e ∈ sfenceVmaAsid asid tlb ↔ (e ∈ tlb ∧ e.asid ≠ asid) := by
  unfold sfenceVmaAsid
  simp [List.mem_filter, bne_iff_ne]

/-- Active-ASID `SFENCE.VMA`: flushing just `satpAsid st.satp` also unconditionally establishes
    `tlbCoherent` for `st` while leaving all other address spaces' cached TLB entries intact. -/
theorem tlb_coherent_after_sfence_active_asid (st : SecureState) (sum : Bool) (tlb : List TlbEntry) :
    tlbCoherent st sum (sfenceVmaAsid (satpAsid st.satp) tlb) := by
  intro e he hAsid
  have hne := (sfence_asid_preserves_other_asids (satpAsid st.satp) tlb e).mp he |>.2
  exact absurd hAsid hne

/-- Soundness of coherent TLB caching: every hit in a coherent TLB returns the exact same physical
    address as a full hardware 3-level `sv39Walk` (inheriting all PMP and W^X guarantees). -/
theorem tlb_hit_agrees_with_sv39Walk (st : SecureState) (sum : Bool) (tlb : List TlbEntry)
    (va pa : BitVec 64) (acc : MemAccess)
    (hCoh : tlbCoherent st sum tlb)
    (hHit : tlbLookup st sum tlb va acc = some pa) :
    sv39Walk st sum va acc = some pa := by
  unfold tlbLookup at hHit
  split at hHit
  · cases hHit
  · rename_i hNotCan
    have hCan : isCanonicalSv39 va = true := by
      cases hc : isCanonicalSv39 va
      · simp [hc] at hNotCan
      · rfl
    cases hFind : tlb.find? (fun e => e.asid == satpAsid st.satp && e.vpn == vaVpn va) with
    | none => rw [hFind] at hHit; cases hHit
    | some e =>
      rw [hFind] at hHit
      dsimp only at hHit
      split at hHit
      · rename_i hAllow
        cases hHit
        have hMem  : e ∈ tlb := List.mem_of_find?_eq_some hFind
        have hPred := List.find?_some hFind
        have hBoth := (Bool.and_eq_true _ _).mp hPred
        have hAsid : e.asid = satpAsid st.satp := beq_iff_eq.mp hBoth.1
        have hVpn  : e.vpn = vaVpn va := beq_iff_eq.mp hBoth.2
        have hWalk := hCoh e hMem hAsid (vaPageOff va) acc hAllow
        rw [hVpn, canonicalVaOfVpn_id va hCan] at hWalk
        exact hWalk
      · cases hHit

/-! ### Section 8: Concrete, Non-Vacuous 3-Level Sv39 Page-Table Witnesses (Zero `ofReduceBool`) -/

/-- Helper to construct a 64-bit Sv39 PTE from a 44-bit PPN and 8-bit flag byte. -/
def mkSv39Pte (ppn : BitVec 44) (flags : BitVec 64) : BitVec 64 :=
  (ppn.zeroExtend 64 <<< 10) ||| flags

/-- Concrete 3-level Sv39 page table in 64 KB DRAM:
    - L2 root at `0x8000_4000` (entry 0 → L1 at `0x8000_5000`)
    - L1 table at `0x8000_5000` (entry 0 → L0 at `0x8000_6000`)
    - L0 table at `0x8000_6000`:
      - entry 1 (VA `0x1000`): malicious leaf PTE → Secret Vault `0x8000_1000` (`V|R|W|U|A|D`)
      - entry 2 (VA `0x2000`): U-mode Code leaf PTE → `0x8000_2000` (`V|R|X|U|A`, W^X!)
      - entry 3 (VA `0x3000`): U-mode Data leaf PTE → `0x8000_3000` (`V|R|W|U|A|D`, W^X!) -/
def witnessSv39L2Addr : BitVec 64 := 0x80004000#64
def witnessSv39L1Addr : BitVec 64 := 0x80005000#64
def witnessSv39L0Addr : BitVec 64 := 0x80006000#64

def witnessPteL2    : BitVec 64 := mkSv39Pte 0x80005#44 PTE_V
def witnessPteL1    : BitVec 64 := mkSv39Pte 0x80006#44 PTE_V
def witnessPteVault : BitVec 64 := mkSv39Pte 0x80001#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U ||| PTE_A ||| PTE_D)
def witnessPteUCode : BitVec 64 := mkSv39Pte 0x80002#44 (PTE_V ||| PTE_R ||| PTE_X ||| PTE_U ||| PTE_A)
def witnessPteUData : BitVec 64 := mkSv39Pte 0x80003#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U ||| PTE_A ||| PTE_D)

def witnessSv39Mem : BitVec 64 → BitVec 8 :=
  let m0 : BitVec 64 → BitVec 8 := fun _ => 0#8
  let m1 := writeU64 m0 witnessSv39L2Addr            witnessPteL2
  let m2 := writeU64 m1 witnessSv39L1Addr            witnessPteL1
  let m3 := writeU64 m2 (witnessSv39L0Addr + 8#64)   witnessPteVault
  let m4 := writeU64 m3 (witnessSv39L0Addr + 16#64)  witnessPteUCode
  writeU64 m4 (witnessSv39L0Addr + 24#64)            witnessPteUData

/-- `satp` pointing to Sv39 L2 root at `0x8000_4000` (`MODE = 8`, `ASID = 0`, `PPN = 0x80004`). -/
def witnessSv39Satp : BitVec 64 := 0x8000000000080004#64

/-- Concrete U-mode `SecureState` with Stage-2B 4-entry locked PMP and 3-level Sv39 page tables
    at `0x8000_4000` / `0x8000_5000` / `0x8000_6000`. -/
def witnessSv39State : SecureState :=
  { pc       := 0x0000000000002000#64
    mem      := witnessSv39Mem
    pmpcfg0  := STAGE2B_PMPCFG0
    pmpaddr0 := STAGE2B_PMPADDR0
    pmpaddr1 := STAGE2B_PMPADDR1
    pmpaddr2 := STAGE2B_PMPADDR2
    pmpaddr3 := STAGE2B_PMPADDR3
    satp     := witnessSv39Satp
    privMode := PRIV_U }

/-- Theorem 9 (`sv39_concrete_walk_witness`): Pure kernel-verified (zero `ofReduceBool`) concrete
    3-level Sv39 page-table witness (L2 at `0x8000_4000`, L1 at `0x8000_5000`, L0 at `0x8000_6000`):
    - VA `0x2000` translates for `.exec` in U-mode to `some 0x8000_2000` (and `.write` returns `none`, W^X!).
    - VA `0x3000` translates for `.write` in U-mode to `some 0x8000_3000` (and `.exec` returns `none`, W^X!).
    - Malicious PTE mapping VA `0x1000` → Secret Vault `0x8000_1000` passes `pteAllowsAccess` for
      `.read`/`.write`, yet `translateSv39` returns `none` for ALL accesses because hardware PMP0
      blocks `0x8000_1000`!
    - S-mode execution of user code VA `0x2000` fails even with `mstatus.SUM = true` (SMEP!). -/
theorem sv39_concrete_walk_witness :
    stage2bPmpActive witnessSv39State ∧
    -- VA 0x2000 -> PA 0x8000_2000 (.exec allowed, .write denied by W^X)
    translateSv39 witnessSv39State false 0x0000000000002000#64 .exec  = some 0x80002000#64 ∧
    translateSv39 witnessSv39State false 0x0000000000002000#64 .write = none ∧
    -- VA 0x3000 -> PA 0x8000_3000 (.write allowed, .exec denied by W^X)
    translateSv39 witnessSv39State false 0x0000000000003000#64 .write = some 0x80003000#64 ∧
    translateSv39 witnessSv39State false 0x0000000000003000#64 .exec  = none ∧
    -- Malicious VA 0x1000 -> PA 0x8000_1000 (Secret Vault): PTE itself is permissive, PMP blocks it!
    sv39Lookup witnessSv39State 0x0000000000001000#64 = some (witnessPteVault, 0x80001000#64) ∧
    pteAllowsAccess PRIV_U false witnessPteVault .read  = true ∧
    pteAllowsAccess PRIV_U false witnessPteVault .write = true ∧
    translateSv39 witnessSv39State false 0x0000000000001000#64 .read  = none ∧
    translateSv39 witnessSv39State false 0x0000000000001000#64 .write = none ∧
    translateSv39 witnessSv39State false 0x0000000000001000#64 .exec  = none ∧
    -- Hardware SMEP: S-mode cannot execute U=1 page VA 0x2000 even with SUM=true
    translateSv39 { witnessSv39State with privMode := PRIV_S } true 0x0000000000002000#64 .exec = none := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Compact 3-level Sv39 page table inside `UData` (`0x8000_3000`) demonstrating non-vacuity of
    `sv39_vault_unmapped_pmp_layered` directly under exact `stage1PmpActive`:
    - Slot 0 (`vpn2 = 0`): non-leaf → `0x8000_3000`
    - Slot 1 (`vpn1 = 1`): non-leaf → `0x8000_3000`
    - Slot 2 (`vpn0 = 2`, VA `0x0020_2000`): leaf → UCode `0x8000_2000` (`V|R|X|U|A`)
    - Slot 3 (`vpn0 = 3`, VA `0x0020_3000`): leaf → UData `0x8000_3000` (`V|R|W|U|A|D`)
    - Slot 4 (`vpn0 = 4`, VA `0x0020_4000`): malicious leaf → Vault `0x8000_1000` (`V|R|W|U|A|D`) -/
def witnessStage1Sv39Mem : BitVec 64 → BitVec 8 :=
  let m0 : BitVec 64 → BitVec 8 := fun _ => 0#8
  let ptePtr := mkSv39Pte 0x80003#44 PTE_V
  let m1 := writeU64 m0 0x80003000#64 ptePtr
  let m2 := writeU64 m1 0x80003008#64 ptePtr
  let m3 := writeU64 m2 0x80003010#64 witnessPteUCode
  let m4 := writeU64 m3 0x80003018#64 witnessPteUData
  writeU64 m4 0x80003020#64           witnessPteVault

def witnessStage1Sv39State : SecureState :=
  { pc       := 0x0000000000202000#64
    mem      := witnessStage1Sv39Mem
    pmpcfg0  := STAGE1_PMPCFG0
    pmpaddr0 := STAGE1_PMPADDR0
    pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2
    pmpaddr3 := STAGE1_PMPADDR3
    satp     := 0x8000000000080003#64
    privMode := PRIV_U }

/-- Non-vacuity witness directly under exact Stage-1 PMP (`stage1PmpActive`): proves 3-level Sv39
    translation succeeds for UCode/UData while Stage-1 PMP1 blocks the malicious Vault mapping. -/
theorem sv39_stage1_nonvacuous_witness :
    stage1PmpActive witnessStage1Sv39State ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000202000#64 .exec  = some 0x80002000#64 ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000202000#64 .write = none ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000203000#64 .write = some 0x80003000#64 ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000203000#64 .exec  = none ∧
    sv39Lookup witnessStage1Sv39State 0x0000000000204000#64 = some (witnessPteVault, 0x80001000#64) ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000204000#64 .read  = none ∧
    translateSv39 witnessStage1Sv39State false 0x0000000000204000#64 .write = none := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

end LeanOS.Sv39Mmu
