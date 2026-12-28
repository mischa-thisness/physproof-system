import PhysProofISA.Rv64Isa

/-!
# PhysProofISA.Sv39Mmu — Formal RISC-V Sv39 3-Level Virtual Memory MMU & PMP Defense-in-Depth

Mechanically verifies **Stage-2B RISC-V Sv39 3-Level Virtual Memory** (RISC-V Privileged Spec
v1.12 §4.4), S-mode/U-mode hardware permission enforcement (SMEP, SMAP, `mstatus.SUM`, W^X,
reserved `R=0, W=1` fault), PMP defense-in-depth layering against adversarial S-mode page tables, cross-address-space isolation,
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
     the same virtual address (`sv39_wx_enforced_of_dram_ptes`).
   - `sv39_umode_supervisor_page_denied`: U-mode cannot access supervisor pages (`U=0`).
   - `sv39_smode_user_exec_denied` & `sv39_smode_user_data_denied_without_sum`: hardware SMEP
     (S-mode never executes `U=1` pages even when `SUM=1`) and hardware SMAP (`SUM=0` denies
     S-mode data access to `U=1` pages).
   - `sv39_vault_unmapped_stage2b_pmp_layered`: **Stage-2B Defense-in-Depth Theorem** —
     under Stage-2B PMP, for ANY non-M-mode privilege (`PRIV_S` or `PRIV_U`), ANY adversarial
     `satp`, ANY adversarial page tables in `mem`, ANY `va`, and ANY access type, NO translation
     can EVER target the Secret Vault (`0x8000_1000..0x8000_1FFF`) or M-mode ROM
     (`0x8000_0000..0x8000_0FFF`), `.exec` lands strictly in `UCode`, and `.write` lands
     strictly in `UData`. (Stage-1 OS PMP specializations live in `PhysProofOS.SecurityProof`.)
   - `sv39_disjoint_pt_isolation`: if no physical 4 KB frame can be written through both address
     spaces, then no physical address can, for any mix of 4 KB / 2 MB / 1 GB mappings. Different PPNs
     in the leaf PTEs are not enough: a 1 GB leaf covers 2^18 frames, so a 1 GB leaf with PPN
     `0x80000` and a 4 KB leaf with PPN `0x80003` both reach frame `0x80003`.
3. **`SFENCE.VMA` Abstract TLB Coherence & Concrete 3-Level Witnesses:**
   - `tlb_coherent_after_sfence_all`, `tlb_coherent_after_sfence_active_asid`,
     `sfence_asid_preserves_other_asids`, and `tlb_hit_agrees_with_sv39Walk`.
   - `sv39_concrete_walk_witness` (3-level page table at L2 `0x8000_4000`, L1 `0x8000_5000`,
     L0 `0x8000_6000` under the Stage-2B 4-entry PMP).
-/

namespace PhysProofISA.Sv39Mmu

open PhysProofISA.Rv64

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

/-- A valid entry with a reserved encoding, which ends the walk in a page fault: `R = 0` with `W = 1`, one of
    the bits `[63:54]` (without Svnapot and Svpbmt), or `D`, `A` or `U` in an entry that points to the next
    level. -/
def pteReserved (pte : BitVec 64) : Bool :=
  pteReservedRW pte || (pte >>> 54) != 0#64 ||
  (!pteR pte && !pteX pte && (pte &&& 0xD0#64) != 0#64)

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

/-- Outcome of the shared 3-level Sv39 page-table walk (`sv39WalkCore`) before the final
    physical-address PMP check. Distinguishes page faults (non-canonical VA, invalid/reserved/
    misaligned PTE, non-leaf at L0, or `leafAllows` refusal) from access faults (unsupported
    `satp.MODE` or PMP/DRAM refusal on an implicit 8-byte PTE fetch). -/
inductive Sv39WalkResult where
  | ok (pte : BitVec 64) (pa : BitVec 64) (level : Nat)
  | pageFault
  | accessFault
  deriving DecidableEq, Repr

/-- Reconstruct the translated physical address from leaf `pte`, virtual address `va`, and page
    `level` (`0` = 4 KiB, `1` = 2 MiB megapage, `2` = 1 GiB gigapage). Shared by `sv39WalkCore`
    and the hardware TLB hit path so both compute the exact same physical address. -/
def leafPaOfLevel (pte va : BitVec 64) : Nat → BitVec 64
  | 0 => (((ptePpn pte).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)
  | 1 => (((ptePpn pte).zeroExtend 64 <<< 12) &&& ~~~0x1FFFFF#64) ||| (va &&& 0x1FFFFF#64)
  | _ => (((ptePpn pte).zeroExtend 64 <<< 12) &&& ~~~0x3FFFFFFF#64) ||| (va &&& 0x3FFFFFFF#64)

/-- Single shared parameterized 3-level Sv39 page-table walker (RISC-V Priv Spec v1.12 §4.4):
    - `mem`, `satp`, `va`: memory image, root `satp`, and virtual address to translate.
    - `canReadPte`: 8-byte implicit PTE fetch permission check (PMP + DRAM bounds).
    - `leafAllows`: leaf PTE permission/access policy (e.g. `pteAllowsAccess`, `Stage3Isa.pteAllowsHw`,
      or `fun _ => true` for access-independent lookup).
    Walks L2 (1 GiB gigapage, `level = 2`), L1 (2 MiB megapage, `level = 1`), and L0 (4 KiB page,
    `level = 0`), checking `satp.MODE = Sv39`, canonical VA sign-extension, `canReadPte` before
    every `readU64`, `pteValid`, `pteReserved`, superpage PPN alignment, and `leafAllows`. -/
def sv39WalkCore (mem : BitVec 64 → BitVec 8) (satp va : BitVec 64)
    (canReadPte : BitVec 64 → Bool) (leafAllows : BitVec 64 → Bool) : Sv39WalkResult :=
  if satpMode satp != SATP_MODE_SV39 then
    .accessFault
  else if !isCanonicalSv39 va then
    .pageFault
  else
    -- Level 2: 1 GB gigapage (PPN[1:0] = bits [17:0] must be 0) or pointer to Level 1
    let l2Base   : BitVec 64 := (satpPpn satp).zeroExtend 64 <<< 12
    let vpn2     : BitVec 64 := (va.extractLsb' 30 9).zeroExtend 64
    let pteAddr2 : BitVec 64 := l2Base + (vpn2 <<< 3)
    if !canReadPte pteAddr2 then
      .accessFault
    else
      let pte2 := readU64 mem pteAddr2
      if !pteValid pte2 || pteReserved pte2 then
        .pageFault
      else if pteIsLeaf pte2 then
        if (ptePpn pte2).extractLsb' 0 18 != 0#18 || !leafAllows pte2 then
          .pageFault
        else
          .ok pte2 (leafPaOfLevel pte2 va 2) 2
      else
        -- Level 1: 2 MB megapage (PPN[0] = bits [8:0] must be 0) or pointer to Level 0
        let l1Base   : BitVec 64 := (ptePpn pte2).zeroExtend 64 <<< 12
        let vpn1     : BitVec 64 := (va.extractLsb' 21 9).zeroExtend 64
        let pteAddr1 : BitVec 64 := l1Base + (vpn1 <<< 3)
        if !canReadPte pteAddr1 then
          .accessFault
        else
          let pte1 := readU64 mem pteAddr1
          if !pteValid pte1 || pteReserved pte1 then
            .pageFault
          else if pteIsLeaf pte1 then
            if (ptePpn pte1).extractLsb' 0 9 != 0#9 || !leafAllows pte1 then
              .pageFault
            else
              .ok pte1 (leafPaOfLevel pte1 va 1) 1
          else
            -- Level 0: 4 KB leaf page (non-leaf at L0 is a page fault)
            let l0Base   : BitVec 64 := (ptePpn pte1).zeroExtend 64 <<< 12
            let vpn0     : BitVec 64 := (va.extractLsb' 12 9).zeroExtend 64
            let pteAddr0 : BitVec 64 := l0Base + (vpn0 <<< 3)
            if !canReadPte pteAddr0 then
              .accessFault
            else
              let pte0 := readU64 mem pteAddr0
              if !pteValid pte0 || pteReserved pte0 || !pteIsLeaf pte0 || !leafAllows pte0 then
                .pageFault
              else
                .ok pte0 (leafPaOfLevel pte0 va 0) 0

/-- Access-independent 3-level Sv39 page-table lookup on `SecureState` (4-entry PMP), instantiating
    the shared walker `sv39WalkCore` with `leafAllows := fun _ => true`. -/
def sv39Lookup (st : SecureState) (va : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  match sv39WalkCore st.mem st.satp va
      (fun a => pmpAllowRange st a 8 PMP_R && inDramRange a 8) (fun _ => true) with
  | .ok pte pa _ => some (pte, pa)
  | _ => none

/-- Full 3-level Sv39 virtual-to-physical translation on `SecureState` instantiating the shared
    walker `sv39WalkCore` with leaf policy `pteAllowsAccess` and final hardware PMP gate. -/
def sv39Walk (st : SecureState) (mstatusSum : Bool) (va : BitVec 64) (acc : MemAccess) :
    Option (BitVec 64) :=
  match sv39WalkCore st.mem st.satp va
      (fun a => pmpAllowRange st a 8 PMP_R && inDramRange a 8)
      (fun pte => pteAllowsAccess st.privMode mstatusSum pte acc) with
  | .ok _ pa _ => if pmpAllow st pa (accessToPmpMask acc) then some pa else none
  | _ => none

/-- Unified RV64 address translation:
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

/-! ### Section 3: Stage-2B 4-Entry PMP Layout (16 KB Read-Only Sv39 Page-Table Arena) -/

/-- Stage-2B 16 KB Sv39 Page-Table Arena (`0x8000_4000..0x8000_7FFF`: L2/L1/L0 + spare frame). -/
def inSv39PtRegion (a : BitVec 64) : Bool :=
  0x80004000#64 <= a && a <= 0x80007FFF#64

/-- Stage-2B 4-Entry PMP Contract (`PMP1..PMP3` are locked, `PMP0` is not: `cfg0` has `L = 0`, so
    M-mode code can still change the entry that covers the ROM and the vault):
    Coalesces the contiguous 4 KB M-mode ROM (`0x8000_0000..0x8000_0FFF`) and 4 KB Secret Vault
    (`0x8000_1000..0x8000_1FFF`) into a single 8 KB M-only NAPOT entry (`PMP0`), preserving exact
    Stage-1 hardware isolation on ROM/Vault/UCode/UData while dedicating `PMP3` to a locked
    Read-Only 16 KB Sv39 Page-Table Arena (`0x8000_4000..0x8000_7FFF`):
    - PMP0 (`0x8000_0000..0x8000_1FFF`,  8 KB): M-mode ROM + Secret Vault (`cfg0 = 0x18`, M-only, not locked)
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

/-- Stage-2B PMP0 (`0x2000_03FF`, 8 KB NAPOT) matches exact union `inMModeRom a || inVault a`. -/
theorem stage2b_napot0_iff (a : BitVec 64) :
    napotMatch STAGE2B_PMPADDR0 a = (inMModeRom a || inVault a) := by
  change (((a ^^^ 0x80000FFC#64) &&& 0xFFFFFFFFFFFFE000#64) == 0#64) = (inMModeRom a || inVault a)
  rw [Bits.masked_xor_iff 13 51 a _ _ rfl rfl]
  unfold inMModeRom inVault
  simp only [BitVec.le_def, BitVec.toNat_ofNat]
  by_cases h : a.toNat / 2 ^ 13 = 0x80000FFC % 2 ^ 64 / 2 ^ 13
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
  exact Bits.masked_page_iff 14 50 0x80004000 0x80007FFF a 0x80005FFC#64 0xFFFFFFFFFFFFC000#64 rfl rfl rfl rfl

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

/-! ### Section 4B: Generic Theorems for the Unified Parameterized Walker (`sv39WalkCore`) -/

/-- Decoupling the leaf policy from the 3-level walk: `sv39WalkCore` with policy `leafAllows`
    returns `.ok pte pa lvl` iff the policy-free walk (`fun _ => true`) returns `.ok pte pa lvl`
    and `leafAllows pte = true`. -/
theorem sv39WalkCore_leafAllows_iff (mem : BitVec 64 → BitVec 8) (satp va : BitVec 64)
    (canReadPte leafAllows : BitVec 64 → Bool) (pte pa : BitVec 64) (lvl : Nat) :
    sv39WalkCore mem satp va canReadPte leafAllows = .ok pte pa lvl ↔
      sv39WalkCore mem satp va canReadPte (fun _ => true) = .ok pte pa lvl ∧ leafAllows pte = true := by
  unfold sv39WalkCore
  by_cases hMode : (satpMode satp != SATP_MODE_SV39) = true
  · simp [hMode]
  simp only [hMode, Bool.false_eq_true, ↓reduceIte]
  by_cases hCan : (!isCanonicalSv39 va) = true
  · simp [hCan]
  simp only [hCan, Bool.false_eq_true, ↓reduceIte]
  generalize ((satpPpn satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) = a2
  cases canReadPte a2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]
  generalize readU64 mem a2 = p2
  cases (!pteValid p2 || pteReserved p2) <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]
  cases pteIsLeaf p2
  case true =>
    cases ((ptePpn p2).extractLsb' 0 18 != 0#18)
    case true =>
      simp only [Bool.true_or, ↓reduceIte, reduceCtorEq, false_and]
    case false =>
      cases hL : leafAllows p2 <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                   reduceCtorEq, Sv39WalkResult.ok.injEq, false_iff, not_and]
      · intro ⟨h1, _, _⟩; subst h1; simp [hL]
      · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, by subst h1; exact hL⟩, fun ⟨h, _⟩ => h⟩
  case false =>
    generalize ((ptePpn p2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) = a1
    cases canReadPte a1 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]
    generalize readU64 mem a1 = p1
    cases (!pteValid p1 || pteReserved p1) <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]
    cases pteIsLeaf p1
    case true =>
      cases ((ptePpn p1).extractLsb' 0 9 != 0#9)
      case true =>
        simp only [Bool.true_or, ↓reduceIte, reduceCtorEq, false_and]
      case false =>
        cases hL : leafAllows p1 <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                     reduceCtorEq, Sv39WalkResult.ok.injEq, false_iff, not_and]
        · intro ⟨h1, _, _⟩; subst h1; simp [hL]
        · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, by subst h1; exact hL⟩, fun ⟨h, _⟩ => h⟩
    case false =>
      generalize ((ptePpn p1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3) = a0
      cases canReadPte a0 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and]
      generalize readU64 mem a0 = p0
      cases (!pteValid p0 || pteReserved p0 || !pteIsLeaf p0)
      case true =>
        simp only [Bool.true_or, ↓reduceIte, reduceCtorEq, false_and]
      case false =>
        cases hL : leafAllows p0 <;>
          simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                     reduceCtorEq, Sv39WalkResult.ok.injEq, false_iff, not_and]
        · intro ⟨h1, _, _⟩; subst h1; simp [hL]
        · exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3⟩, by subst h1; exact hL⟩, fun ⟨h, _⟩ => h⟩

/-- Extensional congruence for `sv39WalkCore`: if two machines have the same `satp`, the same
    `canReadPte` predicate, the same `leafAllows` policy, and identical 64-bit words at every
    address where `canReadPte` holds, their walks return the exact same `Sv39WalkResult`. -/
theorem sv39WalkCore_congr {mem1 mem2 : BitVec 64 → BitVec 8} {satp1 satp2 va : BitVec 64}
    {canRead1 canRead2 leaf1 leaf2 : BitVec 64 → Bool}
    (hSatp : satp1 = satp2)
    (hCan : ∀ a, canRead1 a = canRead2 a)
    (hMem : ∀ a, canRead1 a = true → readU64 mem1 a = readU64 mem2 a)
    (hLeaf : ∀ pte, leaf1 pte = leaf2 pte) :
    sv39WalkCore mem1 satp1 va canRead1 leaf1 = sv39WalkCore mem2 satp2 va canRead2 leaf2 := by
  subst hSatp
  unfold sv39WalkCore
  by_cases hMode : (satpMode satp1 != SATP_MODE_SV39) = true
  · simp [hMode]
  simp only [hMode, Bool.false_eq_true, ↓reduceIte]
  by_cases hCanVa : (!isCanonicalSv39 va) = true
  · simp [hCanVa]
  simp only [hCanVa, Bool.false_eq_true, ↓reduceIte]
  generalize ((satpPpn satp1).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3) = a2
  rw [← hCan a2]
  cases hr2 : canRead1 a2
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMem a2 hr2]
  generalize readU64 mem2 a2 = p2
  cases (!pteValid p2 || pteReserved p2)
  case true => rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pteIsLeaf p2
  case true => simp only [↓reduceIte, hLeaf p2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize ((ptePpn p2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3) = a1
  rw [← hCan a1]
  cases hr1 : canRead1 a1
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMem a1 hr1]
  generalize readU64 mem2 a1 = p1
  cases (!pteValid p1 || pteReserved p1)
  case true => rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pteIsLeaf p1
  case true => simp only [↓reduceIte, hLeaf p1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize ((ptePpn p1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3) = a0
  rw [← hCan a0]
  cases hr0 : canRead1 a0
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMem a0 hr0, hLeaf]

/-- Every successful `sv39WalkCore` requires `satp.MODE = Sv39` and canonical `va`, returns
    `level ∈ {0, 1, 2}`, and produces `pa = leafPaOfLevel pte va level` with `leafAllows pte = true`. -/
theorem sv39WalkCore_ok_spec {mem : BitVec 64 → BitVec 8} {satp va pte pa : BitVec 64}
    {canReadPte leafAllows : BitVec 64 → Bool} {lvl : Nat}
    (h : sv39WalkCore mem satp va canReadPte leafAllows = .ok pte pa lvl) :
    satpMode satp = SATP_MODE_SV39 ∧
    isCanonicalSv39 va = true ∧
    leafAllows pte = true ∧
    (lvl = 0 ∨ lvl = 1 ∨ lvl = 2) ∧
    pa = leafPaOfLevel pte va lvl := by
  unfold sv39WalkCore at h
  split at h; · cases h
  rename_i hMode
  have hSv : satpMode satp = SATP_MODE_SV39 := by
    cases hm : (satpMode satp != SATP_MODE_SV39)
    · exact bne_eq_false_iff_eq.mp hm
    · exact absurd hm hMode
  split at h; · cases h
  rename_i hCan
  have hCanT : isCanonicalSv39 va = true := by
    cases hc : isCanonicalSv39 va
    · simp [hc] at hCan
    · rfl
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    rename_i hLeaf2
    have hL : leafAllows pte = true := by
      injection h with hPte _ _
      rw [← hPte]
      have hOr := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hLeaf2)).2
      cases hB : leafAllows _ <;> simp [hB] at hOr ⊢
    cases h
    exact ⟨hSv, hCanT, hL, .inr (.inr rfl), rfl⟩
  · split at h; · cases h
    split at h; · cases h
    split at h
    · split at h; · cases h
      rename_i hLeaf1
      have hL : leafAllows pte = true := by
        injection h with hPte _ _
        rw [← hPte]
        have hOr := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hLeaf1)).2
        cases hB : leafAllows _ <;> simp [hB] at hOr ⊢
      cases h
      exact ⟨hSv, hCanT, hL, .inr (.inl rfl), rfl⟩
    · split at h; · cases h
      split at h; · cases h
      rename_i hLeaf0
      have hL : leafAllows pte = true := by
        injection h with hPte _ _
        rw [← hPte]
        have hOr := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hLeaf0)).2
        cases hB : leafAllows _ <;> simp [hB] at hOr ⊢
      cases h
      exact ⟨hSv, hCanT, hL, .inl rfl, rfl⟩

/-- Pure kernel-checked bit-vector identity: clearing low `k` bits equals `(x.toNat / 2^k) * 2^k`. -/
private theorem bv64_and_not_mask_toNat_mmu (x : BitVec 64) (k : Nat) (_hk : k ≤ 64) :
    (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat = (x.toNat / 2 ^ k) * 2 ^ k := by
  have hEq : (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))) = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
               BitVec.getLsbD_ushiftRight, hi]
    by_cases hlt : i < k
    · have hbit : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hlt
      have hge : ¬ (k ≤ i) := by omega
      simp [hbit, hge]
    · have hge : k ≤ i := by omega
      have hbit : (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        exact Nat.testBit_lt_two_pow (by omega)
      simp [hbit, hge]
  rw [hEq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
             Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmul : x.toNat / 2 ^ k * 2 ^ k ≤ x.toNat := Nat.div_mul_le_self x.toNat (2 ^ k)
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem bv64_page_offset_or_mmu (p v : BitVec 64) (n : Nat) (hn : n ≤ 64) :
    ((p &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1))) ||| (v &&& BitVec.ofNat 64 (2 ^ n - 1))).toNat =
      2 ^ n * (p.toNat / 2 ^ n) + v.toNat % 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hle : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hn
  rw [BitVec.toNat_or, bv64_and_not_mask_toNat_mmu p n hn, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mul_comm (p.toNat / 2 ^ n), Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ hpos)]

/-- Within one 4 KiB page (`va % 4096 + k < 4096`), `leafPaOfLevel` shifts by `k` bytes. -/
theorem leafPaOfLevel_add (pte va : BitVec 64) (lvl k : Nat) (hk : va.toNat % 4096 + k < 4096) :
    leafPaOfLevel pte (va + BitVec.ofNat 64 k) lvl = leafPaOfLevel pte va lvl + BitVec.ofNat 64 k := by
  have hLt := va.isLt
  have hNat : (va + BitVec.ofNat 64 k).toNat = va.toNat + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hOff : ∀ p : BitVec 64, ∀ n, n = 12 ∨ n = 21 ∨ n = 30 →
      ((p &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1))) |||
        ((va + BitVec.ofNat 64 k) &&& BitVec.ofNat 64 (2 ^ n - 1))) =
      ((p &&& ~~~(BitVec.ofNat 64 (2 ^ n - 1))) ||| (va &&& BitVec.ofNat 64 (2 ^ n - 1))) +
        BitVec.ofNat 64 k := by
    intro p n hn
    have hp := p.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_page_offset_or_mmu p _ n (by omega), bv64_page_offset_or_mmu p va n (by omega),
        hNat, BitVec.toNat_ofNat]
    rcases hn with rfl | rfl | rfl <;> omega
  match lvl with
  | 0 => exact hOff _ 12 (.inl rfl)
  | 1 => exact hOff _ 21 (.inr (.inl rfl))
  | _ + 2 => exact hOff _ 30 (.inr (.inr rfl))

/-- Within one 4 KiB page (`va % 4096 + k < 4096`), `sv39WalkCore` maps `va + k` to the exact same
    leaf PTE and level at `pa + k`. -/
theorem sv39WalkCore_add (mem : BitVec 64 → BitVec 8) (satp va pte pa : BitVec 64)
    (canReadPte leafAllows : BitVec 64 → Bool) (lvl k : Nat)
    (hk : va.toNat % 4096 + k < 4096)
    (hOk : sv39WalkCore mem satp va canReadPte leafAllows = .ok pte pa lvl) :
    sv39WalkCore mem satp (va + BitVec.ofNat 64 k) canReadPte leafAllows =
      .ok pte (pa + BitVec.ofNat 64 k) lvl := by
  have hLt := va.isLt
  have hNat : (va + BitVec.ofNat 64 k).toNat = va.toNat + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hHigh : ∀ s w, 12 ≤ s →
      (va + BitVec.ofNat 64 k).extractLsb' s w = va.extractLsb' s w := by
    intro s w hs
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, hNat, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, show 2 ^ s = 2 ^ 12 * 2 ^ (s - 12) by
          rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (va.toNat + k) / 2 ^ 12 = va.toNat / 2 ^ 12 by omega]
  have hBit : (va + BitVec.ofNat 64 k).getLsbD 38 = va.getLsbD 38 := by
    have h := congrArg (fun x : BitVec 1 => x.getLsbD 0) (hHigh 38 1 (by omega))
    simpa only [BitVec.getLsbD_extractLsb', Nat.zero_lt_one, decide_true, Bool.true_and,
                Nat.add_zero] using h
  have hCan : isCanonicalSv39 (va + BitVec.ofNat 64 k) = isCanonicalSv39 va := by
    unfold isCanonicalSv39; rw [hBit, hHigh 39 25 (by omega)]
  unfold sv39WalkCore at hOk ⊢
  rw [hCan]
  simp only [hHigh 30 9 (by omega), hHigh 21 9 (by omega), hHigh 12 9 (by omega),
             leafPaOfLevel_add _ va _ k hk]
  revert hOk
  have hIte : ∀ (c : Prop) [Decidable c] (x y x' y' : Sv39WalkResult),
      (x = .ok pte pa lvl → x' = .ok pte (pa + BitVec.ofNat 64 k) lvl) →
      (y = .ok pte pa lvl → y' = .ok pte (pa + BitVec.ofNat 64 k) lvl) →
      (if c then x else y) = .ok pte pa lvl →
      (if c then x' else y') = .ok pte (pa + BitVec.ofNat 64 k) lvl := by
    intro c _ x y x' y' h1 h2 h
    by_cases hc : c <;> simp only [hc, ↓reduceIte] at h ⊢
    · exact h1 h
    · exact h2 h
  repeat' apply hIte
  all_goals (intro h; cases h <;> rfl)

/-- A successful `sv39WalkCore` has encountered no PTE with reserved bits at any walked level. -/
theorem sv39WalkCore_ok_not_reserved (mem : BitVec 64 → BitVec 8) (satp va pte pa : BitVec 64)
    (canReadPte leafAllows : BitVec 64 → Bool) (lvl : Nat)
    (h : sv39WalkCore mem satp va canReadPte leafAllows = .ok pte pa lvl) :
    let pte2 := readU64 mem (((satpPpn satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3))
    let pte1 := readU64 mem (((ptePpn pte2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3))
    let pte0 := readU64 mem (((ptePpn pte1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3))
    pteReserved pte2 = false ∧
    (pteIsLeaf pte2 = false → pteReserved pte1 = false ∧ (pteIsLeaf pte1 = false → pteReserved pte0 = false)) := by
  unfold sv39WalkCore at h
  split at h; · cases h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  split at h; · cases h
  rename_i h2
  have hr2 : pteReserved (readU64 mem (((satpPpn satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3))) = false :=
    (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h2)).2
  refine ⟨hr2, fun hl2 => ?_⟩
  simp only [hl2, Bool.false_eq_true, ↓reduceIte] at h
  split at h; · cases h
  split at h; · cases h
  rename_i h1
  have hr1 : pteReserved (readU64 mem (((ptePpn (readU64 mem (((satpPpn satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)))).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3))) = false :=
    (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h1)).2
  refine ⟨hr1, fun hl1 => ?_⟩
  simp only [hl1, Bool.false_eq_true, ↓reduceIte] at h
  split at h; · cases h
  split at h; · cases h
  rename_i h0
  exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h0)).1).1).2

/-! ### Section 5: Core Universal Sv39 Security & Permission Theorems -/

/-- Non-canonical virtual address rejection: any VA violating Sv39 sign-extension (`bits [63:39] = bit 38`)
    unconditionally faults under `sv39Walk`. -/
theorem sv39_noncanonical_va_faults (st : SecureState) (sum : Bool) (va : BitVec 64) (acc : MemAccess)
    (hNonCan : isCanonicalSv39 va = false) :
    sv39Walk st sum va acc = none := by
  unfold sv39Walk sv39WalkCore
  by_cases hMode : (satpMode st.satp != SATP_MODE_SV39) = true <;> simp [hMode, hNonCan]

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
  cases hW : sv39WalkCore st.mem st.satp va
      (fun a => pmpAllowRange st a 8 PMP_R && inDramRange a 8)
      (fun pte => pteAllowsAccess st.privMode sum pte acc) with
  | pageFault => rw [hW] at h; cases h
  | accessFault => rw [hW] at h; cases h
  | ok pte pa' lvl =>
    rw [hW] at h
    dsimp only at h
    split at h
    · rename_i hPmp
      cases h
      have hDec := (sv39WalkCore_leafAllows_iff st.mem st.satp va
        (fun a => pmpAllowRange st a 8 PMP_R && inDramRange a 8)
        (fun pte => pteAllowsAccess st.privMode sum pte acc) pte pa lvl).mp hW
      exact ⟨pte, by unfold sv39Lookup; rw [hDec.1], hDec.2, hPmp⟩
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

/-- Every leaf PTE returned by `sv39WalkCore` was fetched from an 8-byte-aligned address
    authorized by `canReadPte`. -/
theorem sv39WalkCore_leaf_from_aligned_pte (mem : BitVec 64 → BitVec 8) (satp va pte pa : BitVec 64)
    (canReadPte leafAllows : BitVec 64 → Bool) (lvl : Nat)
    (h : sv39WalkCore mem satp va canReadPte leafAllows = .ok pte pa lvl) :
    ∃ pteAddr, canReadPte pteAddr = true ∧
               (pteAddr &&& 7#64) = 0#64 ∧
               pte = readU64 mem pteAddr := by
  have hNotFalse : ∀ {b : Bool}, ¬(!b = true) → b = true := fun {b} h => by cases b <;> simp at h ⊢
  unfold sv39WalkCore at h
  split at h; · cases h
  split at h; · cases h
  dsimp only at h
  split at h; · cases h
  rename_i hGate2
  split at h; · cases h
  split at h
  · split at h; · cases h
    cases h
    exact ⟨_, hNotFalse hGate2, pteAddr_aligned8 (satpPpn satp) (va.extractLsb' 30 9), rfl⟩
  · split at h; · cases h
    rename_i hGate1
    split at h; · cases h
    split at h
    · split at h; · cases h
      cases h
      exact ⟨_, hNotFalse hGate1, pteAddr_aligned8 _ (va.extractLsb' 21 9), rfl⟩
    · split at h; · cases h
      rename_i hGate0
      split at h; · cases h
      cases h
      exact ⟨_, hNotFalse hGate0, pteAddr_aligned8 _ (va.extractLsb' 12 9), rfl⟩

/-- Every leaf PTE returned by `sv39Lookup st va` was fetched from an 8-byte-aligned DRAM address
    authorized for PMP read. -/
theorem sv39Lookup_leaf_from_aligned_dram (st : SecureState) (va pte pa : BitVec 64)
    (h : sv39Lookup st va = some (pte, pa)) :
    ∃ pteAddr, inDramRange pteAddr 8 = true ∧
               (pteAddr &&& 7#64) = 0#64 ∧
               pmpAllowRange st pteAddr 8 PMP_R = true ∧
               pte = readU64 st.mem pteAddr := by
  unfold sv39Lookup at h
  cases hW : sv39WalkCore st.mem st.satp va
      (fun a => pmpAllowRange st a 8 PMP_R && inDramRange a 8) (fun _ => true) with
  | pageFault => rw [hW] at h; cases h
  | accessFault => rw [hW] at h; cases h
  | ok pte' pa' lvl =>
    rw [hW] at h; cases h
    rcases sv39WalkCore_leaf_from_aligned_pte st.mem st.satp va pte pa _ _ lvl hW with
      ⟨addr, hRead, hAlign, hPte⟩
    have hBoth := (Bool.and_eq_true _ _).mp hRead
    exact ⟨addr, hBoth.2, hAlign, hBoth.1, hPte⟩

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
  cases hC : sv39WalkCore st.mem st.satp va
      (fun a => pmpAllowRange st a 8 PMP_R && inDramRange a 8)
      (fun pte => pteAllowsAccess st.privMode sum pte .exec) with
  | pageFault => rfl
  | accessFault => rfl
  | ok pte2 pa2 lvl2 =>
    have hDec := (sv39WalkCore_leafAllows_iff _ _ _ _ _ _ _ _).mp hC
    unfold sv39Lookup at hLookup
    rw [hDec.1] at hLookup
    cases hLookup
    rw [hDenyX] at hDec; cases hDec.2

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

/-- Stage-2B Defense-in-Depth Headline Theorem: under `stage2bPmpActive st`
    (with locked Read-Only 16 KB Sv39 Page-Table Arena at `0x8000_4000..0x8000_7FFF`),
    no non-M-mode translation can ever reach the Secret Vault or M-mode ROM. -/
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

/-- No physical 4 KB frame can be written through both Sv39 address spaces `stA` and `stB`. -/
def disjointWritablePpns (stA stB : SecureState) (sumA sumB : Bool) : Prop :=
  ∀ ppn, ¬ (writableLeafPpn stA sumA ppn ∧ writableLeafPpn stB sumB ppn)

/-- Theorem 6 (`sv39_disjoint_pt_isolation`): If two states `stA`, `stB` have disjoint sets of
    writable physical 4 KB frames under `sv39Walk`, then NO physical address `pa` can be translated for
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

/-- Concrete U-mode `SecureState` with the Stage-2B 4-entry PMP and 3-level Sv39 page tables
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
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end PhysProofISA.Sv39Mmu
