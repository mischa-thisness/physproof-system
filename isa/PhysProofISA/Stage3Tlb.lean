import PhysProofISA.ExecView

/-!
# PhysProofISA.Stage3Tlb — Model of an Sv39 TLB in the Executing Stage-3 Machine

Layers a model of one possible Sv39 Translation Lookaside Buffer (`tlb : List HwTlbEntry`, an
unlimited list of valid last-level entries; the RISC-V specification also allows other
implementations) over the Stage-3 RV64IM executing machine (`Stage3Isa`) using the single shared
Sv39 page-table walker `Sv39Mmu.sv39WalkCore`, while leaving `Stage3State` / `stepStage3` untouched
for `Core64` / `SocCore` / Sail lockstep compatibility:

1. **Sv39 TLB Model & Superpage Matching (`HwTlbEntry`, `TlbConfig`):**
   - Caches valid leaf translations `(asid, vpn, level, pte)` populated on TLB misses by
     `sv39WalkStage3` (`sv39WalkCore`), supporting 4 KiB (`level = 0`), 2 MiB (`level = 1`),
     and 1 GiB (`level = 2`) pages via shared `leafPaOfLevel`.
   - `TlbConfig.asidTagged`: distinguishes a spec-compliant 16-bit ASID-tagged TLB
     (`asidTagged = true`, `ASIDLEN = 16`, Priv Spec v1.12 §4.1.11) from an untagged TLB
     (`asidTagged = false`, matching VPN across address-space switches until `sfence.vma`).
   - Models the four cases of `sfence.vma rs1, rs2` invalidation in RISC-V Priv Spec v1.12 §4.2.1:
     global flush (`x0, x0`), ASID-scoped flush (`x0, rs2`, preserving `G = 1` entries),
     VA-scoped flush (`rs1, x0`), and `(VA, ASID)`-scoped flush (`rs1, rs2`). For an invalid
     (non-canonical) address in `rs1`, the specification says no effect whereas this model still
     removes entries with matching VPN bits (removing more entries is allowed by the specification).
   - PMP is checked on the translated physical address on EVERY TLB hit (`pmpGate`), so even a
     stale/poisoned TLB can NEVER bypass hardware PMP protection of M-mode ROM or Secret Vault
     (`translateStage3Tlb_denies_rom_and_vault`).
2. **Universal TLB Coherence & Single-Step Refinement to `stepStage3`:**
   - `tlbCoherent3_nil` & `tlbCoherent3_after_sfence_all`: empty or globally flushed TLBs are
     unconditionally coherent for any post-update machine state.
   - `sfenceVmaTlb_asid_mem` & `tlbCoherent3_after_sfence_asid`: ASID-scoped `sfence.vma x0, rs2`
     evicts all non-global entries for the target ASID while retaining surviving entries for other
     ASIDs or global (`G = 1`) mappings.
   - `translateStage3Tlb_eq_translateStage3_of_coherent`: under `tlbCoherent3`, TLB translation
     returns the exact same `TransResult` as `translateStage3` AND preserves `tlbCoherent3` on
     TLB fills across all 3 page sizes (4 KiB / 2 MiB / 1 GiB).
   - `stepStage3Tlb_refines_stepStage3_of_coherent`: for a single step starting from a coherent
     TLB (`tlbCoherent3`), `stepStage3Tlb` produces the exact same architectural state (modulo
     `mmuWalks`, since TLB hits avoid page-table walks) as `stepStage3`. Preserving `tlbCoherent3`
     across a whole multi-step run (since a store to a page table can break coherence until
     `sfence.vma`) is not proved here.
3. **Same-ASID Concrete Witness (`ASIDLEN = 16`, empty initial TLB):**
   - `same_asid_unmap_tlb_witness`: starting from an empty TLB with `asidTagged = true`, after
     U-mode reads `VA 0x3000` and M-mode unmaps it in memory for the same ASID (`ASID = 1`),
     returning without `sfence.vma` still reads `0x5EEDCAFE` from the stale TLB (`mcause = 3`),
     whereas global `sfence.vma x0, x0` or VA-scoped `sfence.vma a1, x0` forces a walk and raises
     `CAUSE_LOAD_PAGE_FAULT` (`mcause = 13`, `mtval = 0x3000`, `a2 = 0`).
-/

namespace PhysProofISA.Stage3Tlb

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa

/-! ### Section 1: Hardware TLB Entries, Matching, and `sfence.vma` Semantics -/

/-- Hardware Sv39 TLB entry populated by a successful `sv39WalkCore` walk.
    - `asid`: 16-bit `satp.ASID` active when the entry was cached.
    - `vpn`: 27-bit `VA[38:12]` (matched at granularity `level`: all 27 bits for 4 KiB, top 18
      bits for 2 MiB megapages, top 9 bits for 1 GiB gigapages).
    - `level`: leaf page size (`0` = 4 KiB, `1` = 2 MiB, `2` = 1 GiB).
    - `pte`: full 64-bit leaf PTE (`PPN` + `V/R/W/X/U/G/A/D`). -/
structure HwTlbEntry where
  asid  : BitVec 16
  vpn   : BitVec 27
  level : Nat
  pte   : BitVec 64
  deriving DecidableEq, Repr

/-- TLB matching policy:
    - `asidTagged = true`: spec-compliant 16-bit ASID-tagged TLB (`ASIDLEN = 16`). Non-global
      (`G = 0`) entries match only when `e.asid = satp.ASID`.
    - `asidTagged = false`: untagged TLB matching VPN regardless of `satp.ASID` (requiring
      `sfence.vma` on address-space switches). -/
structure TlbConfig where
  asidTagged : Bool := true
  deriving DecidableEq, Repr

/-- VPN match at the page granularity `level` (`0` = 4 KiB, `1` = 2 MiB, `2` = 1 GiB). -/
def vpnMatchesLevel (entryVpn queryVpn : BitVec 27) : Nat → Bool
  | 0 => entryVpn == queryVpn
  | 1 => entryVpn.extractLsb' 9 18 == queryVpn.extractLsb' 9 18
  | _ => entryVpn.extractLsb' 18 9 == queryVpn.extractLsb' 18 9

/-- Whether TLB entry `e` matches an Sv39 lookup for `(asid, va)` under `cfg`. -/
def hwTlbMatches (cfg : TlbConfig) (asid : BitVec 16) (va : BitVec 64) (e : HwTlbEntry) : Bool :=
  (pteG e.pte || !cfg.asidTagged || e.asid == asid) && vpnMatchesLevel e.vpn (vaVpn va) e.level

/-- The four cases of `sfence.vma rs1, rs2` invalidation in RISC-V Priv Spec v1.12 §4.2.1:
    - `rs1 = x0, rs2 = x0`: evict all entries (global and non-global).
    - `rs1 = x0, rs2 ≠ x0`: evict all non-global entries matching `asid = regs[rs2][15:0]`
      (or all non-global entries if `!cfg.asidTagged`).
    - `rs1 ≠ x0, rs2 = x0`: evict all entries (including global) matching `va = regs[rs1]`.
    - `rs1 ≠ x0, rs2 ≠ x0`: evict all non-global entries matching `(va, asid)`.
    Note: for an invalid (non-canonical) address in `rs1`, the specification says no effect whereas
    this model removes matching entries (removing more entries is allowed by the specification). -/
def sfenceVmaTlb (cfg : TlbConfig) (st : Stage3State) (rs1 rs2 : BitVec 5)
    (tlb : List HwTlbEntry) : List HwTlbEntry :=
  if rs1 == 0#5 && rs2 == 0#5 then
    []
  else if rs1 == 0#5 then
    let asid : BitVec 16 := (readReg3 st rs2).extractLsb' 0 16
    tlb.filter fun e => pteG e.pte || (cfg.asidTagged && e.asid != asid)
  else if rs2 == 0#5 then
    let va : BitVec 64 := readReg3 st rs1
    tlb.filter fun e => !vpnMatchesLevel e.vpn (vaVpn va) e.level
  else
    let va : BitVec 64 := readReg3 st rs1
    let asid : BitVec 16 := (readReg3 st rs2).extractLsb' 0 16
    tlb.filter fun e =>
      pteG e.pte || (cfg.asidTagged && e.asid != asid) || !vpnMatchesLevel e.vpn (vaVpn va) e.level

/-! ### Section 2: TLB-Equipped Stage-3 Executing Machine (`Stage3TlbState`, `stepStage3Tlb`) -/

/-- Stage-3 machine state extended with an explicit hardware Sv39 TLB and hit counter. -/
structure Stage3TlbState where
  base    : Stage3State := {}
  tlb     : List HwTlbEntry := []
  tlbHits : Nat := 0

/-- Construct a TLB-equipped Stage-3 state from a `Stage3State` and initial TLB contents. -/
def mkStage3TlbState (st : Stage3State) (initTlb : List HwTlbEntry := []) : Stage3TlbState :=
  { base := st, tlb := initTlb, tlbHits := 0 }

/-- Translate `(va, width, acc)` through the hardware TLB, falling back to the single shared walker
    `sv39WalkStage3` (`Sv39Mmu.sv39WalkCore`) on a TLB miss and caching valid leaf translations.
    - On a TLB hit: checks `pteAllowsHw` and physical `pmpGate`, increments `tlbHits` (no PTW walk).
    - On a TLB miss: increments `base.mmuWalks`, runs `sv39WalkStage3`, caches `.ok pte pa level`
      in `tlb`, and applies `pmpGate`. -/
def translateStage3Tlb (cfg : TlbConfig) (m : Stage3TlbState) (va : BitVec 64)
    (width : Nat) (acc : MemAccess) : TransResult × Stage3TlbState :=
  if m.base.privMode == PRIV_M || satpMode m.base.satp == SATP_MODE_BARE then
    (pmpGate m.base va va width acc, m)
  else if satpMode m.base.satp != SATP_MODE_SV39 then
    (.accessFault, m)
  else if !isCanonicalSv39 va then
    (.pageFault, m)
  else
    match m.tlb.find? (hwTlbMatches cfg (satpAsid m.base.satp) va) with
    | some e =>
      let m' : Stage3TlbState := { m with tlbHits := m.tlbHits + 1 }
      if !pteAllowsHw m.base.privMode m.base.mstatus e.pte acc then
        (.pageFault, m')
      else
        (pmpGate m.base va (leafPaOfLevel e.pte va e.level) width acc, m')
    | none =>
      let stWalk : Stage3State := { m.base with mmuWalks := m.base.mmuWalks + 1 }
      match sv39WalkStage3 m.base va acc with
      | .ok pte pa level =>
        let entry : HwTlbEntry :=
          { asid := satpAsid m.base.satp, vpn := vaVpn va, level := level, pte := pte }
        (pmpGate m.base va pa width acc, { m with base := stWalk, tlb := entry :: m.tlb })
      | .pageFault =>
        (.pageFault, { m with base := stWalk })
      | .accessFault =>
        (.accessFault, { m with base := stWalk })

/-- Data-access translation under `m.base.dataView` (respecting `mstatus.MPRV`), restoring
    architectural `privMode` on the returned state. -/
def translateDataTlb (cfg : TlbConfig) (m : Stage3TlbState) (va : BitVec 64)
    (width : Nat) (acc : MemAccess) : TransResult × Stage3TlbState :=
  let dv : Stage3TlbState := { m with base := m.base.dataView }
  let (res, dv') := translateStage3Tlb cfg dv va width acc
  (res, { dv' with base := { dv'.base with privMode := m.base.privMode } })

/-- Faulting `mtval` for a misaligned data access fault under the TLB-equipped machine. -/
def accessFaultAddr3Tlb (cfg : TlbConfig) (m : Stage3TlbState) (va : BitVec 64)
    (width : Nat) (acc : MemAccess) : BitVec 64 :=
  if va &&& BitVec.ofNat 64 (width - 1) == 0#64 then va
  else
    let dv : Stage3TlbState := { m with base := m.base.dataView }
    match (translateStage3Tlb cfg dv va 1 acc).1 with
    | .ok pa => accessFaultAddr (pmpAllow8 m.base m.base.dataView.privMode · (accessToPmpMask acc)) va pa width
    | _ => va

/-- TLB-equipped load execution mirroring `Stage3Isa.doLoad3`. -/
def doLoad3Tlb (cfg : TlbConfig) (m1 : Stage3TlbState) (nextPc : BitVec 64) (rd : BitVec 5)
    (va : BitVec 64) (width : Nat) (signed : Bool) : Stage3TlbState :=
  let (res, m2) := translateDataTlb cfg m1 va width .read
  let stw := m2.base
  match res with
  | .pageFault   => { m2 with base := trap3 stw CAUSE_LOAD_PAGE_FAULT va }
  | .accessFault => { m2 with base := trap3 stw CAUSE_LOAD_FAULT (accessFaultAddr3Tlb cfg m1 va width .read) }
  | .misaligned  => { m2 with base := trap3 stw CAUSE_LOAD_MISALIGNED va }
  | .ok pa =>
    match width with
    | 1 =>
      match loadBytePhys3 stw pa with
      | some b =>
        let v := if signed then b.signExtend 64 else b.zeroExtend 64
        { m2 with base := { writeReg3 stw rd v with pc := nextPc } }
      | none => { m2 with base := trap3 stw CAUSE_LOAD_FAULT va }
    | 2 =>
      if inDramRange pa 2 then
        let u := readU16 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { m2 with base := { writeReg3 stw rd v with pc := nextPc } }
      else { m2 with base := trap3 stw CAUSE_LOAD_FAULT va }
    | 4 =>
      if inDramRange pa 4 then
        let u := readU32 stw.mem pa
        let v := if signed then u.signExtend 64 else u.zeroExtend 64
        { m2 with base := { writeReg3 stw rd v with pc := nextPc } }
      else { m2 with base := trap3 stw CAUSE_LOAD_FAULT va }
    | 8 =>
      if inDramRange pa 8 then
        { m2 with base := { writeReg3 stw rd (readU64 stw.mem pa) with pc := nextPc } }
      else { m2 with base := trap3 stw CAUSE_LOAD_FAULT va }
    | _ => { m2 with base := trap3 stw CAUSE_LOAD_FAULT va }

/-- TLB-equipped store execution mirroring `Stage3Isa.doStore3`. -/
def doStore3Tlb (cfg : TlbConfig) (m1 : Stage3TlbState) (nextPc : BitVec 64)
    (va : BitVec 64) (val : BitVec 64) (width : Nat) : Stage3TlbState :=
  let (res, m2) := translateDataTlb cfg m1 va width .write
  let stw := m2.base
  match res with
  | .pageFault   => { m2 with base := trap3 stw CAUSE_STORE_PAGE_FAULT va }
  | .accessFault => { m2 with base := trap3 stw CAUSE_STORE_FAULT (accessFaultAddr3Tlb cfg m1 va width .write) }
  | .misaligned  => { m2 with base := trap3 stw CAUSE_STORE_MISALIGNED va }
  | .ok pa =>
    match width with
    | 1 =>
      match storeBytePhys3 stw pa (val.extractLsb' 0 8) with
      | some st2 => { m2 with base := { st2 with pc := nextPc } }
      | none     => { m2 with base := trap3 stw CAUSE_STORE_FAULT va }
    | 2 =>
      if inDramRange pa 2 then
        { m2 with base := { stw with mem := writeU16 stw.mem pa (val.extractLsb' 0 16), pc := nextPc } }
      else { m2 with base := trap3 stw CAUSE_STORE_FAULT va }
    | 4 =>
      if inDramRange pa 4 then
        { m2 with base := { stw with mem := writeU32 stw.mem pa (val.extractLsb' 0 32), pc := nextPc } }
      else { m2 with base := trap3 stw CAUSE_STORE_FAULT va }
    | 8 =>
      if inDramRange pa 8 then
        { m2 with base := { stw with mem := writeU64 stw.mem pa val, pc := nextPc } }
      else { m2 with base := trap3 stw CAUSE_STORE_FAULT va }
    | _ => { m2 with base := trap3 stw CAUSE_STORE_FAULT va }

/-- Execute one cycle of the TLB-equipped Stage-3 RV64IM machine.
    - Fetch uses `translateStage3Tlb` (populating `tlb` on miss, hitting on match).
    - `sfence.vma rs1, rs2` invalidates `tlb` via `sfenceVmaTlb`.
    - Loads and stores use `doLoad3Tlb` / `doStore3Tlb` (with `translateDataTlb`).
    - All other instructions execute identically via `Stage3Isa.s3ExecBody`. -/
def stepStage3Tlb (cfg : TlbConfig) (m : Stage3TlbState) : Stage3TlbState :=
  if m.base.stopped then m
  else
    let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
    let (fRes, mFetch) := translateStage3Tlb cfg m0 m.base.pc 4 .exec
    let stf := mFetch.base
    match fRes with
    | .pageFault   => { mFetch with base := trap3 stf CAUSE_FETCH_PAGE_FAULT m.base.pc }
    | .accessFault => { mFetch with base := trap3 stf CAUSE_FETCH_FAULT m.base.pc }
    | .misaligned  => { mFetch with base := trap3 stf CAUSE_FETCH_MISALIGNED m.base.pc }
    | .ok pcPa =>
      if !inDramRange pcPa 4 then
        { mFetch with base := trap3 stf CAUSE_FETCH_FAULT m.base.pc }
      else
        let word := readU32 stf.mem pcPa
        let nextPc := m.base.pc + 4#64
        let ins := decodeStage3 word
        match ins with
        | .sfenceVma rs1 rs2 =>
          if sfenceIllegal stf.privMode stf.mstatus then
            { mFetch with base := trap3 stf CAUSE_ILLEGAL_INSN (word.zeroExtend 64) }
          else
            { mFetch with base := { stf with pc := nextPc }, tlb := sfenceVmaTlb cfg stf rs1 rs2 mFetch.tlb }
        | .base (.lb  rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 true
        | .base (.lbu rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 1 false
        | .base (.lh  rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 true
        | .base (.lhu rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 2 false
        | .base (.lw  rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 true
        | .base (.lwu rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 4 false
        | .base (.ld  rd rs1 imm12) => doLoad3Tlb cfg mFetch nextPc rd (readReg3 stf rs1 + imm12.signExtend 64) 8 false
        | .base (.sb rs1 rs2 imm12) => doStore3Tlb cfg mFetch nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 1
        | .base (.sh rs1 rs2 imm12) => doStore3Tlb cfg mFetch nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 2
        | .base (.sw rs1 rs2 imm12) => doStore3Tlb cfg mFetch nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 4
        | .base (.sd rs1 rs2 imm12) => doStore3Tlb cfg mFetch nextPc (readReg3 stf rs1 + imm12.signExtend 64) (readReg3 stf rs2) 8
        | _ => { mFetch with base := s3ExecBody m.base stf word ins }

/-- Run `n` steps of the TLB-equipped Stage-3 executing machine. -/
def runStage3Tlb (cfg : TlbConfig) : Nat → Stage3TlbState → Stage3TlbState
  | 0, m => m
  | n + 1, m => runStage3Tlb cfg n (stepStage3Tlb cfg m)

/-! ### Section 3: Universal TLB Coherence, Defense-in-Depth & Refinement to `stepStage3` -/

/-- Coherence invariant for the hardware TLB: whenever Sv39 translation is active, every TLB entry
    matching `(satp.ASID, va)` for a canonical `va` agrees with the policy-free architectural walk
    (`sv39WalkCore ... (fun _ => true)`) on `(pte, leafPaOfLevel pte va level, level)`. -/
def tlbCoherent3 (cfg : TlbConfig) (st : Stage3State) (tlb : List HwTlbEntry) : Prop :=
  satpMode st.satp = SATP_MODE_SV39 →
  ∀ e ∈ tlb, ∀ va, isCanonicalSv39 va = true →
    hwTlbMatches cfg (satpAsid st.satp) va e = true →
    sv39WalkCore st.mem st.satp va
      (fun a => pmpAllow8Range st PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
      .ok e.pte (leafPaOfLevel e.pte va e.level) e.level

/-- An empty TLB is unconditionally coherent for every machine state and configuration. -/
theorem tlbCoherent3_nil (cfg : TlbConfig) (st : Stage3State) : tlbCoherent3 cfg st [] := by
  intro _ e he; cases he

/-- Global `sfence.vma x0, x0` empties the TLB and unconditionally establishes `tlbCoherent3`
    for any post-update machine state `st'`. -/
theorem tlbCoherent3_after_sfence_all (cfg : TlbConfig) (st st' : Stage3State)
    (tlb : List HwTlbEntry) :
    sfenceVmaTlb cfg st 0#5 0#5 tlb = [] ∧ tlbCoherent3 cfg st' (sfenceVmaTlb cfg st 0#5 0#5 tlb) := by
  have hEmpty : sfenceVmaTlb cfg st 0#5 0#5 tlb = [] := rfl
  exact ⟨hEmpty, by rw [hEmpty]; exact tlbCoherent3_nil cfg st'⟩

/-- ASID-scoped `sfence.vma x0, rs2` (`rs2 ≠ x0`) on an ASID-tagged TLB evicts every non-global
    entry with matching `asid` and preserves all global entries and entries of other ASIDs. -/
theorem sfenceVmaTlb_asid_mem (st : Stage3State) (rs2 : BitVec 5) (hRs2 : rs2 ≠ 0#5)
    (tlb : List HwTlbEntry) (e : HwTlbEntry) :
    e ∈ sfenceVmaTlb { asidTagged := true } st 0#5 rs2 tlb ↔
      e ∈ tlb ∧ (pteG e.pte = true ∨ e.asid ≠ (readReg3 st rs2).extractLsb' 0 16) := by
  unfold sfenceVmaTlb
  have h1 : (rs2 == 0#5) = false := beq_false_of_ne hRs2
  simp only [beq_self_eq_true, h1, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
             List.mem_filter, Bool.true_and, Bool.or_eq_true, bne_iff_ne]

/-- Active-ASID `sfence.vma x0, rs2` on an ASID-tagged TLB with no global entries unconditionally
    establishes `tlbCoherent3` for the target ASID while preserving all other ASIDs' entries. -/
theorem tlbCoherent3_after_sfence_asid (st st' : Stage3State) (rs2 : BitVec 5) (hRs2 : rs2 ≠ 0#5)
    (tlb : List HwTlbEntry)
    (hAsid : (readReg3 st rs2).extractLsb' 0 16 = satpAsid st'.satp)
    (hNoGlobal : ∀ e ∈ tlb, pteG e.pte = false) :
    tlbCoherent3 { asidTagged := true } st' (sfenceVmaTlb { asidTagged := true } st 0#5 rs2 tlb) := by
  intro _ e he va _ hMatch
  have hMem := (sfenceVmaTlb_asid_mem st rs2 hRs2 tlb e).mp he
  have hNg : pteG e.pte = false := hNoGlobal e hMem.1
  have hNe : e.asid ≠ satpAsid st'.satp := by
    rw [← hAsid]
    rcases hMem.2 with hG | hNe
    · rw [hNg] at hG; cases hG
    · exact hNe
  unfold hwTlbMatches at hMatch
  simp only [hNg, Bool.not_true, Bool.or_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hMatch
  exact absurd hMatch.1 hNe

/-- **PMP Defense-in-Depth Under an Arbitrary Poisoned/Stale TLB:**
    Under `stage3PmpActive m.base` and `m.base.privMode ≠ PRIV_M`, EVEN WITH AN ARBITRARY
    ADVERSARIAL OR STALE TLB `m.tlb`, `translateStage3Tlb` NEVER returns `.ok pa` for any
    physical address inside M-mode ROM or Secret Vault! -/
theorem translateStage3Tlb_denies_rom_and_vault (cfg : TlbConfig) (m : Stage3TlbState)
    (hPmp : stage3PmpActive m.base) (hNotM : m.base.privMode ≠ PRIV_M)
    (va pa : BitVec 64) (width : Nat) (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (acc : MemAccess)
    (hProt : inMModeRom pa = true ∨ inVault pa = true) :
    (translateStage3Tlb cfg m va width acc).1 ≠ .ok pa := by
  have hPmpGateDeny : ∀ p : BitVec 64, pmpGate m.base va p width acc = .ok pa → False := by
    intro p hOk
    rcases pmpGate_eq_ok_implies _ _ _ _ _ _ hOk with ⟨hEq, hAllow, _⟩
    subst hEq
    have hDenyByte : pmpAllow8 m.base m.base.privMode pa (accessToPmpMask acc) = false := by
      apply stage3_pmp_denies_rom_and_vault m.base m.base.privMode hPmp hNotM pa (accessToPmpMask acc)
      · cases acc <;> simp [accessToPmpMask]
      · exact hProt
    rcases hWidth with rfl | rfl | rfl | rfl <;> simp [pmpAllow8Range, hDenyByte] at hAllow
  intro hOk
  unfold translateStage3Tlb at hOk
  split at hOk
  · exact hPmpGateDeny va hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · cases hFind : m.tlb.find? (hwTlbMatches cfg (satpAsid m.base.satp) va) with
        | some e =>
          rw [hFind] at hOk; dsimp only at hOk
          split at hOk
          · cases hOk
          · exact hPmpGateDeny _ hOk
        | none =>
          rw [hFind] at hOk; dsimp only at hOk
          cases hW : sv39WalkStage3 m.base va acc with
          | ok _ pa' _ => rw [hW] at hOk; exact hPmpGateDeny pa' hOk
          | pageFault => rw [hW] at hOk; cases hOk
          | accessFault => rw [hW] at hOk; cases hOk

private theorem extract_vpn_parts (va : BitVec 64) :
    (vaVpn va).extractLsb' 18 9 = va.extractLsb' 30 9 ∧
    (vaVpn va).extractLsb' 9 9 = va.extractLsb' 21 9 ∧
    (vaVpn va).extractLsb' 0 9 = va.extractLsb' 12 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [vaVpn, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    have : 18 + i < 27 := by omega
    have : 9 + i < 27 := by omega
    have : 0 + i < 27 := by omega
    simp only [*, decide_true, Bool.true_and]
    congr 1; omega)

private theorem vpnMatchesLevel_eq_vpn2 {va0 va : BitVec 64} {lvl : Nat}
    (h : vpnMatchesLevel (vaVpn va0) (vaVpn va) lvl = true) :
    va.extractLsb' 30 9 = va0.extractLsb' 30 9 := by
  have h0 := (extract_vpn_parts va0).1
  have h1 := (extract_vpn_parts va).1
  rw [← h0, ← h1]
  match lvl with
  | 0 =>
    unfold vpnMatchesLevel at h
    rw [beq_iff_eq.mp h]
  | 1 =>
    unfold vpnMatchesLevel at h
    have hEq := beq_iff_eq.mp h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hBit := congrArg (fun x : BitVec 18 => x.getLsbD (9 + i)) hEq
    simp only [BitVec.getLsbD_extractLsb', hi, show 9 + i < 18 by omega,
               show 9 + (9 + i) = 18 + i by omega, decide_true, Bool.true_and] at hBit ⊢
    exact hBit.symm
  | _ + 2 =>
    unfold vpnMatchesLevel at h
    exact (beq_iff_eq.mp h).symm

private theorem vpnMatchesLevel_eq_vpn1 {va0 va : BitVec 64} {lvl : Nat}
    (hLvl : lvl = 0 ∨ lvl = 1)
    (h : vpnMatchesLevel (vaVpn va0) (vaVpn va) lvl = true) :
    va.extractLsb' 21 9 = va0.extractLsb' 21 9 := by
  have h0 := (extract_vpn_parts va0).2.1
  have h1 := (extract_vpn_parts va).2.1
  rw [← h0, ← h1]
  rcases hLvl with rfl | rfl
  · unfold vpnMatchesLevel at h
    rw [beq_iff_eq.mp h]
  · unfold vpnMatchesLevel at h
    have hEq := beq_iff_eq.mp h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hBit := congrArg (fun x : BitVec 18 => x.getLsbD i) hEq
    simp only [BitVec.getLsbD_extractLsb', hi, show i < 18 by omega, decide_true, Bool.true_and] at hBit ⊢
    exact hBit.symm

private theorem vpnMatchesLevel_eq_vpn0 {va0 va : BitVec 64}
    (h : vpnMatchesLevel (vaVpn va0) (vaVpn va) 0 = true) :
    va.extractLsb' 12 9 = va0.extractLsb' 12 9 := by
  unfold vpnMatchesLevel at h
  have h0 := (extract_vpn_parts va0).2.2
  have h1 := (extract_vpn_parts va).2.2
  rw [← h0, ← h1, beq_iff_eq.mp h]

/-- Key superpage/page fill lemma: if `sv39WalkCore ... va0 ... (fun _ => true) = .ok pte pa0 lvl`,
    then for ANY canonical `va` matching `(vaVpn va0, lvl)`, the policy-free walk at `va` returns
    `.ok pte (leafPaOfLevel pte va lvl) lvl`. -/
theorem sv39WalkCore_same_leaf_of_vpnMatches (mem : BitVec 64 → BitVec 8)
    (satp va0 va pte pa0 : BitVec 64) (canReadPte : BitVec 64 → Bool) (lvl : Nat)
    (hWalk : sv39WalkCore mem satp va0 canReadPte (fun _ => true) = .ok pte pa0 lvl)
    (hCan : isCanonicalSv39 va = true)
    (hMatch : vpnMatchesLevel (vaVpn va0) (vaVpn va) lvl = true) :
    sv39WalkCore mem satp va canReadPte (fun _ => true) = .ok pte (leafPaOfLevel pte va lvl) lvl := by
  have hV2 := vpnMatchesLevel_eq_vpn2 hMatch
  unfold sv39WalkCore at hWalk ⊢
  cases hMode : (satpMode satp != SATP_MODE_SV39)
  case true => rw [hMode] at hWalk; simp at hWalk
  rw [hMode] at hWalk
  simp only [Bool.false_eq_true, ↓reduceIte, hCan, Bool.not_true] at hWalk ⊢
  cases hCan0 : isCanonicalSv39 va0
  case false => rw [hCan0] at hWalk; simp at hWalk
  rw [hCan0] at hWalk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
  rw [hV2]
  let a2 := ((satpPpn satp).zeroExtend 64 <<< 12) + ((va0.extractLsb' 30 9).zeroExtend 64 <<< 3)
  cases hR2 : canReadPte a2
  case false => rw [hR2] at hWalk; simp at hWalk
  rw [hR2] at hWalk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk ⊢
  let p2 := readU64 mem a2
  cases hV2' : (!pteValid p2 || pteReserved p2)
  case true => rw [hV2'] at hWalk; simp at hWalk
  rw [hV2'] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk ⊢
  cases hL2 : pteIsLeaf p2
  case true =>
    rw [hL2] at hWalk; simp only [↓reduceIte] at hWalk ⊢
    cases hA2 : ((ptePpn p2).extractLsb' 0 18 != 0#18)
    case true => rw [hA2] at hWalk; simp at hWalk
    rw [hA2] at hWalk; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hWalk ⊢
    cases hWalk; rfl
  case false =>
    rw [hL2] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk ⊢
    let a1 := ((ptePpn p2).zeroExtend 64 <<< 12) + ((va0.extractLsb' 21 9).zeroExtend 64 <<< 3)
    cases hR1 : canReadPte a1
    case false => rw [hR1] at hWalk; simp at hWalk
    rw [hR1] at hWalk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
    let p1 := readU64 mem a1
    cases hV1' : (!pteValid p1 || pteReserved p1)
    case true => rw [hV1'] at hWalk; simp at hWalk
    rw [hV1'] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk
    cases hL1 : pteIsLeaf p1
    case true =>
      rw [hL1] at hWalk; simp only [↓reduceIte] at hWalk
      cases hA1 : ((ptePpn p1).extractLsb' 0 9 != 0#9)
      case true => rw [hA1] at hWalk; simp at hWalk
      rw [hA1] at hWalk; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hWalk
      cases hWalk
      have hV1 := vpnMatchesLevel_eq_vpn1 (.inr rfl) hMatch
      dsimp only [a2, p2, a1, p1] at hR1 hV1' hL1 hA1
      rw [hV1]
      simp only [hR1, hV1', hL1, hA1, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    case false =>
      rw [hL1] at hWalk; simp only [Bool.false_eq_true, ↓reduceIte] at hWalk
      let a0 := ((ptePpn p1).zeroExtend 64 <<< 12) + ((va0.extractLsb' 12 9).zeroExtend 64 <<< 3)
      cases hR0 : canReadPte a0
      case false => rw [hR0] at hWalk; simp at hWalk
      rw [hR0] at hWalk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hWalk
      let p0 := readU64 mem a0
      cases hV0' : (!pteValid p0 || pteReserved p0 || !pteIsLeaf p0)
      case true => rw [hV0'] at hWalk; simp at hWalk
      rw [hV0'] at hWalk; simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hWalk
      cases hWalk
      have hV1 := vpnMatchesLevel_eq_vpn1 (.inl rfl) hMatch
      have hV0 := vpnMatchesLevel_eq_vpn0 hMatch
      dsimp only [a2, p2, a1, p1, a0, p0] at hR1 hV1' hL1 hR0 hV0'
      rw [hV1, hV0]
      simp only [hR1, hV1', hL1, hR0, hV0', Bool.not_true, Bool.false_or,
                 Bool.false_eq_true, ↓reduceIte]

/-- An `.accessFault` from `sv39WalkCore` is independent of the leaf permission policy `leafAllows`. -/
private theorem sv39WalkCore_accessFault_indep (mem : BitVec 64 → BitVec 8) (satp va : BitVec 64)
    (canReadPte leaf1 leaf2 : BitVec 64 → Bool)
    (h : sv39WalkCore mem satp va canReadPte leaf1 = .accessFault) :
    sv39WalkCore mem satp va canReadPte leaf2 = .accessFault := by
  unfold sv39WalkCore at h ⊢
  cases hM : (satpMode satp != SATP_MODE_SV39)
  case true => rw [hM] at h; simp
  rw [hM] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hC : isCanonicalSv39 va
  case false => rw [hC] at h; simp at h
  rw [hC] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hR2 : canReadPte (((satpPpn satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3))
  case false => rw [hR2] at h; simp
  rw [hR2] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  generalize readU64 mem (((satpPpn satp).zeroExtend 64 <<< 12) + ((va.extractLsb' 30 9).zeroExtend 64 <<< 3)) = p2 at h ⊢
  cases hV2 : (!pteValid p2 || pteReserved p2)
  case true => rw [hV2] at h; simp at h
  rw [hV2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hL2 : pteIsLeaf p2
  case true => rw [hL2] at h; simp only [↓reduceIte] at h; split at h <;> cases h
  rw [hL2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hR1 : canReadPte (((ptePpn p2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3))
  case false => rw [hR1] at h; simp
  rw [hR1] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  generalize readU64 mem (((ptePpn p2).zeroExtend 64 <<< 12) + ((va.extractLsb' 21 9).zeroExtend 64 <<< 3)) = p1 at h ⊢
  cases hV1 : (!pteValid p1 || pteReserved p1)
  case true => rw [hV1] at h; simp at h
  rw [hV1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hL1 : pteIsLeaf p1
  case true => rw [hL1] at h; simp only [↓reduceIte] at h; split at h <;> cases h
  rw [hL1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases hR0 : canReadPte (((ptePpn p1).zeroExtend 64 <<< 12) + ((va.extractLsb' 12 9).zeroExtend 64 <<< 3))
  case false => rw [hR0] at h; simp
  rw [hR0] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h <;> cases h

/-- **Coherent TLB Translation Soundness & Invariant Preservation:**
    Whenever `tlbCoherent3 cfg m.base m.tlb` holds:
    1. `translateStage3Tlb cfg m va width acc` returns the EXACT same `TransResult` as `translateStage3`.
    2. The updated TLB remains coherent (`tlbCoherent3 cfg m'.base m'.tlb`).
    3. Every architectural field of `m.base` EXCEPT `mmuWalks` is unchanged. -/
theorem translateStage3Tlb_eq_translateStage3_of_coherent (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hCoh : tlbCoherent3 cfg m.base m.tlb) :
    (translateStage3Tlb cfg m va width acc).1 = translateStage3 m.base va width acc ∧
    tlbCoherent3 cfg (translateStage3Tlb cfg m va width acc).2.base (translateStage3Tlb cfg m va width acc).2.tlb ∧
    { (translateStage3Tlb cfg m va width acc).2.base with mmuWalks := m.base.mmuWalks } = m.base := by
  unfold translateStage3Tlb translateStage3
  cases hBare : (m.base.privMode == PRIV_M || satpMode m.base.satp == SATP_MODE_BARE)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hMode : (satpMode m.base.satp != SATP_MODE_SV39)
    · have hSv : satpMode m.base.satp = SATP_MODE_SV39 := bne_eq_false_iff_eq.mp hMode
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hCan : isCanonicalSv39 va
      · simp only [Bool.not_false, ↓reduceIte]
        have hPf : sv39WalkStage3 m.base va acc = .pageFault := by
          unfold sv39WalkStage3 sv39WalkCore
          simp [hMode, hCan]
        rw [hPf]
        exact ⟨rfl, hCoh, trivial⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hFind : m.tlb.find? (hwTlbMatches cfg (satpAsid m.base.satp) va) with
        | some e =>
          dsimp only
          have hMem : e ∈ m.tlb := List.mem_of_find?_eq_some hFind
          have hMatch : hwTlbMatches cfg (satpAsid m.base.satp) va e = true := List.find?_some hFind
          have hBase := hCoh hSv e hMem va hCan hMatch
          cases hAllow : pteAllowsHw m.base.privMode m.base.mstatus e.pte acc
          · simp only [Bool.not_false, ↓reduceIte]
            have hPf : sv39WalkStage3 m.base va acc = .pageFault := by
              unfold sv39WalkStage3
              cases hW : sv39WalkCore m.base.mem m.base.satp va
                  (fun a => pmpAllow8Range m.base PRIV_S a 8 PMP_R && inDramRange a 8)
                  (fun pte => pteAllowsHw m.base.privMode m.base.mstatus pte acc) with
              | pageFault => rfl
              | ok pte' pa' lvl' =>
                have hDec := (sv39WalkCore_leafAllows_iff _ _ _ _ _ _ _ _).mp hW
                rw [hBase] at hDec
                cases hDec.1
                rw [hAllow] at hDec; cases hDec.2
              | accessFault =>
                have hNe := sv39WalkCore_accessFault_indep m.base.mem m.base.satp va
                  (fun a => pmpAllow8Range m.base PRIV_S a 8 PMP_R && inDramRange a 8) _ (fun _ => true) hW
                rw [hBase] at hNe; cases hNe
            rw [hPf]
            exact ⟨rfl, hCoh, trivial⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hOk : sv39WalkStage3 m.base va acc = .ok e.pte (leafPaOfLevel e.pte va e.level) e.level :=
              (sv39WalkCore_leafAllows_iff _ _ _ _ _ _ _ _).mpr ⟨hBase, hAllow⟩
            rw [hOk]
            exact ⟨rfl, hCoh, trivial⟩
        | none =>
          dsimp only
          cases hW : sv39WalkStage3 m.base va acc with
          | pageFault => exact ⟨rfl, hCoh, rfl⟩
          | accessFault => exact ⟨rfl, hCoh, rfl⟩
          | ok pte pa lvl =>
            refine ⟨rfl, ?_, rfl⟩
            intro hSv' e he va' hCan' hM'
            rcases List.mem_cons.mp he with rfl | heOld
            · have hBase0 := (sv39WalkCore_leafAllows_iff _ _ _ _ _ _ _ _).mp hW |>.1
              have hVpnM : vpnMatchesLevel (vaVpn va) (vaVpn va') lvl = true :=
                ((Bool.and_eq_true _ _).mp hM').2
              exact sv39WalkCore_same_leaf_of_vpnMatches m.base.mem m.base.satp va va' pte pa
                (fun a => pmpAllow8Range m.base PRIV_S a 8 PMP_R && inDramRange a 8) lvl hBase0 hCan' hVpnM
            · exact hCoh hSv' e heOld va' hCan' hM'
    · simp only [↓reduceIte]
      have hAf : sv39WalkStage3 m.base va acc = .accessFault := by
        unfold sv39WalkStage3 sv39WalkCore
        simp [hMode]
      rw [hAf]
      exact ⟨rfl, hCoh, trivial⟩
  · simp only [↓reduceIte]
    exact ⟨trivial, hCoh, trivial⟩

/-- Architectural equivalence modulo the page-table walk counter `mmuWalks` (a TLB hit avoids a
    hardware PTW walk while computing the exact same architectural registers, memory, CSRs, traps,
    UART output, and cycle count). -/
def ArchEqModWalks (a b : Stage3State) : Prop :=
  { a with mmuWalks := 0 } = { b with mmuWalks := 0 }

private theorem archEq_eq_with {a b : Stage3State} (h : ArchEqModWalks a b) :
    b = { a with mmuWalks := b.mmuWalks } := by
  cases a; cases b; unfold ArchEqModWalks at h; cases h; rfl

private theorem trap3_archEq (st : Stage3State) (w : Nat) (c v : BitVec 64) :
    ArchEqModWalks (trap3 st c v) (trap3 { st with mmuWalks := w } c v) := by
  unfold trap3 ArchEqModWalks; split <;> rfl

private theorem writeReg3_archEq (st : Stage3State) (w : Nat) (rd : BitVec 5) (v : BitVec 64) :
    ArchEqModWalks (writeReg3 st rd v) (writeReg3 { st with mmuWalks := w } rd v) := by
  unfold writeReg3 ArchEqModWalks; split <;> rfl

private theorem setPc_archEq {a b : Stage3State} (h : ArchEqModWalks a b) (p : BitVec 64) :
    ArchEqModWalks { a with pc := p } { b with pc := p } := by
  rw [archEq_eq_with h]; rfl

private theorem ite_archEq {c : Prop} [Decidable c] {x1 x2 y1 y2 : Stage3State}
    (hx : ArchEqModWalks x1 x2) (hy : ArchEqModWalks y1 y2) :
    ArchEqModWalks (if c then x1 else y1) (if c then x2 else y2) := by
  split <;> assumption

private theorem tlb_base_ite {c : Prop} [Decidable c] (a b : Stage3TlbState) :
    (if c then a else b).base = if c then a.base else b.base := by
  split <;> rfl

private theorem writeCsr3_archEq {a b : Stage3State} (h : ArchEqModWalks a b) (csr : BitVec 12) (v : BitVec 64) :
    ArchEqModWalks (writeCsr3 a csr v) (writeCsr3 b csr v) := by
  rw [archEq_eq_with h]
  unfold writeCsr3
  dsimp only
  repeat' apply ite_archEq
  all_goals rfl

private theorem s3ExecBody_archEqModWalks (st stf1 stf2 : Stage3State) (word : BitVec 32)
    (ins : Stage3Instr) (hEq : ArchEqModWalks stf1 stf2)
    (hNotMem : ∀ rd rs1 imm, ins ≠ .base (.lb rd rs1 imm) ∧ ins ≠ .base (.lbu rd rs1 imm) ∧
      ins ≠ .base (.lh rd rs1 imm) ∧ ins ≠ .base (.lhu rd rs1 imm) ∧
      ins ≠ .base (.lw rd rs1 imm) ∧ ins ≠ .base (.lwu rd rs1 imm) ∧
      ins ≠ .base (.ld rd rs1 imm))
    (hNotStore : ∀ rs1 rs2 imm, ins ≠ .base (.sb rs1 rs2 imm) ∧ ins ≠ .base (.sh rs1 rs2 imm) ∧
      ins ≠ .base (.sw rs1 rs2 imm) ∧ ins ≠ .base (.sd rs1 rs2 imm)) :
    ArchEqModWalks (s3ExecBody st stf1 word ins) (s3ExecBody st stf2 word ins) := by
  rw [archEq_eq_with hEq]
  have hReg : ∀ rd v p, ArchEqModWalks { writeReg3 stf1 rd v with pc := p }
      { writeReg3 { stf1 with mmuWalks := stf2.mmuWalks } rd v with pc := p } :=
    fun rd v p => setPc_archEq (writeReg3_archEq stf1 stf2.mmuWalks rd v) p
  cases ins with
  | fence => rfl
  | sfenceVma _ _ => exact ite_archEq (trap3_archEq _ _ _ _) rfl
  | sret => exact ite_archEq (trap3_archEq _ _ _ _) rfl
  | mul _ _ _ | mulhu _ _ _ | divu _ _ _ | remu _ _ _ | mulDiv _ _ _ _
  | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _
  | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _ =>
    exact hReg _ _ _
  | base b =>
    cases b with
    | lb rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).1
    | lbu rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).2.1
    | lh rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).2.2.1
    | lhu rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).2.2.2.1
    | lw rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).2.2.2.2.1
    | lwu rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).2.2.2.2.2.1
    | ld rd rs1 imm => exact absurd rfl (hNotMem rd rs1 imm).2.2.2.2.2.2
    | sb rs1 rs2 imm => exact absurd rfl (hNotStore rs1 rs2 imm).1
    | sh rs1 rs2 imm => exact absurd rfl (hNotStore rs1 rs2 imm).2.1
    | sw rs1 rs2 imm => exact absurd rfl (hNotStore rs1 rs2 imm).2.2.1
    | sd rs1 rs2 imm => exact absurd rfl (hNotStore rs1 rs2 imm).2.2.2
    | jal _ _ | jalr _ _ _ => exact ite_archEq (trap3_archEq _ _ _ _) (hReg _ _ _)
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      exact ite_archEq (trap3_archEq _ _ _ _) rfl
    | csrrw rd rs1 csr =>
      exact ite_archEq (trap3_archEq _ _ _ _) (setPc_archEq (writeCsr3_archEq (writeReg3_archEq stf1 stf2.mmuWalks rd _) csr _) _)
    | csrrs rd rs1 csr | csrrc rd rs1 csr =>
      exact ite_archEq (trap3_archEq _ _ _ _)
        (setPc_archEq (ite_archEq (writeCsr3_archEq (writeReg3_archEq stf1 stf2.mmuWalks rd _) csr _) (writeReg3_archEq stf1 stf2.mmuWalks rd _)) _)
    | csrrwi rd zimm csr =>
      exact ite_archEq (trap3_archEq _ _ _ _) (setPc_archEq (writeCsr3_archEq (writeReg3_archEq stf1 stf2.mmuWalks rd _) csr _) _)
    | csrrsi rd zimm csr | csrrci rd zimm csr =>
      exact ite_archEq (trap3_archEq _ _ _ _)
        (setPc_archEq (ite_archEq (writeCsr3_archEq (writeReg3_archEq stf1 stf2.mmuWalks rd _) csr _) (writeReg3_archEq stf1 stf2.mmuWalks rd _)) _)
    | ecall | ebreak | illegal _ => exact trap3_archEq _ _ _ _
    | wfi | mret => exact ite_archEq (trap3_archEq _ _ _ _) rfl
    | _ => exact hReg _ _ _

private theorem doLoad3Tlb_archEqModWalks (cfg : TlbConfig) (m1 : Stage3TlbState) (st2 : Stage3State)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hCoh : tlbCoherent3 cfg m1.base.dataView m1.tlb)
    (hEq : ArchEqModWalks m1.base st2) :
    ArchEqModWalks (doLoad3Tlb cfg m1 nextPc rd va width signed).base
      (doLoad3 st2 nextPc rd va width signed) := by
  have hRec := archEq_eq_with hEq
  have hTr := translateStage3Tlb_eq_translateStage3_of_coherent cfg { m1 with base := m1.base.dataView } va width .read hCoh
  have hTr1 := translateStage3Tlb_eq_translateStage3_of_coherent cfg { m1 with base := m1.base.dataView } va 1 .read hCoh
  have hData : (translateDataTlb cfg m1 va width .read).1 = translateStage3 (bumpDataWalk st2).dataView va width .read := by
    unfold translateDataTlb; dsimp only
    rw [hTr.1, hRec]
    unfold bumpDataWalk Stage3State.dataView
    split <;> rfl
  have hBaseEq : ArchEqModWalks (translateDataTlb cfg m1 va width .read).2.base (bumpDataWalk st2) := by
    unfold translateDataTlb ArchEqModWalks; dsimp only
    have hM0 := congrArg (fun s : Stage3State => { s with privMode := m1.base.privMode, mmuWalks := 0 }) hTr.2.2
    rw [hM0, hRec]
    unfold bumpDataWalk; split <;> rfl
  have hD1 : translateStage3 (bumpDataWalk st2).dataView va 1 .read =
      translateStage3 m1.base.dataView va 1 .read := by
    rw [hRec]; unfold bumpDataWalk Stage3State.dataView; split <;> rfl
  have hFaultAddr : accessFaultAddr3Tlb cfg m1 va width .read = accessFaultAddr3 (bumpDataWalk st2).dataView va width .read := by
    unfold accessFaultAddr3Tlb accessFaultAddr3
    dsimp only
    rw [hTr1.1, hD1]; dsimp only
    split
    · rfl
    · cases translateStage3 m1.base.dataView va 1 .read with
      | ok pa =>
        rw [hRec]; unfold bumpDataWalk Stage3State.dataView
        cases (effectivePriv m1.base.privMode m1.base.mstatus != PRIV_M && satpMode m1.base.satp == SATP_MODE_SV39) <;>
          (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
      | pageFault => rfl
      | accessFault => rfl
      | misaligned => rfl
  unfold doLoad3Tlb doLoad3
  cases hTD : translateDataTlb cfg m1 va width .read with
  | mk res m2 =>
    dsimp only
    rw [hTD] at hData hBaseEq
    dsimp only at hData hBaseEq
    rw [← hData, hFaultAddr]
    have hBaseRec := archEq_eq_with hBaseEq
    cases res with
    | pageFault => rw [hBaseRec]; exact trap3_archEq _ _ _ _
    | accessFault => rw [hBaseRec]; exact trap3_archEq _ _ _ _
    | misaligned => rw [hBaseRec]; exact trap3_archEq _ _ _ _
    | ok pa =>
      dsimp only
      rw [hBaseRec]
      by_cases hw1 : width = 1
      · subst hw1
        cases hU : (UART0_BASE <= pa && pa < UART0_BASE + 8#64)
        · cases hD : inDram pa <;>
            simp only [loadBytePhys3, hU, hD, Bool.false_eq_true, ↓reduceIte]
          · exact trap3_archEq _ _ _ _
          · exact setPc_archEq (writeReg3_archEq _ _ _ _) _
        · simp only [loadBytePhys3, hU, ↓reduceIte]
          exact setPc_archEq (writeReg3_archEq _ _ _ _) _
      by_cases hw2 : width = 2
      · subst hw2; simp only [tlb_base_ite]; exact ite_archEq (setPc_archEq (writeReg3_archEq _ _ _ _) _) (trap3_archEq _ _ _ _)
      by_cases hw4 : width = 4
      · subst hw4; simp only [tlb_base_ite]; exact ite_archEq (setPc_archEq (writeReg3_archEq _ _ _ _) _) (trap3_archEq _ _ _ _)
      by_cases hw8 : width = 8
      · subst hw8; simp only [tlb_base_ite]; exact ite_archEq (setPc_archEq (writeReg3_archEq _ _ _ _) _) (trap3_archEq _ _ _ _)
      split <;> first | contradiction | (dsimp only; split <;> first | contradiction | exact trap3_archEq _ _ _ _)

private theorem doStore3Tlb_archEqModWalks (cfg : TlbConfig) (m1 : Stage3TlbState) (st2 : Stage3State)
    (nextPc : BitVec 64) (va val : BitVec 64) (width : Nat)
    (hCoh : tlbCoherent3 cfg m1.base.dataView m1.tlb)
    (hEq : ArchEqModWalks m1.base st2) :
    ArchEqModWalks (doStore3Tlb cfg m1 nextPc va val width).base
      (doStore3 st2 nextPc va val width) := by
  have hRec := archEq_eq_with hEq
  have hTr := translateStage3Tlb_eq_translateStage3_of_coherent cfg { m1 with base := m1.base.dataView } va width .write hCoh
  have hTr1 := translateStage3Tlb_eq_translateStage3_of_coherent cfg { m1 with base := m1.base.dataView } va 1 .write hCoh
  have hData : (translateDataTlb cfg m1 va width .write).1 = translateStage3 (bumpDataWalk st2).dataView va width .write := by
    unfold translateDataTlb; dsimp only
    rw [hTr.1, hRec]
    unfold bumpDataWalk Stage3State.dataView
    split <;> rfl
  have hBaseEq : ArchEqModWalks (translateDataTlb cfg m1 va width .write).2.base (bumpDataWalk st2) := by
    unfold translateDataTlb ArchEqModWalks; dsimp only
    have hM0 := congrArg (fun s : Stage3State => { s with privMode := m1.base.privMode, mmuWalks := 0 }) hTr.2.2
    rw [hM0, hRec]
    unfold bumpDataWalk; split <;> rfl
  have hD1 : translateStage3 (bumpDataWalk st2).dataView va 1 .write =
      translateStage3 m1.base.dataView va 1 .write := by
    rw [hRec]; unfold bumpDataWalk Stage3State.dataView; split <;> rfl
  have hFaultAddr : accessFaultAddr3Tlb cfg m1 va width .write = accessFaultAddr3 (bumpDataWalk st2).dataView va width .write := by
    unfold accessFaultAddr3Tlb accessFaultAddr3
    dsimp only
    rw [hTr1.1, hD1]; dsimp only
    split
    · rfl
    · cases translateStage3 m1.base.dataView va 1 .write with
      | ok pa =>
        rw [hRec]; unfold bumpDataWalk Stage3State.dataView
        cases (effectivePriv m1.base.privMode m1.base.mstatus != PRIV_M && satpMode m1.base.satp == SATP_MODE_SV39) <;>
          (simp only [Bool.false_eq_true, ↓reduceIte]; rfl)
      | pageFault => rfl
      | accessFault => rfl
      | misaligned => rfl
  unfold doStore3Tlb doStore3
  cases hTD : translateDataTlb cfg m1 va width .write with
  | mk res m2 =>
    dsimp only
    rw [hTD] at hData hBaseEq
    dsimp only at hData hBaseEq
    rw [← hData, hFaultAddr]
    have hBaseRec := archEq_eq_with hBaseEq
    cases res with
    | pageFault => rw [hBaseRec]; exact trap3_archEq _ _ _ _
    | accessFault => rw [hBaseRec]; exact trap3_archEq _ _ _ _
    | misaligned => rw [hBaseRec]; exact trap3_archEq _ _ _ _
    | ok pa =>
      dsimp only
      rw [hBaseRec]
      by_cases hw1 : width = 1
      · subst hw1
        cases hU0 : (pa == UART0_BASE)
        · cases hU1 : (UART0_BASE < pa && pa < UART0_BASE + 8#64)
          · cases hD : inDram pa <;>
              simp only [storeBytePhys3, hU0, hU1, hD, Bool.false_eq_true, ↓reduceIte]
            · exact trap3_archEq _ _ _ _
            · rfl
          · simp only [storeBytePhys3, hU0, hU1, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [storeBytePhys3, hU0, ↓reduceIte]; rfl
      by_cases hw2 : width = 2
      · subst hw2; simp only [tlb_base_ite]; exact ite_archEq rfl (trap3_archEq _ _ _ _)
      by_cases hw4 : width = 4
      · subst hw4; simp only [tlb_base_ite]; exact ite_archEq rfl (trap3_archEq _ _ _ _)
      by_cases hw8 : width = 8
      · subst hw8; simp only [tlb_base_ite]; exact ite_archEq rfl (trap3_archEq _ _ _ _)
      split <;> first | contradiction | (dsimp only; split <;> first | contradiction | exact trap3_archEq _ _ _ _)

/-- **Single-Step Coherent-TLB Refinement Bridge (`stepStage3Tlb` ↔ `stepStage3`):**
    Whenever the TLB is coherent with `m.base` (and `m.base.dataView`, which agrees with `m.base`
    for `tlbCoherent3` whenever `MPRV = 0` — or whenever `tlbCoherent3` holds for `m.base`, since
    `tlbCoherent3` does not even depend on `privMode`!), one step of `stepStage3Tlb` produces the
    EXACT same architectural state (modulo `mmuWalks`) as `stepStage3 m.base`. -/
theorem stepStage3Tlb_refines_stepStage3_of_coherent (cfg : TlbConfig) (m : Stage3TlbState)
    (hCoh : tlbCoherent3 cfg m.base m.tlb) :
    ArchEqModWalks (stepStage3Tlb cfg m).base (stepStage3 m.base) := by
  unfold stepStage3Tlb
  cases hStop : m.base.stopped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
    have hCoh0 : tlbCoherent3 cfg m0.base m0.tlb := hCoh
    have hF := translateStage3Tlb_eq_translateStage3_of_coherent cfg m0 m.base.pc 4 .exec hCoh0
    let stfSpec := bumpWalk { m.base with mcycle := m.base.mcycle + 1 }
    have hTrEq : (translateStage3Tlb cfg m0 m.base.pc 4 .exec).1 = translateStage3 stfSpec m.base.pc 4 .exec := by
      rw [hF.1]; unfold stfSpec bumpWalk; split <;> rfl
    have hFetchEq : ArchEqModWalks (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base stfSpec := by
      unfold ArchEqModWalks stfSpec bumpWalk
      have hM0 := congrArg (fun s : Stage3State => { s with mmuWalks := 0 }) hF.2.2
      dsimp only [m0] at hM0
      rw [hM0]; split <;> rfl
    have hFetchRec := archEq_eq_with hFetchEq
    have hStepShape : stepStage3 m.base =
        match translateStage3 stfSpec m.base.pc 4 .exec with
        | .pageFault   => trap3 stfSpec CAUSE_FETCH_PAGE_FAULT m.base.pc
        | .accessFault => trap3 stfSpec CAUSE_FETCH_FAULT m.base.pc
        | .misaligned  => trap3 stfSpec CAUSE_FETCH_MISALIGNED m.base.pc
        | .ok pa =>
          if !inDramRange pa 4 then trap3 stfSpec CAUSE_FETCH_FAULT m.base.pc
          else s3ExecBody m.base stfSpec (readU32 stfSpec.mem pa) (decodeStage3 (readU32 stfSpec.mem pa)) := by
      unfold stepStage3; rw [hStop]; rfl
    rw [hStepShape, ← hTrEq]
    cases hRes : (translateStage3Tlb cfg m0 m.base.pc 4 .exec).1 with
    | pageFault => rw [hFetchRec]; exact trap3_archEq _ _ _ _
    | accessFault => rw [hFetchRec]; exact trap3_archEq _ _ _ _
    | misaligned => rw [hFetchRec]; exact trap3_archEq _ _ _ _
    | ok pcPa =>
      dsimp only
      cases hDram : inDramRange pcPa 4
      · simp only [Bool.not_false, ↓reduceIte]; rw [hFetchRec]; exact trap3_archEq _ _ _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hMemEq : readU32 stfSpec.mem pcPa =
            readU32 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base.mem pcPa := by
          rw [hFetchRec]
        rw [hMemEq]
        have hCohPost : tlbCoherent3 cfg (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base.dataView
            (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.tlb := hF.2.1
        generalize decodeStage3 (readU32 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base.mem pcPa) = ins
        cases ins with
        | sfenceVma rs1 rs2 =>
          dsimp only [s3ExecBody]
          rw [hFetchRec]
          split
          · exact trap3_archEq _ _ _ _
          · rfl
        | base b =>
          cases b with
          | lb rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | lbu rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | lh rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | lhu rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | lw rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | lwu rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | ld rd rs1 imm =>
            have hR : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR]
            exact doLoad3Tlb_archEqModWalks cfg _ _ _ _ _ _ _ hCohPost hFetchEq
          | sb rs1 rs2 imm =>
            have hR1 : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            have hR2 : readReg3 stfSpec rs2 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs2 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR1, hR2]
            exact doStore3Tlb_archEqModWalks cfg _ _ _ _ _ _ hCohPost hFetchEq
          | sh rs1 rs2 imm =>
            have hR1 : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            have hR2 : readReg3 stfSpec rs2 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs2 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR1, hR2]
            exact doStore3Tlb_archEqModWalks cfg _ _ _ _ _ _ hCohPost hFetchEq
          | sw rs1 rs2 imm =>
            have hR1 : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            have hR2 : readReg3 stfSpec rs2 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs2 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR1, hR2]
            exact doStore3Tlb_archEqModWalks cfg _ _ _ _ _ _ hCohPost hFetchEq
          | sd rs1 rs2 imm =>
            have hR1 : readReg3 stfSpec rs1 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs1 := by
              rw [hFetchRec]; rfl
            have hR2 : readReg3 stfSpec rs2 = readReg3 (translateStage3Tlb cfg m0 m.base.pc 4 .exec).2.base rs2 := by
              rw [hFetchRec]; rfl
            dsimp only [s3ExecBody]; rw [hR1, hR2]
            exact doStore3Tlb_archEqModWalks cfg _ _ _ _ _ _ hCohPost hFetchEq
          | _ =>
            exact s3ExecBody_archEqModWalks m.base _ _ _ _ hFetchEq (by intro _ _ _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nofun)
              (by intro _ _ _; refine ⟨?_, ?_, ?_, ?_⟩ <;> nofun)
        | _ =>
          exact s3ExecBody_archEqModWalks m.base _ _ _ _ hFetchEq (by intro _ _ _; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nofun)
            (by intro _ _ _; refine ⟨?_, ?_, ?_, ?_⟩ <;> nofun)
  · simp only [↓reduceIte]
    unfold stepStage3; rw [hStop]; rfl

/-! ### Section 4: Same-ASID Empty-TLB Page-Table Unmap Witness (`ASIDLEN = 16`) -/

/-- Minimal 3-level Sv39 page table (`ASID = 1`) mapping:
    - `VA 0x2000 → PA 0x8000_2000` (U-mode code, `R|X|U|A`)
    - `VA 0x3000 → PA 0x8000_3000` (U-mode data, `R|W|U|A|D`, holding `0x5EED_CAFE`)
    with M-mode trap handler at `0x8000_0000` that unmaps `L0[3]` (`VA 0x3000 := 0`) and
    optionally executes `sfence.vma` (`withSfence`) before `mret` back to the SAME `ASID = 1`. -/
private def unmapWitnessSatp : BitVec 64 := (8#64 <<< 60) ||| (1#64 <<< 44) ||| 0x80008#64

private def unmapWitnessUCode : List (BitVec 32) :=
  [ encLui  11#5 3#20         -- 2000: a1 = VA 0x3000
  , encLd   10#5 11#5 0#12    -- 2004: ld a0, 0(0x3000) -> fills TLB with (ASID=1, VA 0x3000 -> PA 0x8000_3000)
  , encEcall                  -- 2008: trap to M-mode handler to unmap VA 0x3000
  , encLd   12#5 11#5 0#12    -- 200C: ld a2, 0(0x3000) -> MUST fault with mcause=13 if sfence.vma ran!
  , encEbreak                 -- 2010: halt marker if stale load succeeded
  ]

private def unmapWitnessMHandler (sfenceInsn : BitVec 32) : List (BitVec 32) :=
  [ encCsrrs 5#5 0#5 CSR_MCAUSE
  , encAddi  6#5 0#5 8#12     -- CAUSE_ECALL_U
  , encBne   5#5 6#5 32#13    -- non-ecall trap (page fault / ebreak) -> halt at wfi (+32 = 0x28)
  , encAuipc 5#5 10#20        -- 0x0C: t0 = 0x8000_A00C
  , encSd    5#5 0#5 12#12    -- 0x10: UNMAP VA 0x3000: mem[0x8000_A018] := 0
  , sfenceInsn                -- 0x14: sfence.vma OR nop
  , encCsrrs 5#5 0#5 CSR_MEPC
  , encAddi  5#5 5#5 4#12     -- advance mepc past ecall -> VA 0x200C
  , encCsrrw 0#5 5#5 CSR_MEPC
  , encMret
  , encWfi                    -- 0x28: halt
  ]

private def unmapWitnessInit (sfenceInsn : BitVec 32) : Stage3TlbState :=
  let m0 := initStage3Mem (unmapWitnessMHandler sfenceInsn) unmapWitnessUCode []
  let m1 := writeU64 m0 0x80008000#64 (mkSv39Pte 0x80009#44 PTE_V)
  let m2 := writeU64 m1 0x80009000#64 (mkSv39Pte 0x8000A#44 PTE_V)
  let m3 := writeU64 m2 0x8000A010#64 (mkSv39Pte 0x80002#44 (PTE_V ||| PTE_R ||| PTE_X ||| PTE_U ||| PTE_A))
  let m4 := writeU64 m3 0x8000A018#64 (mkSv39Pte 0x80003#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U ||| PTE_A ||| PTE_D))
  let m5 := writeU64 m4 0x80003000#64 0x5EEDCAFE#64
  mkStage3TlbState
    { pc       := 0x2000#64
      mem      := m5
      mtvec    := RESET_PC
      satp     := unmapWitnessSatp
      mstatus  := 0x0000000A00000080#64
      privMode := PRIV_U
      pmpcfg0  := 0x000000000000001F#64
      pmpaddr0 := 0x003FFFFFFFFFFFFF#64 }
    []

/-- **Same-ASID Concrete Witness (`ASIDLEN = 16`, empty initial TLB):**
    Starting from an empty TLB (`tlb = []`) with `asidTagged = true`:
    1. Replacing `sfence.vma` with `nop` (`0x00000013`) after unmapping `VA 0x3000` allows U-mode
       to read the unmapped page (`a2 = 0x5EEDCAFE`) via the stale TLB entry and never raise
       `CAUSE_LOAD_PAGE_FAULT` (`mcause = CAUSE_BREAKPOINT = 3`, not `13`).
    2. With `sfence.vma x0, x0` (`encSfenceVma 0#5 0#5`), U-mode raises `CAUSE_LOAD_PAGE_FAULT`
       (`mcause = 13`, `mtval = 0x3000`, `a2 = 0`).
    3. With VA-scoped `sfence.vma a1, x0` (`encSfenceVma 11#5 0#5`, flushing only `VA 0x3000`),
       U-mode likewise raises `CAUSE_LOAD_PAGE_FAULT` (`mcause = 13`, `mtval = 0x3000`, `a2 = 0`). -/
theorem same_asid_unmap_tlb_witness :
    let cfg : TlbConfig := { asidTagged := true }
    let sNoFlush := runStage3Tlb cfg 20 (unmapWitnessInit 0x00000013#32)
    let sAll     := runStage3Tlb cfg 20 (unmapWitnessInit (encSfenceVma 0#5 0#5))
    let sVa      := runStage3Tlb cfg 20 (unmapWitnessInit (encSfenceVma 11#5 0#5))
    -- Without sfence.vma: stale TLB hit leaks 0x5EEDCAFE into a2 despite L0[3] = 0!
    readU64 sNoFlush.base.mem 0x8000A018#64 = 0#64 ∧
    readReg3 sNoFlush.base 12#5 = 0x5EEDCAFE#64 ∧
    sNoFlush.base.mcause = CAUSE_BREAKPOINT ∧
    sNoFlush.tlbHits > 0 ∧
    -- With global sfence.vma x0, x0: traps with Load Page Fault (mcause = 13)
    sAll.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
    sAll.base.mtval = 0x3000#64 ∧
    readReg3 sAll.base 12#5 = 0#64 ∧
    -- With VA-scoped sfence.vma a1, x0: traps with Load Page Fault (mcause = 13)
    sVa.base.mcause = CAUSE_LOAD_PAGE_FAULT ∧
    sVa.base.mtval = 0x3000#64 ∧
    readReg3 sVa.base 12#5 = 0#64 := by
  decide +kernel

end PhysProofISA.Stage3Tlb
