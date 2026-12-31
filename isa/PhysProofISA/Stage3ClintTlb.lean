import PhysProofISA.Stage3Tlb
import PhysProofISA.Stage3Clint

/-!
# PhysProofISA.Stage3ClintTlb — One Possible Sv39 TLB Model Layered over `Stage3Clint`

Layers the Sv39 Translation Lookaside Buffer model of `PhysProofISA.Stage3Tlb` (`HwTlbEntry`,
`TlbConfig`, `hwTlbMatches`, `sfenceVmaTlb`, `translateStage3Tlb`, `translateDataTlb`,
`stepStage3Tlb`, `tlbCoherent3`) over the interrupt- and CLINT-equipped machine `Stage3Clint`,
leaving `Stage3Isa`, `Stage3Tlb`, `Stage3Interrupts`, and `Stage3Clint` untouched.

**Scope limit (one possible TLB model):** `Stage3Tlb` / `Stage3ClintTlb` models **one possible**
Sv39 TLB architecture — an unbounded list of valid leaf entries (`List HwTlbEntry`) with
configurable 16-bit ASID tagging (`TlbConfig.asidTagged`) and `sfence.vma` invalidation
(`sfenceVmaTlb`). It does NOT model all RISC-V hardware TLB architectures (such as bounded/evicting
set-associative TLBs, non-leaf page-table caches, speculative walks, or physical data/instruction
caches), and is NOT wired into the TLB-free `Core64` / `Core64Clint` RTL circuit.

Key components:
1. **TLB-Equipped CLINT Machine (`ClintTlbState`, `stepClintTlb`, `runClintTlb`):**
   - Translates CLINT instruction fetches and data accesses via `translateStage3Tlb` /
     `translateDataTlb`, preserves exact `Stage3Interrupts` interrupt/WFI/CSR semantics, and
     delegates all other instructions (including `sfence.vma`, loads, stores, and traps) directly
     to `Stage3Tlb.stepStage3Tlb`.
   - `stepStage3Tlb_tlbHits_mono` and `stepClintTlb_tlbHits_mono`: `tlbHits` never decreases.
2. **Walk-Counter Congruence & M-Mode TLB Independence (`ClintArchEqModWalks`):**
   - `stepStage3_archEqModWalks`, `stepClint_archEqModWalks`: neither `stepStage3` nor `stepClint`
     reads `mmuWalks`.
   - `stepStage3Tlb_mmode_refines`, `stepClintTlb_mmode_refines`: whenever `privMode = PRIV_M` and
     `mstatus.MPRV = 0`, one step of the TLB machine matches the TLB-free machine identically
     regardless of `tlb` (even if `tlb` is stale or adversarially poisoned), empties `tlb` to `[]`
     on `sfence.vma x0, x0`, and leaves `tlb` unchanged on every non-`sfence.vma` instruction.
3. **Coherent Single-Step Refinement, U-Mode Preservation & PMP Defense-in-Depth:**
   - `stepClintTlb_refines_stepClint_of_coherent`: under `tlbCoherent3`, `stepClintTlb` agrees with
     `stepClint` modulo `mmuWalks`.
   - `stepStage3Tlb_preserves_coherent`, `stepClintTlb_preserves_coherent`:
     whenever a coherent step preserves `satp` and the policy-free Sv39 walk result on all
     canonical virtual addresses, `tlbCoherent3` is preserved across the step (including TLB fills
     and any `sfence.vma` invalidation).
   - `translateClintTlb_denies_rom_and_vault`: PMP protects M-mode ROM and Vault even under an
     arbitrary poisoned TLB.
-/

namespace PhysProofISA.Stage3ClintTlb

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Tlb
open PhysProofISA.Stage3Irq
open PhysProofISA.Stage3Clint

/-! ### Section 1: TLB-Equipped CLINT Machine (`ClintTlbState`, `stepClintTlb`, `runClintTlb`) -/

/-- `ClintState` extended with the explicit `Stage3Tlb` address cache (`tlb`) and hit counter
    (`tlbHits`). Models one possible Sv39 TLB (unbounded list of valid leaf entries). -/
structure ClintTlbState where
  clint   : ClintState := {}
  tlb     : List HwTlbEntry := []
  tlbHits : Nat := 0

/-- Construct a `ClintTlbState` from a base `ClintState` and initial TLB contents. -/
def mkClintTlbState (m : ClintState) (initTlb : List HwTlbEntry := []) : ClintTlbState :=
  { clint := m, tlb := initTlb, tlbHits := 0 }

/-- Project a `ClintTlbState` down to `Stage3TlbState`. -/
def ClintTlbState.toStage3Tlb (m : ClintTlbState) : Stage3TlbState :=
  { base := m.clint.irq.base, tlb := m.tlb, tlbHits := m.tlbHits }

/-- Fetch the 32-bit instruction word at `m.base.pc` through `translateStage3Tlb`. -/
def fetchWordTlb (cfg : TlbConfig) (m : Stage3TlbState) : Option (BitVec 32) :=
  let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
  match (translateStage3Tlb cfg m0 m.base.pc 4 .exec).1 with
  | .ok pa => if inDramRange pa 4 then some (readU32 m.base.mem pa) else none
  | _ => none

/-- Next instruction is a legal M-mode `mie`/`mip` CSR access, fetching via `fetchWordTlb`. -/
def irqAccessTlb (cfg : TlbConfig) (m : Stage3TlbState) : Option CsrAccess :=
  match fetchWordTlb cfg m with
  | none => none
  | some w =>
    match csrAccessOf m.base (decodeStage3 w) with
    | none => none
    | some a => if m.base.privMode == PRIV_M && (a.csr == CSR_MIE || a.csr == CSR_MIP) then some a else none

/-- Next instruction is a load or store reaching a CLINT register, translating fetch and data
    through `translateStage3Tlb` and `translateDataTlb` and returning the updated TLB state. -/
def clintAccessTlb (cfg : TlbConfig) (m : ClintTlbState) :
    Option (DataAccess × ClintReg × Part × Stage3TlbState) :=
  let m0 : Stage3TlbState :=
    { base := { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }
    , tlb := m.tlb
    , tlbHits := m.tlbHits }
  let (fRes, mFetch) := translateStage3Tlb cfg m0 m.clint.irq.base.pc 4 .exec
  match fRes with
  | .ok pcPa =>
    if !inDramRange pcPa 4 then none
    else
      let w := readU32 mFetch.base.mem pcPa
      match dataAccessOf m.clint.irq.base (decodeStage3 w) with
      | none => none
      | some a =>
        let (dRes, mData) := translateDataTlb cfg mFetch a.va a.width a.acc
        match dRes with
        | .ok pa => (clintAt pa a.width).map fun rp => (a, rp.1, rp.2, mData)
        | _ => none
  | _ => none

/-- Execute a CLINT register access using the translated `Stage3TlbState` (`mData`). -/
def ClintTlbState.access (m : ClintTlbState) (i : Sample) (a : DataAccess) (r : ClintReg)
    (p : Part) (mData : Stage3TlbState) : ClintTlbState :=
  let st := mData.base
  let old := m.clint.read i r
  let clint' :=
    if a.acc = .write then
      { m.clint.write i (p.store old a.val) r with
          irq := { m.clint.irq with base := { st with pc := st.pc + 4#64 } } }
    else
      { m.clint with
          irq := { m.clint.irq with
            base := { writeReg3 st a.rd (p.load a.signed old) with pc := st.pc + 4#64 } } }
  { clint := clint', tlb := mData.tlb, tlbHits := mData.tlbHits }

/-- Execute one interrupt/instruction step on the TLB-equipped machine when no CLINT access fires,
    delegating non-`mie`/`mip` instructions directly to `Stage3Tlb.stepStage3Tlb`. -/
def stepIrqTlb (cfg : TlbConfig) (lines : BitVec 3) (m : ClintTlbState) : ClintTlbState :=
  if m.clint.irq.base.halted then
    if m.clint.irq.pending lines == 0#64 then m
    else
      { m with
          clint := { m.clint with irq := { m.clint.irq with base := { m.clint.irq.base with halted := false } } } }
  else match m.clint.irq.taken lines with
    | some code =>
      { m with
          clint := { m.clint with irq := { m.clint.irq with base := enterIrq m.clint.irq.base code } } }
    | none =>
      let stTlb := m.toStage3Tlb
      match irqAccessTlb cfg stTlb with
      | some a =>
        { m with clint := { m.clint with irq := m.clint.irq.access lines a } }
      | none =>
        let next := stepStage3Tlb cfg stTlb
        { clint := { m.clint with irq := { m.clint.irq with base := next.base } }
        , tlb := next.tlb
        , tlbHits := next.tlbHits }

/-- One step of the TLB-equipped CLINT machine. -/
def stepClintTlb (cfg : TlbConfig) (i : Sample) (m : ClintTlbState) : ClintTlbState :=
  match if m.clint.starts i then clintAccessTlb cfg m else none with
  | some (a, r, p, mData) => m.access i a r p mData
  | none => stepIrqTlb cfg (m.clint.lines i) m

/-- Run `n` steps of the TLB-equipped CLINT machine; step `k` sees sample `smps k`. -/
def runClintTlb (cfg : TlbConfig) : Nat → (Nat → Sample) → ClintTlbState → ClintTlbState
  | 0,     _,    m => m
  | n + 1, smps, m => runClintTlb cfg n (fun k => smps (k + 1)) (stepClintTlb cfg (smps 0) m)

theorem runClintTlb_add (cfg : TlbConfig) (i k : Nat) (smps : Nat → Sample) (m : ClintTlbState) :
    runClintTlb cfg (i + k) smps m =
      runClintTlb cfg k (fun j => smps (i + j)) (runClintTlb cfg i smps m) := by
  induction i generalizing smps m with
  | zero => simp [runClintTlb]
  | succ i ih =>
    rw [Nat.succ_add, runClintTlb, runClintTlb, ih]
    congr 1
    funext j
    congr 1
    omega

theorem runStage3Tlb_add (cfg : TlbConfig) (i k : Nat) (m : Stage3TlbState) :
    runStage3Tlb cfg (i + k) m = runStage3Tlb cfg k (runStage3Tlb cfg i m) := by
  induction i generalizing m with
  | zero => simp [runStage3Tlb]
  | succ i ih =>
    rw [Nat.succ_add, runStage3Tlb, runStage3Tlb, ih]

/-! ### Section 2: `tlbHits` Monotonicity & Walk-Counter Congruence (`ClintArchEqModWalks`) -/

/-- Architectural equivalence on `ClintState` modulo the page-table walk counter `mmuWalks`. -/
def ClintArchEqModWalks (a b : ClintState) : Prop :=
  { a with irq := { a.irq with base := { a.irq.base with mmuWalks := 0 } } } =
  { b with irq := { b.irq with base := { b.irq.base with mmuWalks := 0 } } }

private theorem translateStage3Tlb_tlbHits_mono (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    m.tlbHits ≤ (translateStage3Tlb cfg m va width acc).2.tlbHits := by
  unfold translateStage3Tlb
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · cases m.tlb.find? (hwTlbMatches cfg (satpAsid m.base.satp) va) with
        | some e =>
          dsimp only
          split <;> exact Nat.le_succ _
        | none =>
          dsimp only
          cases sv39WalkStage3 m.base va acc <;> exact Nat.le_refl _

private theorem translateDataTlb_tlbHits_mono (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    m.tlbHits ≤ (translateDataTlb cfg m va width acc).2.tlbHits := by
  unfold translateDataTlb
  exact translateStage3Tlb_tlbHits_mono cfg { m with base := m.base.dataView } va width acc

private theorem doLoad3Tlb_tlb (cfg : TlbConfig) (m1 : Stage3TlbState)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool) :
    (doLoad3Tlb cfg m1 nextPc rd va width signed).tlb =
      (translateDataTlb cfg m1 va width .read).2.tlb := by
  unfold doLoad3Tlb
  cases hTD : translateDataTlb cfg m1 va width .read with
  | mk res m2 =>
    dsimp only
    cases res with
    | pageFault | accessFault | misaligned => rfl
    | ok pa =>
      dsimp only
      split
      · cases loadBytePhys3 m2.base pa <;> rfl
      · cases inDramRange pa 2 <;> rfl
      · cases inDramRange pa 4 <;> rfl
      · cases inDramRange pa 8 <;> rfl
      · rfl

private theorem doLoad3Tlb_hits (cfg : TlbConfig) (m1 : Stage3TlbState)
    (nextPc : BitVec 64) (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool) :
    (doLoad3Tlb cfg m1 nextPc rd va width signed).tlbHits =
      (translateDataTlb cfg m1 va width .read).2.tlbHits := by
  unfold doLoad3Tlb
  cases hTD : translateDataTlb cfg m1 va width .read with
  | mk res m2 =>
    dsimp only
    cases res with
    | pageFault | accessFault | misaligned => rfl
    | ok pa =>
      dsimp only
      split
      · cases loadBytePhys3 m2.base pa <;> rfl
      · cases inDramRange pa 2 <;> rfl
      · cases inDramRange pa 4 <;> rfl
      · cases inDramRange pa 8 <;> rfl
      · rfl

private theorem doStore3Tlb_tlb (cfg : TlbConfig) (m1 : Stage3TlbState)
    (nextPc : BitVec 64) (va val : BitVec 64) (width : Nat) :
    (doStore3Tlb cfg m1 nextPc va val width).tlb =
      (translateDataTlb cfg m1 va width .write).2.tlb := by
  unfold doStore3Tlb
  cases hTD : translateDataTlb cfg m1 va width .write with
  | mk res m2 =>
    dsimp only
    cases res with
    | pageFault | accessFault | misaligned => rfl
    | ok pa =>
      dsimp only
      split
      · cases storeBytePhys3 m2.base pa (val.extractLsb' 0 8) <;> rfl
      · cases inDramRange pa 2 <;> rfl
      · cases inDramRange pa 4 <;> rfl
      · cases inDramRange pa 8 <;> rfl
      · rfl

private theorem doStore3Tlb_hits (cfg : TlbConfig) (m1 : Stage3TlbState)
    (nextPc : BitVec 64) (va val : BitVec 64) (width : Nat) :
    (doStore3Tlb cfg m1 nextPc va val width).tlbHits =
      (translateDataTlb cfg m1 va width .write).2.tlbHits := by
  unfold doStore3Tlb
  cases hTD : translateDataTlb cfg m1 va width .write with
  | mk res m2 =>
    dsimp only
    cases res with
    | pageFault | accessFault | misaligned => rfl
    | ok pa =>
      dsimp only
      split
      · cases storeBytePhys3 m2.base pa (val.extractLsb' 0 8) <;> rfl
      · cases inDramRange pa 2 <;> rfl
      · cases inDramRange pa 4 <;> rfl
      · cases inDramRange pa 8 <;> rfl
      · rfl

theorem stepStage3Tlb_tlbHits_mono (cfg : TlbConfig) (m : Stage3TlbState) :
    m.tlbHits ≤ (stepStage3Tlb cfg m).tlbHits := by
  unfold stepStage3Tlb
  cases hStop : m.base.stopped
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hF : m.tlbHits ≤
        (translateStage3Tlb cfg { m with base := { m.base with mcycle := m.base.mcycle + 1 } } m.base.pc 4 .exec).2.tlbHits :=
      translateStage3Tlb_tlbHits_mono cfg { m with base := { m.base with mcycle := m.base.mcycle + 1 } } m.base.pc 4 .exec
    cases hFT : translateStage3Tlb cfg { m with base := { m.base with mcycle := m.base.mcycle + 1 } } m.base.pc 4 .exec with
    | mk fRes mFetch =>
      rw [hFT] at hF; dsimp only at hF ⊢
      cases fRes with
      | pageFault | accessFault | misaligned => exact hF
      | ok pcPa =>
        dsimp only
        cases hDram : inDramRange pcPa 4
        · simp only [Bool.not_false, ↓reduceIte]; exact hF
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases decodeStage3 (readU32 mFetch.base.mem pcPa) with
          | sfenceVma _ _ => dsimp only; split <;> exact hF
          | base b =>
            cases b with
            | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
              rw [doLoad3Tlb_hits cfg mFetch _ _ _ _ _]
              exact Nat.le_trans hF (translateDataTlb_tlbHits_mono cfg mFetch _ _ .read)
            | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
              rw [doStore3Tlb_hits cfg mFetch _ _ _ _]
              exact Nat.le_trans hF (translateDataTlb_tlbHits_mono cfg mFetch _ _ .write)
            | _ => exact hF
          | _ => exact hF
  · simp only [↓reduceIte]; exact Nat.le_refl _

theorem runStage3Tlb_tlbHits_mono (cfg : TlbConfig) (n : Nat) (m : Stage3TlbState) :
    m.tlbHits ≤ (runStage3Tlb cfg n m).tlbHits := by
  induction n generalizing m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (stepStage3Tlb_tlbHits_mono cfg m) (ih (stepStage3Tlb cfg m))

theorem stepClintTlb_tlbHits_mono (cfg : TlbConfig) (i : Sample) (m : ClintTlbState) :
    m.tlbHits ≤ (stepClintTlb cfg i m).tlbHits := by
  unfold stepClintTlb
  cases hC : (if m.clint.starts i then clintAccessTlb cfg m else none) with
  | some x =>
    rcases x with ⟨a, r, p, mData⟩
    dsimp only [ClintTlbState.access]
    split at hC
    · unfold clintAccessTlb at hC
      dsimp only at hC
      have hF : m.tlbHits ≤
          (translateStage3Tlb cfg
            { base := { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }, tlb := m.tlb, tlbHits := m.tlbHits }
            m.clint.irq.base.pc 4 .exec).2.tlbHits :=
        translateStage3Tlb_tlbHits_mono cfg
          { base := { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }, tlb := m.tlb, tlbHits := m.tlbHits }
          m.clint.irq.base.pc 4 .exec
      cases hFT : translateStage3Tlb cfg
          { base := { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }, tlb := m.tlb, tlbHits := m.tlbHits }
          m.clint.irq.base.pc 4 .exec with
      | mk fRes mFetch =>
        rw [hFT] at hF hC; dsimp only at hF hC
        cases fRes with
        | ok pcPa =>
          cases hDram : inDramRange pcPa 4
          · simp only [hDram, Bool.not_false, ↓reduceIte] at hC; cases hC
          · simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hC
            cases hDA : dataAccessOf m.clint.irq.base (decodeStage3 (readU32 mFetch.base.mem pcPa)) with
            | none => rw [hDA] at hC; cases hC
            | some a' =>
              rw [hDA] at hC; dsimp only at hC
              have hD := translateDataTlb_tlbHits_mono cfg mFetch a'.va a'.width a'.acc
              cases hDT : translateDataTlb cfg mFetch a'.va a'.width a'.acc with
              | mk dRes mData' =>
                rw [hDT] at hD hC; dsimp only at hD hC
                cases dRes with
                | ok pa =>
                  dsimp only at hC
                  cases hAt : clintAt pa a'.width with
                  | none => rw [hAt] at hC; cases hC
                  | some rp =>
                    rw [hAt] at hC; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hC
                    rcases hC with ⟨_, _, _, rfl⟩
                    exact Nat.le_trans hF hD
                | pageFault | accessFault | misaligned => cases hC
        | pageFault | accessFault | misaligned => cases hC
    · cases hC
  | none =>
    dsimp only [stepIrqTlb]
    split
    · split <;> exact Nat.le_refl _
    · cases m.clint.irq.taken (m.clint.lines i) with
      | some _ => exact Nat.le_refl _
      | none =>
        cases irqAccessTlb cfg m.toStage3Tlb with
        | some _ => exact Nat.le_refl _
        | none => exact stepStage3Tlb_tlbHits_mono cfg m.toStage3Tlb

theorem runClintTlb_tlbHits_mono (cfg : TlbConfig) (n : Nat) (smps : Nat → Sample)
    (m : ClintTlbState) :
    m.tlbHits ≤ (runClintTlb cfg n smps m).tlbHits := by
  induction n generalizing smps m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (stepClintTlb_tlbHits_mono cfg (smps 0) m)
      (ih (fun k => smps (k + 1)) (stepClintTlb cfg (smps 0) m))

private theorem archEq_eq_with {a b : Stage3State} (h : ArchEqModWalks a b) :
    b = { a with mmuWalks := b.mmuWalks } := by
  cases a; cases b; unfold ArchEqModWalks at h; cases h; rfl

private theorem clintArchEq_eq_with {a b : ClintState} (h : ClintArchEqModWalks a b) :
    b = { a with irq := { a.irq with base := { a.irq.base with mmuWalks := b.irq.base.mmuWalks } } } := by
  cases a with | mk ia ms mc off =>
  cases b with | mk ib ms' mc' off' =>
  cases ia with | mk ba miea softa =>
  cases ib with | mk bb mieb softb =>
  cases ba; cases bb
  unfold ClintArchEqModWalks at h; cases h; rfl

private theorem trap3_with_walks (st : Stage3State) (w : Nat) (c v : BitVec 64) :
    ArchEqModWalks (trap3 st c v) (trap3 { st with mmuWalks := w } c v) := by
  unfold trap3 ArchEqModWalks; split <;> rfl

private theorem writeReg3_with_walks (st : Stage3State) (w : Nat) (rd : BitVec 5) (v : BitVec 64) :
    ArchEqModWalks (writeReg3 st rd v) (writeReg3 { st with mmuWalks := w } rd v) := by
  unfold writeReg3 ArchEqModWalks; split <;> rfl

private theorem setPc_archEq {a b : Stage3State} (h : ArchEqModWalks a b) (p : BitVec 64) :
    ArchEqModWalks { a with pc := p } { b with pc := p } := by
  rw [archEq_eq_with h]; rfl

private theorem ite_archEq {c : Prop} [Decidable c] {x1 x2 y1 y2 : Stage3State}
    (hx : ArchEqModWalks x1 x2) (hy : ArchEqModWalks y1 y2) :
    ArchEqModWalks (if c then x1 else y1) (if c then x2 else y2) := by
  split <;> assumption

private theorem writeCsr3_archEq {a b : Stage3State} (h : ArchEqModWalks a b)
    (csr : BitVec 12) (v : BitVec 64) :
    ArchEqModWalks (writeCsr3 a csr v) (writeCsr3 b csr v) := by
  rw [archEq_eq_with h]
  unfold writeCsr3; dsimp only
  repeat' apply ite_archEq
  all_goals rfl

private theorem doLoad3_with_walks (st : Stage3State) (w : Nat) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool) :
    ArchEqModWalks (doLoad3 st nextPc rd va width signed)
      (doLoad3 { st with mmuWalks := w } nextPc rd va width signed) := by
  have hBump : ArchEqModWalks (bumpDataWalk st) (bumpDataWalk { st with mmuWalks := w }) := by
    unfold bumpDataWalk ArchEqModWalks; split <;> rfl
  have hBRec := archEq_eq_with hBump
  unfold doLoad3
  dsimp only
  rw [hBRec]
  generalize bumpDataWalk st = b
  generalize (bumpDataWalk { st with mmuWalks := w }).mmuWalks = w'
  have hTr : translateStage3 { b with mmuWalks := w' }.dataView va width .read =
      translateStage3 b.dataView va width .read := rfl
  have hAf : accessFaultAddr3 { b with mmuWalks := w' }.dataView va width .read =
      accessFaultAddr3 b.dataView va width .read := rfl
  rw [hTr, hAf]
  cases translateStage3 b.dataView va width .read with
  | pageFault | accessFault | misaligned => exact trap3_with_walks b w' _ _
  | ok pa =>
    dsimp only
    split
    · have hLb : loadBytePhys3 { b with mmuWalks := w' } pa = loadBytePhys3 b pa := rfl
      rw [hLb]
      cases loadBytePhys3 b pa with
      | some byte => exact setPc_archEq (writeReg3_with_walks b w' rd _) nextPc
      | none => exact trap3_with_walks b w' _ _
    · exact ite_archEq (setPc_archEq (writeReg3_with_walks b w' rd _) nextPc) (trap3_with_walks b w' _ _)
    · exact ite_archEq (setPc_archEq (writeReg3_with_walks b w' rd _) nextPc) (trap3_with_walks b w' _ _)
    · exact ite_archEq (setPc_archEq (writeReg3_with_walks b w' rd _) nextPc) (trap3_with_walks b w' _ _)
    · exact trap3_with_walks b w' _ _

private theorem doStore3_with_walks (st : Stage3State) (w : Nat) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat) :
    ArchEqModWalks (doStore3 st nextPc va val width)
      (doStore3 { st with mmuWalks := w } nextPc va val width) := by
  have hBump : ArchEqModWalks (bumpDataWalk st) (bumpDataWalk { st with mmuWalks := w }) := by
    unfold bumpDataWalk ArchEqModWalks; split <;> rfl
  have hBRec := archEq_eq_with hBump
  unfold doStore3
  dsimp only
  rw [hBRec]
  generalize bumpDataWalk st = b
  generalize (bumpDataWalk { st with mmuWalks := w }).mmuWalks = w'
  have hTr : translateStage3 { b with mmuWalks := w' }.dataView va width .write =
      translateStage3 b.dataView va width .write := rfl
  have hAf : accessFaultAddr3 { b with mmuWalks := w' }.dataView va width .write =
      accessFaultAddr3 b.dataView va width .write := rfl
  rw [hTr, hAf]
  cases translateStage3 b.dataView va width .write with
  | pageFault | accessFault | misaligned => exact trap3_with_walks b w' _ _
  | ok pa =>
    dsimp only
    split
    · cases hU0 : (pa == UART0_BASE)
      · cases hU1 : (UART0_BASE < pa && pa < UART0_BASE + 8#64)
        · cases hD : inDram pa <;>
            simp only [storeBytePhys3, hU0, hU1, hD, Bool.false_eq_true, ↓reduceIte]
          · exact trap3_with_walks b w' _ _
          · rfl
        · simp only [storeBytePhys3, hU0, hU1, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [storeBytePhys3, hU0, ↓reduceIte]; rfl
    · exact ite_archEq rfl (trap3_with_walks b w' _ _)
    · exact ite_archEq rfl (trap3_with_walks b w' _ _)
    · exact ite_archEq rfl (trap3_with_walks b w' _ _)
    · exact trap3_with_walks b w' _ _

theorem stepStage3_archEqModWalks {s1 s2 : Stage3State} (h : ArchEqModWalks s1 s2) :
    ArchEqModWalks (stepStage3 s1) (stepStage3 s2) := by
  rw [archEq_eq_with h]
  generalize s2.mmuWalks = w2
  unfold stepStage3
  dsimp only
  cases hStop : s1.stopped
  · have hStop2 : ({ s1 with mmuWalks := w2 } : Stage3State).stopped = false := hStop
    simp only [hStop2, Bool.false_eq_true, ↓reduceIte]
    have hBw : ArchEqModWalks (bumpWalk { s1 with mcycle := s1.mcycle + 1 })
        (bumpWalk { s1 with mcycle := s1.mcycle + 1, mmuWalks := w2 }) := by
      unfold bumpWalk ArchEqModWalks; split <;> rfl
    have hBwRec := archEq_eq_with hBw
    rw [hBwRec]
    generalize bumpWalk { s1 with mcycle := s1.mcycle + 1 } = stf1
    generalize (bumpWalk { s1 with mcycle := s1.mcycle + 1, mmuWalks := w2 }).mmuWalks = wf2
    have hTr : translateStage3 { stf1 with mmuWalks := wf2 } s1.pc 4 .exec =
        translateStage3 stf1 s1.pc 4 .exec := rfl
    rw [hTr]
    cases translateStage3 stf1 s1.pc 4 .exec with
    | pageFault | accessFault | misaligned => exact trap3_with_walks stf1 wf2 _ _
    | ok pcPa =>
      dsimp only
      cases hDram : inDramRange pcPa 4
      · simp only [Bool.not_false, ↓reduceIte]; exact trap3_with_walks stf1 wf2 _ _
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hReg : ∀ rd v p, ArchEqModWalks
            { writeReg3 stf1 rd v with pc := p }
            { writeReg3 { stf1 with mmuWalks := wf2 } rd v with pc := p } :=
          fun rd v p => setPc_archEq (writeReg3_with_walks stf1 wf2 rd v) p
        cases decodeStage3 (readU32 stf1.mem pcPa) with
        | fence => rfl
        | sfenceVma _ _ => exact ite_archEq (trap3_with_walks stf1 wf2 _ _) rfl
        | sret => exact ite_archEq (trap3_with_walks stf1 wf2 _ _) rfl
        | mul _ _ _ | mulhu _ _ _ | divu _ _ _ | remu _ _ _ | mulDiv _ _ _ _
        | addiw _ _ _ | slliw _ _ _ | srliw _ _ _ | sraiw _ _ _
        | addw _ _ _ | subw _ _ _ | sllw _ _ _ | srlw _ _ _ | sraw _ _ _ =>
          exact hReg _ _ _
        | base b =>
          cases b with
          | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
            exact doLoad3_with_walks stf1 wf2 _ _ _ _ _
          | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
            exact doStore3_with_walks stf1 wf2 _ _ _ _
          | jal _ _ | jalr _ _ _ => exact ite_archEq (trap3_with_walks stf1 wf2 _ _) (hReg _ _ _)
          | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
            exact ite_archEq (trap3_with_walks stf1 wf2 _ _) rfl
          | csrrw rd _ csr =>
            exact ite_archEq (trap3_with_walks stf1 wf2 _ _)
              (setPc_archEq (writeCsr3_archEq (writeReg3_with_walks stf1 wf2 rd _) csr _) _)
          | csrrs rd _ csr | csrrc rd _ csr =>
            exact ite_archEq (trap3_with_walks stf1 wf2 _ _)
              (setPc_archEq (ite_archEq (writeCsr3_archEq (writeReg3_with_walks stf1 wf2 rd _) csr _)
                (writeReg3_with_walks stf1 wf2 rd _)) _)
          | csrrwi rd _ csr =>
            exact ite_archEq (trap3_with_walks stf1 wf2 _ _)
              (setPc_archEq (writeCsr3_archEq (writeReg3_with_walks stf1 wf2 rd _) csr _) _)
          | csrrsi rd _ csr | csrrci rd _ csr =>
            exact ite_archEq (trap3_with_walks stf1 wf2 _ _)
              (setPc_archEq (ite_archEq (writeCsr3_archEq (writeReg3_with_walks stf1 wf2 rd _) csr _)
                (writeReg3_with_walks stf1 wf2 rd _)) _)
          | ecall | ebreak | illegal _ => exact trap3_with_walks stf1 wf2 _ _
          | wfi | mret => exact ite_archEq (trap3_with_walks stf1 wf2 _ _) rfl
          | _ => exact hReg _ _ _
  · have hStop2 : ({ s1 with mmuWalks := w2 } : Stage3State).stopped = true := hStop
    simp only [hStop2, ↓reduceIte]; rfl

private theorem archEq_lift_clint {m1 m2 : ClintState} (h : ArchEqModWalks m1.irq.base m2.irq.base)
    (hMie : m1.irq.mie = m2.irq.mie) (hSoft : m1.irq.soft = m2.irq.soft)
    (hMsip : m1.msip = m2.msip) (hCmp : m1.mtimecmp = m2.mtimecmp) (hOff : m1.offset = m2.offset) :
    ClintArchEqModWalks m1 m2 := by
  cases m1 with | mk i1 ms1 mc1 o1 =>
  cases m2 with | mk i2 ms2 mc2 o2 =>
  cases i1 with | mk b1 mie1 s1 =>
  cases i2 with | mk b2 mie2 s2 =>
  dsimp only at h hMie hSoft hMsip hCmp hOff
  subst hMie hSoft hMsip hCmp hOff
  unfold ClintArchEqModWalks
  unfold ArchEqModWalks at h
  rw [h]

private theorem fetchWord_with_walks (st : Stage3State) (w : Nat) :
    Stage3Irq.fetchWord { st with mmuWalks := w } = Stage3Irq.fetchWord st := by
  have hTr : translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1, mmuWalks := w }) st.pc 4 .exec =
      translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec := by
    unfold bumpWalk; split <;> rfl
  unfold Stage3Irq.fetchWord; rw [hTr]

private theorem irqAccess_with_walks (st : Stage3State) (w : Nat) :
    irqAccess { st with mmuWalks := w } = irqAccess st := by
  unfold irqAccess; rw [fetchWord_with_walks]; rfl

private theorem bumpDataWalk_running_with_walks (st : Stage3State) (w : Nat) :
    ArchEqModWalks (bumpDataWalk (running st)) (bumpDataWalk (running { st with mmuWalks := w })) := by
  unfold bumpDataWalk running bumpWalk ArchEqModWalks; split <;> split <;> rfl

private theorem dataAccessOf_with_walks (st : Stage3State) (w : Nat) (ins : Stage3Instr) :
    dataAccessOf { st with mmuWalks := w } ins = dataAccessOf st ins := by
  cases ins with
  | base b => cases b <;> rfl
  | _ => rfl

private theorem translateStage3_with_walks (st : Stage3State) (w : Nat)
    (va : BitVec 64) (width : Nat) (acc : MemAccess) :
    translateStage3 { st with mmuWalks := w } va width acc = translateStage3 st va width acc := by
  unfold translateStage3 sv39WalkStage3 pmpGate; rfl

private theorem clintAccess_with_walks (st : Stage3State) (w : Nat) :
    clintAccess { st with mmuWalks := w } = clintAccess st := by
  unfold clintAccess
  rw [fetchWord_with_walks]
  cases Stage3Irq.fetchWord st with
  | none => rfl
  | some word =>
    dsimp only
    rw [dataAccessOf_with_walks]
    cases dataAccessOf st (decodeStage3 word) with
    | none => rfl
    | some a =>
      have hBd := bumpDataWalk_running_with_walks st w
      have hBdRec := archEq_eq_with hBd
      dsimp only
      rw [hBdRec]
      exact congrArg (fun x => match x with | .ok pa => (clintAt pa a.width).map (a, ·) | _ => none)
        (translateStage3_with_walks (bumpDataWalk (running st)).dataView _ a.va a.width a.acc)

theorem stepClint_archEqModWalks (i : Sample) {m1 m2 : ClintState} (h : ClintArchEqModWalks m1 m2) :
    ClintArchEqModWalks (stepClint i m1) (stepClint i m2) := by
  rw [clintArchEq_eq_with h]
  generalize m2.irq.base.mmuWalks = w2
  let m1' : ClintState := { m1 with irq := { m1.irq with base := { m1.irq.base with mmuWalks := w2 } } }
  have hStarts : m1'.starts i = m1.starts i := rfl
  have hLines : m1'.lines i = m1.lines i := rfl
  have hCa : clintAccess m1'.irq.base = clintAccess m1.irq.base := clintAccess_with_walks m1.irq.base w2
  change ClintArchEqModWalks (stepClint i m1) (stepClint i m1')
  unfold stepClint
  rw [hStarts, hLines, hCa]
  cases (if m1.starts i then clintAccess m1.irq.base else none) with
  | some x =>
    rcases x with ⟨a, r, p⟩
    dsimp only [ClintState.access]
    have hBd := bumpDataWalk_running_with_walks m1.irq.base w2
    have hBdRec := archEq_eq_with hBd
    have hRead : m1'.read i r = m1.read i r := by cases r <;> rfl
    dsimp only [m1'] at hBdRec hRead ⊢
    rw [hRead, hBdRec]
    generalize bumpDataWalk (running m1.irq.base) = bd
    generalize (bumpDataWalk (running { m1.irq.base with mmuWalks := w2 })).mmuWalks = wbd
    split
    · cases r <;> exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
    · apply archEq_lift_clint
      · exact setPc_archEq (writeReg3_with_walks bd wbd _ _) _
      all_goals rfl
  | none =>
    have hTk : m1'.irq.taken (m1.lines i) = m1.irq.taken (m1.lines i) := rfl
    have hPend : m1'.irq.pending (m1.lines i) = m1.irq.pending (m1.lines i) := rfl
    have hHaltEq : m1'.irq.base.halted = m1.irq.base.halted := rfl
    have hIa := irqAccess_with_walks m1.irq.base w2
    dsimp only [stepIrq]
    rw [hHaltEq, hTk, hPend]
    cases hHalt : m1.irq.base.halted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases m1.irq.taken (m1.lines i) with
      | some code =>
        apply archEq_lift_clint
        · unfold enterIrq ArchEqModWalks; rfl
        all_goals rfl
      | none =>
        dsimp only [m1']
        rw [hIa]
        cases irqAccess m1.irq.base with
        | some a =>
          dsimp only [IrqState.access, IrqState.read, IrqState.mip]
          apply archEq_lift_clint
          · exact setPc_archEq (writeReg3_with_walks _ _ _ _) _
          all_goals rfl
        | none =>
          apply archEq_lift_clint
          · exact stepStage3_archEqModWalks (s1 := m1.irq.base) (s2 := { m1.irq.base with mmuWalks := w2 }) rfl
          all_goals rfl
    · simp only [↓reduceIte]
      split
      · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
      · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl

/-! ### Section 3: M-Mode TLB Independence & `sfence.vma` Flush Semantics -/

private theorem translateStage3Tlb_mmode (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess) (hPriv : m.base.privMode = PRIV_M) :
    translateStage3Tlb cfg m va width acc = (pmpGate m.base va va width acc, m) := by
  unfold translateStage3Tlb
  simp only [hPriv, beq_self_eq_true, Bool.true_or, ↓reduceIte]

private theorem dataView_mmode_eq {st : Stage3State} (hPriv : st.privMode = PRIV_M)
    (hMprv : st.mstatus.getLsbD 17 = false) :
    st.dataView = st := by
  cases st
  dsimp only at hPriv hMprv ⊢
  unfold Stage3State.dataView effectivePriv
  simp only [hPriv, hMprv, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem translateDataTlb_mmode (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hPriv : m.base.privMode = PRIV_M) (hMprv : m.base.mstatus.getLsbD 17 = false) :
    translateDataTlb cfg m va width acc = (pmpGate m.base va va width acc, m) := by
  unfold translateDataTlb
  dsimp only
  rw [dataView_mmode_eq hPriv hMprv]
  have hMk : ({ base := m.base, tlb := m.tlb, tlbHits := m.tlbHits } : Stage3TlbState) = m := by
    cases m; rfl
  rw [hMk, translateStage3Tlb_mmode cfg m va width acc hPriv]

private theorem accessFaultAddr3Tlb_mmode (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hPriv : m.base.privMode = PRIV_M) (hMprv : m.base.mstatus.getLsbD 17 = false) :
    accessFaultAddr3Tlb cfg m va width acc = accessFaultAddr3Tlb cfg { m with tlb := [] } va width acc := by
  unfold accessFaultAddr3Tlb
  dsimp only
  rw [dataView_mmode_eq hPriv hMprv]
  have hMk1 : ({ base := m.base, tlb := m.tlb, tlbHits := m.tlbHits } : Stage3TlbState) = m := by
    cases m; rfl
  have hMk2 : ({ base := m.base, tlb := [], tlbHits := m.tlbHits } : Stage3TlbState) = { m with tlb := [] } := rfl
  rw [hMk1, hMk2, translateStage3Tlb_mmode cfg m va 1 acc hPriv,
      translateStage3Tlb_mmode cfg { m with tlb := [] } va 1 acc hPriv]

private theorem doLoad3Tlb_mmode (cfg : TlbConfig) (m1 : Stage3TlbState) (nextPc : BitVec 64)
    (rd : BitVec 5) (va : BitVec 64) (width : Nat) (signed : Bool)
    (hPriv : m1.base.privMode = PRIV_M) (hMprv : m1.base.mstatus.getLsbD 17 = false) :
    (doLoad3Tlb cfg m1 nextPc rd va width signed).base =
      (doLoad3Tlb cfg { m1 with tlb := [] } nextPc rd va width signed).base ∧
    (doLoad3Tlb cfg m1 nextPc rd va width signed).tlb = m1.tlb := by
  refine ⟨?_, ?_⟩
  · unfold doLoad3Tlb
    dsimp only
    rw [translateDataTlb_mmode cfg m1 va width .read hPriv hMprv]
    rw [translateDataTlb_mmode cfg { m1 with tlb := [] } va width .read hPriv hMprv]
    rw [accessFaultAddr3Tlb_mmode cfg m1 va width .read hPriv hMprv]
    dsimp only
    cases pmpGate m1.base va va width .read with
    | pageFault | accessFault | misaligned => rfl
    | ok pa =>
      dsimp only
      split
      · cases loadBytePhys3 m1.base pa <;> rfl
      · cases inDramRange pa 2 <;> rfl
      · cases inDramRange pa 4 <;> rfl
      · cases inDramRange pa 8 <;> rfl
      · rfl
  · rw [doLoad3Tlb_tlb cfg m1 nextPc rd va width signed,
        translateDataTlb_mmode cfg m1 va width .read hPriv hMprv]

private theorem doStore3Tlb_mmode (cfg : TlbConfig) (m1 : Stage3TlbState) (nextPc : BitVec 64)
    (va val : BitVec 64) (width : Nat)
    (hPriv : m1.base.privMode = PRIV_M) (hMprv : m1.base.mstatus.getLsbD 17 = false) :
    (doStore3Tlb cfg m1 nextPc va val width).base =
      (doStore3Tlb cfg { m1 with tlb := [] } nextPc va val width).base ∧
    (doStore3Tlb cfg m1 nextPc va val width).tlb = m1.tlb := by
  refine ⟨?_, ?_⟩
  · unfold doStore3Tlb
    dsimp only
    rw [translateDataTlb_mmode cfg m1 va width .write hPriv hMprv]
    rw [translateDataTlb_mmode cfg { m1 with tlb := [] } va width .write hPriv hMprv]
    rw [accessFaultAddr3Tlb_mmode cfg m1 va width .write hPriv hMprv]
    dsimp only
    cases pmpGate m1.base va va width .write with
    | pageFault | accessFault | misaligned => rfl
    | ok pa =>
      dsimp only
      split
      · cases storeBytePhys3 m1.base pa (val.extractLsb' 0 8) <;> rfl
      · cases inDramRange pa 2 <;> rfl
      · cases inDramRange pa 4 <;> rfl
      · cases inDramRange pa 8 <;> rfl
      · rfl
  · rw [doStore3Tlb_tlb cfg m1 nextPc va val width,
        translateDataTlb_mmode cfg m1 va width .write hPriv hMprv]

/-- In M-mode with `MPRV = 0`, `stepStage3Tlb` produces the exact same architectural state (modulo
    `mmuWalks`) as `stepStage3` regardless of `m.tlb` (even if `m.tlb` is stale or poisoned),
    empties `tlb` to `[]` when executing `sfence.vma x0, x0`, and leaves `tlb` unchanged whenever
    the fetched instruction is not `sfence.vma`. -/
theorem stepStage3Tlb_mmode_refines (cfg : TlbConfig) (m : Stage3TlbState)
    (hPriv : m.base.privMode = PRIV_M)
    (hMprv : m.base.mstatus.getLsbD 17 = false) :
    ArchEqModWalks (stepStage3Tlb cfg m).base (stepStage3 m.base) ∧
    (∀ pcPa, m.base.stopped = false →
      pmpGate { m.base with mcycle := m.base.mcycle + 1 } m.base.pc m.base.pc 4 .exec = .ok pcPa →
      inDramRange pcPa 4 = true →
      decodeStage3 (readU32 m.base.mem pcPa) = .sfenceVma 0#5 0#5 →
      (stepStage3Tlb cfg m).tlb = []) ∧
    ((∀ pcPa, m.base.stopped = false →
      pmpGate { m.base with mcycle := m.base.mcycle + 1 } m.base.pc m.base.pc 4 .exec = .ok pcPa →
      inDramRange pcPa 4 = true →
      ∀ rs1 rs2, decodeStage3 (readU32 m.base.mem pcPa) ≠ .sfenceVma rs1 rs2) →
      (stepStage3Tlb cfg m).tlb = m.tlb) := by
  have hBaseEq : (stepStage3Tlb cfg m).base = (stepStage3Tlb cfg { m with tlb := [] }).base := by
    unfold stepStage3Tlb
    cases hStop : m.base.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
      have hF1 := translateStage3Tlb_mmode cfg m0 m.base.pc 4 .exec hPriv
      have hF2 := translateStage3Tlb_mmode cfg { m0 with tlb := [] } m.base.pc 4 .exec hPriv
      dsimp only [m0] at hF1 hF2
      rw [hF1, hF2]; dsimp only
      cases pmpGate { m.base with mcycle := m.base.mcycle + 1 } m.base.pc m.base.pc 4 .exec with
      | pageFault | accessFault | misaligned => rfl
      | ok pcPa =>
        dsimp only
        split
        · rfl
        · cases decodeStage3 (readU32 m.base.mem pcPa) with
          | sfenceVma _ _ => dsimp only; split <;> rfl
          | base b =>
            cases b with
            | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
              exact (doLoad3Tlb_mmode cfg m0 _ _ _ _ _ hPriv hMprv).1
            | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
              exact (doStore3Tlb_mmode cfg m0 _ _ _ _ hPriv hMprv).1
            | _ => rfl
          | _ => rfl
    · simp only [↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [hBaseEq]
    exact stepStage3Tlb_refines_stepStage3_of_coherent cfg { m with tlb := [] } (tlbCoherent3_nil cfg m.base)
  · intro pcPa hStop hGate hDram hIns
    unfold stepStage3Tlb
    simp only [hStop, Bool.false_eq_true, ↓reduceIte]
    let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
    have hF1 := translateStage3Tlb_mmode cfg m0 m.base.pc 4 .exec hPriv
    dsimp only [m0] at hF1
    rw [hF1]; dsimp only
    rw [hGate]; dsimp only
    simp only [hDram, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hIns]
    have hLegal : sfenceIllegal PRIV_M m.base.mstatus = false := by
      unfold sfenceIllegal; rfl
    simp only [hPriv, hLegal, Bool.false_eq_true, ↓reduceIte]
    rfl
  · intro hNoSf
    unfold stepStage3Tlb
    cases hStop : m.base.stopped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
      have hF1 := translateStage3Tlb_mmode cfg m0 m.base.pc 4 .exec hPriv
      dsimp only [m0] at hF1
      rw [hF1]; dsimp only
      cases hGate : pmpGate { m.base with mcycle := m.base.mcycle + 1 } m.base.pc m.base.pc 4 .exec with
      | pageFault | accessFault | misaligned => rfl
      | ok pcPa =>
        dsimp only
        cases hDram : inDramRange pcPa 4
        · simp only [Bool.not_false, ↓reduceIte]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hIns : decodeStage3 (readU32 m.base.mem pcPa) with
          | sfenceVma rs1 rs2 =>
            exact absurd hIns (hNoSf pcPa hStop hGate hDram rs1 rs2)
          | base b =>
            cases b with
            | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
              exact (doLoad3Tlb_mmode cfg m0 _ _ _ _ _ hPriv hMprv).2
            | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
              exact (doStore3Tlb_mmode cfg m0 _ _ _ _ hPriv hMprv).2
            | _ => rfl
          | _ => rfl
    · simp only [↓reduceIte]

/-- Exact `stepClintTlb` analogue of `stepStage3Tlb_mmode_refines`: in M-mode with `MPRV = 0`,
    `stepClintTlb` agrees with `stepClint` modulo `mmuWalks` regardless of `m.tlb`, empties `tlb`
    to `[]` when executing `sfence.vma x0, x0` (with `starts = true`), and leaves `tlb` unchanged
    whenever the step does not execute `sfence.vma`. -/
theorem stepClintTlb_mmode_refines (cfg : TlbConfig) (i : Sample) (m : ClintTlbState)
    (hPriv : m.clint.irq.base.privMode = PRIV_M)
    (hMprv : m.clint.irq.base.mstatus.getLsbD 17 = false) :
    ClintArchEqModWalks (stepClintTlb cfg i m).clint (stepClint i m.clint) ∧
    (∀ pcPa, m.clint.starts i = true →
      pmpGate { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }
        m.clint.irq.base.pc m.clint.irq.base.pc 4 .exec = .ok pcPa →
      inDramRange pcPa 4 = true →
      decodeStage3 (readU32 m.clint.irq.base.mem pcPa) = .sfenceVma 0#5 0#5 →
      (stepClintTlb cfg i m).tlb = []) ∧
    ((∀ pcPa, m.clint.starts i = true →
      pmpGate { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }
        m.clint.irq.base.pc m.clint.irq.base.pc 4 .exec = .ok pcPa →
      inDramRange pcPa 4 = true →
      ∀ rs1 rs2, decodeStage3 (readU32 m.clint.irq.base.mem pcPa) ≠ .sfenceVma rs1 rs2) →
      (stepClintTlb cfg i m).tlb = m.tlb) := by
  let st := m.clint.irq.base
  let m0 : Stage3TlbState :=
    { base := { st with mcycle := st.mcycle + 1 }, tlb := m.tlb, tlbHits := m.tlbHits }
  have hBw : bumpWalk { st with mcycle := st.mcycle + 1 } = { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; dsimp only [st]; rw [hPriv]; rfl
  have hBumpRun : running st = { st with mcycle := st.mcycle + 1 } := hBw
  have hBumpData : bumpDataWalk (running st) = { st with mcycle := st.mcycle + 1 } := by
    rw [hBumpRun]; unfold bumpDataWalk effectivePriv
    dsimp only [st]; rw [hPriv, hMprv]; rfl
  have hTrM : ∀ s : Stage3State, s.privMode = PRIV_M → ∀ va width acc,
      translateStage3 s va width acc = pmpGate s va va width acc := by
    intro s hs va width acc; unfold translateStage3; simp only [hs, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  have hFwEq : fetchWordTlb cfg m.toStage3Tlb = Stage3Irq.fetchWord st := by
    unfold fetchWordTlb Stage3Irq.fetchWord
    dsimp only [ClintTlbState.toStage3Tlb]
    have hF1 := translateStage3Tlb_mmode cfg m0 st.pc 4 .exec hPriv
    dsimp only [m0, st] at hF1
    rw [hF1, hBw, hTrM { st with mcycle := st.mcycle + 1 } hPriv]; rfl
  have hIaEq : irqAccessTlb cfg m.toStage3Tlb = irqAccess st := by
    unfold irqAccessTlb irqAccess; rw [hFwEq]; rfl
  have hCaEq : clintAccessTlb cfg m = (clintAccess st).map (fun x => (x.1, x.2.1, x.2.2, m0)) := by
    unfold clintAccessTlb clintAccess Stage3Irq.fetchWord
    dsimp only
    have hF1 := translateStage3Tlb_mmode cfg m0 st.pc 4 .exec hPriv
    dsimp only [m0, st] at hF1
    rw [hF1, hBw, hTrM { st with mcycle := st.mcycle + 1 } hPriv, hBumpData,
        dataView_mmode_eq (st := { st with mcycle := st.mcycle + 1 }) hPriv hMprv]
    dsimp only
    cases pmpGate { st with mcycle := st.mcycle + 1 } st.pc st.pc 4 .exec with
    | pageFault | accessFault | misaligned => rfl
    | ok pcPa =>
      dsimp only
      cases hD : inDramRange pcPa 4
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases dataAccessOf st (decodeStage3 (readU32 st.mem pcPa)) with
        | none => rfl
        | some a =>
          dsimp only
          have hD1 := translateDataTlb_mmode cfg m0 a.va a.width a.acc hPriv hMprv
          dsimp only [m0, st] at hD1
          rw [hD1, hTrM { st with mcycle := st.mcycle + 1 } hPriv]
          dsimp only
          cases pmpGate { st with mcycle := st.mcycle + 1 } a.va a.va a.width a.acc with
          | pageFault | accessFault | misaligned => rfl
          | ok pa =>
            dsimp only
            cases clintAt pa a.width with
            | none => rfl
            | some rp => rfl
  have hS3 := stepStage3Tlb_mmode_refines cfg m.toStage3Tlb hPriv hMprv
  refine ⟨?_, ?_, ?_⟩
  · unfold stepClintTlb stepClint
    rw [hCaEq]
    cases hSt : m.clint.starts i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [stepIrqTlb, stepIrq]
      split
      · split
        · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
        · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
      · cases m.clint.irq.taken (m.clint.lines i) with
        | some _ => exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
        | none =>
          rw [hIaEq]
          cases irqAccess st with
          | some _ => exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
          | none => exact archEq_lift_clint hS3.1 rfl rfl rfl rfl rfl
    · simp only [↓reduceIte]
      cases hCa : clintAccess st with
      | some x =>
        rcases x with ⟨a, r, p⟩
        simp only [Option.map_some, ClintTlbState.access, ClintState.access]
        rw [hBumpData]
        split
        · cases r <;> exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
        · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
      | none =>
        simp only [Option.map_none]
        dsimp only [stepIrqTlb, stepIrq]
        split
        · split
          · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
          · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
        · cases m.clint.irq.taken (m.clint.lines i) with
          | some _ => exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
          | none =>
            rw [hIaEq]
            cases irqAccess st with
            | some _ => exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
            | none => exact archEq_lift_clint hS3.1 rfl rfl rfl rfl rfl
  · intro pcPa hStarts hGate hDram hIns
    have hStarts' := hStarts
    unfold ClintState.starts at hStarts'
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hStarts'
    rcases hStarts' with ⟨hHalt, hTaken⟩
    have hFw : Stage3Irq.fetchWord st = some (readU32 st.mem pcPa) := by
      unfold Stage3Irq.fetchWord
      rw [hBw, hTrM { st with mcycle := st.mcycle + 1 } hPriv, hGate]; simp [hDram]
    have hCaNone : clintAccess st = none := by
      unfold clintAccess; rw [hFw]; dsimp only; rw [hIns]; rfl
    have hIaNone : irqAccess st = none := by
      unfold irqAccess; rw [hFw]; dsimp only; rw [hIns]; rfl
    unfold stepClintTlb
    rw [hStarts, hCaEq, hCaNone]
    simp only [↓reduceIte, Option.map_none, stepIrqTlb, hHalt, Bool.false_eq_true, hTaken, hIaEq, hIaNone]
    exact hS3.2.1 pcPa hHalt hGate hDram hIns
  · intro hNoSf
    unfold stepClintTlb
    rw [hCaEq]
    cases hStarts : m.clint.starts i
    · simp only [Bool.false_eq_true, ↓reduceIte, stepIrqTlb]
      unfold ClintState.starts at hStarts
      cases hHalt : m.clint.irq.base.halted
      · simp only [hHalt, Bool.not_false, Bool.true_and, Option.isNone_eq_false_iff,
          Option.isSome_iff_exists] at hStarts
        obtain ⟨code, hCode⟩ := hStarts
        simp only [Bool.false_eq_true, ↓reduceIte, hCode]
      · simp only [↓reduceIte]; split <;> rfl
    · simp only [↓reduceIte]
      cases clintAccess st with
      | some x => rfl
      | none =>
        simp only [Option.map_none, stepIrqTlb]
        have hStarts' := hStarts
        unfold ClintState.starts at hStarts'
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hStarts'
        rcases hStarts' with ⟨hHalt, hTaken⟩
        simp only [hHalt, Bool.false_eq_true, ↓reduceIte, hTaken, hIaEq]
        cases irqAccess st with
        | some _ => rfl
        | none =>
          exact hS3.2.2 (fun pcPa _ hGate hDram rs1 rs2 => hNoSf pcPa hStarts hGate hDram rs1 rs2)

/-! ### Section 4: Coherent Single-Step Refinement, U-Mode Preservation & PMP Defense-in-Depth -/

private theorem tlbCoherent3_of_archEq {cfg : TlbConfig} {s1 s2 : Stage3State} {tlb : List HwTlbEntry}
    (hEq : ArchEqModWalks s1 s2) (hCoh : tlbCoherent3 cfg s1 tlb) :
    tlbCoherent3 cfg s2 tlb := by
  rw [archEq_eq_with hEq]; exact hCoh

private theorem tlbCoherent3_of_dataView {cfg : TlbConfig} {s : Stage3State} {tlb : List HwTlbEntry}
    (hCoh : tlbCoherent3 cfg s.dataView tlb) :
    tlbCoherent3 cfg s tlb := hCoh

private theorem translateDataTlb_preserves_coherent (cfg : TlbConfig) (m : Stage3TlbState)
    (va : BitVec 64) (width : Nat) (acc : MemAccess)
    (hCoh : tlbCoherent3 cfg m.base m.tlb) :
    tlbCoherent3 cfg m.base (translateDataTlb cfg m va width acc).2.tlb := by
  have hTr := translateStage3Tlb_eq_translateStage3_of_coherent cfg
    { m with base := m.base.dataView } va width acc hCoh
  have hBaseEq : ArchEqModWalks
      (translateStage3Tlb cfg { m with base := m.base.dataView } va width acc).2.base m.base.dataView := by
    unfold ArchEqModWalks
    exact congrArg (fun s : Stage3State => { s with mmuWalks := 0 }) hTr.2.2
  exact tlbCoherent3_of_dataView (tlbCoherent3_of_archEq hBaseEq hTr.2.1)

private theorem clintAccessTlb_of_coherent (cfg : TlbConfig) (m : ClintTlbState)
    (hCoh : tlbCoherent3 cfg m.clint.irq.base m.tlb) :
    (clintAccessTlb cfg m = none ↔ clintAccess m.clint.irq.base = none) ∧
    (∀ a r p mData, clintAccessTlb cfg m = some (a, r, p, mData) →
      clintAccess m.clint.irq.base = some (a, r, p) ∧
      ArchEqModWalks mData.base (bumpDataWalk (running m.clint.irq.base)) ∧
      tlbCoherent3 cfg m.clint.irq.base mData.tlb) := by
  let st := m.clint.irq.base
  let m0 : Stage3TlbState :=
    { base := { st with mcycle := st.mcycle + 1 }, tlb := m.tlb, tlbHits := m.tlbHits }
  have hF := translateStage3Tlb_eq_translateStage3_of_coherent cfg m0 st.pc 4 .exec hCoh
  have hFRes : (translateStage3Tlb cfg m0 st.pc 4 .exec).1 =
      translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec := by
    rw [hF.1]; unfold bumpWalk; split <;> rfl
  have hFBase : ArchEqModWalks (translateStage3Tlb cfg m0 st.pc 4 .exec).2.base (running st) := by
    have hM0 := congrArg (fun s : Stage3State => { s with mmuWalks := 0 }) hF.2.2
    unfold ArchEqModWalks running bumpWalk; dsimp only [m0] at hM0
    rw [hM0]; split <;> rfl
  have hFRec := archEq_eq_with hFBase
  unfold clintAccessTlb clintAccess Stage3Irq.fetchWord
  dsimp only
  cases hFT : translateStage3Tlb cfg m0 st.pc 4 .exec with
  | mk fRes mFetch =>
    rw [hFT] at hF hFRes hFBase hFRec
    dsimp only at hF hFRes hFBase hFRec ⊢
    rw [← hFRes]
    cases fRes with
    | pageFault | accessFault | misaligned =>
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ h => by cases h⟩
    | ok pcPa =>
      dsimp only
      cases hDram : inDramRange pcPa 4
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hMemEq : mFetch.base.mem = st.mem := by
          have hM := congrArg Stage3State.mem hF.2.2
          exact hM
        rw [hMemEq]
        cases dataAccessOf st (decodeStage3 (readU32 st.mem pcPa)) with
        | none =>
          exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ h => by cases h⟩
        | some a =>
          dsimp only
          have hCohDv : tlbCoherent3 cfg mFetch.base.dataView mFetch.tlb := hF.2.1
          have hD := translateStage3Tlb_eq_translateStage3_of_coherent cfg
            { mFetch with base := mFetch.base.dataView } a.va a.width a.acc hCohDv
          have hDRes : (translateDataTlb cfg mFetch a.va a.width a.acc).1 =
              translateStage3 (bumpDataWalk (running st)).dataView a.va a.width a.acc := by
            unfold translateDataTlb; dsimp only
            rw [hD.1, hFRec]
            unfold bumpDataWalk Stage3State.dataView; split <;> rfl
          have hDBase : ArchEqModWalks (translateDataTlb cfg mFetch a.va a.width a.acc).2.base
              (bumpDataWalk (running st)) := by
            unfold translateDataTlb ArchEqModWalks; dsimp only
            have hM0 := congrArg (fun s : Stage3State => { s with privMode := mFetch.base.privMode, mmuWalks := 0 }) hD.2.2
            rw [hM0, hFRec]
            unfold bumpDataWalk; split <;> rfl
          have hFEq0 : ArchEqModWalks mFetch.base m0.base := by
            unfold ArchEqModWalks
            exact congrArg (fun s : Stage3State => { s with mmuWalks := 0 }) hF.2.2
          have hDCoh : tlbCoherent3 cfg st (translateDataTlb cfg mFetch a.va a.width a.acc).2.tlb :=
            show tlbCoherent3 cfg m0.base _ from
              tlbCoherent3_of_archEq hFEq0 (translateDataTlb_preserves_coherent cfg mFetch a.va a.width a.acc hF.2.1)
          cases hDT : translateDataTlb cfg mFetch a.va a.width a.acc with
          | mk dRes mData' =>
            rw [hDT] at hDRes hDBase hDCoh
            dsimp only at hDRes hDBase hDCoh ⊢
            rw [← hDRes]
            cases dRes with
            | pageFault | accessFault | misaligned =>
              exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ h => by cases h⟩
            | ok pa =>
              dsimp only
              cases clintAt pa a.width with
              | none => exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ h => by cases h⟩
              | some rp =>
                refine ⟨⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩
                intro a' r' p' mData'' hSome
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSome
                rcases hSome with ⟨rfl, rfl, rfl, rfl⟩
                exact ⟨rfl, hDBase, hDCoh⟩

/-- Whenever `tlbCoherent3` holds, one step of `stepClintTlb` agrees with `stepClint` modulo
    `mmuWalks`. -/
theorem stepClintTlb_refines_stepClint_of_coherent (cfg : TlbConfig) (i : Sample)
    (m : ClintTlbState) (hCoh : tlbCoherent3 cfg m.clint.irq.base m.tlb) :
    ClintArchEqModWalks (stepClintTlb cfg i m).clint (stepClint i m.clint) := by
  let st := m.clint.irq.base
  let m0 : Stage3TlbState :=
    { base := { st with mcycle := st.mcycle + 1 }, tlb := m.tlb, tlbHits := m.tlbHits }
  have hF := translateStage3Tlb_eq_translateStage3_of_coherent cfg m0 st.pc 4 .exec hCoh
  have hFwEq : fetchWordTlb cfg m.toStage3Tlb = Stage3Irq.fetchWord st := by
    unfold fetchWordTlb Stage3Irq.fetchWord
    dsimp only [ClintTlbState.toStage3Tlb]
    have hFRes : (translateStage3Tlb cfg m0 st.pc 4 .exec).1 =
        translateStage3 (bumpWalk { st with mcycle := st.mcycle + 1 }) st.pc 4 .exec := by
      rw [hF.1]; unfold bumpWalk; split <;> rfl
    dsimp only [m0, st] at hFRes
    rw [hFRes]; rfl
  have hIaEq : irqAccessTlb cfg m.toStage3Tlb = irqAccess st := by
    unfold irqAccessTlb irqAccess; rw [hFwEq]; rfl
  have hCa := clintAccessTlb_of_coherent cfg m hCoh
  have hStepIrq : ClintArchEqModWalks (stepIrqTlb cfg (m.clint.lines i) m).clint
      { m.clint with irq := stepIrq (m.clint.lines i) m.clint.irq } := by
    unfold stepIrqTlb stepIrq
    split
    · split
      · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
      · exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
    · cases m.clint.irq.taken (m.clint.lines i) with
      | some _ => exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
      | none =>
        dsimp only
        rw [hIaEq]
        cases irqAccess st with
        | some _ => exact archEq_lift_clint rfl rfl rfl rfl rfl rfl
        | none =>
          exact archEq_lift_clint
            (stepStage3Tlb_refines_stepStage3_of_coherent cfg m.toStage3Tlb hCoh)
            rfl rfl rfl rfl rfl
  unfold stepClintTlb stepClint
  cases hSt : m.clint.starts i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hStepIrq
  · simp only [↓reduceIte]
    cases hCT : clintAccessTlb cfg m with
    | some x =>
      rcases x with ⟨a, r, p, mData⟩
      obtain ⟨hCS, hBaseEq, _⟩ := hCa.2 a r p mData hCT
      rw [hCS]
      dsimp only [ClintTlbState.access, ClintState.access]
      have hPcEq : mData.base.pc = (bumpDataWalk (running m.clint.irq.base)).pc :=
        (congrArg Stage3State.pc (archEq_eq_with hBaseEq)).symm
      split
      · cases r <;> apply archEq_lift_clint <;> first | (dsimp only; rw [hPcEq]; exact setPc_archEq hBaseEq _) | rfl
      · apply archEq_lift_clint
        · dsimp only; rw [hPcEq, archEq_eq_with hBaseEq]
          exact setPc_archEq (writeReg3_with_walks _ _ _ _) _
        all_goals rfl
    | none =>
      rw [hCa.1.mp hCT]
      exact hStepIrq

private theorem tlbCoherent3_transport {cfg : TlbConfig} {s1 s2 : Stage3State} {tlb : List HwTlbEntry}
    (hCoh : tlbCoherent3 cfg s1 tlb) (hSatp : s2.satp = s1.satp)
    (hWalkEq : ∀ va, isCanonicalSv39 va = true →
      sv39WalkCore s2.mem s2.satp va
        (fun a => pmpAllow8Range s2 PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
      sv39WalkCore s1.mem s1.satp va
        (fun a => pmpAllow8Range s1 PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true)) :
    tlbCoherent3 cfg s2 tlb := by
  intro hSv e he va hCan hMatch
  rw [hWalkEq va hCan]
  rw [hSatp] at hSv hMatch
  exact hCoh hSv e he va hCan hMatch

private theorem tlbCoherent3_of_subset {cfg : TlbConfig} {st : Stage3State} {t1 t2 : List HwTlbEntry}
    (hSub : ∀ e ∈ t1, e ∈ t2) (hCoh : tlbCoherent3 cfg st t2) :
    tlbCoherent3 cfg st t1 :=
  fun hSv e he va hCan hMatch => hCoh hSv e (hSub e he) va hCan hMatch

private theorem sfenceVmaTlb_subset (cfg : TlbConfig) (st : Stage3State) (rs1 rs2 : BitVec 5)
    (tlb : List HwTlbEntry) :
    ∀ e ∈ sfenceVmaTlb cfg st rs1 rs2 tlb, e ∈ tlb := by
  intro e he
  unfold sfenceVmaTlb at he
  split at he
  · cases he
  · split at he
    · exact (List.mem_filter.mp he).1
    · split at he
      · exact (List.mem_filter.mp he).1
      · exact (List.mem_filter.mp he).1

private theorem stepStage3Tlb_tlb_coherent_base (cfg : TlbConfig) (m : Stage3TlbState)
    (hCoh : tlbCoherent3 cfg m.base m.tlb) :
    tlbCoherent3 cfg m.base (stepStage3Tlb cfg m).tlb := by
  unfold stepStage3Tlb
  split
  · exact hCoh
  · dsimp only
    let m0 : Stage3TlbState := { m with base := { m.base with mcycle := m.base.mcycle + 1 } }
    have hF := translateStage3Tlb_eq_translateStage3_of_coherent cfg m0 m.base.pc 4 .exec hCoh
    cases hFT : translateStage3Tlb cfg m0 m.base.pc 4 .exec with
    | mk fRes mFetch =>
      rw [hFT] at hF; dsimp only at hF ⊢
      have hFEq : ArchEqModWalks mFetch.base m0.base := by
        unfold ArchEqModWalks
        exact congrArg (fun s : Stage3State => { s with mmuWalks := 0 }) hF.2.2
      have hCohM : tlbCoherent3 cfg m.base mFetch.tlb :=
        show tlbCoherent3 cfg m0.base mFetch.tlb from tlbCoherent3_of_archEq hFEq hF.2.1
      have hCohFetch : tlbCoherent3 cfg mFetch.base mFetch.tlb := hF.2.1
      cases fRes with
      | pageFault | accessFault | misaligned => exact hCohM
      | ok pcPa =>
        dsimp only
        split
        · exact hCohM
        · cases decodeStage3 (readU32 mFetch.base.mem pcPa) with
          | sfenceVma rs1 rs2 =>
            dsimp only
            split
            · exact hCohM
            · exact tlbCoherent3_of_subset (sfenceVmaTlb_subset cfg mFetch.base rs1 rs2 mFetch.tlb) hCohM
          | base b =>
            cases b with
            | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
              rw [doLoad3Tlb_tlb cfg mFetch _ _ _ _ _]
              exact show tlbCoherent3 cfg m0.base _ from
                tlbCoherent3_of_archEq hFEq (translateDataTlb_preserves_coherent cfg mFetch _ _ .read hCohFetch)
            | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
              rw [doStore3Tlb_tlb cfg mFetch _ _ _ _]
              exact show tlbCoherent3 cfg m0.base _ from
                tlbCoherent3_of_archEq hFEq (translateDataTlb_preserves_coherent cfg mFetch _ _ .write hCohFetch)
            | _ => exact hCohM
          | _ => exact hCohM

/-- Single-step coherence preservation on `stepStage3Tlb`: if `tlbCoherent3` holds before a step
    and `stepStage3` preserves `satp` and the policy-free Sv39 walk result for every canonical
    virtual address, then `tlbCoherent3` holds after `stepStage3Tlb` (covering fetch/load/store TLB
    fills, `sfence.vma` invalidations, and traps). -/
theorem stepStage3Tlb_preserves_coherent (cfg : TlbConfig) (m : Stage3TlbState)
    (hCoh : tlbCoherent3 cfg m.base m.tlb)
    (hSatp : (stepStage3 m.base).satp = m.base.satp)
    (hWalkEq : ∀ va, isCanonicalSv39 va = true →
      sv39WalkCore (stepStage3 m.base).mem (stepStage3 m.base).satp va
        (fun a => pmpAllow8Range (stepStage3 m.base) PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
      sv39WalkCore m.base.mem m.base.satp va
        (fun a => pmpAllow8Range m.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true)) :
    tlbCoherent3 cfg (stepStage3Tlb cfg m).base (stepStage3Tlb cfg m).tlb := by
  have hBase := stepStage3Tlb_tlb_coherent_base cfg m hCoh
  have hCohSpec : tlbCoherent3 cfg (stepStage3 m.base) (stepStage3Tlb cfg m).tlb :=
    tlbCoherent3_transport hBase hSatp hWalkEq
  have hRef := stepStage3Tlb_refines_stepStage3_of_coherent cfg m hCoh
  exact tlbCoherent3_of_archEq (by unfold ArchEqModWalks at hRef ⊢; exact hRef.symm) hCohSpec

/-- Single-step coherence preservation on `stepClintTlb`: if `tlbCoherent3` holds before a step
    and `stepClint` preserves `satp` and the policy-free Sv39 walk result for every canonical
    virtual address, then `tlbCoherent3` holds after `stepClintTlb` (covering interrupts, CLINT
    accesses, fetches, loads, stores, `sfence.vma` invalidations, and traps). -/
theorem stepClintTlb_preserves_coherent (cfg : TlbConfig) (i : Sample) (m : ClintTlbState)
    (hCoh : tlbCoherent3 cfg m.clint.irq.base m.tlb)
    (hSatp : (stepClint i m.clint).irq.base.satp = m.clint.irq.base.satp)
    (hWalkEq : ∀ va, isCanonicalSv39 va = true →
      sv39WalkCore (stepClint i m.clint).irq.base.mem (stepClint i m.clint).irq.base.satp va
        (fun a => pmpAllow8Range (stepClint i m.clint).irq.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true) =
      sv39WalkCore m.clint.irq.base.mem m.clint.irq.base.satp va
        (fun a => pmpAllow8Range m.clint.irq.base PRIV_S a 8 PMP_R && inDramRange a 8) (fun _ => true)) :
    tlbCoherent3 cfg (stepClintTlb cfg i m).clint.irq.base (stepClintTlb cfg i m).tlb := by
  have hBase : tlbCoherent3 cfg m.clint.irq.base (stepClintTlb cfg i m).tlb := by
    unfold stepClintTlb
    cases hSt : m.clint.starts i
    · simp only [Bool.false_eq_true, ↓reduceIte, stepIrqTlb]
      split
      · split <;> exact hCoh
      · cases m.clint.irq.taken (m.clint.lines i) with
        | some _ => exact hCoh
        | none =>
          cases irqAccessTlb cfg m.toStage3Tlb with
          | some _ => exact hCoh
          | none => exact stepStage3Tlb_tlb_coherent_base cfg m.toStage3Tlb hCoh
    · simp only [↓reduceIte]
      cases hCT : clintAccessTlb cfg m with
      | some x =>
        rcases x with ⟨a, r, p, mData⟩
        exact ((clintAccessTlb_of_coherent cfg m hCoh).2 a r p mData hCT).2.2
      | none =>
        dsimp only [stepIrqTlb]
        split
        · split <;> exact hCoh
        · cases m.clint.irq.taken (m.clint.lines i) with
          | some _ => exact hCoh
          | none =>
            cases irqAccessTlb cfg m.toStage3Tlb with
            | some _ => exact hCoh
            | none => exact stepStage3Tlb_tlb_coherent_base cfg m.toStage3Tlb hCoh
  have hCohSpec : tlbCoherent3 cfg (stepClint i m.clint).irq.base (stepClintTlb cfg i m).tlb :=
    tlbCoherent3_transport hBase hSatp hWalkEq
  have hRef := stepClintTlb_refines_stepClint_of_coherent cfg i m hCoh
  have hBaseRef : ArchEqModWalks (stepClint i m.clint).irq.base (stepClintTlb cfg i m).clint.irq.base := by
    have h := congrArg (fun c : ClintState => c.irq.base) hRef
    exact h.symm
  exact tlbCoherent3_of_archEq hBaseRef hCohSpec

/-- PMP defense-in-depth on `ClintTlbState`: under `stage3PmpActive` and `privMode ≠ PRIV_M`, even
    with an arbitrary stale or poisoned TLB, translation never returns `.ok pa` in M-mode ROM or
    Secret Vault. -/
theorem translateClintTlb_denies_rom_and_vault (cfg : TlbConfig) (m : ClintTlbState)
    (hPmp : stage3PmpActive m.clint.irq.base) (hNotM : m.clint.irq.base.privMode ≠ PRIV_M)
    (va pa : BitVec 64) (width : Nat) (hWidth : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (acc : MemAccess) (hProt : inMModeRom pa = true ∨ inVault pa = true) :
    (translateStage3Tlb cfg m.toStage3Tlb va width acc).1 ≠ .ok pa :=
  translateStage3Tlb_denies_rom_and_vault cfg m.toStage3Tlb hPmp hNotM va pa width hWidth acc hProt

end PhysProofISA.Stage3ClintTlb
