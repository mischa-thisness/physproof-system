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
  sorry

theorem runStage3Tlb_add (cfg : TlbConfig) (i k : Nat) (m : Stage3TlbState) :
    runStage3Tlb cfg (i + k) m = runStage3Tlb cfg k (runStage3Tlb cfg i m) := by
  sorry

/-! ### Section 2: `tlbHits` Monotonicity & Walk-Counter Congruence (`ClintArchEqModWalks`) -/

/-- Architectural equivalence on `ClintState` modulo the page-table walk counter `mmuWalks`. -/
def ClintArchEqModWalks (a b : ClintState) : Prop :=
  { a with irq := { a.irq with base := { a.irq.base with mmuWalks := 0 } } } =
  { b with irq := { b.irq with base := { b.irq.base with mmuWalks := 0 } } }

theorem stepStage3Tlb_tlbHits_mono (cfg : TlbConfig) (m : Stage3TlbState) :
    m.tlbHits ≤ (stepStage3Tlb cfg m).tlbHits := by
  sorry

theorem runStage3Tlb_tlbHits_mono (cfg : TlbConfig) (n : Nat) (m : Stage3TlbState) :
    m.tlbHits ≤ (runStage3Tlb cfg n m).tlbHits := by
  sorry

theorem stepClintTlb_tlbHits_mono (cfg : TlbConfig) (i : Sample) (m : ClintTlbState) :
    m.tlbHits ≤ (stepClintTlb cfg i m).tlbHits := by
  sorry

theorem runClintTlb_tlbHits_mono (cfg : TlbConfig) (n : Nat) (smps : Nat → Sample)
    (m : ClintTlbState) :
    m.tlbHits ≤ (runClintTlb cfg n smps m).tlbHits := by
  sorry

theorem stepStage3_archEqModWalks {s1 s2 : Stage3State} (h : ArchEqModWalks s1 s2) :
    ArchEqModWalks (stepStage3 s1) (stepStage3 s2) := by
  sorry

theorem stepClint_archEqModWalks (i : Sample) {m1 m2 : ClintState} (h : ClintArchEqModWalks m1 m2) :
    ClintArchEqModWalks (stepClint i m1) (stepClint i m2) := by
  sorry

/-! ### Section 3: M-Mode TLB Independence & `sfence.vma` Flush Semantics -/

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
  sorry

/-- Exact `stepClintTlb` analogue of `stepStage3Tlb_mmode_refines`: in M-mode with `MPRV = 0`,
    `stepClintTlb` agrees with `stepClint` modulo `mmuWalks` regardless of `m.tlb`, empties `tlb`
    to `[]` when executing `sfence.vma x0, x0` (with `starts = true` and `trapped = false`), and
    leaves `tlb` unchanged whenever the step does not execute `sfence.vma`. -/
theorem stepClintTlb_mmode_refines (cfg : TlbConfig) (i : Sample) (m : ClintTlbState)
    (hPriv : m.clint.irq.base.privMode = PRIV_M)
    (hMprv : m.clint.irq.base.mstatus.getLsbD 17 = false) :
    ClintArchEqModWalks (stepClintTlb cfg i m).clint (stepClint i m.clint) ∧
    (∀ pcPa, m.clint.starts i = true → m.clint.irq.base.trapped = false →
      pmpGate { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }
        m.clint.irq.base.pc m.clint.irq.base.pc 4 .exec = .ok pcPa →
      inDramRange pcPa 4 = true →
      decodeStage3 (readU32 m.clint.irq.base.mem pcPa) = .sfenceVma 0#5 0#5 →
      (stepClintTlb cfg i m).tlb = []) ∧
    ((∀ pcPa, m.clint.starts i = true → m.clint.irq.base.trapped = false →
      pmpGate { m.clint.irq.base with mcycle := m.clint.irq.base.mcycle + 1 }
        m.clint.irq.base.pc m.clint.irq.base.pc 4 .exec = .ok pcPa →
      inDramRange pcPa 4 = true →
      ∀ rs1 rs2, decodeStage3 (readU32 m.clint.irq.base.mem pcPa) ≠ .sfenceVma rs1 rs2) →
      (stepClintTlb cfg i m).tlb = m.tlb) := by
  sorry

/-! ### Section 4: Coherent Single-Step Refinement, U-Mode Preservation & PMP Defense-in-Depth -/

/-- Whenever `tlbCoherent3` holds, one step of `stepClintTlb` agrees with `stepClint` modulo
    `mmuWalks`. -/
theorem stepClintTlb_refines_stepClint_of_coherent (cfg : TlbConfig) (i : Sample)
    (m : ClintTlbState) (hCoh : tlbCoherent3 cfg m.clint.irq.base m.tlb) :
    ClintArchEqModWalks (stepClintTlb cfg i m).clint (stepClint i m.clint) := by
  sorry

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
  sorry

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
  sorry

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
