import PhysProofISA.Stage3Isa

/-!
# PhysProofISA.Sv39Hw — Sv39 translation with every check of the page-table entry

`Sv39Mmu.translateSv39` does not look at `A` and `D` in the entry that maps the page, nor at `mstatus.MXR`. With
`MXR = 0` it accepts more than hardware, so a statement about all accepted translations is stronger for it.
`translateSv39Hw` is the same walk of the same machine with the whole check of the entry (`Stage3Isa.pteAllowsHw`).

- `translateSv39Hw_to_translateSv39`: with `MXR = 0` every address that the strict translation accepts is accepted
  by `translateSv39`, with the same physical address. For stores and fetches `MXR` does not matter. For loads the
  premise is needed (`translateSv39Hw_mxr_counterexample`).
- `translateSv39Hw_accessed_dirty`: a mapped page has `A` set, and `D` if the access is a store.
- `translateStage3_ok_iff_translateSv39Hw`: the strict translation agrees with `Stage3Isa.translateStage3`, the
  function that the lockstep tests compare with the official Sail model, on every machine whose PMP entries 4 to 7
  are off.
-/

namespace PhysProofISA.Sv39Hw

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa

/-- Sv39 translation of the byte at `va` as hardware does it: the walk of `sv39Lookup`, then the check of the entry
    with `SUM`, `MXR`, `A` and `D`, then PMP on the physical address. `st.privMode` is the privilege of the access.
    For a load or store this is the effective privilege (`SecureState.dataView`). -/
def translateSv39Hw (st : SecureState) (va : BitVec 64) (acc : MemAccess) : Option (BitVec 64) :=
  if st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE then
    if pmpAllow st va (accessToPmpMask acc) then some va else none
  else if satpMode st.satp == SATP_MODE_SV39 then
    match sv39Lookup st va with
    | none => none
    | some (pte, pa) =>
      if pteAllowsHw st.privMode st.mstatus pte acc && pmpAllow st pa (accessToPmpMask acc) then some pa else none
  else
    none

/-- What a successful strict translation has checked. Without translation the physical address is `va`. With Sv39 it
    comes from the walk, and the entry passed the whole check. PMP allows the physical address in both cases. -/
theorem translateSv39Hw_spec {st : SecureState} {va pa : BitVec 64} {acc : MemAccess}
    (h : translateSv39Hw st va acc = some pa) :
    pmpAllow st pa (accessToPmpMask acc) = true ∧
    (((st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = true ∧ pa = va) ∨
     ((st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = false ∧ satpMode st.satp = SATP_MODE_SV39 ∧
      ∃ pte, sv39Lookup st va = some (pte, pa) ∧ pteAllowsHw st.privMode st.mstatus pte acc = true)) := by
  unfold translateSv39Hw at h
  cases hB : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE)
  · rw [hB] at h
    cases hS : (satpMode st.satp == SATP_MODE_SV39)
    · rw [hS] at h; cases h
    · rw [hS] at h
      cases hL : sv39Lookup st va with
      | none => rw [hL] at h; cases h
      | some r =>
        obtain ⟨pte, pa'⟩ := r
        rw [hL] at h
        cases hc : (pteAllowsHw st.privMode st.mstatus pte acc && pmpAllow st pa' (accessToPmpMask acc))
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hb := (Bool.and_eq_true _ _).mp hc
          exact ⟨hb.2, .inr ⟨rfl, beq_iff_eq.mp hS, pte, rfl, hb.1⟩⟩
  · rw [hB] at h
    cases hc : pmpAllow st va (accessToPmpMask acc)
    · rw [hc] at h; cases h
    · rw [hc] at h; cases h; exact ⟨hc, .inl ⟨rfl, rfl⟩⟩

/-- PMP allows every physical address that the strict translation returns. -/
theorem translateSv39Hw_implies_pmpAllow {st : SecureState} {va pa : BitVec 64} {acc : MemAccess}
    (h : translateSv39Hw st va acc = some pa) : pmpAllow st pa (accessToPmpMask acc) = true :=
  (translateSv39Hw_spec h).1

/-! ### The strict translation accepts less than `translateSv39` -/

/-- Without `MXR`, or for a store or a fetch, the whole check of the entry contains the check of `translateSv39`. -/
theorem pteAllowsHw_to_pteAllowsAccess {priv : BitVec 2} {mstatus pte : BitVec 64} {acc : MemAccess}
    (hMxr : acc = .read → mstatus.getLsbD 19 = false) (h : pteAllowsHw priv mstatus pte acc = true) :
    pteAllowsAccess priv (mstatus.getLsbD 18) pte acc = true := by
  have hNo : pteMxrRead priv mstatus pte acc = false := by
    cases acc with
    | read => simp only [pteMxrRead, hMxr rfl, Bool.false_and]
    | write => rfl
    | exec => rfl
  unfold pteAllowsHw at h
  rw [hNo, Bool.or_false, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.1.1

/-- With `MXR = 0` every address that the strict translation accepts is accepted by `translateSv39` with the `SUM` of
    `mstatus`, and the physical address is the same. The premise is only about loads. -/
theorem translateSv39Hw_to_translateSv39 {st : SecureState} {va pa : BitVec 64} {acc : MemAccess}
    (hMxr : acc = .read → st.mstatus.getLsbD 19 = false) (h : translateSv39Hw st va acc = some pa) :
    translateSv39 st (st.mstatus.getLsbD 18) va acc = some pa := by
  obtain ⟨hPmp, ⟨hB, rfl⟩ | ⟨hB, hSv, pte, hL, hA⟩⟩ := translateSv39Hw_spec h
  · unfold translateSv39; rw [hB, hPmp]; rfl
  · unfold translateSv39 sv39Walk
    rw [hB, hSv, hL]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, pteAllowsHw_to_pteAllowsAccess hMxr hA, hPmp,
      Bool.and_self]

theorem translateSv39Hw_write_to_translateSv39 {st : SecureState} {va pa : BitVec 64}
    (h : translateSv39Hw st va .write = some pa) :
    translateSv39 st (st.mstatus.getLsbD 18) va .write = some pa :=
  translateSv39Hw_to_translateSv39 nofun h

theorem translateSv39Hw_exec_to_translateSv39 {st : SecureState} {va pa : BitVec 64}
    (h : translateSv39Hw st va .exec = some pa) :
    translateSv39 st (st.mstatus.getLsbD 18) va .exec = some pa :=
  translateSv39Hw_to_translateSv39 nofun h

/-! ### `A` and `D` -/

private theorem sv39Lookup_mode {st : SecureState} {va : BitVec 64} {r : BitVec 64 × BitVec 64}
    (h : sv39Lookup st va = some r) : satpMode st.satp = SATP_MODE_SV39 := by
  unfold sv39Lookup at h
  split at h
  · cases h
  · rename_i hc
    rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hc
    exact bne_eq_false_iff_eq.mp hc.2

/-- Under Sv39 every translated address has an entry with `A` set, and with `D` set if the access is a store. -/
theorem translateSv39Hw_accessed_dirty {st : SecureState} {va pa : BitVec 64} {acc : MemAccess}
    (hNotM : st.privMode ≠ PRIV_M) (hMode : satpMode st.satp = SATP_MODE_SV39)
    (h : translateSv39Hw st va acc = some pa) :
    ∃ pte, sv39Lookup st va = some (pte, pa) ∧ pteA pte = true ∧ (acc = .write → pteD pte = true) := by
  obtain ⟨_, ⟨hB, _⟩ | ⟨_, _, pte, hL, hA⟩⟩ := translateSv39Hw_spec h
  · rw [beq_false_of_ne hNotM, hMode] at hB; cases hB
  · unfold pteAllowsHw at hA
    rw [Bool.and_eq_true, Bool.and_eq_true] at hA
    exact ⟨pte, hL, hA.1.2, fun hw => by subst hw; exact hA.2⟩

/-- A page whose entry has `A = 0` cannot be used at all. -/
theorem translateSv39Hw_refuses_not_accessed {st : SecureState} {va pte pa : BitVec 64} (acc : MemAccess)
    (hNotM : st.privMode ≠ PRIV_M) (hL : sv39Lookup st va = some (pte, pa)) (hA : pteA pte = false) :
    translateSv39Hw st va acc = none := by
  cases h : translateSv39Hw st va acc with
  | none => rfl
  | some pa' =>
    obtain ⟨pte', hL', hA', _⟩ := translateSv39Hw_accessed_dirty hNotM (sv39Lookup_mode hL) h
    rw [hL] at hL'; cases hL'; rw [hA] at hA'; cases hA'

/-- A page whose entry has `D = 0` cannot be written. -/
theorem translateSv39Hw_refuses_store_not_dirty {st : SecureState} {va pte pa : BitVec 64}
    (hNotM : st.privMode ≠ PRIV_M) (hL : sv39Lookup st va = some (pte, pa)) (hD : pteD pte = false) :
    translateSv39Hw st va .write = none := by
  cases h : translateSv39Hw st va .write with
  | none => rfl
  | some pa' =>
    obtain ⟨pte', hL', _, hD'⟩ := translateSv39Hw_accessed_dirty hNotM (sv39Lookup_mode hL) h
    rw [hL] at hL'; cases hL'; rw [hD] at hD'; cases hD' rfl

/-! ### Examples -/

/-- U-mode with `MXR = 1`, all of memory open in PMP, and four 1 GiB pages at `0x8000_0000`: the first only
    executable, the second readable and writable without `A`, the third without `D`, the fourth with both. -/
def exampleState : SecureState :=
  { mem :=
      writeU64 (writeU64 (writeU64 (writeU64 (fun _ => 0#8)
        0x80004000#64 (mkSv39Pte 0x80000#44 (PTE_V ||| PTE_X ||| PTE_U ||| PTE_A)))
        0x80004008#64 (mkSv39Pte 0x80000#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U)))
        0x80004010#64 (mkSv39Pte 0x80000#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U ||| PTE_A)))
        0x80004018#64 (mkSv39Pte 0x80000#44 (PTE_V ||| PTE_R ||| PTE_W ||| PTE_U ||| PTE_A ||| PTE_D))
    pmpcfg0  := 0x1F#64
    pmpaddr0 := 0x003FFFFFFFFFFFFF#64
    satp     := 0x8000000000080004#64
    mstatus  := 0x0000000A00080000#64
    privMode := PRIV_U }

/-- With `MXR = 1` a load from a page that is only executable is accepted by the strict translation and refused by
    `translateSv39`, whatever `SUM` is. `translateSv39Hw_to_translateSv39` therefore needs `MXR = 0` for loads. -/
theorem translateSv39Hw_mxr_counterexample :
    ∃ (st : SecureState) (va pa : BitVec 64), st.mstatus.getLsbD 19 = true ∧
      translateSv39Hw st va .read = some pa ∧ ∀ sum, translateSv39 st sum va .read = none :=
  ⟨exampleState, 0x3000#64, 0x80003000#64, by decide⟩

/-- The two functions differ on `A` and `D`: `translateSv39` accepts a load from a page without `A` and a store to a
    page without `D`; the strict translation refuses both and accepts the same accesses to a page with both bits. -/
theorem translateSv39Hw_stricter_example :
    translateSv39 exampleState false 0x40003000#64 .read = some 0x80003000#64 ∧
    translateSv39Hw exampleState 0x40003000#64 .read = none ∧
    translateSv39 exampleState false 0x80003000#64 .write = some 0x80003000#64 ∧
    translateSv39Hw exampleState 0x80003000#64 .write = none ∧
    translateSv39Hw exampleState 0x80003000#64 .read = some 0x80003000#64 ∧
    translateSv39Hw exampleState 0xC0003000#64 .write = some 0x80003000#64 := by
  decide

/-! ### Agreement with `translateStage3` -/

/-- The parts of the state that a translation reads are the same in both machines. `pmpaddr4` to `pmpaddr7` exist
    only in `Stage3State`. -/
structure SameMmu (s : SecureState) (st : Stage3State) : Prop where
  mem      : s.mem = st.mem
  satp     : s.satp = st.satp
  privMode : s.privMode = st.privMode
  mstatus  : s.mstatus = st.mstatus
  pmpcfg0  : s.pmpcfg0 = st.pmpcfg0
  pmpaddr0 : s.pmpaddr0 = st.pmpaddr0
  pmpaddr1 : s.pmpaddr1 = st.pmpaddr1
  pmpaddr2 : s.pmpaddr2 = st.pmpaddr2
  pmpaddr3 : s.pmpaddr3 = st.pmpaddr3

/-- The two machines also agree in the view that loads and stores use, with the effective privilege. -/
theorem SameMmu.dataView {s : SecureState} {st : Stage3State} (h : SameMmu s st) : SameMmu s.dataView st.dataView :=
  { h with privMode := by unfold SecureState.dataView Stage3State.dataView; rw [h.privMode, h.mstatus] }

/-- PMP entries 4 to 7 are off (address mode `OFF`). The other bits of their configuration bytes do not matter. -/
def PmpHiOff (pmpcfg0 : BitVec 64) : Prop :=
  ∀ i : Fin 4, (pmpcfg0.extractLsb' (32 + 8 * i.val) 8 >>> 3) &&& 3#8 = 0#8

example : PmpHiOff STAGE1_PMPCFG0 ∧ PmpHiOff STAGE2B_PMPCFG0 := by unfold PmpHiOff; decide

private theorem pmpEntryMatch_off {cfg : BitVec 8} (h : (cfg >>> 3) &&& 3#8 = 0#8) (p c a : BitVec 64) :
    pmpEntryMatch cfg p c a = false := by
  unfold pmpEntryMatch; dsimp only; rw [h]; rfl

private theorem PmpHiOff.no_match {cfg : BitVec 64} (h : PmpHiOff cfg) (p c a : BitVec 64) :
    pmpEntryMatch (cfg.extractLsb' 32 8) p c a = false ∧ pmpEntryMatch (cfg.extractLsb' 40 8) p c a = false ∧
    pmpEntryMatch (cfg.extractLsb' 48 8) p c a = false ∧ pmpEntryMatch (cfg.extractLsb' 56 8) p c a = false :=
  ⟨pmpEntryMatch_off (h 0) p c a, pmpEntryMatch_off (h 1) p c a, pmpEntryMatch_off (h 2) p c a,
    pmpEntryMatch_off (h 3) p c a⟩

private theorem pmpAllow8_same {s : SecureState} {st : Stage3State} (hS : SameMmu s st) (hOff : PmpHiOff st.pmpcfg0)
    (a : BitVec 64) (m : BitVec 8) : pmpAllow8 st st.privMode a m = pmpAllow s a m := by
  unfold pmpAllow8 pmpAllow8Raw pmpAllow pmpAllowRaw
  dsimp only
  rw [hS.privMode, hS.pmpcfg0, hS.pmpaddr0, hS.pmpaddr1, hS.pmpaddr2, hS.pmpaddr3,
    (hOff.no_match _ _ _).1, (hOff.no_match _ _ _).2.1, (hOff.no_match _ _ _).2.2.1, (hOff.no_match _ _ _).2.2.2]
  rfl

private theorem pmpAllow8_walk {s : SecureState} {st : Stage3State} (hS : SameMmu s st) (hOff : PmpHiOff st.pmpcfg0)
    (hNotM : s.privMode ≠ PRIV_M) (a : BitVec 64) (m : BitVec 8) : pmpAllow8 st PRIV_S a m = pmpAllow s a m := by
  rw [← pmpAllow8_same hS hOff]
  have hP : ∀ cfg, pmpCheckCfg PRIV_S cfg m = pmpCheckCfg st.privMode cfg m := fun cfg => by
    unfold pmpCheckCfg; rw [← hS.privMode, beq_false_of_ne hNotM]; rfl
  unfold pmpAllow8 pmpAllow8Raw
  dsimp only
  simp only [hP]
  rw [← hS.privMode, beq_false_of_ne hNotM]; rfl

private theorem pmpSplitsDword8_same {s : SecureState} {st : Stage3State} (hS : SameMmu s st)
    (hOff : PmpHiOff st.pmpcfg0) (a : BitVec 64) : pmpSplitsDword8 st a = pmpSplitsDword s a := by
  have hF : ∀ x, pmpFirstMatch8 st.pmpcfg0 st.pmpaddr0 st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5
      st.pmpaddr6 st.pmpaddr7 x = pmpFirstMatch s.pmpcfg0 s.pmpaddr0 s.pmpaddr1 s.pmpaddr2 s.pmpaddr3 x := fun x => by
    unfold pmpFirstMatch8 pmpFirstMatch
    rw [hS.pmpcfg0, hS.pmpaddr0, hS.pmpaddr1, hS.pmpaddr2, hS.pmpaddr3,
      (hOff.no_match _ _ _).1, (hOff.no_match _ _ _).2.1, (hOff.no_match _ _ _).2.2.1, (hOff.no_match _ _ _).2.2.2]
    rfl
  unfold pmpSplitsDword8 pmpSplitsDword
  dsimp only
  rw [hF, hF]

/-- PMP decides the read of a page-table entry in the same way in both machines. -/
private theorem pteRead_same {s : SecureState} {st : Stage3State} (hS : SameMmu s st) (hOff : PmpHiOff st.pmpcfg0)
    (hNotM : s.privMode ≠ PRIV_M) (a : BitVec 64) :
    pmpAllow8Range st PRIV_S a 8 PMP_R = pmpAllowRange s a 8 PMP_R := by
  simp only [pmpAllow8Range, pmpAllowRange, pmpAllow8_walk hS hOff hNotM, pmpSplitsDword8_same hS hOff]

/-- `t` is the result of a walk with the check of the entry, `o` the result of the walk without it. -/
private def WalkRel (ok : BitVec 64 → Bool) (t : TransResult) (o : Option (BitVec 64 × BitVec 64)) : Prop :=
  ∀ pa, t = .ok pa ↔ ∃ pte, o = some (pte, pa) ∧ ok pte = true

private theorem WalkRel.fault {ok : BitVec 64 → Bool} {t : TransResult} (h : ∀ pa, t ≠ .ok pa) : WalkRel ok t none :=
  fun pa => ⟨fun h' => absurd h' (h pa), nofun⟩

private theorem WalkRel.leaf (ok : BitVec 64 → Bool) (pte pa : BitVec 64) :
    WalkRel ok (if !ok pte then .pageFault else .ok pa) (some (pte, pa)) := fun pa' => by
  cases h : ok pte
  · exact ⟨nofun, fun ⟨_, h1, h2⟩ => by cases h1; rw [h] at h2; cases h2⟩
  · exact ⟨fun h1 => by cases h1; exact ⟨pte, rfl, h⟩, fun ⟨_, h1, _⟩ => by cases h1; rfl⟩

private theorem WalkRel.ite {ok : BitVec 64 → Bool} {b b' : Bool} {t t' : TransResult}
    {o o' : Option (BitVec 64 × BitVec 64)} (hb : b = b') (h : WalkRel ok t o) (h' : WalkRel ok t' o') :
    WalkRel ok (if b then t else t') (if b' then o else o') := by
  subst hb; cases b
  · exact h'
  · exact h

private theorem WalkRel.skip {ok : BitVec 64 → Bool} {b : Bool} {t t' : TransResult}
    {o : Option (BitVec 64 × BitVec 64)} (hb : b = false) (h : WalkRel ok t' o) :
    WalkRel ok (if b then t else t') o := by
  subst hb; exact h

private theorem WalkRel.fault_ite {ok : BitVec 64 → Bool} {b : Bool} {t : TransResult} (hb : b = true) :
    WalkRel ok (if b then .accessFault else t) none := by
  subst hb; exact .fault nofun

private theorem WalkRel.bare {b : Bool} {t : TransResult} {va : BitVec 64} (hb : b = true) :
    WalkRel (fun _ => true) (if b then .ok va else t) (some (0#64, va)) := by
  subst hb; exact .leaf (fun _ => true) _ _

/-- The final checks of `translateStage3` on one byte are the PMP check alone: one byte never crosses a page. -/
private theorem gate_iff {allow : BitVec 64 → Bool} {gate : BitVec 64 → TransResult} {ok : BitVec 64 → Bool}
    {t : TransResult} {o : Option (BitVec 64 × BitVec 64)} (pa : BitVec 64) :
    WalkRel ok t o → (∀ p, gate p = if allow p then .ok p else .accessFault) →
    ((match t with
      | .ok p => gate p
      | .pageFault => .pageFault
      | .accessFault => .accessFault
      | .misaligned => .misaligned) = .ok pa ↔
    (match o with
      | none => none
      | some (pte, p) => if ok pte && allow p then some p else none) = some pa) := by
  intro hW hG
  cases o with
  | none => cases t with
    | ok p => obtain ⟨_, h, _⟩ := (hW p).mp rfl; cases h
    | _ => exact ⟨nofun, nofun⟩
  | some r =>
    obtain ⟨pte, p⟩ := r
    cases hk : ok pte
    · cases t with
      | ok q => obtain ⟨_, h1, h2⟩ := (hW q).mp rfl; cases h1; rw [hk] at h2; cases h2
      | _ => simp only [hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    · rw [(hW p).mpr ⟨pte, rfl, hk⟩]
      simp only [hG, hk, Bool.true_and]
      cases allow p <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, TransResult.ok.injEq, Option.some.injEq]

/-- **The strict translation is the translation of the model that is tested against Sail.** For the same memory, `satp`,
    privilege, `mstatus` and PMP entries 0 to 3, and with entries 4 to 7 off, `translateStage3` accepts the byte at `va`
    exactly if the strict translation does, with the same physical address. -/
theorem translateStage3_ok_iff_translateSv39Hw {s : SecureState} {st : Stage3State} (hS : SameMmu s st)
    (hOff : PmpHiOff st.pmpcfg0) (va pa : BitVec 64) (acc : MemAccess) :
    translateStage3 st va 1 acc = .ok pa ↔ translateSv39Hw s va acc = some pa := by
  have hNoCross : crossesPageSv39 st va 1 = false := by
    unfold crossesPageSv39; rw [decide_eq_false (by omega), Bool.and_false]
  have hAllow : ∀ p m, pmpAllow8Range st st.privMode p 1 m = pmpAllow s p m := pmpAllow8_same hS hOff
  have hGate : ∀ p, (if crossesPageSv39 st va 1 then
        if pmpAllow8 st st.privMode p (accessToPmpMask acc) then TransResult.misaligned else .accessFault
      else if pmpAllow8Range st st.privMode p 1 (accessToPmpMask acc) then .ok p else .accessFault) =
      if pmpAllow s p (accessToPmpMask acc) then .ok p else .accessFault := fun p => by
    rw [hNoCross, hAllow]; rfl
  unfold translateStage3 translateSv39Hw
  cases hB : (s.privMode == PRIV_M || satpMode s.satp == SATP_MODE_BARE)
  · have hNotM : s.privMode ≠ PRIV_M := fun h => by rw [h] at hB; cases hB
    have hB' : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = false := by
      rw [← hS.privMode, ← hS.satp]; exact hB
    have hPte := pteRead_same hS hOff hNotM
    cases hMode : (satpMode s.satp == SATP_MODE_SV39)
    · refine gate_iff (o := none) (ok := fun _ => true) pa ?_ hGate
      refine WalkRel.skip hB' (WalkRel.fault_ite ?_)
      rw [← hS.satp, bne, hMode]; rfl
    · refine gate_iff (ok := fun pte => pteAllowsHw s.privMode s.mstatus pte acc) pa ?_ hGate
      unfold sv39Lookup
      rw [hS.mem, hS.satp, hS.privMode, hS.mstatus]
      refine WalkRel.skip hB' (WalkRel.skip (by rw [bne, ← hS.satp, hMode]; rfl) ?_)
      refine WalkRel.ite (by rw [bne, ← hS.satp, hMode]; exact (Bool.or_false _).symm) (.fault nofun) ?_
      refine WalkRel.ite (by rw [hPte]) (.fault nofun) ?_
      refine WalkRel.ite rfl (.fault nofun) ?_
      refine WalkRel.ite rfl (WalkRel.ite rfl (.fault nofun) (.leaf _ _ _)) ?_
      refine WalkRel.ite (by rw [hPte]) (.fault nofun) ?_
      refine WalkRel.ite rfl (.fault nofun) ?_
      refine WalkRel.ite rfl (WalkRel.ite rfl (.fault nofun) (.leaf _ _ _)) ?_
      refine WalkRel.ite (by rw [hPte]) (.fault nofun) ?_
      exact WalkRel.ite rfl (.fault nofun) (.leaf _ _ _)
  · refine gate_iff (o := some (0#64, va)) (ok := fun _ => true) pa ?_ hGate
    exact WalkRel.bare (by rw [← hS.privMode, ← hS.satp]; exact hB)

/-- Each byte of an access that `translateStage3` accepts is accepted by the strict translation. -/
theorem translateStage3_ok_to_translateSv39Hw {s : SecureState} {st : Stage3State} (hS : SameMmu s st)
    (hOff : PmpHiOff st.pmpcfg0) {va pa : BitVec 64} {width : Nat} {acc : MemAccess}
    (hW : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8) (h : translateStage3 st va width acc = .ok pa)
    (k : Nat) (hk : k < width) :
    translateSv39Hw s (va + BitVec.ofNat 64 k) acc = some (pa + BitVec.ofNat 64 k) :=
  (translateStage3_ok_iff_translateSv39Hw hS hOff _ _ acc).mp (translateStage3_ok_bytewise st va pa width acc h hW k hk)

end PhysProofISA.Sv39Hw
