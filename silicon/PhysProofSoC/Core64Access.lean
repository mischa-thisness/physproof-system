import PhysProofSoC.Core64Mmu

/-!
# PhysProofSoC.Core64Access — loads and stores after the translation of their address

`Placed` says that the processor, in the phase `exec`, has the physical address `pa` of the access at `va`. From there on memory
protection decides as in the model (`placed_checked`), and an access that reaches the next page is refused
(`placed_crossing`). `access_result` puts the translation in front.
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State}

/-! ### The model -/

/-- The page offset is not translated. -/
theorem leafAddr_low (e va : BitVec 64) (l : Nat) : ((leafAddr e va l).zeroExtend 64).extractLsb' 0 12 = va.extractLsb' 0 12 := by
  have h (x : BitVec 44) (y : BitVec 12) : ((x ++ y : BitVec (44 + 12)).zeroExtend 64).extractLsb' 0 12 = y := by
    have := x.isLt; have := y.isLt
    rw [← BitVec.toNat_inj, toNat_part]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, toNat_cat]; omega
  unfold leafAddr; split <;> exact h _ _

theorem walkFrom_low {va pa : BitVec 64} {acc : MemAccess} {l : Nat} {table : BitVec 44}
    (h : walkFrom st va acc l table = .ok pa) : pa.extractLsb' 0 12 = va.extractLsb' 0 12 := by
  induction l generalizing table with
  | zero =>
    unfold walkFrom walkLevel at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> cases h
    exact leafAddr_low _ _ _
  | succ l ih =>
    unfold walkFrom walkLevel at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h
    · cases h; exact leafAddr_low _ _ _
    · exact ih h

theorem place_low {va pa : BitVec 64} {acc : MemAccess} (h : place st va acc = .ok pa) :
    pa.extractLsb' 0 12 = va.extractLsb' 0 12 := by
  unfold place at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · exact walkFrom_low h

theorem low_mod {a b : BitVec 64} (h : a.extractLsb' 0 12 = b.extractLsb' 0 12) : a.toNat % 4096 = b.toNat % 4096 := by
  have := congrArg BitVec.toNat h
  rw [toNat_part, toNat_part] at this; omega

theorem low_align {a b : BitVec 64} (h : a.extractLsb' 0 12 = b.extractLsb' 0 12) {n : Nat} (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    (a &&& BitVec.ofNat 64 n == 0#64) = (b &&& BitVec.ofNat 64 n == 0#64) := by
  have e (x : BitVec 64) : (x &&& BitVec.ofNat 64 n == 0#64) = ((x.extractLsb' 0 12).extractLsb' 0 3 &&& BitVec.ofNat 3 n == 0#3) := by
    have : (x.extractLsb' 0 12).extractLsb' 0 3 = x.extractLsb' 0 3 := by
      rw [← BitVec.toNat_inj, toNat_part, toNat_part, toNat_part]; omega
    rw [this]
    rcases hn with rfl | rfl | rfl | rfl
    · exact and_low x 0#3
    · exact and_low x 1#3
    · exact and_low x 3#3
    · exact and_low x 7#3
  rw [e, e, h]

/-- The mode of the data. -/
abbrev dataMode (st : Stage3State) : BitVec 2 := effectivePriv st.privMode st.mstatus

/-- PMP allows the access. -/
abbrev dataOk (st : Stage3State) (a : BitVec 64) (n : Nat) (acc : MemAccess) : Bool :=
  pmpAllow8Range st (dataMode st) a n (accessToPmpMask acc)

/-- `mtval` if it does not. -/
abbrev dataFault (st : Stage3State) (va pa : BitVec 64) (n : Nat) (acc : MemAccess) : BitVec 64 :=
  accessFaultAddr (pmpAllow8 st (dataMode st) · (accessToPmpMask acc)) va pa n

/-- The access reaches the next page. -/
abbrev dataCrosses (st : Stage3State) (va : BitVec 64) (n : Nat) : Bool := crossesPageSv39 st.dataView va n

theorem crosses_direct {va : BitVec 64} {n : Nat} (h : isDirect st = true) : crossesPageSv39 st va n = false := by
  unfold isDirect at h; unfold crossesPageSv39
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
  rcases h with h | h
  · rw [h, show (PRIV_M != PRIV_M) = false from rfl, Bool.false_and, Bool.false_and]
  · rw [h, show (SATP_MODE_BARE == SATP_MODE_SV39) = false from rfl, Bool.and_false, Bool.false_and]

theorem crosses_paged (hl : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39) {va : BitVec 64} {n : Nat}
    (h : isDirect st = false) : crossesPageSv39 st va n = decide (4096 < va.toNat % 4096 + n) := by
  unfold isDirect at h; unfold crossesPageSv39
  rw [Bool.or_eq_false_iff] at h
  have h2 := beq_eq_false_iff_ne.mp h.2
  rw [bne, h.1, hl.resolve_left h2]; rfl

theorem translate_placed (hl : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39) {va pa : BitVec 64}
    {acc : MemAccess} (h : place st.dataView va acc = .ok pa) (n : Nat) : translateStage3 st.dataView va n acc =
      if dataCrosses st va n then (if pmpAllow8 st (dataMode st) pa (accessToPmpMask acc) then .misaligned else .accessFault)
      else if dataOk st pa n acc then .ok pa else .accessFault := by
  rw [translate_eq (st := st.dataView) hl, h]; rfl

/-- `mtval` for data that PMP refuses. -/
theorem faultAddr_placed (hl : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39) {va pa : BitVec 64}
    {acc : MemAccess} (h : place st.dataView va acc = .ok pa) (n : Nat) :
    accessFaultAddr3 st.dataView va n acc = dataFault st va pa n acc := by
  have hc : dataCrosses st va 1 = false := by
    unfold dataCrosses crossesPageSv39
    rw [decide_eq_false (by omega), Bool.and_false]
  unfold accessFaultAddr3
  rw [translate_placed hl h, hc]
  cases ha : va &&& BitVec.ofNat 64 (n - 1) == 0#64
  · cases h1 : dataOk st pa 1 acc
    · exact (accessFaultAddr_first _ va pa n h1).symm
    · rfl
  · exact (accessFaultAddr_aligned _ va pa n (beq_iff_eq.mp ha)).symm

/-- An access outside the memory reports its own address. -/
theorem dataFault_outside {va a : BitVec 64} {n : Nat} {acc : MemAccess} (h : inDramRange a n = false) :
    dataFault st va a n acc = va := by
  unfold dataFault accessFaultAddr; rw [h, Bool.not_false, Bool.or_true]; rfl

theorem dataFault_byte {va a : BitVec 64} {acc : MemAccess} : dataFault st va a 1 acc = va :=
  accessFaultAddr_aligned _ va a 1 (BitVec.and_zero)

/-- The first cause that applies if the access reaches the next page. -/
def crossCause (st : Stage3State) (pa : BitVec 64) (acc : MemAccess) : BitVec 64 :=
  if pmpAllow8 st (dataMode st) pa (accessToPmpMask acc) then
    (if acc = .write then CAUSE_STORE_MISALIGNED else CAUSE_LOAD_MISALIGNED)
  else accessCause acc

theorem dataFault_cross {va pa : BitVec 64} {n : Nat} {acc : MemAccess}
    (h : pmpAllow8 st (dataMode st) pa (accessToPmpMask acc) = false) : dataFault st va pa n acc = va :=
  accessFaultAddr_first _ va pa n h

/-! ### The processor -/

/-- The processor has the physical address `pa` for its load or store at `va`. -/
structure Placed (s : State R M) (st : Stage3State) (acc : MemAccess) (va pa : BitVec 64) : Prop where
  phase : s.reg .phase = Phase.exec
  rel   : Rel s st
  legal : satpMode st.satp = SATP_MODE_BARE ∨ satpMode st.satp = SATP_MODE_SV39
  place : place st.dataView va acc = .ok pa
  vaddr : s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) = va
  how   : s.reg .physical = 0#1 ∧ isDirect st.dataView = true ∨
    s.reg .physical = 1#1 ∧ isDirect st.dataView = false ∧ (s.reg .pa).zeroExtend 64 = pa

theorem Placed.need {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) {k : Kind} (f : Flags s k)
    (hk : IsAccess k acc) : val s .needWalk = 0#1 := by
  have h := p.phase
  obtain ⟨p1, p2, p3⟩ := phase_exec h
  rcases p.how with ⟨hq, hd⟩ | ⟨hq, _⟩
  · have hne : acc ≠ .exec := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    rw [needWalk_view p.rel p.legal (acc := acc)
      (by rw [dataSide_exec h]; rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)).1
      (by rw [p1, p2, f.load, f.store]; rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl) hq]
    unfold view; rw [ite_eq_right hne, hd]; rfl
  · rw [needWalk_eq, hq]; simp

theorem Placed.va {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) : val s .vaddr = va :=
  (vaddr_eq (dataSide_exec p.phase)).trans p.vaddr

theorem Placed.addr {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) : val s .addr = pa := by
  rw [val_eq]
  change (if s.reg .physical = 1#1 then (s.reg .pa).zeroExtend 64 else val s .vaddr) = _
  rcases p.how with ⟨hq, hd⟩ | ⟨hq, _, h⟩
  · have := p.place
    unfold Core64.place at this; rw [hd] at this; cases this
    rw [hq, p.va]; rfl
  · rw [hq]; exact h

theorem other_page {a : BitVec 64} {n : BitVec 3} :
    a.extractLsb' 12 1 ^^^ (a + n.zeroExtend 64).extractLsb' 12 1 = BitVec.ofBool (decide (4096 < a.toNat % 4096 + (n.toNat + 1))) := by
  have x (u v : BitVec 1) : u ^^^ v = BitVec.ofBool (!(u.toNat == v.toNat)) := by revert u v; decide
  rw [x, toNat_part, toNat_part, BitVec.toNat_add, show (n.zeroExtend 64).toNat = n.toNat from by revert n; decide]
  congr 1
  rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
  have := n.isLt; have := a.isLt; omega

/-- The processor sees an access that reaches the next page. -/
theorem Placed.crosses {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) {n : Nat}
    (hn : (sizeOf (val s .f3)).toNat = n) : val s .crosses = BitVec.ofBool (dataCrosses st va (n + 1)) := by
  subst hn
  rw [crosses_eq, p.addr, size_eq p.phase, other_page, low_mod (place_low p.place)]
  rcases p.how with ⟨hq, hd⟩ | ⟨hq, hd, _⟩
  · rw [hq, dataCrosses, crosses_direct hd, BitVec.zero_and]; rfl
  · rw [hq, dataCrosses, crosses_paged (st := st.dataView) p.legal hd]
    generalize decide (4096 < _) = x; revert x; decide

theorem Placed.wants {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) {k : Kind} (f : Flags s k)
    (hk : IsAccess k acc) : Wants s (dataMode st) (accessToPmpMask acc) := by
  have h := p.phase
  have hw := (not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)).1
  constructor
  · rw [accPriv_view (acc := acc) p.rel (by rw [dataSide_exec h]; rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) hw]
    rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · intro c
    rw [(phase_exec h).1, (phase_exec h).2.1, f.store]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert c <;> decide

theorem faultVa_view : val s .faultVa = (if s.reg .physical = 1#1 then (val s .vaddr).extractLsb' 12 52 else
    (val s .faultAddr).extractLsb' 12 52) ++ (val s .faultAddr).extractLsb' 0 12 := val_eq s _

/-- The same byte of the access, as a virtual address. -/
theorem same_byte {va pa : BitVec 64} (h : pa.extractLsb' 0 12 = va.extractLsb' 0 12) {i : Nat} (hi : va.toNat % 4096 + i < 4096) :
    (va.extractLsb' 12 52 ++ (pa + BitVec.ofNat 64 i).extractLsb' 0 12 : BitVec 64) = va + BitVec.ofNat 64 i := by
  have := low_mod h
  have := va.isLt
  rw [← BitVec.toNat_inj]
  change ((va.extractLsb' 12 52 ++ (pa + BitVec.ofNat 64 i).extractLsb' 0 12 : BitVec (52 + 12))).toNat = _
  rw [toNat_cat, toNat_part, toNat_part, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem found_lt (f : Nat → Bool) (n : Nat) : ((List.range (n + 1)).find? f).getD 0 < n + 1 := by
  cases h : (List.range (n + 1)).find? f with
  | none => exact Nat.succ_pos _
  | some i => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem inside {i n m : Nat} (h : i < n + 1) (h' : ¬ 4096 < m + (n + 1)) : m + i < 4096 := by omega

/-- **Memory protection of a load or store** that stays inside one page. -/
theorem placed_checked {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) {k : Kind} (f : Flags s k)
    (hk : IsAccess k acc) {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) (hc : dataCrosses st va (n + 1) = false) :
    val s .permitted = BitVec.ofBool (dataOk st pa (n + 1) acc) ∧ val s .faultVa = dataFault st va pa (n + 1) acc ∧
    (val s .accCause).zeroExtend 64 = accessCause acc := by
  have h := p.phase
  have hx := (p.crosses hn).trans (by rw [hc])
  have hy := p.need f hk
  have hw := p.wants f hk
  have hs := size_cases (val s .f3)
  have hsz := size_eq h
  have hin := (not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)).2
  subst hn
  refine ⟨by rw [permitted_eq p.rel hx hy hw p.addr hsz hs], ?_, ?_⟩
  · have hf := faultAddr_eq p.rel hx hy hw p.addr hsz hs
    rw [faultVa_view, p.va, hf]
    rcases p.how with ⟨hq, hd⟩ | ⟨hq, hd, _⟩
    · have := p.place
      unfold Core64.place at this; rw [hd] at this
      rw [hq, ← TransResult.ok.inj this]; exact two_parts _
    · rw [hq, ite_eq_left rfl]
      rw [dataCrosses, crosses_paged (st := st.dataView) p.legal hd, decide_eq_false_iff_not] at hc
      have low := place_low p.place
      unfold dataFault accessFaultAddr
      rw [Nat.add_sub_cancel, low_align low hs]
      split
      · have := same_byte low (i := 0) (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at this
      · exact same_byte low (inside (found_lt _ _) hc)
  · refine access_cause (by rw [dataSide_exec h]; rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) (fun _ => ?_)
      (by rw [hy, hin]; rfl) hx
    rw [f.store]; rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **An access that reaches the next page** is refused. -/
theorem placed_crossing {acc : MemAccess} {va pa : BitVec 64} (p : Placed s st acc va pa) {k : Kind} (f : Flags s k)
    (hk : IsAccess k acc) {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) (hc : dataCrosses st va (n + 1) = true) :
    Outcome s st (trap3 st (crossCause st pa acc) va) := by
  have h := p.phase
  have hx := (p.crosses hn).trans (by rw [hc])
  have hy := p.need f hk
  have hw := p.wants f hk
  have hin := (not_walking (s := s) (by rw [h]; decide) (by rw [h]; decide)).2
  have hz : val s .permitted = 0#1 := by
    rw [val_eq]; change _ &&& ~~~(val s .crosses ||| val s .needWalk) = _; rw [hx, hy]
    exact (by decide : ∀ x : BitVec 1, x &&& ~~~(BitVec.ofBool true ||| 0#1) = 0#1) _
  have hk' : k = .load ∨ k = .store := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hfa : val s .faultVa = va := by
    rw [faultVa_view, p.va, faultAddr_view, hx, hy, p.addr, show BitVec.ofBool true ||| 0#1 = 1#1 from rfl, one_or, one_or, one_or,
      ite_eq_left rfl]
    rcases p.how with ⟨hq, hd⟩ | ⟨hq, hd, _⟩
    · have := p.place
      unfold Core64.place at this; rw [hd] at this
      rw [hq, ← TransResult.ok.inj this]; exact two_parts _
    · rw [hq, ite_eq_left rfl, place_low p.place]; exact two_parts _
  have hcause : (val s .accCause).zeroExtend 64 = crossCause st pa acc := by
    rw [accCause_view, hx, hy, hin, pmpOk_eq p.rel hw, p.addr, crossCause, pmpAllow8_unit st _ pa, dataSide_exec h, f.store,
      show ((0 : Fin 3).val) = 0 from rfl]
    generalize pmpAllow8 st (dataMode st) (unitAt pa 0) (accessToPmpMask acc) = x
    change ((if 0#1 ||| 0#1 = 1#1 then _ else if BitVec.ofBool true &&& BitVec.ofBool x = 1#1 then _ else _ : BitVec 4)).zeroExtend 64 = _
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases x <;> rfl
  have ht := access_trapped h (startWalk_zero hy) p.rel f hk' rfl (p := false) hz rfl hcause
  rw [hfa] at ht
  exact .trapped ht (refused_tx h hz)

/-! ### Translation and access -/

/-- **A load or store with the translation of its address.** The model goes to `st'`. It is enough to look at the exceptions of
    the translation, and at the access from the cycle on in which the processor has the physical address. -/
theorem access_result {ir : BitVec 32} (r : Ready s st ir) (hl : CsrLegal st) {k : Kind} (f : Flags s k) {acc : MemAccess} (hk : IsAccess k acc)
    {va : BitVec 64} (hva : s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) = va) {st' : Stage3State}
    (h1 : place st.dataView va acc = .pageFault → st' = trap3 st (pageCause acc) va)
    (h2 : place st.dataView va acc = .accessFault → st' = trap3 st (accessCause acc) va)
    (h3 : ∀ s' pa, Placed s' st acc va pa → Holds s s' → Outcome s' st st') : Result s st st' .quick := by
  cases hd : isDirect st.dataView
  · have hne : acc ≠ .exec := by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    have e := data_translates r.phase r.phys r.rel hl f hk hva hd
    have ht := transTime_le st.dataView va acc
    refine ⟨_, ht, ?_⟩
    generalize transTime st.dataView va acc = t at e
    have split1 {st0 : Stage3State} (h : sent (t + 1) s = [] ∧ Calm (t + 1) s ∧ Trapped (core.run (t + 1) s) st st0 ∧
        ∀ j, 0 < j → j < t + 1 → Walks (core.run j s)) :
        sent t s = [] ∧ Calm t s ∧ Outcome (core.run t s) st st0 ∧ ∀ j, 0 < j → j ≤ t → Waits s (core.run j s) := by
      obtain ⟨a, m, b, w⟩ := h
      rw [sent_add, List.append_eq_nil_iff] at a
      rw [run_add] at b
      refine ⟨a.1, m.mono (Nat.le_succ _), .trapped b ?_, fun j j0 j1 => .inl (w j j0 (by omega))⟩
      have := a.2
      rwa [sent, sent, List.append_nil] at this
    cases hp : place st.dataView va acc with
    | ok pa =>
      rw [hp] at e
      obtain ⟨a, m, b, w⟩ := e
      refine ⟨a, m, h3 _ pa ⟨by rw [b.phase, ite_eq_right hne], b.rel, hl.satp, hp, ?_, .inr ⟨b.phys, hd, b.pa⟩⟩ b.holds,
        fun j j0 j1 => ?_⟩
      rotate_left
      · by_cases hj : j < t
        · exact .inl (w j j0 hj)
        · obtain rfl : j = t := by omega
          exact .inr ⟨by rw [b.phase, ite_eq_right hne], b.holds.ir, b.rel.priv.trans r.rel.priv.symm⟩
      have hs : Asks s .read va → True := fun _ => trivial
      have q : Asks s acc va := by
        refine ⟨fun _ => ?_, by rw [ite_eq_right hne]; exact hva⟩
        rw [f.store]; rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have q' := (q.next b.holds).va
      rwa [ite_eq_right hne] at q'
    | pageFault => rw [hp] at e; rw [h1 hp]; exact split1 e
    | accessFault => rw [hp] at e; rw [h2 hp]; exact split1 e
    | misaligned => rw [hp] at e; exact e.elim
  · refine (h3 s va ⟨r.phase, r.rel, hl.satp, ?_, hva, .inl ⟨r.phys, hd⟩⟩ (.refl s)).now
    unfold Core64.place; rw [hd]; rfl

end PhysProofSoC.Core64
