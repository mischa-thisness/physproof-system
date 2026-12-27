import PhysProofOS.IsolationDefs
import PhysProofOS.IsolationMmu
import PhysProofISA.Stage3Spec

/-!
# PhysProofOS.IsolationUserSame — an instruction of a program does not depend on the memory of the other program

`stepUserSame`: two machines that run the same program and differ in the memory of the other program only still do so after one
instruction. The instruction itself comes from memory, so this covers every program.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Spec

/-! ### Changes that keep two machines the same -/

section Same
variable {hid : BitVec 64 → Bool} {u v : List (BitVec 8)} {x y : Stage3State}

private theorem Same.setPc (h : Same hid u v x y) {p q : BitVec 64} (e : p = q) :
    Same hid u v { x with pc := p } { y with pc := q } := { h with pc := e }

private theorem Same.counters (h : Same hid u v x y) (a b c d : Nat) :
    Same hid u v { x with mcycle := a, mmuWalks := b } { y with mcycle := c, mmuWalks := d } := { h with }

private theorem Same.read (h : Same hid u v x y) (r : BitVec 5) : readReg3 x r = readReg3 y r := by
  unfold readReg3; rw [h.regs]

private theorem Same.write (h : Same hid u v x y) (r : BitVec 5) (w : BitVec 64) :
    Same hid u v (writeReg3 x r w) (writeReg3 y r w) := by
  unfold writeReg3
  split
  · exact h
  · exact { h with regs := by simp only [h.regs] }

private theorem Same.trap (h : Same hid u v x y) (c : BitVec 64) {a b : BitVec 64} (e : a = b) :
    Same hid u v (trap3 x c a) (trap3 y c b) := by
  subst e
  unfold trap3
  dsimp only
  rw [h.mtvec]
  split
  · exact { h with pc := rfl, mtvec := rfl, mepc := h.pc, mcause := rfl, mtval := rfl, priv := rfl
                   mstatus := by simp only [h.mstatus, h.priv] }
  · exact { h with pc := rfl, mtvec := rfl, mepc := h.pc, mcause := rfl, mtval := rfl, priv := rfl, trapped := rfl
                   mstatus := by simp only [h.mstatus, h.priv] }

private theorem Same.memory (h : Same hid u v x y) {m n : BitVec 64 → BitVec 8}
    (e : ∀ a, inDram a = true → hid a = false → m a = n a) :
    Same hid u v { x with mem := m } { y with mem := n } := { h with mem := e }

private theorem same_ite {c : Prop} [Decidable c] {a b a' b' : Stage3State} (h1 : Same hid u v a a')
    (h2 : Same hid u v b b') : Same hid u v (if c then a else b) (if c then a' else b') := by
  split
  · exact h1
  · exact h2

private theorem Same.allow (h : Same hid u v x y) (p : BitVec 2) (a : BitVec 64) (m : BitVec 8) :
    pmpAllow8 x p a m = pmpAllow8 y p a m := by
  unfold pmpAllow8
  rw [h.pmpcfg0, h.pmpaddr0, h.pmpaddr1, h.pmpaddr2, h.pmpaddr3, h.pmpaddr4, h.pmpaddr5, h.pmpaddr6, h.pmpaddr7]

private theorem writeByte_same {m n : BitVec 64 → BitVec 8} (e : ∀ a, inDram a = true → hid a = false → m a = n a)
    (p : BitVec 64) (w : BitVec 8) :
    ∀ a, inDram a = true → hid a = false → writeByte m p w a = writeByte n p w a := by
  intro a h1 h2
  unfold writeByte
  split
  · rfl
  · exact e a h1 h2

private theorem storeByte_same (h : Same hid u v x y) (p : BitVec 64) (w : BitVec 8) :
    (storeBytePhys3 x p w = none ∧ storeBytePhys3 y p w = none) ∨
    ∃ x' y', storeBytePhys3 x p w = some x' ∧ storeBytePhys3 y p w = some y' ∧ Same hid u v x' y' := by
  unfold storeBytePhys3
  split
  · obtain ⟨z, h1, h2⟩ := h.uart
    exact .inr ⟨_, _, rfl, rfl, { h with uart := ⟨z ++ [w], by simp only [h1, List.append_assoc],
      by simp only [h2, List.append_assoc]⟩ }⟩
  · split
    · exact .inr ⟨_, _, rfl, rfl, h⟩
    · split
      · exact .inr ⟨_, _, rfl, rfl, h.memory (writeByte_same h.mem p w)⟩
      · exact .inl ⟨rfl, rfl⟩

end Same

/-! ### The memory of a program is not that of the other -/

private theorem own_visible {d : Dom} {a : BitVec 64} (h : d.own a = true) :
    inDram a = true ∧ d.other.own a = false := by
  cases d <;>
  · simp only [Dom.own, Dom.code, Dom.data, Dom.other, inDomACode, inDomAData, inDomBCode, inDomBData, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h ⊢
    have hd : inDram a = (0x80000000#64 ≤ a && a < 0x80010000#64) := rfl
    rw [hd]
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    omega

private theorem user_counters {d : Dom} {st : Stage3State} (h : UserState d st) (a b : Nat) :
    UserState d { st with mcycle := a, mmuWalks := b } :=
  { satp := h.satp, pmp := h.pmp, mtvec := h.mtvec, x0 := h.x0, running := h.running, mem := h.mem, priv := h.priv
    mstatus := h.mstatus }

private theorem user_view {d : Dom} {st : Stage3State} (h : UserState d st) : st.dataView = st :=
  dataView_self st (.inl (by rw [h.priv]; decide))

private theorem bumpData_eq (st : Stage3State) :
    bumpDataWalk st = { st with mcycle := st.mcycle, mmuWalks := (bumpDataWalk st).mmuWalks } := by
  unfold bumpDataWalk; split <;> rfl

/-- No CSR instruction gets through in user mode. -/
private theorem csr_refused (m : BitVec 64) (c : BitVec 12) (b : Bool) :
    (decide (PRIV_U < csrPriv m c) || b || !csrExists c) = true := by
  cases he : csrExists c
  · simp
  · have h : PRIV_U < csrPriv m c := by
      unfold csrPriv
      split
      · decide
      · exact csrExists_not_umode c he
    simp [h]

/-! ### Loads, stores and the execute stage -/

section Steps
variable (translate_user : ∀ (d : Dom) (st : Stage3State), UserState d st → ∀ (va : BitVec 64) (w : Nat) (acc : MemAccess),
  w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 → ∀ {pa : BitVec 64}, translateStage3 st va w acc = .ok pa →
  (∀ i, i < w → d.own (pa + BitVec.ofNat 64 i) = true) ∧
  (acc = .write → ∀ i, i < w → d.data (pa + BitVec.ofNat 64 i) = true) ∧ inDramRange pa w = true)
variable (translate_same : ∀ (d : Dom) (s t : Stage3State), UserState d s → UserState d t →
  ∀ (va : BitVec 64) (w : Nat) (acc : MemAccess), translateStage3 s va w acc = translateStage3 t va w acc)
variable {d : Dom} {u v : List (BitVec 8)} {x y : Stage3State}

include translate_same in
private theorem faultAddr_agrees (hx : UserState d x) (hy : UserState d y) (h : Same d.other.own u v x y) (va : BitVec 64)
    (w : Nat) (acc : MemAccess) : accessFaultAddr3 x va w acc = accessFaultAddr3 y va w acc := by
  unfold accessFaultAddr3
  rw [translate_same d x y hx hy, h.priv]
  simp only [h.allow]

include translate_user in
private theorem bytes_same (hx : UserState d x) (h : Same d.other.own u v x y) {va pa : BitVec 64} {w : Nat}
    {acc : MemAccess} (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (e : translateStage3 x va w acc = .ok pa) :
    ∀ i, i < w → x.mem (pa + BitVec.ofNat 64 i) = y.mem (pa + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨a, b⟩ := own_visible ((translate_user d x hx va w acc hw e).1 i hi)
  exact h.mem _ a b

private theorem read32 {m n : BitVec 64 → BitVec 8} {pa : BitVec 64}
    (h : ∀ i, i < 4 → m (pa + BitVec.ofNat 64 i) = n (pa + BitVec.ofNat 64 i)) : readU32 m pa = readU32 n pa := by
  have h0 := h 0 (by decide)
  rw [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at h0
  unfold readU32
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem read16 {m n : BitVec 64 → BitVec 8} {pa : BitVec 64}
    (h : ∀ i, i < 2 → m (pa + BitVec.ofNat 64 i) = n (pa + BitVec.ofNat 64 i)) : readU16 m pa = readU16 n pa := by
  have h0 := h 0 (by decide)
  rw [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at h0
  unfold readU16
  rw [h0, h 1 (by decide)]

private theorem read64 {m n : BitVec 64 → BitVec 8} {pa : BitVec 64}
    (h : ∀ i, i < 8 → m (pa + BitVec.ofNat 64 i) = n (pa + BitVec.ofNat 64 i)) : readU64 m pa = readU64 n pa := by
  have h0 := h 0 (by decide)
  rw [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at h0
  unfold readU64
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]

include translate_user translate_same in
private theorem load_same (hx : UserState d x) (hy : UserState d y) (h : Same d.other.own u v x y) {p q : BitVec 64}
    (hp : p = q) (rd : BitVec 5) (va : BitVec 64) (w : Nat) (sg : Bool) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    Same d.other.own u v (doLoad3 x p rd va w sg) (doLoad3 y q rd va w sg) := by
  subst hp
  unfold doLoad3
  rw [bumpData_eq x, bumpData_eq y]
  have hx' := user_counters hx x.mcycle (bumpDataWalk x).mmuWalks
  have hy' := user_counters hy y.mcycle (bumpDataWalk y).mmuWalks
  have h' := h.counters x.mcycle (bumpDataWalk x).mmuWalks y.mcycle (bumpDataWalk y).mmuWalks
  generalize ({ x with mcycle := x.mcycle, mmuWalks := (bumpDataWalk x).mmuWalks } : Stage3State) = x1 at hx' h' ⊢
  generalize ({ y with mcycle := y.mcycle, mmuWalks := (bumpDataWalk y).mmuWalks } : Stage3State) = y1 at hy' h' ⊢
  dsimp only
  rw [user_view hx', user_view hy', ← translate_same d x1 y1 hx' hy', faultAddr_agrees translate_same hx' hy' h']
  cases e : translateStage3 x1 va w .read with
  | ok pa =>
    have hb := bytes_same translate_user hx' h' hw e
    dsimp only
    rcases hw with rfl | rfl | rfl | rfl
    · have hl : loadBytePhys3 x1 pa = loadBytePhys3 y1 pa := by
        have h0 := hb 0 (by decide)
        rw [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at h0
        unfold loadBytePhys3; rw [h0]
      rw [hl]
      cases loadBytePhys3 y1 pa with
      | some b => exact (h'.write _ _).setPc rfl
      | none => exact h'.trap _ rfl
    · rw [read16 hb]; exact same_ite ((h'.write _ _).setPc rfl) (h'.trap _ rfl)
    · rw [read32 hb]; exact same_ite ((h'.write _ _).setPc rfl) (h'.trap _ rfl)
    · rw [read64 hb]; exact same_ite ((h'.write _ _).setPc rfl) (h'.trap _ rfl)
  | _ => exact h'.trap _ rfl

include translate_same in
private theorem store_same (hx : UserState d x) (hy : UserState d y) (h : Same d.other.own u v x y) {p q : BitVec 64}
    (hp : p = q) (va val : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    Same d.other.own u v (doStore3 x p va val w) (doStore3 y q va val w) := by
  subst hp
  unfold doStore3
  rw [bumpData_eq x, bumpData_eq y]
  have hx' := user_counters hx x.mcycle (bumpDataWalk x).mmuWalks
  have hy' := user_counters hy y.mcycle (bumpDataWalk y).mmuWalks
  have h' := h.counters x.mcycle (bumpDataWalk x).mmuWalks y.mcycle (bumpDataWalk y).mmuWalks
  generalize ({ x with mcycle := x.mcycle, mmuWalks := (bumpDataWalk x).mmuWalks } : Stage3State) = x1 at hx' h' ⊢
  generalize ({ y with mcycle := y.mcycle, mmuWalks := (bumpDataWalk y).mmuWalks } : Stage3State) = y1 at hy' h' ⊢
  dsimp only
  rw [user_view hx', user_view hy', ← translate_same d x1 y1 hx' hy', faultAddr_agrees translate_same hx' hy' h']
  cases translateStage3 x1 va w .write with
  | ok pa =>
    dsimp only
    rcases hw with rfl | rfl | rfl | rfl
    · rcases storeByte_same h' pa (val.extractLsb' 0 8) with ⟨e1, e2⟩ | ⟨a, b, e1, e2, hs⟩
      · rw [e1, e2]; exact h'.trap _ rfl
      · rw [e1, e2]; exact hs.setPc rfl
    · exact same_ite ((h'.memory (writeByte_same (writeByte_same h'.mem _ _) _ _)).setPc rfl) (h'.trap _ rfl)
    · exact same_ite ((h'.memory (writeByte_same (writeByte_same (writeByte_same (writeByte_same h'.mem _ _) _ _) _ _)
        _ _)).setPc rfl) (h'.trap _ rfl)
    · exact same_ite ((h'.memory (writeByte_same (writeByte_same (writeByte_same (writeByte_same (writeByte_same
        (writeByte_same (writeByte_same (writeByte_same h'.mem _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _)).setPc rfl)
        (h'.trap _ rfl)
  | _ => exact h'.trap _ rfl

include translate_user translate_same in
private theorem exec_same {s t : Stage3State} (hx : UserState d x) (hy : UserState d y) (h : Same d.other.own u v x y)
    (hs : s.pc = t.pc) (w : BitVec 32) (ins : Stage3Instr) :
    Same d.other.own u v (s3ExecBody s x w ins) (s3ExecBody t y w ins) := by
  have hr := h.read
  have px := hx.priv
  have py := hy.priv
  have hw : ∀ rd val {p q : BitVec 64}, p = q → Same d.other.own u v { writeReg3 x rd val with pc := p }
      { writeReg3 y rd val with pc := q } := fun rd val _ _ e => (h.write rd val).setPc e
  have ht := fun c a => h.trap c (a := a) rfl
  cases ins with
  | base i =>
    cases i with
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only [s3ExecBody]; rw [← hr, hs]
      exact load_same translate_user translate_same hx hy h rfl _ _ _ _ (by decide)
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
      dsimp only [s3ExecBody]; rw [← hr, ← hr, hs]
      exact store_same translate_same hx hy h rfl _ _ _ (by decide)
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      dsimp only [s3ExecBody]; simp only [← hr, hs]
      exact same_ite (ht _ _) (h.setPc rfl)
    | jal _ _ | jalr _ _ _ =>
      dsimp only [s3ExecBody]; simp only [← hr, hs]
      exact same_ite (ht _ _) (hw _ _ rfl)
    | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
      dsimp only [s3ExecBody]; rw [px, py]; simp only [csr_refused, ↓reduceIte]
      exact ht _ _
    | wfi =>
      dsimp only [s3ExecBody]; rw [px, py]; exact ht _ _
    | mret =>
      dsimp only [s3ExecBody]; rw [px, py]; exact ht _ _
    | ecall => dsimp only [s3ExecBody]; rw [px, py]; exact ht _ _
    | ebreak | illegal _ => exact ht _ _
    | _ => dsimp only [s3ExecBody]; simp only [← hr, hs]; exact hw _ _ rfl
  | fence => exact h.setPc (by rw [hs])
  | sfenceVma _ _ | sret => dsimp only [s3ExecBody]; rw [px, py]; exact ht _ _
  | _ => dsimp only [s3ExecBody]; simp only [← hr, hs]; exact hw _ _ rfl

private theorem step_cases (st : Stage3State) (h : st.halted = false) : stepStage3 st =
    match translateStage3 (advance st) st.pc 4 .exec with
    | .pageFault   => trap3 (advance st) CAUSE_FETCH_PAGE_FAULT st.pc
    | .accessFault => trap3 (advance st) CAUSE_FETCH_FAULT st.pc
    | .misaligned  => trap3 (advance st) CAUSE_FETCH_MISALIGNED st.pc
    | .ok pa =>
      if !inDramRange pa 4 then trap3 (advance st) CAUSE_FETCH_FAULT st.pc
      else s3ExecBody st (advance st) (readU32 (advance st).mem pa) (decodeStage3 (readU32 (advance st).mem pa)) := by
  have hs : st.stopped = false := h
  have hShape : stepStage3 st = if st.stopped then st else
      match translateStage3 (advance st) st.pc 4 .exec with
      | .pageFault   => trap3 (advance st) CAUSE_FETCH_PAGE_FAULT st.pc
      | .accessFault => trap3 (advance st) CAUSE_FETCH_FAULT st.pc
      | .misaligned  => trap3 (advance st) CAUSE_FETCH_MISALIGNED st.pc
      | .ok pa =>
        if !inDramRange pa 4 then trap3 (advance st) CAUSE_FETCH_FAULT st.pc
        else s3ExecBody st (advance st) (readU32 (advance st).mem pa) (decodeStage3 (readU32 (advance st).mem pa)) := rfl
  rw [hShape, hs, ite_false_view]

include translate_user translate_same in
/-- `stepUserSame` from the two facts about address translation that it needs. -/
private theorem stepUserSame_of : StepUserSame := by
  intro d u v s t hs ht h
  rw [step_cases s hs.running.1, step_cases t ht.running.1, ← h.pc]
  have hx := user_counters hs (s.mcycle + 1) (advance s).mmuWalks
  have hy := user_counters ht (t.mcycle + 1) (advance t).mmuWalks
  have h' := h.counters (s.mcycle + 1) (advance s).mmuWalks (t.mcycle + 1) (advance t).mmuWalks
  rw [← advance_eq] at hx hy h'
  rw [← advance_eq] at h'
  generalize advance s = x at hx h' ⊢
  generalize advance t = y at hy h' ⊢
  rw [← translate_same d x y hx hy]
  cases e : translateStage3 x s.pc 4 .exec with
  | ok pa =>
    dsimp only
    rw [read32 (bytes_same translate_user hx h' (by decide) e)]
    exact same_ite (h'.trap _ rfl) (exec_same translate_user translate_same hx hy h' h.pc _ _)
  | _ => exact h'.trap _ rfl

end Steps

/-- **An instruction of a program does not depend on the memory of the other program.** -/
theorem stepUserSame : StepUserSame :=
  stepUserSame_of (fun d st h va w acc hw _ e => translate_user d st h va w acc hw e) translate_same

end PhysProofOS.Isolation
