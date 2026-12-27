import PhysProofOS.IsolationDefs
import PhysProofOS.IsolationMmu
import PhysProofISA.Stage3Spec

/-!
# PhysProofOS.IsolationUser — an instruction of a program changes nothing but the memory of that program

`stepUser`: whatever instruction a program executes, no byte outside its data page changes, nothing is sent to the UART, and
afterwards either the program goes on or the machine has entered the kernel at its trap vector. The instruction comes from
memory and is not restricted, so this covers every program.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofISA.Stage3Spec

/-- `y` is a possible machine after an instruction of `d` that started from `x`. -/
private def Good (d : Dom) (x y : Stage3State) : Prop :=
  (UserState d y ∨ TrapState d y) ∧ (∀ a, d.data a = false → y.mem a = x.mem a) ∧ y.uartTx = x.uartTx

section Steps
variable {d : Dom} {x y : Stage3State}

private theorem good_ite {c : Prop} [Decidable c] {a b : Stage3State} (h1 : Good d x a) (h2 : Good d x b) :
    Good d x (if c then a else b) := by
  split
  · exact h1
  · exact h2

private theorem good_trap (h : UserState d x) {c t : BitVec 64} (hc : c ∈ userCauses) (ht : c = CAUSE_ECALL_U → t = 0#64) :
    Good d x (trap3 x c t) := by
  have e : trap3 x c t =
      { x with
          mepc := x.pc, mcause := c, mtval := t,
          aux := { x.aux with instretOff := x.aux.instretOff - 1#64 },
          privMode := PRIV_M, mstatus := 0x0000000A00000000#64, pc := 0x80000148#64 } := by
    unfold trap3
    rw [h.mtvec, h.mstatus, h.priv]
    rfl
  rw [e]
  exact ⟨.inr ⟨⟨h.satp, h.pmp, h.mtvec, h.x0, h.running, h.mem⟩, rfl, rfl, rfl, hc, ht⟩, fun _ _ => rfl, rfl⟩

private theorem user_pc (h : UserState d x) (p : BitVec 64) : UserState d { x with pc := p } :=
  ⟨⟨h.satp, h.pmp, h.mtvec, h.x0, h.running, h.mem⟩, h.priv, h.mstatus⟩

private theorem good_pc (h : UserState d x) (p : BitVec 64) : Good d x { x with pc := p } :=
  ⟨.inl (user_pc h p), fun _ _ => rfl, rfl⟩

private theorem good_write (h : UserState d x) (r : BitVec 5) (v p : BitVec 64) :
    Good d x { writeReg3 x r v with pc := p } := by
  unfold writeReg3
  split
  · exact good_pc h p
  · rename_i hr
    refine ⟨.inl ⟨⟨h.satp, h.pmp, h.mtvec, ?_, h.running, h.mem⟩, h.priv, h.mstatus⟩, fun _ _ => rfl, rfl⟩
    have hn : (0#5 == r) = false := beq_false_of_ne fun e => hr (by rw [← e]; rfl)
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact h.x0

/-- A change of memory inside the data page of `d`. -/
private theorem good_mem (h : UserState d x) {m : BitVec 64 → BitVec 8} (e : ∀ a, d.data a = false → m a = x.mem a)
    (p : BitVec 64) : Good d x { x with mem := m, pc := p } := by
  refine ⟨.inl ⟨⟨h.satp, h.pmp, h.mtvec, h.x0, h.running, fun a h1 h2 h3 h4 => ?_⟩, h.priv, h.mstatus⟩, e, rfl⟩
  have hd : d.data a = false := by
    cases d
    · exact (Bool.or_eq_false_iff.mp h2).2
    · exact (Bool.or_eq_false_iff.mp h3).2
  exact (e a hd).trans (h.mem a h1 h2 h3 h4)

private theorem writeByte_off {m n : BitVec 64 → BitVec 8} (e : ∀ a, d.data a = false → m a = n a) {q : BitVec 64}
    (hq : d.data q = true) (w : BitVec 8) : ∀ a, d.data a = false → writeByte m q w a = n a := by
  intro a ha
  have hn : (a == q) = false := beq_false_of_ne fun z => by rw [z, hq] at ha; cases ha
  unfold writeByte
  rw [hn]
  exact e a ha

/-- A data page is RAM and not the UART. -/
private theorem data_ram {q : BitVec 64} (h : d.data q = true) : (q == UART0_BASE) = false ∧
    (decide (UART0_BASE < q) && decide (q < UART0_BASE + 8#64)) = false := by
  have hl : 0x80000000 ≤ q.toNat := by
    cases d <;>
    · simp only [Dom.data, inDomAData, inDomBData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat,
        Nat.reducePow, Nat.reduceMod] at h
      omega
  refine ⟨beq_false_of_ne fun e => by rw [e] at hl; exact absurd hl (by decide), ?_⟩
  have hu : ¬ q < UART0_BASE + 8#64 := fun z => by
    have : q.toNat < 0x10000008 := z
    omega
  rw [decide_eq_false hu, Bool.and_false]

private theorem Good.of_counters {k : Nat} (h : Good d { x with mmuWalks := k } y) : Good d x y := h

private theorem good_load (h0 : UserState d x) (p va : BitVec 64) (rd : BitVec 5) (w : Nat) (sg : Bool)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) : Good d x (doLoad3 x p rd va w sg) := by
  unfold doLoad3
  obtain ⟨k, hk⟩ := bumpDataWalk_eq x
  rw [hk]
  have h : UserState d { x with mmuWalks := k } := h0.counters x.mcycle k
  apply Good.of_counters (k := k)
  generalize ({ x with mmuWalks := k } : Stage3State) = z at h ⊢
  dsimp only
  rw [h.dataView]
  cases translateStage3 z va w .read with
  | ok pa =>
    dsimp only
    rcases hw with rfl | rfl | rfl | rfl
    · cases loadBytePhys3 z pa with
      | some b => exact good_write h _ _ _
      | none => exact good_trap h (by decide) (fun e => absurd e (by decide))
    all_goals exact good_ite (good_write h _ _ _) (good_trap h (by decide) (fun e => absurd e (by decide)))
  | _ => exact good_trap h (by decide) (fun e => absurd e (by decide))

private theorem good_store (h0 : UserState d x) (p va v : BitVec 64) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    Good d x (doStore3 x p va v w) := by
  unfold doStore3
  obtain ⟨k, hk⟩ := bumpDataWalk_eq x
  rw [hk]
  have h : UserState d { x with mmuWalks := k } := h0.counters x.mcycle k
  apply Good.of_counters (k := k)
  generalize ({ x with mmuWalks := k } : Stage3State) = z at h ⊢
  dsimp only
  rw [h.dataView]
  cases e : translateStage3 z va w .write with
  | ok pa =>
    have hd := (translate_user d z h va w .write hw e).2.1 rfl
    have hd0 : d.data pa = true := by
      have := hd 0 (by omega)
      rwa [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at this
    have ht : ∀ t, Good d z (trap3 z CAUSE_STORE_FAULT t) := fun t =>
      good_trap h (by decide) (fun e => absurd e (by decide))
    have m0 := fun v => writeByte_off (fun a _ => rfl : ∀ a, d.data a = false → z.mem a = z.mem a) hd0 v
    dsimp only
    rcases hw with rfl | rfl | rfl | rfl
    · unfold storeBytePhys3
      rw [(data_ram hd0).1, (data_ram hd0).2]
      cases inDram pa
      · exact ht va
      · exact good_mem h (m0 _) p
    · exact good_ite (good_mem h (writeByte_off (m0 _) (hd 1 (by decide)) _) p) (ht va)
    · exact good_ite (good_mem h (writeByte_off (writeByte_off (writeByte_off (m0 _) (hd 1 (by decide)) _)
        (hd 2 (by decide)) _) (hd 3 (by decide)) _) p) (ht va)
    · exact good_ite (good_mem h (writeByte_off (writeByte_off (writeByte_off (writeByte_off (writeByte_off (writeByte_off
        (writeByte_off (m0 _) (hd 1 (by decide)) _) (hd 2 (by decide)) _) (hd 3 (by decide)) _) (hd 4 (by decide)) _)
        (hd 5 (by decide)) _) (hd 6 (by decide)) _) (hd 7 (by decide)) _) p) (ht va)
  | _ => exact good_trap h (by decide) (fun e => absurd e (by decide))

/-- No CSR instruction gets through in user mode. -/
private theorem csr_illegal (m : BitVec 64) (c : BitVec 12) (b : Bool) :
    (decide (PRIV_U < csrPriv m c) || b || !csrExists c) = true := by
  cases he : csrExists c
  · simp
  · have h : PRIV_U < csrPriv m c := by
      unfold csrPriv
      split
      · decide
      · exact csrExists_not_umode c he
    simp [h]

private theorem good_exec (h : UserState d x) (s : Stage3State) (w : BitVec 32) (ins : Stage3Instr) :
    Good d x (s3ExecBody s x w ins) := by
  have px := h.priv
  have il : ∀ t, Good d x (trap3 x CAUSE_ILLEGAL_INSN t) := fun t =>
    good_trap h (by decide) (fun e => absurd e (by decide))
  have mis : ∀ t, Good d x (trap3 x CAUSE_FETCH_MISALIGNED t) := fun t =>
    good_trap h (by decide) (fun e => absurd e (by decide))
  cases ins with
  | base i =>
    cases i with
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only [s3ExecBody]; exact good_load h _ _ _ _ _ (by decide)
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ => exact good_store h _ _ _ _ (by decide)
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      exact good_ite (mis _) (good_pc h _)
    | jal _ _ | jalr _ _ _ => exact good_ite (mis _) (good_write h _ _ _)
    | csrrw _ _ _ | csrrs _ _ _ | csrrc _ _ _ | csrrwi _ _ _ | csrrsi _ _ _ | csrrci _ _ _ =>
      dsimp only [s3ExecBody]; rw [px]; simp only [csr_illegal, ↓reduceIte]
      exact il _
    | wfi | mret => dsimp only [s3ExecBody]; rw [px]; exact il _
    | ecall => dsimp only [s3ExecBody]; rw [px]; exact good_trap h (c := CAUSE_ECALL_U) (by decide) (fun _ => rfl)
    | ebreak => exact good_trap h (by decide) (fun e => absurd e (by decide))
    | illegal _ => exact il _
    | _ => exact good_write h _ _ _
  | fence => exact good_pc h _
  | sfenceVma _ _ | sret => dsimp only [s3ExecBody]; rw [px]; exact il _
  | _ => exact good_write h _ _ _

end Steps

/-- **An instruction of a program changes no byte outside the data page of that program and sends nothing, and after it either
    the program goes on or the kernel has been entered.** -/
theorem stepUser : StepUser := by
  intro d st h0
  obtain ⟨k, hk⟩ := bumpWalk_eq { st with mcycle := st.mcycle + 1 }
  have h : UserState d (bumpWalk { st with mcycle := st.mcycle + 1 }) := by
    rw [hk]; exact h0.counters (st.mcycle + 1) k
  suffices g : Good d (bumpWalk { st with mcycle := st.mcycle + 1 }) (stepStage3 st) by
    rw [hk] at g; exact g
  have hs : st.stopped = false := h0.running.1
  generalize hx : bumpWalk { st with mcycle := st.mcycle + 1 } = x at h ⊢
  have tr : ∀ c t, c ∈ userCauses → c ≠ CAUSE_ECALL_U → Good d x (trap3 x c t) := fun c t hc hn =>
    good_trap h hc (fun e => absurd e hn)
  cases e : translateStage3 x st.pc 4 .exec with
  | ok pa =>
    rw [stepStage3_eq_execBody st x pa _ hs hx e (translate_user d x h st.pc 4 .exec (by decide) e).2.2 rfl]
    exact good_exec h _ _ _
  | _ =>
    unfold stepStage3
    rw [hs, ite_false_view, hx]
    dsimp only
    rw [e]
    exact tr _ _ (by decide) (by decide)

end PhysProofOS.Isolation
