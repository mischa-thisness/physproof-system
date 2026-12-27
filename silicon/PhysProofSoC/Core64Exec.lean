import PhysProofSoC.Core64Csr
import PhysProofSoC.Core64Access

/-!
# PhysProofSoC.Core64Exec — the phase `exec` agrees with the model for every word

Upper immediates, jumps, branches, loads, stores, fences, system instructions and words that are no instruction. With
`Core64Arith` this covers all 32-bit words (`exec_all`).
-/

namespace PhysProofSoC.Core64

open PhysProofSoC.Hdl
open PhysProofISA.Rv64 PhysProofISA.Sv39Mmu PhysProofISA.Stage3Isa

variable {s : State R M} {st : Stage3State} {w : BitVec 32}

/-! ### Immediates, jumps and branches -/

theorem immUx_eq : val s .immUx = ((s.reg .ir).extractLsb' 12 20 ++ 0#12).signExtend 64 := by
  rw [val_eq]; change (val s .immU).signExtend 64 = _; rw [val_eq s .immU]; rfl

theorem exec_lui (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0110111#7) : Runs s st (decodeStage3 w) := by
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have f : Flags s .lui := by flags [hop, n1, n2, n3, n4, n5, n6]
  exact compute_result h hp hr f (by decide) rfl (by rw [result_eq h f (by decide), f.lui, immUx_eq]; rfl)

theorem exec_auipc (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0010111#7) : Runs s st (decodeStage3 w) := by
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have f : Flags s .auipc := by flags [hop, n1, n2, n3, n4, n5, n6]
  exact compute_result h hp hr f (by decide) rfl (by rw [result_eq h f (by decide), f.lui, f.auipc, immUx_eq, hr.pc]; rfl)

theorem target_eq : val s .target = if val s .isJalr = 1#1 then
      (s.reg .a + ((s.reg .ir).extractLsb' 20 12).signExtend 64) &&& ~~~1#64
    else s.reg .pc + (if val s .isJal = 1#1 then
      ((s.reg .ir).extractLsb' 31 1 ++ (s.reg .ir).extractLsb' 12 8 ++ (s.reg .ir).extractLsb' 20 1 ++
        (s.reg .ir).extractLsb' 21 10 ++ 0#1 : BitVec 21).signExtend 64 else
      ((s.reg .ir).extractLsb' 31 1 ++ (s.reg .ir).extractLsb' 7 1 ++ (s.reg .ir).extractLsb' 25 6 ++
        (s.reg .ir).extractLsb' 8 4 ++ 0#1 : BitVec 13).signExtend 64) := by
  rw [val_eq]
  change (if val s .isJalr = 1#1 then (s.reg .a + val s .immIx) &&& _ else
    s.reg .pc + (if val s .isJal = 1#1 then val s .immJx else val s .immBx)) = _
  rw [val_eq s .immIx, val_eq s .immJx, val_eq s .immBx]
  change (if val s .isJalr = 1#1 then (s.reg .a + (val s .immI).signExtend 64) &&& _ else
    s.reg .pc + (if val s .isJal = 1#1 then (val s .immJ).signExtend 64 else (val s .immB).signExtend 64)) = _
  rw [val_eq s .immI, val_eq s .immJ, val_eq s .immB]; rfl

theorem jump_result (h : s.reg .phase = Phase.exec) (hp : st.halted = false) (hr : Rel s st) {k : Kind} (f : Flags s k)
    (hk : k = .jal ∨ k = .jalr) {t : BitVec 64} (ht : val s .target = t) :
    Result s st (if jumpMisaligned t then trap3 st CAUSE_FETCH_MISALIGNED t
      else { writeReg3 st ((s.reg .ir).extractLsb' 7 5) (st.pc + 4#64) with pc := t }) .quick := by
  cases hm : jumpMisaligned t
  · exact .went (went_jump h hr f hk rd_val ht hm) (runs_write hp _ _ _)
  · exact .trapped (jump_trapped h hr f (by rcases hk with rfl | rfl <;> simp) ht hm)
      (tx_nil h f (by rcases hk with rfl | rfl <;> decide))

theorem exec_jal (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b1101111#7) : Runs s st (decodeStage3 w) := by
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have f : Flags s .jal := by flags [hop, n1, n2, n3, n4, n5, n6]
  exact jump_result h hp hr f (.inl rfl) (by rw [target_eq, f.jalr, f.jal, hr.pc]; rfl)

theorem exec_jalr (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b1100111#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (s.reg .ir).extractLsb' 12 3 = 0#3
  · simp only [h3, BitVec.reduceBEq, ↓reduceIte]
    have f : Flags s .jalr := by flags [hop, h3, n1, n2, n3, n4, n5, n6]
    exact jump_result h hp hr f (.inr rfl) (by rw [target_eq, f.jalr, ha]; rfl)
  · replace h3 := beq_eq_false_iff_ne.mpr h3
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    exact hi (by flags [hop, h3, n1, n2, n3, n4, n5, n6])

theorem taken_eq : val s .taken = (if (val s .f3).extractLsb' 2 1 = 1#1 then
      (if (val s .f3).extractLsb' 1 1 = 1#1 then BitVec.ofBool (BitVec.ult (s.reg .a) (s.reg .b))
        else BitVec.ofBool (BitVec.slt (s.reg .a) (s.reg .b)))
      else BitVec.ofBool (s.reg .a == s.reg .b)) ^^^ (val s .f3).extractLsb' 0 1 := val_eq s _

theorem flip (b : Bool) : BitVec.ofBool b ^^^ 1#1 = BitVec.ofBool (!b) := by cases b <;> rfl
theorem noflip (b : Bool) : BitVec.ofBool b ^^^ 0#1 = BitVec.ofBool b := by cases b <;> rfl

theorem branch_result (h : s.reg .phase = Phase.exec) (hp : st.halted = false) (hr : Rel s st) (f : Flags s .branch)
    {t : BitVec 64} (ht : val s .target = t) {take : Bool} (htk : val s .taken = BitVec.ofBool take) :
    Result s st (if take && jumpMisaligned t then trap3 st CAUSE_FETCH_MISALIGNED t
      else { st with pc := if take then t else st.pc + 4#64 }) .quick := by
  cases hm : take && jumpMisaligned t
  · exact .went (went_branch h hr f ht htk hm) hp
  · rw [Bool.and_eq_true] at hm
    exact .trapped (jump_trapped h hr f (.inr (.inr ⟨rfl, by rw [htk, hm.1]; rfl⟩)) ht hm.2) (tx_nil h f (by decide))

theorem exec_branch (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b1100011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  case inr.inr.inl | inr.inr.inr.inl => exact hi (by flags [hop, h3, n1, n2, n3, n4, n5, n6])
  all_goals
    have f : Flags s .branch := by flags [hop, h3, n1, n2, n3, n4, n5, n6]
    have ht : val s .target = st.pc + ((s.reg .ir).extractLsb' 31 1 ++ (s.reg .ir).extractLsb' 7 1 ++
        (s.reg .ir).extractLsb' 25 6 ++ (s.reg .ir).extractLsb' 8 4 ++ 0#1 : BitVec 13).signExtend 64 := by
      rw [target_eq, f.jalr, f.jal, hr.pc]; rfl
    refine branch_result h hp hr f ht ?_
    rw [taken_eq, show val s .f3 = _ from f3_val.trans h3, ha, hb]
    first | exact noflip _ | exact flip _

/-! ### Loads -/

/-- The count of translations, which no program can see, does not matter here. -/
theorem Result.of_walks {st1 st' : Stage3State} (e : bumpDataWalk st = st1) (h : Result s st1 st' .quick) :
    Result s st st' .quick := by
  have hu : st1.uartTx = st.uartTx := by rw [← e]; unfold bumpDataWalk; split <;> rfl
  have hh : st1.halted = st.halted := by rw [← e]; unfold bumpDataWalk; split <;> rfl
  obtain ⟨k, hk, ht, hm, o, hw⟩ := h
  refine ⟨k, hk, ht, hm, ?_, hw⟩
  cases o with
  | went h hp => exact .went ⟨h.exec, h.phase, h.rel, by rw [h.sent, hu]⟩ hp
  | loaded a b c d r u p => exact .loaded a b c d r (u.trans hu) p
  | halted a r h u t => exact .halted a r h (u.trans hu) t
  | trapped a t u p => exact .trapped a t (u.trans hu) (p.trans hh)

theorem Ready.of_walks {st1 : Stage3State} (e : bumpDataWalk st = st1) (r : Ready s st w) :
    Ready s st1 w ∧ st1.pc = st.pc ∧ (CsrLegal st → CsrLegal st1) ∧ (∀ x, readReg3 st1 x = readReg3 st x) := by
  subst e; unfold bumpDataWalk
  split
  · exact ⟨⟨r.phase, r.phys, r.runs, ⟨r.rel.pc, r.rel.regs, r.rel.ram, fun c => (r.rel.csr c).trans (by
      cases c <;> rfl), r.rel.priv⟩, r.ir, r.a, r.b⟩, rfl, id, fun _ => rfl⟩
  · exact ⟨r, rfl, id, fun _ => rfl⟩

theorem doLoad3_byte {st1 : Stage3State} (e : bumpDataWalk st = st1)
    (hl : satpMode st1.satp = SATP_MODE_BARE ∨ satpMode st1.satp = SATP_MODE_SV39) {va pa : BitVec 64}
    (hp : place st1.dataView va .read = .ok pa) (np : BitVec 64) (rd : BitVec 5) (sg : Bool) :
    doLoad3 st np rd va 1 sg =
      if dataCrosses st1 va 1 then trap3 st1 (crossCause st1 pa .read) va else
      if dataOk st1 pa 1 .read then
        if inUart pa then
          { writeReg3 st1 rd (if pa == UART0_BASE + 5#64 then 0x60#64 else 0#64) with pc := np }
        else if inDramRange pa 1 then
          { writeReg3 st1 rd (if sg then (st1.mem pa).signExtend 64 else (st1.mem pa).zeroExtend 64) with pc := np }
        else trap3 st1 CAUSE_LOAD_FAULT va
      else trap3 st1 CAUSE_LOAD_FAULT va := by
  simp only [doLoad3, e, translate_placed hl hp, faultAddr_placed hl hp, crossCause, loadBytePhys3, inUart, inDramRange]
  cases dataCrosses st1 va 1
  case true =>
    cases hx : pmpAllow8 st1 (dataMode st1) pa (accessToPmpMask .read)
    · exact congrArg (trap3 st1 CAUSE_LOAD_FAULT) (dataFault_cross hx)
    · rfl
  cases dataOk st1 pa 1 .read
  · exact congrArg (trap3 st1 CAUSE_LOAD_FAULT) (dataFault_byte (st := st1) (acc := .read))
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases hu : (decide (UART0_BASE ≤ pa) && decide (pa < UART0_BASE + 8#64)) = true
  · simp only [hu, ↓reduceIte]
    cases pa == UART0_BASE + 5#64 <;> cases sg <;> rfl
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases inDram pa <;> rfl

theorem doLoad3_wide {st1 : Stage3State} (e : bumpDataWalk st = st1)
    (hl : satpMode st1.satp = SATP_MODE_BARE ∨ satpMode st1.satp = SATP_MODE_SV39) {va pa : BitVec 64}
    (hp : place st1.dataView va .read = .ok pa) (np : BitVec 64) (rd : BitVec 5) (sg : Bool) :
    (doLoad3 st np rd va 2 sg = if dataCrosses st1 va 2 then trap3 st1 (crossCause st1 pa .read) va else
      if dataOk st1 pa 2 .read then if inDramRange pa 2 then
        { writeReg3 st1 rd (if sg then (readU16 st1.mem pa).signExtend 64 else (readU16 st1.mem pa).zeroExtend 64)
          with pc := np } else trap3 st1 CAUSE_LOAD_FAULT va else trap3 st1 CAUSE_LOAD_FAULT (dataFault st1 va pa 2 .read)) ∧
    (doLoad3 st np rd va 4 sg = if dataCrosses st1 va 4 then trap3 st1 (crossCause st1 pa .read) va else
      if dataOk st1 pa 4 .read then if inDramRange pa 4 then
        { writeReg3 st1 rd (if sg then (readU32 st1.mem pa).signExtend 64 else (readU32 st1.mem pa).zeroExtend 64)
          with pc := np } else trap3 st1 CAUSE_LOAD_FAULT va else trap3 st1 CAUSE_LOAD_FAULT (dataFault st1 va pa 4 .read)) ∧
    (doLoad3 st np rd va 8 sg = if dataCrosses st1 va 8 then trap3 st1 (crossCause st1 pa .read) va else
      if dataOk st1 pa 8 .read then if inDramRange pa 8 then
        { writeReg3 st1 rd (readU64 st1.mem pa) with pc := np } else trap3 st1 CAUSE_LOAD_FAULT va
        else trap3 st1 CAUSE_LOAD_FAULT (dataFault st1 va pa 8 .read)) := by
  simp only [doLoad3, e, translate_placed hl hp, faultAddr_placed hl hp, crossCause]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    cases dataCrosses st1 va _
    case true =>
      cases hx : pmpAllow8 st1 (dataMode st1) pa (accessToPmpMask .read)
      · exact congrArg (trap3 st1 CAUSE_LOAD_FAULT) (dataFault_cross hx)
      · rfl
    cases dataOk st1 pa _ .read <;> rfl

/-- The exceptions of the translation. -/
theorem doLoad3_fault {st1 : Stage3State} (e : bumpDataWalk st = st1)
    (hl : satpMode st1.satp = SATP_MODE_BARE ∨ satpMode st1.satp = SATP_MODE_SV39) (va np : BitVec 64) (rd : BitVec 5) (sg : Bool)
    (n : Nat) :
    (place st1.dataView va .read = .pageFault → doLoad3 st np rd va n sg = trap3 st1 (pageCause .read) va) ∧
    (place st1.dataView va .read = .accessFault → doLoad3 st np rd va n sg = trap3 st1 (accessCause .read) va) := by
  constructor <;> intro hp
  · simp only [doLoad3, e, translate_eq (st := st1.dataView) hl, hp]; rfl
  · have h1 := accessFaultAddr3_first st1.dataView va n .read (fun pa => by
      rw [translate_eq (st := st1.dataView) hl, hp]; simp)
    simp only [doLoad3, e, translate_eq (st := st1.dataView) hl, hp, h1]; rfl

theorem loaded_eq : val s .loaded = match val s .f3 with
    | 0#3 => (val s (.rbyte 0)).signExtend 64
    | 1#3 => (val s (.rbyte 1) ++ val s (.rbyte 0)).signExtend 64
    | 2#3 => (val s (.rbyte 3) ++ val s (.rbyte 2) ++ val s (.rbyte 1) ++ val s (.rbyte 0)).signExtend 64
    | 4#3 => (val s (.rbyte 0)).zeroExtend 64
    | 5#3 => (val s (.rbyte 1) ++ val s (.rbyte 0)).zeroExtend 64
    | 6#3 => (val s (.rbyte 3) ++ val s (.rbyte 2) ++ val s (.rbyte 1) ++ val s (.rbyte 0)).zeroExtend 64
    | _ => val s (.rbyte 7) ++ val s (.rbyte 6) ++ val s (.rbyte 5) ++ val s (.rbyte 4) ++ val s (.rbyte 3) ++
        val s (.rbyte 2) ++ val s (.rbyte 1) ++ val s (.rbyte 0) := by
  rw [val_eq, show val s (.rbyte 3) ++ val s (.rbyte 2) ++ val s (.rbyte 1) ++ val s (.rbyte 0) = val s .word from
    (val_eq s .word).symm, show val s (.rbyte 1) ++ val s (.rbyte 0) = val s .half from (val_eq s .half).symm,
    show val s (.rbyte 7) ++ val s (.rbyte 6) ++ val s (.rbyte 5) ++ val s (.rbyte 4) ++ val s (.rbyte 3) ++
        val s (.rbyte 2) ++ val s (.rbyte 1) ++ val s (.rbyte 0) = val s .pte from (val_eq s .pte).symm]
  simp only [wire, sel8_eval, Ref.val, val]
  generalize core.settle s .f3 = x
  revert x
  apply fin8_eta <;> rfl

theorem load_wide {va a : BitVec 64} (p : Placed s st .read va a) (hp : st.halted = false) (f : Flags s .load) {n : Nat}
    (hn : (sizeOf (val s .f3)).toNat = n) (hn0 : n ≠ 0) {rd : BitVec 5} (hrd : (s.reg .ir).extractLsb' 7 5 = rd) {v : BitVec 64}
    (hv : ∀ s' : State R M, val s' .f3 = val s .f3 →
      (∀ k : Fin 8, k.val ≤ n → val s' (.rbyte k) = st.mem (a + BitVec.ofNat 64 k.val)) → val s' .loaded = v) :
    Outcome s st (if dataCrosses st va (n + 1) then trap3 st (crossCause st a .read) va else
      if dataOk st a (n + 1) .read then if inDramRange a (n + 1) then
        { writeReg3 st rd v with pc := st.pc + 4#64 }
      else trap3 st CAUSE_LOAD_FAULT va else trap3 st CAUSE_LOAD_FAULT (dataFault st va a (n + 1) .read)) := by
  subst hrd
  have h := p.phase
  cases hc : dataCrosses st va (n + 1)
  case true => exact placed_crossing p f (.inl ⟨rfl, rfl⟩) hn hc
  obtain ⟨c1, c2, c3⟩ := placed_checked p f (.inl ⟨rfl, rfl⟩) hn hc
  have h0 := startWalk_zero (p.need f (.inl ⟨rfl, rfl⟩))
  have hx := access_trapped h h0 p.rel f (.inl rfl) hn c1 (cause := CAUSE_LOAD_FAULT)
  have ha := p.addr
  rw [c2, ha] at hx
  cases ho : dataOk st a (n + 1) .read
  · exact .trapped (hx (by rw [ho]; rfl) c3) (tx_nil h f (by decide))
  · cases hd : inDramRange a (n + 1)
    · rw [dataFault_outside hd] at hx
      exact .trapped (hx (by rw [allowed, hd, beq_eq_false_iff_ne.mpr hn0]; simp) c3) (tx_nil h f (by decide))
    · subst ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := went_load h h0 p.rel f hn (by rw [c1, ho]; rfl) hd rd_val hv
      exact .loaded h1 h2 h3 h4 h5 (writeReg3_uart _ _ _) (runs_write hp _ _ _)

theorem load_byte {va a : BitVec 64} (p : Placed s st .read va a) (hp : st.halted = false) (f : Flags s .load)
    (hn : (sizeOf (val s .f3)).toNat = 0) {rd : BitVec 5} (hrd : (s.reg .ir).extractLsb' 7 5 = rd) {v : BitVec 64}
    (hv : ∀ s' : State R M, val s' .f3 = val s .f3 →
      (∀ k : Fin 8, k.val ≤ 0 → val s' (.rbyte k) = st.mem (a + BitVec.ofNat 64 k.val)) → val s' .loaded = v) :
    Outcome s st (if dataCrosses st va 1 then trap3 st (crossCause st a .read) va else
      if dataOk st a 1 .read then if inUart a then
        { writeReg3 st rd (if a == UART0_BASE + 5#64 then 0x60#64 else 0#64)
          with pc := st.pc + 4#64 }
      else if inDramRange a 1 then { writeReg3 st rd v with pc := st.pc + 4#64 }
      else trap3 st CAUSE_LOAD_FAULT va else trap3 st CAUSE_LOAD_FAULT va) := by
  subst hrd
  have h := p.phase
  cases hc : dataCrosses st va 1
  case true => exact placed_crossing p f (.inl ⟨rfl, rfl⟩) hn hc
  obtain ⟨c1, c2, c3⟩ := placed_checked p f (.inl ⟨rfl, rfl⟩) hn hc
  have h0 := startWalk_zero (p.need f (.inl ⟨rfl, rfl⟩))
  have hx := access_trapped h h0 p.rel f (.inl rfl) hn c1 (cause := CAUSE_LOAD_FAULT)
  have ha := p.addr
  rw [c2, ha, dataFault_byte] at hx
  cases ho : dataOk st a 1 .read
  · exact .trapped (hx (by rw [ho]; rfl) c3) (tx_nil h f (by decide))
  · have c1' : val s .permitted = 1#1 := by rw [c1, ho]; rfl
    cases hu : inUart a
    · cases hd : inDramRange a 1
      · exact .trapped (hx (by rw [allowed, hd, hu]; simp) c3) (tx_nil h f (by decide))
      · subst ha
        obtain ⟨h1, h2, h3, h4, h5⟩ := went_load h h0 p.rel f hn c1' hd rd_val hv
        exact .loaded h1 h2 h3 h4 h5 (writeReg3_uart _ _ _) (runs_write hp _ _ _)
    · subst ha
      exact .went (went_load_uart h h0 p.rel f hn c1' hu rd_val) (runs_write hp _ _ _)

theorem exec_load (r : Ready s st w) (hl : CsrLegal st) (hop : w.extractLsb' 0 7 = 0b0000011#7) :
    Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨st1, e⟩ : ∃ st1, bumpDataWalk st = st1 := ⟨_, rfl⟩
  obtain ⟨r1, e1, e2, e3⟩ := r.of_walks e
  have hl1 := e2 hl
  have r0 := r1
  obtain ⟨_, _, hp, hr, rfl, ha, _⟩ := r1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have addr (f : Flags s .load) : s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) =
      readReg3 st ((s.reg .ir).extractLsb' 15 5) + ((s.reg .ir).extractLsb' 20 12).signExtend 64 := by
    rw [f.store, ha, e3, val_eq s .immIx]
    change _ + (val s .immI).signExtend 64 = _
    rw [val_eq s .immI]; rfl
  have z (a : BitVec 64) : a + BitVec.ofNat 64 (0 : Fin 8).val = a := BitVec.add_zero a
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  case inr.inr.inr.inr.inr.inr.inr => exact hi (by flags [hop, h3, n1, n2, n3, n4, n5, n6])
  all_goals
    have F (s' : State R M) (k : s'.reg .ir = s.reg .ir) : Flags s' .load := by flags [k, hop, h3, n1, n2, n3, n4, n5, n6]
    have F3 (s' : State R M) (k : s'.reg .ir = s.reg .ir) : val s' .f3 = _ := (f3_val.trans (by rw [k])).trans h3
    have hrd (s' : State R M) (k : s'.reg .ir = s.reg .ir) : (s'.reg .ir).extractLsb' 7 5 = (s.reg .ir).extractLsb' 7 5 := by rw [k]
    first
      | change Result s st (doLoad3 st (st.pc + 4#64) _ _ _ false) .quick
      | change Result s st (doLoad3 st (st.pc + 4#64) _ _ _ true) .quick
    refine Result.of_walks e (access_result r0 hl1 (F s rfl) (.inl ⟨rfl, rfl⟩) (addr (F s rfl)) (doLoad3_fault e hl1.satp _ _ _ _ _).1
      (doLoad3_fault e hl1.satp _ _ _ _ _).2 fun s1 a pl hh => ?_)
    have f := F s1 hh.ir
    have hf3 := F3 s1 hh.ir
    rw [← e1]
  case inl | inr.inr.inr.inr.inl =>
    rw [doLoad3_byte e hl1.satp pl.place]
    refine load_byte pl hp f (by rw [hf3]; rfl) (hrd s1 hh.ir) fun s' e hk => ?_
    rw [loaded_eq, e, hf3, hk 0 (by decide), z]; rfl
  case inr.inl | inr.inr.inr.inr.inr.inl =>
    rw [(doLoad3_wide e hl1.satp pl.place _ _ _).1]
    refine load_wide pl hp f (n := 1) (by rw [hf3]; rfl) (by decide) (hrd s1 hh.ir) fun s' e hk => ?_
    rw [loaded_eq, e, hf3, hk 0 (by decide), hk 1 (by decide), z]; rfl
  case inr.inr.inl | inr.inr.inr.inr.inr.inr.inl =>
    rw [(doLoad3_wide e hl1.satp pl.place _ _ _).2.1]
    refine load_wide pl hp f (n := 3) (by rw [hf3]; rfl) (by decide) (hrd s1 hh.ir) fun s' e hk => ?_
    rw [loaded_eq, e, hf3, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), z]; rfl
  case inr.inr.inr.inl =>
    rw [(doLoad3_wide e hl1.satp pl.place _ _ _).2.2]
    refine load_wide pl hp f (n := 7) (by rw [hf3]; rfl) (by decide) (hrd s1 hh.ir) fun s' e hk => ?_
    rw [loaded_eq, e, hf3, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide),
      hk 5 (by decide), hk 6 (by decide), hk 7 (by decide), z]; rfl

/-! ### Stores -/

theorem doStore3_byte {st1 : Stage3State} (e : bumpDataWalk st = st1)
    (hl : satpMode st1.satp = SATP_MODE_BARE ∨ satpMode st1.satp = SATP_MODE_SV39) {va pa : BitVec 64}
    (hp : place st1.dataView va .write = .ok pa) (np v : BitVec 64) : doStore3 st np va v 1 =
      if dataCrosses st1 va 1 then trap3 st1 (crossCause st1 pa .write) va else
      if dataOk st1 pa 1 .write then
        if inUart pa then
          { st1 with uartTx := if pa == UART0_BASE then st1.uartTx ++ [v.extractLsb' 0 8] else st1.uartTx, pc := np }
        else if inDramRange pa 1 then { st1 with mem := writeBytes st1.mem pa v 0, pc := np }
        else trap3 st1 CAUSE_STORE_FAULT va
      else trap3 st1 CAUSE_STORE_FAULT va := by
  simp only [doStore3, e, translate_placed hl hp, faultAddr_placed hl hp, crossCause, storeBytePhys3, inDramRange, writeByte_eq]
  cases dataCrosses st1 va 1
  case true =>
    cases hx : pmpAllow8 st1 (dataMode st1) pa (accessToPmpMask .write)
    · exact congrArg (trap3 st1 CAUSE_STORE_FAULT) (dataFault_cross hx)
    · rfl
  cases dataOk st1 pa 1 .write
  · exact congrArg (trap3 st1 CAUSE_STORE_FAULT) (dataFault_byte (st := st1) (acc := .write))
  simp only [↓reduceIte, Bool.false_eq_true]
  by_cases h0 : pa = UART0_BASE
  · subst h0; rfl
  · have h0' : (pa == UART0_BASE) = false := beq_eq_false_iff_ne.mpr h0
    have hlt : (decide (UART0_BASE < pa) && decide (pa < UART0_BASE + 8#64)) = inUart pa := by
      rw [Bool.eq_iff_iff, inUart_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.lt_def,
        BitVec.lt_def, show UART0_BASE.toNat = 0x10000000 from rfl, show (UART0_BASE + 8#64).toNat = 0x10000008 from rfl]
      have : pa.toNat ≠ 0x10000000 := fun e => h0 (BitVec.eq_of_toNat_eq e)
      omega
    simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte]
    cases inUart pa
    · cases inDram pa <;> rfl
    · rfl

theorem doStore3_wide {st1 : Stage3State} (e : bumpDataWalk st = st1)
    (hl : satpMode st1.satp = SATP_MODE_BARE ∨ satpMode st1.satp = SATP_MODE_SV39) {va pa : BitVec 64}
    (hp : place st1.dataView va .write = .ok pa) (np v : BitVec 64) :
    (doStore3 st np va v 2 = if dataCrosses st1 va 2 then trap3 st1 (crossCause st1 pa .write) va else
      if dataOk st1 pa 2 .write then if inDramRange pa 2 then { st1 with mem := writeBytes st1.mem pa v 1, pc := np }
      else trap3 st1 CAUSE_STORE_FAULT va else trap3 st1 CAUSE_STORE_FAULT (dataFault st1 va pa 2 .write)) ∧
    (doStore3 st np va v 4 = if dataCrosses st1 va 4 then trap3 st1 (crossCause st1 pa .write) va else
      if dataOk st1 pa 4 .write then if inDramRange pa 4 then { st1 with mem := writeBytes st1.mem pa v 3, pc := np }
      else trap3 st1 CAUSE_STORE_FAULT va else trap3 st1 CAUSE_STORE_FAULT (dataFault st1 va pa 4 .write)) ∧
    (doStore3 st np va v 8 = if dataCrosses st1 va 8 then trap3 st1 (crossCause st1 pa .write) va else
      if dataOk st1 pa 8 .write then if inDramRange pa 8 then { st1 with mem := writeBytes st1.mem pa v 7, pc := np }
      else trap3 st1 CAUSE_STORE_FAULT va else trap3 st1 CAUSE_STORE_FAULT (dataFault st1 va pa 8 .write)) := by
  simp only [doStore3, e, translate_placed hl hp, faultAddr_placed hl hp, crossCause, writeU16_eq, writeU32_eq, writeU64_eq]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    cases dataCrosses st1 va _
    case true =>
      cases hx : pmpAllow8 st1 (dataMode st1) pa (accessToPmpMask .write)
      · exact congrArg (trap3 st1 CAUSE_STORE_FAULT) (dataFault_cross hx)
      · rfl
    cases dataOk st1 pa _ .write <;> rfl

theorem doStore3_fault {st1 : Stage3State} (e : bumpDataWalk st = st1)
    (hl : satpMode st1.satp = SATP_MODE_BARE ∨ satpMode st1.satp = SATP_MODE_SV39) (va np v : BitVec 64) (n : Nat) :
    (place st1.dataView va .write = .pageFault → doStore3 st np va v n = trap3 st1 (pageCause .write) va) ∧
    (place st1.dataView va .write = .accessFault → doStore3 st np va v n = trap3 st1 (accessCause .write) va) := by
  constructor <;> intro hp
  · simp only [doStore3, e, translate_eq (st := st1.dataView) hl, hp]; rfl
  · have h1 := accessFaultAddr3_first st1.dataView va n .write (fun pa => by
      rw [translate_eq (st := st1.dataView) hl, hp]; simp)
    simp only [doStore3, e, translate_eq (st := st1.dataView) hl, hp, h1]; rfl

/-- A store that is not allowed sends nothing. -/
theorem tx_refused (h : s.reg .phase = Phase.exec) {n : Nat} (hn : (sizeOf (val s .f3)).toNat = n) {p : Bool}
    (hp : val s .permitted = BitVec.ofBool p) (ha : (p && allowed (val s .addr) n) = false) : tx s = [] := by
  have hu : val s .uartValid = 0#1 := by
    rw [uartValid_eq h, storeUart_eq, isByte_eq, isUart_eq, hn, hp]
    rw [allowed] at ha
    clear hp
    revert ha
    generalize inDramRange _ _ = e
    generalize (n == 0) = a; generalize inUart _ = b; generalize val s .isStore = c
    generalize BitVec.ofBool (_ == 0#3) = d
    revert p a b c d e; decide
  rw [tx, hu]; rfl

theorem store_wide {va a : BitVec 64} (p : Placed s st .write va a) (hp : st.halted = false) (f : Flags s .store) {n : Nat}
    (hn : (sizeOf (val s .f3)).toNat = n) (hn0 : n ≠ 0) {v : BitVec 64} (hv : s.reg .b = v) :
    Outcome s st (if dataCrosses st va (n + 1) then trap3 st (crossCause st a .write) va else
      if dataOk st a (n + 1) .write then
      if inDramRange a (n + 1) then { st with mem := writeBytes st.mem a v n, pc := st.pc + 4#64 }
      else trap3 st CAUSE_STORE_FAULT va else trap3 st CAUSE_STORE_FAULT (dataFault st va a (n + 1) .write)) := by
  have h := p.phase
  cases hc : dataCrosses st va (n + 1)
  case true => exact placed_crossing p f (.inr ⟨rfl, rfl⟩) hn hc
  obtain ⟨c1, c2, c3⟩ := placed_checked p f (.inr ⟨rfl, rfl⟩) hn hc
  have h0 := startWalk_zero (p.need f (.inr ⟨rfl, rfl⟩))
  have hx := access_trapped h h0 p.rel f (.inr rfl) hn c1 (cause := CAUSE_STORE_FAULT)
  have ht := tx_refused h hn c1
  have ha := p.addr
  subst ha hv
  rw [c2] at hx
  cases ho : dataOk st (val s .addr) (n + 1) .write
  · have ha : (dataOk st (val s .addr) (n + 1) .write && allowed (val s .addr) n) = false := by rw [ho]; rfl
    exact .trapped (hx ha c3) (ht ha)
  · cases hd : inDramRange (val s .addr) (n + 1)
    · have ha : (dataOk st (val s .addr) (n + 1) .write && allowed (val s .addr) n) = false := by
        rw [allowed, hd, beq_eq_false_iff_ne.mpr hn0]; simp
      rw [dataFault_outside hd] at hx
      exact .trapped (hx ha c3) (ht ha)
    · exact .went (went_store h h0 p.rel f hn (by rw [c1, ho]; rfl) hd) hp

theorem store_byte {va a : BitVec 64} (p : Placed s st .write va a) (hp : st.halted = false) (f : Flags s .store)
    (hn : (sizeOf (val s .f3)).toNat = 0) {v : BitVec 64} (hv : s.reg .b = v) :
    Outcome s st (if dataCrosses st va 1 then trap3 st (crossCause st a .write) va else
      if dataOk st a 1 .write then if inUart a then
        { st with uartTx := if a == UART0_BASE then st.uartTx ++ [v.extractLsb' 0 8] else st.uartTx, pc := st.pc + 4#64 }
      else if inDramRange a 1 then { st with mem := writeBytes st.mem a v 0, pc := st.pc + 4#64 }
      else trap3 st CAUSE_STORE_FAULT va else trap3 st CAUSE_STORE_FAULT va) := by
  have h := p.phase
  cases hc : dataCrosses st va 1
  case true => exact placed_crossing p f (.inr ⟨rfl, rfl⟩) hn hc
  obtain ⟨c1, c2, c3⟩ := placed_checked p f (.inr ⟨rfl, rfl⟩) hn hc
  have h0 := startWalk_zero (p.need f (.inr ⟨rfl, rfl⟩))
  have hx := access_trapped h h0 p.rel f (.inr rfl) hn c1 (cause := CAUSE_STORE_FAULT)
  have ht := tx_refused h hn c1
  have ha := p.addr
  subst ha hv
  rw [c2, dataFault_byte] at hx
  cases ho : dataOk st (val s .addr) 1 .write
  · have ha : (dataOk st (val s .addr) 1 .write && allowed (val s .addr) 0) = false := by rw [ho]; rfl
    exact .trapped (hx ha c3) (ht ha)
  · have c1' : val s .permitted = 1#1 := by rw [c1, ho]; rfl
    cases hu : inUart (val s .addr)
    · cases hd : inDramRange (val s .addr) 1
      · have ha : (dataOk st (val s .addr) 1 .write && allowed (val s .addr) 0) = false := by
          rw [allowed, hd, hu]; simp
        exact .trapped (hx ha c3) (ht ha)
      · exact .went (went_store h h0 p.rel f hn c1' hd) hp
    · exact .went (went_store_uart h h0 p.rel f hn c1' hu) hp

theorem exec_store_op (r : Ready s st w) (hl : CsrLegal st) (hop : w.extractLsb' 0 7 = 0b0100011#7) :
    Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨st1, e⟩ : ∃ st1, bumpDataWalk st = st1 := ⟨_, rfl⟩
  obtain ⟨r1, e1, e2, e3⟩ := r.of_walks e
  have hl1 := e2 hl
  have r0 := r1
  obtain ⟨_, _, hp, hr, rfl, ha, hb⟩ := r1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n5, BitVec.reduceBEq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have addr (f : Flags s .store) : s.reg .a + (if val s .isStore = 1#1 then val s .immSx else val s .immIx) =
      readReg3 st ((s.reg .ir).extractLsb' 15 5) +
      ((s.reg .ir).extractLsb' 25 7 ++ (s.reg .ir).extractLsb' 7 5 : BitVec 12).signExtend 64 := by
    rw [f.store, ha, e3, val_eq s .immSx]
    change _ + (val s .immS).signExtend 64 = _
    rw [val_eq s .immS]; rfl
  rw [e3] at hb
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  case inr.inr.inr.inr.inl | inr.inr.inr.inr.inr.inl | inr.inr.inr.inr.inr.inr.inl | inr.inr.inr.inr.inr.inr.inr =>
    exact hi (by flags [hop, h3, n1, n2, n3, n4, n5, n6])
  all_goals
    have F (s' : State R M) (k : s'.reg .ir = s.reg .ir) : Flags s' .store := by flags [k, hop, h3, n1, n2, n3, n4, n5, n6]
    have F3 (s' : State R M) (k : s'.reg .ir = s.reg .ir) : val s' .f3 = _ := (f3_val.trans (by rw [k])).trans h3
    change Result s st (doStore3 st (st.pc + 4#64) _ _ _) .quick
    refine Result.of_walks e (access_result r0 hl1 (F s rfl) (.inr ⟨rfl, rfl⟩) (addr (F s rfl)) (doStore3_fault e hl1.satp _ _ _ _).1
      (doStore3_fault e hl1.satp _ _ _ _).2 fun s1 a pl hh => ?_)
    have f := F s1 hh.ir
    have hf3 := F3 s1 hh.ir
    rw [← e1]
  · rw [doStore3_byte e hl1.satp pl.place]
    exact store_byte pl hp f (by rw [hf3]; rfl) (hh.b.trans hb)
  · rw [(doStore3_wide e hl1.satp pl.place _ _).1]
    exact store_wide pl hp f (n := 1) (by rw [hf3]; rfl) (by decide) (hh.b.trans hb)
  · rw [(doStore3_wide e hl1.satp pl.place _ _).2.1]
    exact store_wide pl hp f (n := 3) (by rw [hf3]; rfl) (by decide) (hh.b.trans hb)
  · rw [(doStore3_wide e hl1.satp pl.place _ _).2.2]
    exact store_wide pl hp f (n := 7) (by rw [hf3]; rfl) (by decide) (hh.b.trans hb)

/-! ### The other groups -/

/-- `Flags` for one particular word. -/
macro "flags_of" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    constructor <;> (
      rw [val_eq]
      simp [wire, oneOf, Expr.eval, Ref.val, op_val, f3_val, f7_val, rd_val, encWfi, encMret, encEcall, encEbreak,
        encSret, $ls,*]
      try decide)))

theorem exec_fence (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b0001111#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system hop (by decide)
  unfold decodeStage3
  simp only [hop, BitVec.reduceBEq, ↓reduceIte]
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  case inl | inr.inl =>
    exact .went (went_fence h hr (by flags [hop, h3, n1, n2, n3, n4, n5, n6])) hp
  all_goals exact hi (by flags [hop, h3, n1, n2, n3, n4, n5, n6])

theorem not_one {b : Bool} (h : b = true) : BitVec.ofBool (!b) = 0#1 := by rw [h]; rfl
theorem not_zero {b : Bool} (h : b = false) : BitVec.ofBool (!b) = 1#1 := by rw [h]; rfl

/-- The opcode SYSTEM: `ecall`, `ebreak`, `wfi`, `mret`, `sret`, `sfence.vma` and the instructions for CSRs. -/
theorem exec_system (r : Ready s st w) (hop : w.extractLsb' 0 7 = 0b1110011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  have refuse (f : Flags s .illegal) : Result s st (trap3 st CAUSE_ILLEGAL_INSN ((s.reg .ir).zeroExtend 64)) .quick :=
    .trapped (trapped_system h hr f (.inr (.inr ⟨rfl, rfl, rfl⟩))) (tx_nil h f (by decide))
  by_cases c1 : s.reg .ir = encWfi
  · have ho := allowedWith_eq hr 21
    have hd : decodeStage3 (s.reg .ir) = .base .wfi := by rw [c1]; decide
    unfold Runs
    rw [hd]
    change Result s st (if wfiIllegal st.privMode st.mstatus = true then _ else _) .quick
    cases hx : wfiIllegal st.privMode st.mstatus
    · replace ho := ho.trans (not_zero hx)
      have f : Flags s .wfi := by flags_of [c1, ho]
      obtain ⟨h1, h2⟩ := halted_wfi h hr f
      exact Outcome.now (st := st) (.halted h1 h2 rfl rfl (tx_nil h f (by decide)))
    · replace ho := ho.trans (not_one hx)
      exact refuse (by flags_of [c1, ho])
  by_cases c2 : s.reg .ir = encMret
  · have hd : decodeStage3 (s.reg .ir) = .base .mret := by rw [c2]; decide
    unfold Runs
    rw [hd]
    change Result s st (if (st.privMode != PRIV_M) = true then _ else _) .quick
    cases hx : st.privMode == PRIV_M
    · rw [bne, hx]
      have ho : (s.reg .priv == PRIV_M) = false := by rw [hr.priv, hx]
      exact refuse (by flags_of [c2, ho])
    · rw [bne, hx]
      have ho : (s.reg .priv == PRIV_M) = true := by rw [hr.priv, hx]
      exact .went (went_mret h hr (by flags_of [c2, ho])) hp
  by_cases c3 : s.reg .ir = encEcall
  · have hd : decodeStage3 (s.reg .ir) = .base .ecall := by rw [c3]; decide
    have f : Flags s .ecall := by flags_of [c3]
    unfold Runs
    rw [hd]
    exact .trapped (trapped_system h hr f (.inl ⟨rfl, rfl, rfl⟩)) (tx_nil h f (by decide))
  by_cases c4 : s.reg .ir = encEbreak
  · have hd : decodeStage3 (s.reg .ir) = .base .ebreak := by rw [c4]; decide
    have f : Flags s .ebreak := by flags_of [c4]
    rw [hd]
    exact .trapped (trapped_system h hr f (.inr (.inl ⟨rfl, rfl, rfl⟩))) (tx_nil h f (by decide))
  by_cases c5 : s.reg .ir = encSret
  · have ho := allowedWith_eq hr 22
    have hd : decodeStage3 (s.reg .ir) = .sret := by rw [c5]; decide
    unfold Runs
    rw [hd]
    change Result s st (if sretIllegal st.privMode st.mstatus = true then _ else _) .quick
    cases hx : sretIllegal st.privMode st.mstatus
    · replace ho := ho.trans (not_zero hx)
      exact .went (went_sret h hr (by flags_of [c5, ho])) hp
    · replace ho := ho.trans (not_one hx)
      exact refuse (by flags_of [c5, ho])
  have n1 := beq_eq_false_iff_ne.mpr c1
  have n2 := beq_eq_false_iff_ne.mpr c2
  have n3 := beq_eq_false_iff_ne.mpr c3
  have n4 := beq_eq_false_iff_ne.mpr c4
  have n5 := beq_eq_false_iff_ne.mpr c5
  unfold decodeStage3 decode
  simp only [hop, n1, n2, n3, n4, n5, BitVec.reduceBEq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hw := csrWrites_eq (s := s)
  have hv := csrNew_eq hr
  rw [ha] at hv
  rcases f3_cases ((s.reg .ir).extractLsb' 12 3) with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    simp only [h3, BitVec.reduceBEq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  case inl =>
    cases h7 : (s.reg .ir).extractLsb' 25 7 == 0b0001001#7
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hi (by flags [hop, h3, h7, n1, n2, n3, n4, n5])
    · cases hrd : (s.reg .ir).extractLsb' 7 5 == 0#5
      · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        exact hi (by flags [hop, h3, h7, hrd, n1, n2, n3, n4, n5])
      · have ho := allowedWith_eq hr 20
        change Result s st (if sfenceIllegal st.privMode st.mstatus = true then _ else _) .quick
        cases hx : sfenceIllegal st.privMode st.mstatus
        · replace ho := ho.trans (not_zero hx)
          exact .went (went_fence h hr (by flags [hop, h3, h7, hrd, ho, n1, n2, n3, n4, n5])) hp
        · replace ho := ho.trans (not_one hx)
          exact refuse (by flags [hop, h3, h7, hrd, ho, n1, n2, n3, n4, n5])
  case inr.inr.inr.inr.inl => exact hi (by flags [hop, h3, n1, n2, n3, n4, n5])
  all_goals
    rw [h3] at hw hv
    refine csr_result h hp hr (writes := _) hw (v := _) (hv.trans ?_) (fun ho => by
      change core.settle s .csrOk = 1#1 at ho; flags [hop, h3, ho, n1, n2, n3, n4, n5]) (fun ho => by
      change core.settle s .csrOk = 0#1 at ho; flags [hop, h3, ho, n1, n2, n3, n4, n5])
  all_goals rfl

theorem exec_other (r : Ready s st w) (o1 : w.extractLsb' 0 7 ≠ 0b0110011#7) (o2 : w.extractLsb' 0 7 ≠ 0b0010011#7)
    (o3 : w.extractLsb' 0 7 ≠ 0b0011011#7) (o4 : w.extractLsb' 0 7 ≠ 0b0111011#7) (o5 : w.extractLsb' 0 7 ≠ 0b0110111#7)
    (o6 : w.extractLsb' 0 7 ≠ 0b0010111#7) (o7 : w.extractLsb' 0 7 ≠ 0b1101111#7) (o8 : w.extractLsb' 0 7 ≠ 0b1100111#7)
    (o9 : w.extractLsb' 0 7 ≠ 0b1100011#7) (oa : w.extractLsb' 0 7 ≠ 0b0000011#7) (ob : w.extractLsb' 0 7 ≠ 0b0100011#7)
    (oc : w.extractLsb' 0 7 ≠ 0b0001111#7) (od : w.extractLsb' 0 7 ≠ 0b1110011#7) : Runs s st (decodeStage3 w) := by
  have hi := runs_illegal r
  obtain ⟨h, _, hp, hr, rfl, ha, hb⟩ := r
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := not_system rfl od
  rw [← beq_eq_false_iff_ne] at o1 o2 o3 o4 o5 o6 o7 o8 o9 oa ob oc od
  unfold decodeStage3 decode
  simp only [o1, o2, o3, o4, o5, o6, o7, o8, o9, oa, ob, oc, od, n1, n2, n3, n5, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  exact hi (by flags [o1, o2, o3, o4, o5, o6, o7, o8, o9, oa, ob, oc, od, n1, n2, n3, n4, n5, n6])

/-- **The phase `exec` does what the model does, for every 32-bit word.** -/
theorem exec_all (r : Ready s st w) (hl : CsrLegal st) : Runs s st (decodeStage3 w) := by
  by_cases o1 : w.extractLsb' 0 7 = 0b0110011#7
  · exact exec_reg r o1
  by_cases o2 : w.extractLsb' 0 7 = 0b0010011#7
  · exact exec_imm r o2
  by_cases o3 : w.extractLsb' 0 7 = 0b0011011#7
  · exact exec_immW r o3
  by_cases o4 : w.extractLsb' 0 7 = 0b0111011#7
  · exact exec_regW r o4
  by_cases o5 : w.extractLsb' 0 7 = 0b0110111#7
  · exact exec_lui r o5
  by_cases o6 : w.extractLsb' 0 7 = 0b0010111#7
  · exact exec_auipc r o6
  by_cases o7 : w.extractLsb' 0 7 = 0b1101111#7
  · exact exec_jal r o7
  by_cases o8 : w.extractLsb' 0 7 = 0b1100111#7
  · exact exec_jalr r o8
  by_cases o9 : w.extractLsb' 0 7 = 0b1100011#7
  · exact exec_branch r o9
  by_cases oa : w.extractLsb' 0 7 = 0b0000011#7
  · exact exec_load r hl oa
  by_cases ob : w.extractLsb' 0 7 = 0b0100011#7
  · exact exec_store_op r hl ob
  by_cases oc : w.extractLsb' 0 7 = 0b0001111#7
  · exact exec_fence r oc
  by_cases od : w.extractLsb' 0 7 = 0b1110011#7
  · exact exec_system r od
  exact exec_other r o1 o2 o3 o4 o5 o6 o7 o8 o9 oa ob oc od

end PhysProofSoC.Core64
