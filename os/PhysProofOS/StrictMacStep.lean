import PhysProofOS.IsolationSteps

/-!
# PhysProofOS.StrictMacStep — a second kernel, and how to follow it with the proofs about the first

The tag of the Stage-3 kernel covers a message only modulo `P61 = 2^61 - 1` (`IsolationLimits`). `bootStage3StrictRom` is
`bootStage3SuperoptRom` with two jumps changed and four instructions appended: before the kernel computes a tag it checks that the
message is less than `P61`, and otherwise refuses the call as it refuses a wrong one, with -1 in `a0`.

No other word moves, so the old kernel and all theorems about it stay as they are.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-- `2^61 - 1`. -/
def P61 : BitVec 64 := 0x1FFFFFFFFFFFFFFF#64

/-- The check, at `0x358`. The message is in `t5`. The register `t6` is free, because `wc_mac61` begins by setting it, and a refused
    call sets it to 0. -/
def strictCheck : List (BitVec 32) :=
  [ encAddi 31#5 0#5 0xFFF#12       -- 358: addi t6, x0, -1
  , encSrli 31#5 31#5 3#6           -- 35C: srli t6, t6, 3 (P61)
  , encBltu 30#5 31#5 (-72#13)      -- 360: bltu t5, t6, -72 (-> 0x318 wc_mac61)
  , encJal 0#5 (-184#21) ]          -- 364: jal x0, -184 (-> 0x2AC eperm)

/-- The kernel with the check. Both calls of `wc_mac61` go through it: `SYS_IPC_SEND_MAC` at `0x184`, `SYS_IPC_VERIFY_MAC` at `0x244`. -/
def bootStage3StrictRom : List (BitVec 32) :=
  (bootStage3SuperoptRom.set 97 (encJal 1#5 468#21)).set 145 (encJal 1#5 276#21) ++ strictCheck

/-! ### The new kernel in step with the old one -/

/-- The bytes of the first page with the new kernel. -/
def strictMem : BitVec 64 → BitVec 8 := initStage3Mem bootStage3StrictRom [] []

/-- The memory `m` with the new kernel in place of the old one. -/
def swapRom (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 := fun a => if inKernelCode a then strictMem a else m a

/-- The same machine with the new kernel. -/
def swap (st : Stage3State) : Stage3State := { st with mem := swapRom st.mem }

section
variable {st : Stage3State}

private theorem out_of_code {a : BitVec 64} (h : 0x80001000 ≤ a.toNat) : inKernelCode a = false := by
  simp only [inKernelCode, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega

private theorem swap_read (m : BitVec 64 → BitVec 8) {a : BitVec 64} (h : 0x80001000 ≤ a.toNat) : swapRom m a = m a := by
  unfold swapRom; rw [out_of_code h]; rfl

private theorem add_ge {a : BitVec 64} (h : 0x80001000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) {i : Nat} (hi : i < 8) :
    0x80001000 ≤ (a + BitVec.ofNat 64 i).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem swap_read64 (m : BitVec 64 → BitVec 8) {a : BitVec 64} (h : 0x80001000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000) :
    readU64 (swapRom m) a = readU64 m a := by
  have k := fun i hi => swap_read m (add_ge h h2 (i := i) hi)
  unfold readU64
  rw [swap_read m h, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide),
    k 7 (by decide)]

private theorem swap_write (m : BitVec 64 → BitVec 8) {a : BitVec 64} (h : 0x80001000 ≤ a.toNat) (v : BitVec 8) :
    writeByte (swapRom m) a v = swapRom (writeByte m a v) := by
  funext b
  unfold writeByte swapRom
  by_cases e : b = a
  · subst e; rw [out_of_code h]; simp
  · have e : (b == a) = false := beq_eq_false_iff_ne.mpr e
    simp only [e, Bool.false_eq_true, ↓reduceIte]

theorem swap_write64 (m : BitVec 64 → BitVec 8) {a : BitVec 64} (h : 0x80001000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x80010000)
    (v : BitVec 64) : writeU64 (swapRom m) a v = swapRom (writeU64 m a v) := by
  have k := fun i hi => add_ge h h2 (i := i) hi
  unfold writeU64
  dsimp only
  rw [swap_write _ h, swap_write _ (k 1 (by decide)), swap_write _ (k 2 (by decide)), swap_write _ (k 3 (by decide)),
    swap_write _ (k 4 (by decide)), swap_write _ (k 5 (by decide)), swap_write _ (k 6 (by decide)), swap_write _ (k 7 (by decide))]

private theorem tr_swap (h : st.privMode = PRIV_M) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 (swap st) va w acc = translateStage3 st va w acc := by
  unfold translateStage3 pmpGate crossesPageSv39
  simp only [swap, h, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rfl

private theorem tr_ok (h : st.privMode = PRIV_M) {va pa : BitVec 64} {w : Nat} {acc : MemAccess}
    (e : translateStage3 st va w acc = .ok pa) : pa = va := by
  unfold translateStage3 pmpGate crossesPageSv39 at e
  simp only [h, beq_self_eq_true, Bool.true_or, bne_self_eq_false, Bool.false_and,
             Bool.false_eq_true, ↓reduceIte] at e
  split at e <;> cases e
  rfl

private theorem trap_swap (c v : BitVec 64) : trap3 (swap st) c v = swap (trap3 st c v) := by
  unfold trap3 swap; dsimp only; split <;> rfl

private theorem fault_swap (h : st.privMode = PRIV_M) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    accessFaultAddr3 (swap st) va w acc = accessFaultAddr3 st va w acc := by
  unfold accessFaultAddr3; rw [tr_swap h]; rfl

private theorem reg_swap (rd : BitVec 5) (v : BitVec 64) : writeReg3 (swap st) rd v = swap (writeReg3 st rd v) := by
  unfold writeReg3 swap; dsimp only; split <;> rfl

private theorem swap_ite {c : Prop} [Decidable c] {a b a' b' : Stage3State} (h1 : a' = swap a) (h2 : b' = swap b) :
    (if c then a' else b') = swap (if c then a else b) := by split <;> assumption

private theorem csr_swap (c : BitVec 12) (v : BitVec 64) : writeCsr3 (swap st) c v = swap (writeCsr3 st c v) := by
  unfold writeCsr3; dsimp only
  repeat' first | apply swap_ite | rfl

private theorem view_mode (h : st.privMode = PRIV_M) (hv : st.mstatus.getLsbD 17 = false) :
    (bumpDataWalk st).dataView.privMode = PRIV_M ∧ bumpDataWalk st = st := by
  have e : effectivePriv st.privMode st.mstatus = PRIV_M := by rw [effectivePriv_of_mprv hv, h]
  have b : bumpDataWalk st = st := by unfold bumpDataWalk; rw [e]; rfl
  rw [b]; exact ⟨e, rfl⟩

private theorem load_swap (h : st.privMode = PRIV_M) (hv : st.mstatus.getLsbD 17 = false) (p : BitVec 64) (rd : BitVec 5)
    {va : BitVec 64} (h1 : 0x80001000 ≤ va.toNat) (h2 : va.toNat + 8 ≤ 0x80010000) :
    doLoad3 (swap st) p rd va 8 false = swap (doLoad3 st p rd va 8 false) := by
  obtain ⟨m, b⟩ := view_mode h hv
  have b' : bumpDataWalk (swap st) = swap st := (view_mode (st := swap st) h hv).2
  rw [b] at m
  unfold doLoad3
  rw [b, b']; dsimp only; rw [show (swap st).dataView = swap st.dataView from rfl, tr_swap m, fault_swap m]
  cases e : translateStage3 st.dataView va 8 .read with
  | ok pa =>
    cases tr_ok m e
    change (if inDramRange va 8 then { writeReg3 (swap st) rd (readU64 (swapRom st.mem) va) with pc := p }
      else trap3 (swap st) CAUSE_LOAD_FAULT va) =
      swap (if inDramRange va 8 then { writeReg3 st rd (readU64 st.mem va) with pc := p } else trap3 st CAUSE_LOAD_FAULT va)
    refine swap_ite ?_ (trap_swap _ _)
    rw [swap_read64 _ h1 h2, reg_swap]; rfl
  | _ => exact trap_swap _ _

private theorem store_swap (h : st.privMode = PRIV_M) (hv : st.mstatus.getLsbD 17 = false) (p v : BitVec 64)
    {va : BitVec 64} (h1 : 0x80001000 ≤ va.toNat) (h2 : va.toNat + 8 ≤ 0x80010000) :
    doStore3 (swap st) p va v 8 = swap (doStore3 st p va v 8) := by
  obtain ⟨m, b⟩ := view_mode h hv
  have b' : bumpDataWalk (swap st) = swap st := (view_mode (st := swap st) h hv).2
  rw [b] at m
  unfold doStore3
  rw [b, b']; dsimp only; rw [show (swap st).dataView = swap st.dataView from rfl, tr_swap m, fault_swap m]
  cases e : translateStage3 st.dataView va 8 .write with
  | ok pa =>
    cases tr_ok m e
    change (if inDramRange va 8 then { swap st with mem := writeU64 (swapRom st.mem) va v, pc := p }
      else trap3 (swap st) CAUSE_STORE_FAULT va) =
      swap (if inDramRange va 8 then { st with mem := writeU64 st.mem va v, pc := p } else trap3 st CAUSE_STORE_FAULT va)
    refine swap_ite ?_ (trap_swap _ _)
    rw [swap_write64 _ h1 h2]; rfl
  | _ => exact trap_swap _ _

private theorem storeByte_swap (h : st.privMode = PRIV_M) (hv : st.mstatus.getLsbD 17 = false) (p v : BitVec 64)
    {va : BitVec 64} (h1 : va = UART0_BASE ∨ 0x80001000 ≤ va.toNat) :
    doStore3 (swap st) p va v 1 = swap (doStore3 st p va v 1) := by
  obtain ⟨m, b⟩ := view_mode h hv
  have b' : bumpDataWalk (swap st) = swap st := (view_mode (st := swap st) h hv).2
  rw [b] at m
  unfold doStore3
  rw [b, b']; dsimp only; rw [show (swap st).dataView = swap st.dataView from rfl, tr_swap m, fault_swap m]
  cases e : translateStage3 st.dataView va 1 .write with
  | ok pa =>
    cases tr_ok m e
    change (match storeBytePhys3 (swap st) va (v.extractLsb' 0 8) with
      | some st2 => { st2 with pc := p } | none => trap3 (swap st) CAUSE_STORE_FAULT va) =
      swap (match storeBytePhys3 st va (v.extractLsb' 0 8) with
      | some st2 => { st2 with pc := p } | none => trap3 st CAUSE_STORE_FAULT va)
    unfold storeBytePhys3
    rcases h1 with rfl | h1
    · rfl
    · rw [show (swap st).mem = swapRom st.mem from rfl, swap_write _ h1]
      by_cases c1 : (va == UART0_BASE) = true
      · simp only [c1, ↓reduceIte]; rfl
      · by_cases c2 : (UART0_BASE < va && va < UART0_BASE + 8#64) = true
        · simp only [c1, c2, ↓reduceIte]; rfl
        · by_cases c3 : inDram va = true
          · simp only [c1, c2, c3, ↓reduceIte]; rfl
          · simp only [c1, c2, c3]; exact trap_swap _ _
  | _ => exact trap_swap _ _

/-- The addresses that an instruction of the kernel uses are not in its code. -/
private def memOk (st : Stage3State) : Stage3Instr → Prop
  | .base (.ld _ r i) | .base (.sd r _ i) =>
    0x80001000 ≤ (readReg3 st r + i.signExtend 64).toNat ∧ (readReg3 st r + i.signExtend 64).toNat + 8 ≤ 0x80010000
  | .base (.sb r _ i) => readReg3 st r + i.signExtend 64 = UART0_BASE ∨ 0x80001000 ≤ (readReg3 st r + i.signExtend 64).toNat
  | .base (.lb ..) | .base (.lbu ..) | .base (.lh ..) | .base (.lhu ..) | .base (.lw ..) | .base (.lwu ..) | .base (.sh ..)
  | .base (.sw ..) => False
  | _ => True

private theorem exec_swap (st : Stage3State) {stf : Stage3State} (h : stf.privMode = PRIV_M) (hv : stf.mstatus.getLsbD 17 = false)
    (w : BitVec 32) (ins : Stage3Instr) (hm : memOk stf ins) :
    s3ExecBody (swap st) (swap stf) w ins = swap (s3ExecBody st stf w ins) := by
  have r : ∀ x, readReg3 (swap stf) x = readReg3 stf x := fun _ => rfl
  have c : ∀ x, readCsr3 (swap stf) x = readCsr3 stf x := fun _ => rfl
  have wp : ∀ (rd : BitVec 5) (v p : BitVec 64), { writeReg3 (swap stf) rd v with pc := p } = swap { writeReg3 stf rd v with pc := p } :=
    fun rd v p => by rw [reg_swap]; rfl
  have upd : ∀ (x y : Stage3State) {p : BitVec 64}, x = swap y → { x with pc := p } = swap { y with pc := p } :=
    fun x y p e => by rw [e]; rfl
  have csr : ∀ (x : Stage3State) (k : BitVec 12) (v p : BitVec 64),
      { writeCsr3 (swap x) k v with pc := p } = swap { writeCsr3 x k v with pc := p } := fun x k v p => upd _ _ (csr_swap _ _)
  cases ins with
  | base b =>
    cases b
    case csrrw | csrrwi =>
      dsimp only [s3ExecBody]
      refine swap_ite (trap_swap _ _) ?_
      rw [c, reg_swap]; exact csr _ _ _ _
    case csrrs | csrrc | csrrsi | csrrci =>
      dsimp only [s3ExecBody]
      refine swap_ite (trap_swap _ _) ?_
      rw [c, reg_swap]
      exact upd _ _ (swap_ite (csr_swap _ _) rfl)
    case jal | jalr => exact swap_ite (trap_swap _ _) (wp _ _ _)
    case beq | bne | blt | bge | bltu | bgeu => exact swap_ite (trap_swap _ _) rfl
    case ecall | ebreak | illegal => exact trap_swap _ _
    case wfi | mret => exact swap_ite (trap_swap _ _) rfl
    case ld => exact load_swap h hv _ _ hm.1 hm.2
    case sd => exact store_swap h hv _ _ hm.1 hm.2
    case sb => exact storeByte_swap h hv _ _ hm
    all_goals first | exact hm.elim | exact wp _ _ _
  | sfenceVma | sret => exact swap_ite (trap_swap _ _) rfl
  | _ => first | rfl | exact wp _ _ _
end

open Steps

private abbrev Fast := s3%S3FastState

private theorem same_words : ((List.range 214).all fun i => changed i || (List.range 4).all fun j =>
    strictMem (0x80000000#64 + BitVec.ofNat 64 (4 * i + j)) == resetMem (0x80000000#64 + BitVec.ofNat 64 (4 * i + j))) = true := by
  decide +kernel

private theorem fetch_swap {f : Fast} (hr : stage3RomLoaded (s3%S3FastState.toStage3State f).mem)
    (h : s3%S3FastState.pcIdx f < 214) (hc : changed (s3%S3FastState.pcIdx f) = false) :
    readU32 (swap (s3%S3FastState.toStage3State f)).mem (s3%S3FastState.toStage3State f).pc =
      readU32 (s3%S3FastState.toStage3State f).mem (s3%S3FastState.toStage3State f).pc := by
  have hp : (s3%S3FastState.toStage3State f).pc = 0x80000000#64 + BitVec.ofNat 64 (4 * s3%S3FastState.pcIdx f) := rfl
  generalize s3%S3FastState.toStage3State f = st at hr hp ⊢
  generalize s3%S3FastState.pcIdx f = i at h hc hp
  have hw := List.all_eq_true.mp same_words i (List.mem_range.mpr h)
  rw [hc, Bool.false_or] at hw
  have key : ∀ j, j < 4 → swapRom st.mem (st.pc + BitVec.ofNat 64 j) = st.mem (st.pc + BitVec.ofNat 64 j) := fun j hj => by
    have e : st.pc + BitVec.ofNat 64 j = 0x80000000#64 + BitVec.ofNat 64 (4 * i + j) := by
      rw [hp]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e' : (0x80000000#64 + BitVec.ofNat 64 (4 * i + j) : BitVec 64) = BitVec.ofNat 64 (0x80000000 + (4 * i + j)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hk : inKernelCode (0x80000000#64 + BitVec.ofNat 64 (4 * i + j)) = true := by
      simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hb := eq_of_beq (List.all_eq_true.mp hw j (List.mem_range.mpr hj))
    rw [e]; unfold swapRom; rw [hk]
    show strictMem _ = _
    rw [hb, e', hr (4 * i + j) (by omega)]; rfl
  have k0 := key 0 (by decide)
  rw [show st.pc + BitVec.ofNat 64 0 = st.pc from BitVec.add_zero _] at k0
  show readU32 (swapRom st.mem) st.pc = _
  unfold readU32
  rw [k0, key 1 (by decide), key 2 (by decide), key 3 (by decide)]

private def pn (s : Lean.Name) : Lean.Name :=
  .num (`_private ++ `PhysProofOS.Stage3Sv39Ipc) 0 ++ `PhysProofOS.Stage3Sv39Ipc ++ s

local macro "unfold_s3 " f:ident " at " h:ident : tactic => do `(tactic| unfold $(Lean.mkIdent (pn f.getId)) at $h:ident)

/-- What the fast evaluator accepts keeps away from the code of the kernel. -/
private theorem memOk_of_step {f f' : Fast} {w : BitVec 32} (hh : s3%S3FastState.halted f = false)
    (hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) = some w) (h : s3%s3FastStep f = some f')
    {stf : Stage3State} (hr : ∀ r, readReg3 stf r = s3%RegFile32.get (s3%S3FastState.regs f) r) : memOk stf (decodeStage3 w) := by
  unfold_s3 s3FastStep at h
  rw [hh] at h
  dsimp only at h
  unfold_s3 s3FastStepActive at h
  rw [hw] at h
  dsimp only at h
  rw [s3%s3Decode_eq] at h
  generalize decodeStage3 w = ins at h ⊢
  cases ins with
  | base b =>
    cases b
    case ld rd a i =>
      change s3%s3StepLd f rd a i = some f' at h
      unfold_s3 s3StepLd at h
      rcases s3%if_none_elim h with ⟨e, _⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      dsimp only [memOk]; rw [hr]; exact ⟨e.1, by omega⟩
    case sd a b i =>
      change s3%s3StepSd f a b i = some f' at h
      unfold_s3 s3StepSd at h
      rcases s3%if_none_elim h with ⟨e, _⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at e
      dsimp only [memOk]; rw [hr]; exact ⟨by omega, e.1.1.1.1.2⟩
    case sb a b i =>
      change s3%s3StepSb f a b i = some f' at h
      unfold_s3 s3StepSb at h
      dsimp only at h
      dsimp only [memOk]; rw [hr]
      split at h
      · rename_i e; exact .inl (eq_of_beq e)
      · rcases s3%if_none_elim h with ⟨e, _⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        exact .inr e.1
    all_goals first | exact trivial | cases h
  | _ => exact trivial

/-- **One step.** Where the two kernels have the same instruction they do the same. -/
private theorem step_swap {f : Fast} {w : BitVec 32} (hi : s3%S3FastInv f) (hh : s3%S3FastState.halted f = false)
    (hr : stage3RomLoaded (s3%S3FastState.toStage3State f).mem) (hc : changed (s3%S3FastState.pcIdx f) = false)
    (hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) = some w)
    (hm : ∀ stf : Stage3State, (∀ r, readReg3 stf r = s3%RegFile32.get (s3%S3FastState.regs f) r) → memOk stf (decodeStage3 w)) :
    stepStage3 (swap (s3%S3FastState.toStage3State f)) = swap (stepStage3 (s3%S3FastState.toStage3State f)) := by
  obtain ⟨b, t, d, r⟩ := s3%s3Fast_fetch_ready f w hi hw
  have hs := fetch_swap hr (s3%s3RomTree_get_some_lt _ _ hw) hc
  have hst : (s3%S3FastState.toStage3State f).stopped = false := hh
  have hM : (s3%S3FastState.toStage3State f).privMode = PRIV_M := rfl
  have hreg : ∀ r, readReg3 { s3%S3FastState.toStage3State f with mcycle := (s3%S3FastState.toStage3State f).mcycle + 1 } r =
      s3%RegFile32.get (s3%S3FastState.regs f) r := s3%readReg3_toStage3State f
  have hv : (s3%S3FastState.toStage3State f).mstatus.getLsbD 17 = false := hi.2.2
  generalize s3%S3FastState.toStage3State f = st at *
  rw [stepStage3_eq_execBody st _ _ w hst b t d r]
  have b' : bumpWalk { swap st with mcycle := (swap st).mcycle + 1 } = swap { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; rw [show (swap st).privMode = PRIV_M from hM]; rfl
  rw [stepStage3_eq_execBody (swap st) _ st.pc w hst b' ((tr_swap (st := { st with mcycle := st.mcycle + 1 }) hM _ _ _).trans t) d
    (hs.trans r)]
  exact exec_swap st (stf := { st with mcycle := st.mcycle + 1 }) hM hv w _ (hm _ hreg)

/-! ### Runs of the new kernel -/

private theorem rom_of_inv {f : Fast} (hi : s3%S3FastInv f) : stage3RomLoaded (s3%S3FastState.toStage3State f).mem := by
  intro off h
  change s3%mkPageMem (s3%S3FastState.pages f) _ = _
  rw [s3%mkPageMem_page0 _ _ h, hi.1, s3%initStage3Mem_eq_mkPageMem [] [] s3%WordTree.empty s3%WordTree.empty (fun _ => rfl)
    (fun _ => rfl) (by decide) (by decide), s3%mkPageMem_page0 _ _ h]
  rfl

/-- The `mret` at 170 is the same in both. -/
theorem mret_swap {f : FS} (hi : s3%S3FastInv f) (hh : s3%S3FastState.halted f = false) (hp : s3%S3FastState.pcIdx f = 170) :
    stepStage3 (swap (s3%S3FastState.toStage3State f)) = swap (stepStage3 (s3%S3FastState.toStage3State f)) :=
  step_swap (w := encMret) hi hh (rom_of_inv hi) (by rw [hp]; rfl) (by rw [hp]; rfl) fun _ _ => trivial

/-- In `n` steps, all in machine mode, the new kernel gets from `f` to `g`. -/
def Go (n : Nat) (f g : FS) : Prop := s3%S3FastInv f →
  runStage3 n (swap (s3%S3FastState.toStage3State f)) = swap (s3%S3FastState.toStage3State g) ∧ s3%S3FastInv g ∧
  ∀ k, k ≤ n → (runStage3 k (swap (s3%S3FastState.toStage3State f))).privMode = PRIV_M

theorem Go.append {m n : Nat} {f g k : FS} (h : Go m f g) (h2 : Go n g k) : Go (m + n) f k := by
  intro hi
  obtain ⟨a, b, c⟩ := h hi
  obtain ⟨a', b', c'⟩ := h2 b
  have add : ∀ (m n : Nat) (st : Stage3State), runStage3 (m + n) st = runStage3 n (runStage3 m st) := by
    intro m n
    induction m with
    | zero => intro st; rw [Nat.zero_add]; rfl
    | succ m ih => intro st; rw [Nat.succ_add]; exact ih _
  refine ⟨by rw [add, a, a'], b', fun j hj => ?_⟩
  rcases Nat.lt_or_ge m j with h | h
  · rw [show j = m + (j - m) by omega, add, a]; exact c' _ (by omega)
  · exact c j h

/-- One step of the new kernel. -/
theorem Go.one {f g : FS} (h : s3%S3FastInv f → stepStage3 (swap (s3%S3FastState.toStage3State f)) = swap (s3%S3FastState.toStage3State g) ∧
    s3%S3FastInv g) : Go 1 f g := fun hi => by
  obtain ⟨a, b⟩ := h hi
  refine ⟨a, b, fun k hk => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · rfl
  · change (stepStage3 _).privMode = _; rw [a]; rfl

/-- A piece of the old kernel without the two jumps is a piece of the new one. -/
theorem _root_.PhysProofOS.Isolation.Steps.Chain.go {n : Nat} {f g : FS} (h : Chain n f g) : Go n f g := by
  induction n generalizing f with
  | zero => cases h; exact fun hi => ⟨rfl, hi, fun k hk => by cases Nat.le_zero.mp hk; rfl⟩
  | succ n ih =>
    obtain ⟨f', hs, hc, h⟩ := h
    rw [Nat.add_comm]
    refine Go.append (Go.one fun hi => ?_) (ih h)
    rw [s3%s3TStep_eq] at hs
    have hr := s3%s3FastStep_refines f f' hi hs
    refine ⟨?_, hr.2⟩
    cases hh : s3%S3FastState.halted f with
    | true =>
      rw [← hr.1]
      exact (s3%stepStage3_of_halted (swap (s3%S3FastState.toStage3State f)) hh).trans (congrArg swap (s3%stepStage3_of_halted _ hh).symm)
    | false =>
      cases hw : s3%WordTree.get s3%s3RomTree (s3%S3FastState.pcIdx f) with
      | none =>
        unfold_s3 s3FastStep at hs
        rw [hh] at hs; dsimp only at hs
        unfold_s3 s3FastStepActive at hs
        rw [hw] at hs; cases hs
      | some w => rw [step_swap hi hh (rom_of_inv hi) hc hw (fun _ hx => memOk_of_step hh hw hs hx), hr.1]

/-! ### The six new instructions -/

/-- Word `i` of the new kernel. -/
private def word (i : Nat) : BitVec 32 := readU32 strictMem (0x80000000#64 + BitVec.ofNat 64 (4 * i))

private theorem and4 {a b c d : Bool} (h : a = true) (h1 : b = true) (h2 : c = true) (h3 : d = true) : (a && b && c && d) = true := by
  rw [h, h1, h2, h3]; rfl

private theorem fetch_new {f : Fast} (hi : s3%S3FastInv f) (h : s3%S3FastState.pcIdx f < 1024) (hh : s3%S3FastState.halted f = false)
    {w : BitVec 32} (hw : word (s3%S3FastState.pcIdx f) = w) {s : Stage3State}
    (hm : memOk { s3%S3FastState.toStage3State f with mcycle := (s3%S3FastState.toStage3State f).mcycle + 1 } (decodeStage3 w))
    (hs : s3ExecBody (s3%S3FastState.toStage3State f)
      { s3%S3FastState.toStage3State f with mcycle := (s3%S3FastState.toStage3State f).mcycle + 1 } w (decodeStage3 w) = s) :
    stepStage3 (swap (s3%S3FastState.toStage3State f)) = swap s := by
  have hp : (s3%S3FastState.toStage3State f).pc = 0x80000000#64 + BitVec.ofNat 64 (4 * s3%S3FastState.pcIdx f) := rfl
  have hst : (s3%S3FastState.toStage3State f).stopped = false := hh
  have hM : (s3%S3FastState.toStage3State f).privMode = PRIV_M := rfl
  have hv : (s3%S3FastState.toStage3State f).mstatus.getLsbD 17 = false := hi.2.2
  have ho := hi.2.1
  generalize s3%S3FastState.toStage3State f = st at *
  generalize s3%S3FastState.pcIdx f = i at *
  have bnd : ∀ j, j < 4 → 0x80000000 ≤ (st.pc + BitVec.ofNat 64 j).toNat ∧ (st.pc + BitVec.ofNat 64 j).toNat < 0x80001000 :=
    fun j hj => by rw [hp]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have z : st.pc + BitVec.ofNat 64 0 = st.pc := BitVec.add_zero _
  have hb : bumpWalk { swap st with mcycle := (swap st).mcycle + 1 } = swap { st with mcycle := st.mcycle + 1 } := by
    unfold bumpWalk; rw [show (swap st).privMode = PRIV_M from hM]; rfl
  have ht : translateStage3 { st with mcycle := st.mcycle + 1 } st.pc 4 .exec = .ok st.pc := by
    refine s3%translateStage3_mmode_eq _ _ 4 .exec hM ?_
    have hB := fun j hj => s3%pmpAllow8_mmode_rom_of_ok { st with mcycle := st.mcycle + 1 } ho _
      (s3%inMModeRom_of_bounds _ (bnd j hj).1 (bnd j hj).2) PMP_X
    have h0 := hB 0 (by decide)
    rw [z] at h0
    exact and4 h0 (hB 1 (by decide)) (hB 2 (by decide)) (hB 3 (by decide))
  have hd : inDramRange st.pc 4 = true := by
    have hD := fun j hj => s3%inDram_of_bounds _ (bnd j hj).1 (Nat.lt_trans (bnd j hj).2 (by decide))
    have h0 := hD 0 (by decide)
    rw [z] at h0
    exact and4 h0 (hD 1 (by decide)) (hD 2 (by decide)) (hD 3 (by decide))
  have hr : readU32 (swapRom st.mem) st.pc = w := by
    have k : ∀ j, j < 4 → swapRom st.mem (st.pc + BitVec.ofNat 64 j) = strictMem (st.pc + BitVec.ofNat 64 j) := fun j hj => by
      have : inKernelCode (st.pc + BitVec.ofNat 64 j) = true := by
        have := bnd j hj
        simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
        exact ⟨this.1, Nat.le_of_lt_succ this.2⟩
      unfold swapRom; rw [this]; rfl
    have k0 := k 0 (by decide)
    rw [z] at k0
    rw [← hw]; unfold word
    rw [← hp]; unfold readU32
    rw [k0, k 1 (by decide), k 2 (by decide), k 3 (by decide)]
  rw [stepStage3_eq_execBody (swap st) _ st.pc w hst hb ((tr_swap (st := { st with mcycle := st.mcycle + 1 }) hM _ _ _).trans ht) hd
    hr, ← hs]
  exact exec_swap st (stf := { st with mcycle := st.mcycle + 1 }) hM hv w _ hm

section
variable {st : Stage3State} {satp e : BitVec 64} {ps : Pages} {u : List (BitVec 8)} {i t : Nat} {r r' : Regs} {c : Nat}
  {rd a b : BitVec 5}

private theorem wr (rd : BitVec 5) (v : BitVec 64) : writeReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r c)) rd v =
    s3%S3FastState.toStage3State (at_ st satp e ps u i (rset r rd v) c) := s3%writeReg3_toStage3State _ rd v
private theorem rr (rd : BitVec 5) : readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r c)) rd = rget r rd :=
  s3%readReg3_toStage3State _ rd
private theorem aligned {t : Nat} (h : t < 1024) : jumpMisaligned (pcOf t) = false := by
  have : ∀ t : Fin 1024, jumpMisaligned (pcOf t.1) = false := by decide +kernel
  exact this ⟨t, h⟩

private theorem n_jal {o : BitVec 21} {w : BitVec 32} (hw : word i = w) (hd : decodeStage3 w = .base (.jal rd o)) (h : i < 1024)
    (ht : pcOf i + o.signExtend 64 = pcOf t) (h2 : t < 1024) (hr : rset r rd (pcOf i + 4#64) = r') :
    Go 1 (at_ st satp e ps u i r c) (at_ st satp e ps u t r' (c + 1)) := Go.one fun hi => by
  refine ⟨fetch_new hi h rfl hw (by rw [hd]; trivial) ?_, hi⟩
  rw [hd]
  change (if jumpMisaligned (pcOf i + o.signExtend 64) then _ else
    { writeReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) rd (pcOf i + 4#64) with pc := pcOf i + o.signExtend 64 }) = _
  rw [ht, aligned h2, wr, hr]; rfl

private theorem n_addi {k : BitVec 12} {w : BitVec 32} (hw : word i = w) (hd : decodeStage3 w = .base (.addi rd a k)) (h : i < 1024)
    (hn : pcOf i + 4#64 = pcOf (i + 1)) (hr : rset r rd (rget r a + k.signExtend 64) = r') :
    Go 1 (at_ st satp e ps u i r c) (at_ st satp e ps u (i + 1) r' (c + 1)) := Go.one fun hi => by
  refine ⟨fetch_new hi h rfl hw (by rw [hd]; trivial) ?_, hi⟩
  rw [hd]
  change { writeReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) rd
    (readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) a + k.signExtend 64) with pc := pcOf i + 4#64 } = _
  rw [rr, wr, hr, hn]; rfl

private theorem n_srli {k : BitVec 6} {w : BitVec 32} (hw : word i = w) (hd : decodeStage3 w = .base (.srli rd a k)) (h : i < 1024)
    (hn : pcOf i + 4#64 = pcOf (i + 1)) (hr : rset r rd (rget r a >>> k.toNat) = r') :
    Go 1 (at_ st satp e ps u i r c) (at_ st satp e ps u (i + 1) r' (c + 1)) := Go.one fun hi => by
  refine ⟨fetch_new hi h rfl hw (by rw [hd]; trivial) ?_, hi⟩
  rw [hd]
  change { writeReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) rd
    (readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) a >>> k.toNat) with pc := pcOf i + 4#64 } = _
  rw [rr, wr, hr, hn]; rfl

private theorem n_bltu {o : BitVec 13} {w : BitVec 32} (hw : word i = w) (hd : decodeStage3 w = .base (.bltu a b o)) (h : i < 1024)
    (ht : pcOf i + o.signExtend 64 = pcOf t) (h2 : t < 1024) (hn : pcOf i + 4#64 = pcOf (i + 1)) :
    Go 1 (at_ st satp e ps u i r c) (at_ st satp e ps u (if BitVec.ult (rget r a) (rget r b) then t else i + 1) r (c + 1)) :=
  Go.one fun hi => by
  refine ⟨fetch_new hi h rfl hw (by rw [hd]; trivial) ?_, hi⟩
  rw [hd]
  change (if (BitVec.ult (readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) a)
      (readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) b) && jumpMisaligned (pcOf i + o.signExtend 64)) then _ else
    { s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1)) with
      pc := if BitVec.ult (readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) a)
        (readReg3 (s3%S3FastState.toStage3State (at_ st satp e ps u i r (c + 1))) b) then pcOf i + o.signExtend 64 else pcOf i + 4#64 }) = _
  rw [rr, rr, ht, aligned h2, hn, Bool.and_false]
  cases BitVec.ult (rget r a) (rget r b) <;> rfl
end

/-! The six words, and what they decode to. -/

private theorem w97 : word 97 = encJal 1#5 468#21 := by decide +kernel
private theorem w145 : word 145 = encJal 1#5 276#21 := by decide +kernel
private theorem w214 : word 214 = encAddi 31#5 0#5 0xFFF#12 := by decide +kernel
private theorem w215 : word 215 = encSrli 31#5 31#5 3#6 := by decide +kernel
private theorem w216 : word 216 = encBltu 30#5 31#5 (-72#13) := by decide +kernel
private theorem w217 : word 217 = encJal 0#5 (-184#21) := by decide +kernel
private theorem d97 : decodeStage3 (encJal 1#5 468#21) = .base (.jal 1#5 468#21) := by decide +kernel
private theorem d145 : decodeStage3 (encJal 1#5 276#21) = .base (.jal 1#5 276#21) := by decide +kernel
private theorem d214 : decodeStage3 (encAddi 31#5 0#5 0xFFF#12) = .base (.addi 31#5 0#5 0xFFF#12) := by decide +kernel
private theorem d215 : decodeStage3 (encSrli 31#5 31#5 3#6) = .base (.srli 31#5 31#5 3#6) := by decide +kernel
private theorem d216 : decodeStage3 (encBltu 30#5 31#5 (-72#13)) = .base (.bltu 30#5 31#5 (-72#13)) := by decide +kernel
private theorem d217 : decodeStage3 (encJal 0#5 (-184#21)) = .base (.jal 0#5 (-184#21)) := by decide +kernel

/-- **The check.** From either jump the new kernel gets to `wc_mac61` if the message in `t5` is less than `P61`, and otherwise to the
    place where it refuses a call. -/
theorem check {i : Nat} (hi : changed i = true) (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m x31 : BitVec 64) :
    ∃ n c', n ≤ 5 ∧ Go n
      (at_ st satp e ps u i (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
        x28 x29 m x31) c)
      (at_ st satp e ps u (if BitVec.ult m P61 then 198 else 171) (R x0 (pcOf (i + 1)) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
        x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m P61) c') := by
  have tail := fun (y : BitVec 64) c => ((n_addi (rd := 31#5) (a := 0#5) (k := 0xFFF#12)
      (r' := R x0 y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m (-1#64)) (st := st) (satp := satp) (e := e) (ps := ps) (u := u) (c := c) (i := 214)
      (r := R x0 y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m x31)
      w214 d214 (by decide) (by decide)
      (congrArg (rset (R x0 y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
        x26 x27 x28 x29 m x31) 31#5) (show 0#64 + (0xFFF#12).signExtend 64 = -1#64 by decide))).append
    (n_srli (rd := 31#5) (a := 31#5) (k := 3#6) (i := 215)
      (r' := R x0 y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m P61) w215 d215 (by decide) (by decide)
      (congrArg (rset (R x0 y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
        x26 x27 x28 x29 m (-1#64)) 31#5) (show (-1#64) >>> (3#6).toNat = P61 by decide)))).append
    (n_bltu (a := 30#5) (b := 31#5) (o := -72#13) (i := 216) (t := 198) w216 d216 (by decide) (by decide) (by decide) (by decide))
  have out := fun (y : BitVec 64) c => n_jal (st := st) (satp := satp) (e := e) (ps := ps) (u := u) (c := c) (i := 217) (t := 171) (rd := 0#5) (o := -184#21)
     
      (r := R x0 y x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m P61)
      w217 d217 (by decide) (by decide) (by decide) rfl
  have go : ∀ f : FS, Go 1 f (at_ st satp e ps u 214 (R x0 (pcOf (i + 1)) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
        x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m x31) (c + 1)) → ∃ n c', n ≤ 5 ∧ Go n f
      (at_ st satp e ps u (if BitVec.ult m P61 then 198 else 171) (R x0 (pcOf (i + 1)) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
        x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m P61) c') := fun f g => by
    have g2 : Go 4 f (at_ st satp e ps u (if BitVec.ult m P61 then 198 else 217) (R x0 (pcOf (i + 1)) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
        x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 m P61) (c + 4)) :=
      show Go (1 + (1 + 1 + 1)) f _ from g.append (tail (pcOf (i + 1)) (c + 1))
    cases h : BitVec.ult m P61 with
    | true => rw [h] at g2; exact ⟨4, _, by decide, g2⟩
    | false => rw [h] at g2; exact ⟨5, _, by decide, g2.append (out _ _)⟩
  have r1 : ∀ v, v = pcOf (i + 1) → rset (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 m x31) 1#5 v = R x0 (pcOf (i + 1)) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
      x21 x22 x23 x24 x25 x26 x27 x28 x29 m x31 := fun _ h => by rw [h]; rfl
  rcases (by simpa [changed] using hi : i = 97 ∨ i = 145) with rfl | rfl
  · exact go _ (n_jal w97 d97 (by decide) (by decide) (by decide) (r1 _ (by decide)))
  · exact go _ (n_jal w145 d145 (by decide) (by decide) (by decide) (r1 _ (by decide)))

end PhysProofOS.Isolation
