import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.IsolationMmu — which memory a program can reach

In user mode the address translation of the Stage-3 kernel lets program `d` reach its own two pages only, and writes only to its
data page (`translate_user`). The translation reads the page tables and nothing else, so it is the same in any two machines in
which `d` runs (`translate_same`).
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

/-! ### The contents of the page tables -/

/-- The writes of `bootMem` on top of any memory. -/
private def bootWrites (m : BitVec 64 → BitVec 8) : BitVec 64 → BitVec 8 :=
  let m := writeByte m STAGE3_VAULT_CANARY_ADDR 0xA5#8
  let m := writeU64 m STAGE3_VAULT_K1_ADDR STAGE3_WC_K1
  let m := writeU64 m STAGE3_VAULT_K2_ADDR STAGE3_WC_K2
  let m := writeU64 m 0x80008000#64 PTE_DOMA_L2
  let m := writeU64 m 0x80009000#64 PTE_DOMA_L1
  let m := writeU64 m 0x8000A010#64 PTE_DOMA_CODE
  let m := writeU64 m 0x8000A018#64 PTE_DOMA_DATA
  let m := writeU64 m DOMB_L2_ADDR PTE_DOMB_L2
  let m := writeU64 m DOMB_L1_ADDR PTE_DOMB_L1
  let m := writeU64 m (DOMB_L0_ADDR + 8#64) PTE_DOMB_ADV_VAULT
  let m := writeU64 m (DOMB_L0_ADDR + 32#64) PTE_DOMB_CODE
  writeU64 m (DOMB_L0_ADDR + 40#64) PTE_DOMB_DATA

private theorem writeByte_at {m m' : BitVec 64 → BitVec 8} {a : BitVec 64} (h : m a = m' a) (x : BitVec 64) (v : BitVec 8) :
    writeByte m x v a = writeByte m' x v a := by
  unfold writeByte; split
  · rfl
  · exact h

private theorem writeU64_at {m m' : BitVec 64 → BitVec 8} {a : BitVec 64} (h : m a = m' a) (x v : BitVec 64) :
    writeU64 m x v a = writeU64 m' x v a := by
  unfold writeU64
  exact writeByte_at (writeByte_at (writeByte_at (writeByte_at (writeByte_at (writeByte_at (writeByte_at (writeByte_at h
    _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

private theorem bootWrites_at {m m' : BitVec 64 → BitVec 8} {a : BitVec 64} (h : m a = m' a) :
    bootWrites m a = bootWrites m' a := by
  unfold bootWrites
  exact writeU64_at (writeU64_at (writeU64_at (writeU64_at (writeU64_at (writeU64_at (writeU64_at (writeU64_at (writeU64_at
    (writeU64_at (writeU64_at (writeByte_at h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

private theorem resetMem_pt {a : BitVec 64} (h : inStage3Pt a = true) : resetMem a = 0#8 := by
  have hn : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF := by
    unfold inStage3Pt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at h
    omega
  have hl : ∀ (b : BitVec 64) (l : List (BitVec 32)), b.toNat ≤ 0x80004000 → l.length ≤ 214 → loadWordListByte b l a = none := by
    intro b l hb hlen
    unfold loadWordListByte
    split
    · rfl
    · have hd : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
      dsimp only
      rw [hd, List.getElem?_eq_none (by omega)]
  unfold resetMem initStage3Mem
  rw [hl MROM_BASE _ (by decide) (by rw [show bootStage3SuperoptRom.length = 214 from rfl]; exact Nat.le_refl _), hl DOMA_CODE_BASE [] (by decide) (by decide),
      hl DOMB_CODE_BASE [] (by decide) (by decide)]

/-- The page tables, zeros elsewhere. -/
private def ptMem : BitVec 64 → BitVec 8 := bootWrites fun _ => 0#8

/-- A byte of kernel memory in the page-table arena, whose value `KernelOk.mem` therefore fixes. -/
private theorem ptByte {a : BitVec 64} (h : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF) :
    inDram a = true ∧ Dom.A.own a = false ∧ Dom.B.own a = false ∧ inMailbox a = false ∧ inStage3Pt a = true := by
  simp only [inDram, DRAM_BASE, DRAM_SIZE, RESET_PC, Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData, inMailbox,
    inStage3Pt, Bool.and_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
    BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

private theorem ptByte_val {d : Dom} {st : Stage3State} (h : KernelOk d st) {a : BitVec 64}
    (ha : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF) : st.mem a = ptMem a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ptByte ha
  rw [h.mem a h1 h2 h3 h4]
  exact bootWrites_at (m' := fun _ => 0#8) (resetMem_pt h5)

private theorem ptWord {d : Dom} {st : Stage3State} (h : KernelOk d st) {a : BitVec 64}
    (ha : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFF8) :
    readU64 st.mem a = readU64 ptMem a ∧ (∀ p, pmpAllow8Range st p a 8 PMP_R = true) ∧ inDramRange a 8 = true := by
  have r : ∀ i, i < 8 → 0x80008000 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat ≤ 0x8000FFFF := by
    intro i hi
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r0 : 0x80008000 ≤ a.toNat ∧ a.toNat ≤ 0x8000FFFF := by omega
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  have r3 := r 3 (by decide)
  have r4 := r 4 (by decide)
  have r5 := r 5 (by decide)
  have r6 := r 6 (by decide)
  have r7 := r 7 (by decide)
  refine ⟨?_, fun p => ?_, ?_⟩
  · unfold readU64
    rw [ptByte_val h r0, ptByte_val h r1, ptByte_val h r2, ptByte_val h r3, ptByte_val h r4, ptByte_val h r5,
        ptByte_val h r6, ptByte_val h r7]
  · have ok : ∀ {b}, _ → pmpAllow8 st p b PMP_R = true :=
      fun hb => stage3_pt_arena_read_ok st p h.pmp _ (ptByte hb).2.2.2.2
    simp only [pmpAllow8Range, ok r0, ok r1, ok r2, ok r3, ok r4, ok r5, ok r6, ok r7,
      pmpSplitsDword8_of_napotOnly st (stage3Pmp_napotOnly st h.pmp), Bool.not_false, Bool.and_self]
  · simp only [inDramRange, (ptByte r0).1, (ptByte r1).1, (ptByte r2).1, (ptByte r3).1, (ptByte r4).1, (ptByte r5).1,
      (ptByte r6).1, (ptByte r7).1, Bool.and_self]

/-- Different aligned doublewords have no byte in common. -/
private theorem dword_ne {a x : BitVec 64} (ha : a.toNat % 8 = 0) (hx : x.toNat % 8 = 0) (h : a ≠ x) (i j : Nat) (hi : i < 8)
    (hj : j < 8) : (a + BitVec.ofNat 64 i == x + BitVec.ofNat 64 j) = false := by
  apply beq_false_of_ne
  intro e
  apply h
  apply BitVec.eq_of_toNat_eq
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
  omega

private theorem writeU64_off {a x : BitVec 64} (ha : a.toNat % 8 = 0) (hx : x.toNat % 8 = 0) (h : a ≠ x)
    (m : BitVec 64 → BitVec 8) (v : BitVec 64) (i : Nat) (hi : i < 8) :
    writeU64 m x v (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i) := by
  have k := fun j hj => dword_ne ha hx h i j hi hj
  have k0 : (a + BitVec.ofNat 64 i == x) = false := by have := k 0 (by decide); rwa [BitVec.add_zero] at this
  simp only [writeU64, writeByte, k0, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide),
    k 6 (by decide), k 7 (by decide), Bool.false_eq_true, ↓reduceIte]

theorem readU64_off {a x : BitVec 64} (ha : a.toNat % 8 = 0) (hx : x.toNat % 8 = 0) (h : a ≠ x)
    (m : BitVec 64 → BitVec 8) (v : BitVec 64) : readU64 (writeU64 m x v) a = readU64 m a := by
  have k := writeU64_off ha hx h m v
  have k0 := k 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at k0
  unfold readU64
  rw [k0, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide), k 7 (by decide)]

theorem readU64_on (m : BitVec 64 → BitVec 8) (x v : BitVec 64) : readU64 (writeU64 m x v) x = v := by
  have k : ∀ i j : Fin 8, i ≠ j → (x + BitVec.ofNat 64 i.val == x + BitVec.ofNat 64 j.val) = false := by
    intro i j h
    apply beq_false_of_ne
    intro e
    have e := congrArg (· - x) e
    simp only [BitVec.add_comm x, BitVec.add_sub_cancel] at e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e
    omega
  have z : x + BitVec.ofNat 64 (0 : Fin 8).val = x := BitVec.add_zero x
  have l : ∀ i : Fin 8, i ≠ 0 → (x == x + BitVec.ofNat 64 i.val) = false := fun i h => by
    have := k 0 i h.symm; rwa [z] at this
  have r : ∀ i : Fin 8, i ≠ 0 → (x + BitVec.ofNat 64 i.val == x) = false := fun i h => by
    have := k i 0 h; rwa [z] at this
  have l1 := l 1 (by decide)
  have l2 := l 2 (by decide)
  have l3 := l 3 (by decide)
  have l4 := l 4 (by decide)
  have l5 := l 5 (by decide)
  have l6 := l 6 (by decide)
  have l7 := l 7 (by decide)
  have k12 := k 1 2 (by decide)
  have k13 := k 1 3 (by decide)
  have k14 := k 1 4 (by decide)
  have k15 := k 1 5 (by decide)
  have k16 := k 1 6 (by decide)
  have k17 := k 1 7 (by decide)
  have k23 := k 2 3 (by decide)
  have k24 := k 2 4 (by decide)
  have k25 := k 2 5 (by decide)
  have k26 := k 2 6 (by decide)
  have k27 := k 2 7 (by decide)
  have k34 := k 3 4 (by decide)
  have k35 := k 3 5 (by decide)
  have k36 := k 3 6 (by decide)
  have k37 := k 3 7 (by decide)
  have k45 := k 4 5 (by decide)
  have k46 := k 4 6 (by decide)
  have k47 := k 4 7 (by decide)
  have k56 := k 5 6 (by decide)
  have k57 := k 5 7 (by decide)
  have k67 := k 6 7 (by decide)
  change (x == x + 1#64) = false at l1
  change (x == x + 2#64) = false at l2
  change (x == x + 3#64) = false at l3
  change (x == x + 4#64) = false at l4
  change (x == x + 5#64) = false at l5
  change (x == x + 6#64) = false at l6
  change (x == x + 7#64) = false at l7
  change (x + 1#64 == x + 2#64) = false at k12
  change (x + 1#64 == x + 3#64) = false at k13
  change (x + 1#64 == x + 4#64) = false at k14
  change (x + 1#64 == x + 5#64) = false at k15
  change (x + 1#64 == x + 6#64) = false at k16
  change (x + 1#64 == x + 7#64) = false at k17
  change (x + 2#64 == x + 3#64) = false at k23
  change (x + 2#64 == x + 4#64) = false at k24
  change (x + 2#64 == x + 5#64) = false at k25
  change (x + 2#64 == x + 6#64) = false at k26
  change (x + 2#64 == x + 7#64) = false at k27
  change (x + 3#64 == x + 4#64) = false at k34
  change (x + 3#64 == x + 5#64) = false at k35
  change (x + 3#64 == x + 6#64) = false at k36
  change (x + 3#64 == x + 7#64) = false at k37
  change (x + 4#64 == x + 5#64) = false at k45
  change (x + 4#64 == x + 6#64) = false at k46
  change (x + 4#64 == x + 7#64) = false at k47
  change (x + 5#64 == x + 6#64) = false at k56
  change (x + 5#64 == x + 7#64) = false at k57
  change (x + 6#64 == x + 7#64) = false at k67
  simp only [readU64, writeU64, writeByte, beq_self_eq_true, l1, l2, l3, l4, l5, l6, l7, k12, k13, k14, k15, k16, k17, k23,
    k24, k25, k26, k27, k34, k35, k36, k37, k45, k46, k47, k56, k57, k67, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  repeat' split
  all_goals (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega)

/-- The doublewords of the page tables that are not zero. -/
private def entry (a : BitVec 64) : BitVec 64 :=
  if a = 0x8000D028#64 then PTE_DOMB_DATA else if a = 0x8000D020#64 then PTE_DOMB_CODE
  else if a = 0x8000D008#64 then PTE_DOMB_ADV_VAULT else if a = 0x8000C000#64 then PTE_DOMB_L1
  else if a = 0x8000B000#64 then PTE_DOMB_L2 else if a = 0x8000A018#64 then PTE_DOMA_DATA
  else if a = 0x8000A010#64 then PTE_DOMA_CODE else if a = 0x80009000#64 then PTE_DOMA_L1
  else if a = 0x80008000#64 then PTE_DOMA_L2 else 0#64

private theorem readU64_write {a x : BitVec 64} (ha : a.toNat % 8 = 0) (hx : x.toNat % 8 = 0) (m : BitVec 64 → BitVec 8)
    (v : BitVec 64) : readU64 (writeU64 m x v) a = if a = x then v else readU64 m a := by
  split
  · next h => subst h; exact readU64_on m a v
  · next h => exact readU64_off ha hx h m v

private theorem ptMem_entry {a : BitVec 64} (ha : a.toNat % 8 = 0) (hr : 0x80008000 ≤ a.toNat) : readU64 ptMem a = entry a := by
  have ne : ∀ x : BitVec 64, x.toNat < 0x80008000 → a ≠ x := fun x hx e => by subst e; omega
  have z : readU64 (writeByte (fun _ => 0#8) STAGE3_VAULT_CANARY_ADDR 0xA5#8) a = 0#64 := by
    have k := fun i hi => dword_ne ha (x := STAGE3_VAULT_CANARY_ADDR) (by decide) (ne _ (by decide)) i 0 hi (by decide)
    have k0 := k 0 (by decide)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at k0
    unfold readU64 writeByte
    rw [show STAGE3_VAULT_CANARY_ADDR = STAGE3_VAULT_CANARY_ADDR + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]
    simp only [k0, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide),
      k 6 (by decide), k 7 (by decide), Bool.false_eq_true, ↓reduceIte]
    rfl
  unfold ptMem bootWrites entry
  dsimp only
  repeat rw [readU64_write ha (by decide)]
  rw [z, ite_eq_right (ne STAGE3_VAULT_K2_ADDR (by decide)), ite_eq_right (ne STAGE3_VAULT_K1_ADDR (by decide))]
  rfl

/-! ### The three levels of the walk -/

private def slot (base : BitVec 64) (v : BitVec 9) : BitVec 64 := base + (v.zeroExtend 64 <<< 3)

/-- The entry of level 0 for the page `v` of the address space of a program. -/
private def leafPte : Dom → BitVec 9 → BitVec 64
  | .A, v => if v == 2#9 then PTE_DOMA_CODE else if v == 3#9 then PTE_DOMA_DATA else 0#64
  | .B, v => if v == 1#9 then PTE_DOMB_ADV_VAULT else if v == 4#9 then PTE_DOMB_CODE else if v == 5#9 then PTE_DOMB_DATA else 0#64

private def l2Pte : Dom → BitVec 64
  | .A => PTE_DOMA_L2
  | .B => PTE_DOMB_L2

private def l1Pte : Dom → BitVec 64
  | .A => PTE_DOMA_L1
  | .B => PTE_DOMB_L1

private def base2 : Dom → BitVec 64
  | .A => 0x80008000#64
  | .B => 0x8000B000#64

private def base1 : Dom → BitVec 64
  | .A => 0x80009000#64
  | .B => 0x8000C000#64

private def base0 : Dom → BitVec 64
  | .A => 0x8000A000#64
  | .B => 0x8000D000#64

private theorem slot_nat (b : BitVec 64) (v : BitVec 9) (hb : b.toNat < 0x80010000) : (slot b v).toNat = b.toNat + 8 * v.toNat := by
  unfold slot
  have := v.isLt
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, show (v.zeroExtend 64).toNat = v.toNat % 2 ^ 64 from BitVec.toNat_setWidth 64 v, Nat.shiftLeft_eq]
  omega

private theorem entries : ∀ (d : Dom) (v : BitVec 9),
    entry (slot (base2 d) v) = (if v == 0#9 then l2Pte d else 0#64) ∧
    entry (slot (base1 d) v) = (if v == 0#9 then l1Pte d else 0#64) ∧ entry (slot (base0 d) v) = leafPte d v := by
  have k : ∀ n : Fin 512, ∀ d : Dom,
      (entry (slot (base2 d) (BitVec.ofFin n)) == (if BitVec.ofFin n == 0#9 then l2Pte d else 0#64)) &&
      (entry (slot (base1 d) (BitVec.ofFin n)) == (if BitVec.ofFin n == 0#9 then l1Pte d else 0#64)) &&
      (entry (slot (base0 d) (BitVec.ofFin n)) == leafPte d (BitVec.ofFin n)) = true := by
    intro n d; revert n
    cases d <;> decide +kernel
  intro d v
  have := k v.toFin d
  rw [Bool.and_eq_true, Bool.and_eq_true] at this
  exact ⟨eq_of_beq this.1.1, eq_of_beq this.1.2, eq_of_beq this.2⟩

private theorem reads {d : Dom} {st : Stage3State} (h : KernelOk d st) (v : BitVec 9) :
    (readU64 st.mem (slot (base2 d) v) = (if v == 0#9 then l2Pte d else 0#64)) ∧
    (readU64 st.mem (slot (base1 d) v) = (if v == 0#9 then l1Pte d else 0#64)) ∧
    (readU64 st.mem (slot (base0 d) v) = leafPte d v) ∧
    ∀ b, b = base2 d ∨ b = base1 d ∨ b = base0 d →
      (pmpAllow8Range st PRIV_S (slot b v) 8 PMP_R && inDramRange (slot b v) 8) = true := by
  have hv := v.isLt
  have n : ∀ b, b = base2 d ∨ b = base1 d ∨ b = base0 d →
      (0x80008000 ≤ (slot b v).toNat ∧ (slot b v).toNat ≤ 0x8000FFF8) ∧ (slot b v).toNat % 8 = 0 := by
    intro b hb
    have : 0x80008000 ≤ b.toNat ∧ b.toNat ≤ 0x8000D000 ∧ b.toNat % 8 = 0 := by
      cases d <;> rcases hb with rfl | rfl | rfl <;> decide
    rw [slot_nat b v (by omega)]
    omega
  obtain ⟨e2, e1, e0⟩ := entries d v
  have r := fun b hb => (ptWord h (n b hb).1).1.trans (ptMem_entry (n b hb).2 (n b hb).1.1)
  refine ⟨(r _ (.inl rfl)).trans e2, (r _ (.inr (.inl rfl))).trans e1, (r _ (.inr (.inr rfl))).trans e0, fun b hb => ?_⟩
  have := ptWord h (n b hb).1
  rw [this.2.1, this.2.2]; rfl

/-! ### The whole translation -/

/-- `mstatus` while a program runs. -/
private def userStatus : BitVec 64 := 0x0000000A00000080#64

/-- The walk for program `d`, with the entries of its page tables written out. -/
private def walkUser (d : Dom) (va : BitVec 64) (acc : MemAccess) : TransResult :=
  if !isCanonicalSv39 va then .pageFault
  else if va.extractLsb' 30 9 == 0#9 then
    if va.extractLsb' 21 9 == 0#9 then
      let pte := leafPte d (va.extractLsb' 12 9)
      if !pteValid pte || pteReserved pte || !pteIsLeaf pte then .pageFault
      else if !pteAllowsHw PRIV_U userStatus pte acc then .pageFault
      else .ok ((((ptePpn pte).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64))
    else .pageFault
  else .pageFault

private theorem walk_user {d : Dom} {st : Stage3State} (h : UserState d st) (va : BitVec 64) (acc : MemAccess) :
    (match sv39WalkStage3 st va acc with
     | .ok _ pa _ => TransResult.ok pa
     | .pageFault => .pageFault
     | .accessFault => .accessFault) = walkUser d va acc := by
  have b2 : (satpPpn st.satp).zeroExtend 64 <<< 12 = base2 d := by rw [h.satp]; cases d <;> decide
  have b1 : (ptePpn (l2Pte d)).zeroExtend 64 <<< 12 = base1 d := by cases d <;> decide
  have b0 : (ptePpn (l1Pte d)).zeroExtend 64 <<< 12 = base0 d := by cases d <;> decide
  have hm : satpMode st.satp = SATP_MODE_SV39 := by rw [h.satp]; cases d <;> decide
  have f2 : (SATP_MODE_SV39 != SATP_MODE_SV39) = false := rfl
  have f3 : (!pteValid 0#64 || pteReserved 0#64) = true := rfl
  have g2 : (!pteValid (l2Pte d) || pteReserved (l2Pte d)) = false ∧ pteIsLeaf (l2Pte d) = false := by cases d <;> decide
  have g1 : (!pteValid (l1Pte d) || pteReserved (l1Pte d)) = false ∧ pteIsLeaf (l1Pte d) = false := by cases d <;> decide
  have r2 := reads h.toKernelOk (va.extractLsb' 30 9)
  have r1 := reads h.toKernelOk (va.extractLsb' 21 9)
  have r0 := reads h.toKernelOk (va.extractLsb' 12 9)
  have p2 := r2.2.2.2 _ (.inl rfl)
  have p1 := r1.2.2.2 _ (.inr (.inl rfl))
  have p0 := r0.2.2.2 _ (.inr (.inr rfl))
  replace r2 := r2.1
  replace r1 := r1.2.1
  replace r0 := r0.2.2.1
  unfold slot at r2 r1 r0 p2 p1 p0
  unfold sv39WalkStage3 sv39WalkCore walkUser
  simp only [h.priv, hm, h.mstatus, b2, f2, p2, r2, Bool.false_eq_true, ↓reduceIte]
  cases isCanonicalSv39 va
  · rfl
  cases va.extractLsb' 30 9 == 0#9
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, f3]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, g2.1, g2.2, b1, p1, r1]
  cases va.extractLsb' 21 9 == 0#9
  · simp only [Bool.false_eq_true, ↓reduceIte, f3]
  simp only [Bool.false_eq_true, ↓reduceIte, g1.1, g1.2, b0, p0, r0, Bool.not_true, leafPaOfLevel]
  unfold userStatus
  cases (!pteValid (leafPte d (va.extractLsb' 12 9)) || pteReserved (leafPte d (va.extractLsb' 12 9)) ||
      !pteIsLeaf (leafPte d (va.extractLsb' 12 9))) <;>
    cases pteAllowsHw PRIV_U 0x0000000A00000080#64 (leafPte d (va.extractLsb' 12 9)) acc <;> rfl

private theorem translate_eq {d : Dom} {st : Stage3State} (h : UserState d st) (va : BitVec 64) (w : Nat) (acc : MemAccess) :
    translateStage3 st va w acc =
      match walkUser d va acc with
      | .ok pa =>
        if crossesPageSv39 st va w then (if pmpAllow8 st st.privMode pa (accessToPmpMask acc) then .misaligned else .accessFault)
        else if pmpAllow8Range st st.privMode pa w (accessToPmpMask acc) then .ok pa else .accessFault
      | .pageFault => .pageFault
      | .accessFault => .accessFault
      | .misaligned => .misaligned := by
  have hBare : (st.privMode == PRIV_M || satpMode st.satp == SATP_MODE_BARE) = false := by
    rw [h.priv, h.satp]; cases d <;> decide
  unfold translateStage3
  rw [hBare, ← walk_user h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases sv39WalkStage3 st va acc <;> rfl

private theorem pmpAllow8_same {s t : Stage3State} (hs : stage3PmpActive s) (ht : stage3PmpActive t) (p : BitVec 2)
    (a : BitVec 64) (m : BitVec 8) : pmpAllow8 s p a m = pmpAllow8 t p a m := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ht
  unfold pmpAllow8
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, b0, b1, b2, b3, b4, b5, b6, b7, b8]

/-- Two machines with the PMP setting of the kernel allow the same accesses. -/
theorem pmp_same {s t : Stage3State} (hs : stage3PmpActive s) (ht : stage3PmpActive t) (p : BitVec 2) (a : BitVec 64) (w : Nat)
    (m : BitVec 8) : pmpAllow8Range s p a w m = pmpAllow8Range t p a w m := by
  unfold pmpAllow8Range
  simp only [pmpAllow8_same hs ht, pmpSplitsDword8_of_napotOnly s (stage3Pmp_napotOnly s hs),
    pmpSplitsDword8_of_napotOnly t (stage3Pmp_napotOnly t ht)]

/-- The translation is the same in any two machines in which `d` runs, whatever the programs and their data are. -/
theorem translate_same (d : Dom) (s t : Stage3State) (hs : UserState d s) (ht : UserState d t) (va : BitVec 64) (w : Nat)
    (acc : MemAccess) : translateStage3 s va w acc = translateStage3 t va w acc := by
  have hx : crossesPageSv39 s va w = crossesPageSv39 t va w := by
    unfold crossesPageSv39; rw [hs.priv, ht.priv, hs.satp, ht.satp]
  rw [translate_eq hs, translate_eq ht]
  simp only [hx, hs.priv, ht.priv, pmpAllow8_same hs.pmp ht.pmp, pmp_same hs.pmp ht.pmp]

/-- The address `mtval` names after an access fault. -/
theorem faultAddr_same (d : Dom) (s t : Stage3State) (hs : UserState d s) (ht : UserState d t) (va : BitVec 64) (w : Nat)
    (acc : MemAccess) : accessFaultAddr3 s va w acc = accessFaultAddr3 t va w acc := by
  unfold accessFaultAddr3
  rw [translate_same d s t hs ht, hs.priv, ht.priv]
  simp only [pmpAllow8_same hs.pmp ht.pmp]

private theorem page_addr (b va : BitVec 64) (hb : b &&& 0xFFF#64 = 0#64) (hn : b.toNat < 0x80010000) :
    (((b &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64)) : BitVec 64).toNat = b.toNat + va.toNat % 4096 := by
  have e : b &&& ~~~0xFFF#64 = b := by
    have : b &&& (0xFFF#64 ||| ~~~0xFFF#64) = b := by
      rw [show (0xFFF#64 ||| ~~~0xFFF#64 : BitVec 64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
    rwa [BitVec.and_or_distrib_left, hb, BitVec.zero_or] at this
  have z : b &&& (va &&& 0xFFF#64) = 0#64 := by
    rw [BitVec.and_comm va, ← BitVec.and_assoc, hb, BitVec.zero_and]
  have m : (va &&& 0xFFF#64).toNat = va.toNat % 4096 := by
    rw [BitVec.toNat_and, show (0xFFF#64).toNat = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e, ← BitVec.add_eq_or_of_and_eq_zero _ _ z, BitVec.toNat_add, m]
  omega

/-- **What a program can reach.** If the translation lets program `d` access `w` bytes at `va`, they are bytes of its own two
    pages, and for a store bytes of its data page. -/
theorem translate_user (d : Dom) (st : Stage3State) (h : UserState d st) (va : BitVec 64) (w : Nat) (acc : MemAccess)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {pa : BitVec 64} (e : translateStage3 st va w acc = .ok pa) :
    (∀ i, i < w → d.own (pa + BitVec.ofNat 64 i) = true) ∧
    (acc = .write → ∀ i, i < w → d.data (pa + BitVec.ofNat 64 i) = true) ∧ inDramRange pa w = true := by
  have hin : va.toNat % 4096 + w ≤ 4096 :=
    translateStage3_ok_no_page_cross st va pa w acc (by rw [h.priv]; decide) (by rw [h.satp]; cases d <;> decide) e
  have hv : inVault pa = false := by
    cases x : inVault pa
    · rfl
    · exact absurd e (translateStage3_denies_rom_and_vault st h.pmp (by rw [h.priv]; decide) va pa w hw acc (.inr x))
  have hr := e
  rw [translate_eq h] at hr
  have hwalk : walkUser d va acc = .ok pa := by
    cases x : walkUser d va acc <;> rw [x] at hr
    · dsimp only at hr
      repeat' split at hr
      all_goals first | exact hr | cases hr
    all_goals cases hr
  -- the entry of level 0
  have hl : ∃ pte, pte = leafPte d (va.extractLsb' 12 9) ∧ pte ≠ 0#64 ∧ pteAllowsHw PRIV_U userStatus pte acc = true ∧
      pa = (((ptePpn pte).zeroExtend 64 <<< 12) &&& ~~~0xFFF#64) ||| (va &&& 0xFFF#64) := by
    unfold walkUser at hwalk
    dsimp only at hwalk
    refine ⟨_, rfl, ?_⟩
    generalize leafPte d (va.extractLsb' 12 9) = pte at hwalk
    repeat' split at hwalk
    all_goals first | cases hwalk | skip
    next h1 h2 h3 h4 h5 =>
      refine ⟨fun z => h4 (by rw [z]; decide), ?_, rfl⟩
      simpa using h5
  obtain ⟨pte, e1, e2, e3, e4⟩ := hl
  -- where the page is
  have hp : ∃ b : BitVec 64, b.toNat % 4096 = 0 ∧ pa.toNat = b.toNat + va.toNat % 4096 ∧
      ((d = .A ∧ (b = 0x80002000#64 ∧ acc ≠ .write ∨ b = 0x80003000#64)) ∨
       (d = .B ∧ (b = 0x80001000#64 ∨ b = 0x80004000#64 ∧ acc ≠ .write ∨ b = 0x80005000#64))) := by
    have code : ∀ x : BitVec 64, pteAllowsHw PRIV_U userStatus x .write = false →
        pteAllowsHw PRIV_U userStatus x acc = true → acc ≠ .write := fun x h1 h2 h3 => by
      rw [h3, h1] at h2; cases h2
    cases d <;> simp only [leafPte] at e1 <;> repeat' split at e1
    all_goals first | exact absurd e1 e2 | skip
    all_goals subst e1
    · exact ⟨0x80002000#64, by decide, by rw [e4]; exact page_addr _ va (by decide) (by decide),
        .inl ⟨rfl, .inl ⟨rfl, code _ (by decide) e3⟩⟩⟩
    · exact ⟨0x80003000#64, by decide, by rw [e4]; exact page_addr _ va (by decide) (by decide), .inl ⟨rfl, .inr rfl⟩⟩
    · exact ⟨0x80001000#64, by decide, by rw [e4]; exact page_addr _ va (by decide) (by decide), .inr ⟨rfl, .inl rfl⟩⟩
    · exact ⟨0x80004000#64, by decide, by rw [e4]; exact page_addr _ va (by decide) (by decide),
        .inr ⟨rfl, .inr (.inl ⟨rfl, code _ (by decide) e3⟩)⟩⟩
    · exact ⟨0x80005000#64, by decide, by rw [e4]; exact page_addr _ va (by decide) (by decide), .inr ⟨rfl, .inr (.inr rfl)⟩⟩
  obtain ⟨b, _, b2, b3⟩ := hp
  have hbyte : ∀ i, i < w → (pa + BitVec.ofNat 64 i).toNat = b.toNat + va.toNat % 4096 + i := by
    intro i hi
    have hb : b.toNat < 0x80006000 := by
      rcases b3 with ⟨_, ⟨rfl, _⟩ | rfl⟩ | ⟨_, rfl | ⟨rfl, _⟩ | rfl⟩ <;> decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, b2]; omega
  have hcode : ∀ i, i < w → d.own (pa + BitVec.ofNat 64 i) = true ∧ inDram (pa + BitVec.ofNat 64 i) = true ∧
      (acc = .write → d.data (pa + BitVec.ofNat 64 i) = true) := by
    intro i hi
    have hn := hbyte i hi
    generalize pa + BitVec.ofNat 64 i = q at hn
    rcases b3 with ⟨rfl, ⟨rfl, na⟩ | rfl⟩ | ⟨rfl, rfl | ⟨rfl, na⟩ | rfl⟩
    case inr.inl =>
      exfalso
      have b2 : pa.toNat = 0x80001000 + va.toNat % 4096 := b2
      simp only [inVault, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hv
      omega
    all_goals
      simp only [BitVec.toNat_ofNat] at hn
      simp only [Dom.own, Dom.code, Dom.data, inDomACode, inDomAData, inDomBCode, inDomBData, inDram, DRAM_BASE, DRAM_SIZE, RESET_PC,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_add]
      refine ⟨by omega, by omega, fun hwr => ?_⟩
      first | exact absurd hwr na | omega
  refine ⟨fun i hi => (hcode i hi).1, fun ha i hi => (hcode i hi).2.2 ha, ?_⟩
  have g := fun i hi => (hcode i hi).2.1
  have g0 := g 0 (by omega)
  rw [show pa + BitVec.ofNat 64 0 = pa from BitVec.add_zero pa] at g0
  rcases hw with rfl | rfl | rfl | rfl
  · exact g0
  · simp only [inDramRange, g0, g 1 (by decide), Bool.and_self]
  · simp only [inDramRange, g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), Bool.and_self]
  · simp only [inDramRange, g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide),
      g 6 (by decide), g 7 (by decide), Bool.and_self]

/-! ### The counters do not matter -/

/-- The machine at the start of an instruction, when the counters have been advanced, still runs `d`. -/
theorem UserState.counters {d : Dom} {st : Stage3State} (h : UserState d st) (c k : Nat) :
    UserState d { st with mcycle := c, mmuWalks := k } :=
  ⟨⟨h.satp, h.pmp, h.mtvec, h.x0, h.running, h.mem⟩, h.priv, h.mstatus⟩

theorem bumpWalk_eq (st : Stage3State) : ∃ k, bumpWalk st = { st with mmuWalks := k } := by
  unfold bumpWalk; split <;> exact ⟨_, rfl⟩

theorem bumpDataWalk_eq (st : Stage3State) : ∃ k, bumpDataWalk st = { st with mmuWalks := k } := by
  unfold bumpDataWalk; split <;> exact ⟨_, rfl⟩

/-- In user mode loads and stores are translated with the mode of the machine. -/
theorem UserState.dataView {d : Dom} {st : Stage3State} (h : UserState d st) : st.dataView = st := by
  unfold Stage3State.dataView
  rw [effectivePriv_of_mprv (by rw [h.mstatus]; decide)]

end PhysProofOS.Isolation
