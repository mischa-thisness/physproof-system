import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.IsolationSteps — the instructions of the kernel's two message calls

One lemma for each kind of instruction, with free registers and free memory, and the straight pieces of the two calls
`SYS_IPC_SEND_MAC` and `SYS_IPC_VERIFY_MAC` put together from them. `Chain` also records that a piece doesn't use the two jumps to
`wc_mac61` that `PhysProofOS.StrictMac` changes. So the pieces hold for both kernels.
-/

namespace PhysProofOS.Isolation.Steps

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

abbrev FS := s3%S3FastState
abbrev Pages := s3%Stage3Pages
abbrev Regs := s3%RegFile32

/-- A kernel state of one of the two message calls. `st` gives what does not change on the way. -/
def at_ (st : Stage3State) (satp mepc : BitVec 64) (ps : Pages) (uart : List (BitVec 8)) (idx : Nat) (regs : Regs)
    (cyc : Nat) : FS :=
  s3%S3FastState.mk st.pmpaddr7 st.mtval CAUSE_ECALL_U st.mmuWalks cyc uart false STAGE3_PMPCFG0 st.pmpaddr0 st.pmpaddr1
    st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 mepc st.mtvec satp ps 0x0000000A00000000#64 idx regs st.aux

/-- The register file with these values. -/
def R (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 : BitVec 64) : Regs :=
  s3%RPair.mk
    (s3%RPair.mk
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x0 x1) (s3%RPair.mk x2 x3)) (s3%RPair.mk (s3%RPair.mk x4 x5) (s3%RPair.mk x6 x7)))
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x8 x9) (s3%RPair.mk x10 x11)) (s3%RPair.mk (s3%RPair.mk x12 x13) (s3%RPair.mk x14 x15))))
    (s3%RPair.mk
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x16 x17) (s3%RPair.mk x18 x19)) (s3%RPair.mk (s3%RPair.mk x20 x21) (s3%RPair.mk x22 x23)))
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x24 x25) (s3%RPair.mk x26 x27)) (s3%RPair.mk (s3%RPair.mk x28 x29) (s3%RPair.mk x30 x31))))

/-- An 8-byte store to the page of the keys and the mailbox. -/
def put (ps : Pages) (off : Nat) (v : BitVec 64) : Pages :=
  s3%Stage3Pages.set ps 1 (s3%pageWriteU64 (s3%Stage3Pages.get ps 1) off v)

theorem run_succ {n : Nat} {f f' : FS} {r : Option FS} (h : s3%s3TStep f = some f') (hr : s3%s3TRun n f' = r) :
    s3%s3TRun (n + 1) f = r := by
  change (match s3%s3TStep f with | some f' => s3%s3TRun n f' | none => none) = r
  rw [h]; exact hr

def p61 : BitVec 64 := (-1#64) >>> 3
/-- The steps of `rv64mMersenne61Mac`: the two halves of the product, the sum, and the sum folded once. -/
def lo (k1 m : BitVec 64) : BitVec 64 := k1 * m
def hi (k1 m : BitVec 64) : BitVec 64 := BitVec.ofNat 64 ((k1.toNat * m.toNat) >>> 64)
def s2 (k1 k2 m : BitVec 64) : BitVec 64 := (lo k1 m &&& p61) + ((hi k1 m <<< 3) ||| (lo k1 m >>> 61)) + k2
def fold (k1 k2 m : BitVec 64) : BitVec 64 := (s2 k1 k2 m &&& p61) + (s2 k1 k2 m >>> 61)

def romAt (i : Nat) : Option Stage3Instr := s3%InstrTree.get s3%s3RomInstrs i
def pcOf (i : Nat) : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * i)
def rget (r : Regs) (i : BitVec 5) : BitVec 64 := s3%RegFile32.get r i
def rset (r : Regs) (i : BitVec 5) (v : BitVec 64) : Regs := s3%RegFile32.set r i v

section
variable {st : Stage3State} {satp e : BitVec 64} {ps : Pages} {u : List (BitVec 8)} {i : Nat} {r r' : Regs} {c : Nat}
  {rd a b : BitVec 5} {x y v w : BitVec 64}

theorem s_eq (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (i : Nat) (r : Regs) (c : Nat) :
    s3%s3TStep (at_ st satp e ps u i r c) = (match romAt i with
      | none => none
      | some ins => match s3%s3EvalAlu (pcOf i) r ins with
        | some (rd, v) => some (at_ st satp e ps u (i + 1) (rset r rd v) (c + 1))
        | none => match s3%s3ClassifyMOp ins with
          | none => none
          | some op => s3%s3TExecM (at_ st satp e ps u i r c) (pcOf i) op) := rfl

theorem s_alu {ins : Stage3Instr} (hi : romAt i = some ins) (hv : s3%s3EvalAlu (pcOf i) r ins = some (rd, v))
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi]; dsimp only; rw [hv]; dsimp only; rw [hr]

theorem s_addi {k : BitVec 12} (hi : romAt i = some (.base (.addi rd a k))) (hx : rget r a = x)
    (hy : k.signExtend 64 = y) (hv : x + y = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_andi {k : BitVec 12} (hi : romAt i = some (.base (.andi rd a k))) (hx : rget r a = x)
    (hy : k.signExtend 64 = y) (hv : x &&& y = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_ori {k : BitVec 12} (hi : romAt i = some (.base (.ori rd a k))) (hx : rget r a = x)
    (hy : k.signExtend 64 = y) (hv : x ||| y = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_slli {k : BitVec 6} (hi : romAt i = some (.base (.slli rd a k))) (hx : rget r a = x)
    (hv : x <<< k.toNat = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hv; rfl) hr
theorem s_srli {k : BitVec 6} (hi : romAt i = some (.base (.srli rd a k))) (hx : rget r a = x)
    (hv : x >>> k.toNat = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hv; rfl) hr
theorem s_lui {k : BitVec 20} (hi : romAt i = some (.base (.lui rd k))) (hv : (k ++ 0#12).signExtend 64 = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hv; rfl) hr
theorem s_auipc {k : BitVec 20} (hi : romAt i = some (.base (.auipc rd k)))
    (hv : pcOf i + (k ++ 0#12).signExtend 64 = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hv; rfl) hr
theorem s_mul (hi : romAt i = some (.mul rd a b)) (hx : rget r a = x) (hy : rget r b = y) (hv : x * y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_mulhu (hi : romAt i = some (.mulhu rd a b)) (hx : rget r a = x) (hy : rget r b = y)
    (hv : BitVec.ofNat 64 ((x.toNat * y.toNat) >>> 64) = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_add (hi : romAt i = some (.base (.add rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x + y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_sub (hi : romAt i = some (.base (.sub rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x - y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_or (hi : romAt i = some (.base (.or rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x ||| y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_xor (hi : romAt i = some (.base (.xor rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x ^^^ y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
theorem s_and (hi : romAt i = some (.base (.and rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x &&& y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr

theorem s_mcause (hi : romAt i = some (.base (.csrrs rd 0#5 CSR_MCAUSE))) (hr : rset r rd CAUSE_ECALL_U = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi, ← hr]; rfl
theorem s_rmepc (hi : romAt i = some (.base (.csrrs rd 0#5 CSR_MEPC))) (hr : rset r rd e = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi, ← hr]; rfl
theorem s_rsatp (hi : romAt i = some (.base (.csrrs rd 0#5 CSR_SATP))) (hr : rset r rd satp = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi, ← hr]; rfl
theorem s_wmepc (hi : romAt i = some (.base (.csrrw 0#5 a CSR_MEPC))) (hx : rget r a = x) (hv : legalEpc x = v) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp v ps u (i + 1) r (c + 1)) := by
  subst hx hv; rw [s_eq, hi]; rfl
theorem s_wsatp (hi : romAt i = some (.base (.csrrw 0#5 a CSR_SATP))) (hx : rget r a = x) (hv : legalSatp satp x = v) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st v e ps u (i + 1) r (c + 1)) := by
  subst hx hv; rw [s_eq, hi]; rfl
theorem s_fence (hi : romAt i = some (.sfenceVma a b)) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r (c + 1)) := by
  rw [s_eq, hi]; rfl

theorem jump {t : Nat} {tgt : BitVec 64} (ht : tgt = pcOf t) (h : t < 214) :
    s3%s3TJump (at_ st satp e ps u i r c) tgt r' = some (at_ st satp e ps u t r' (c + 1)) := by
  have hn : tgt.toNat = 0x80000000 + 4 * t := by
    rw [ht, pcOf, show MROM_BASE = 0x80000000#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  change (if (0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0) = true then
    some (at_ st satp e ps u ((tgt.toNat - 0x80000000) / 4) r' (c + 1)) else none) = _
  rw [hn, show (0x80000000 + 4 * t - 0x80000000) / 4 = t by omega, ite_eq_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

theorem s_jal {t : Nat} {o : BitVec 21} (hi : romAt i = some (.base (.jal rd o))) (ht : pcOf i + o.signExtend 64 = pcOf t)
    (h : t < 214) (hr : rset r rd (pcOf i + 4#64) = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u t r' (c + 1)) := by
  rw [s_eq, hi]
  change s3%s3TJump (at_ st satp e ps u i r c) (pcOf i + o.signExtend 64) (rset r rd (pcOf i + 4#64)) = _
  rw [hr]; exact jump ht h
theorem s_ret {t : Nat} (hi : romAt i = some (.base (.jalr 0#5 a 0#12)))
    (hg : rget r a = x) (hx : (x + (0#12).signExtend 64) &&& ~~~1#64 = pcOf t) (h : t < 214) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u t r (c + 1)) := by
  subst hg; rw [s_eq, hi]
  exact jump (r' := r) hx h
theorem s_bne_not {o : BitVec 13} (hi : romAt i = some (.base (.bne a b o))) (hx : rget r a = x) (hy : rget r b = x) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r (c + 1)) := by
  rw [s_eq, hi]
  change (match rget r a != rget r b with | true => _ | false => _) = _
  rw [hx, hy, bne_self_eq_false]; rfl

theorem s_bne {t : Nat} {o : BitVec 13} (hi : romAt i = some (.base (.bne a b o))) (hx : rget r a = x) (hy : rget r b = y)
    (hn : x ≠ y) (ht : pcOf i + o.signExtend 64 = pcOf t) (h : t < 214) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u t r (c + 1)) := by
  rw [s_eq, hi]
  change (match rget r a != rget r b with
    | true => s3%s3TJump (at_ st satp e ps u i r c) (pcOf i + o.signExtend 64) r
    | false => some (at_ st satp e ps u (i + 1) r (c + 1))) = _
  rw [hx, hy, bne_iff_ne.mpr hn]; exact jump ht h

theorem s_bltu {o : BitVec 13} (hi : romAt i = some (.base (.bltu a b o))) (hx : rget r a = x) (hy : rget r b = y)
    (ht : pcOf i + o.signExtend 64 = pcOf (i + 2)) (h : i + 2 < 214) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (if BitVec.ult x y then i + 2 else i + 1) r (c + 1)) := by
  rw [s_eq, hi]
  change (match BitVec.ult (rget r a) (rget r b) with
    | true => s3%s3TJump (at_ st satp e ps u i r c) (pcOf i + o.signExtend 64) r
    | false => some (at_ st satp e ps u (i + 1) r (c + 1))) = _
  rw [hx, hy]
  cases BitVec.ult x y
  · rfl
  · exact jump ht h

theorem s_ld {k : BitVec 12} {off : Nat} (hi : romAt i = some (.base (.ld rd a k)))
    (hg : rget r a = x) (hx : (x + k.signExtend 64).toNat = 0x80001000 + off) (ho : off + 8 ≤ 4096)
    (hv : s3%readPageU64 (s3%Stage3Pages.p1 ps) off = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  subst hg; rw [s_eq, hi]
  change (if (0x80001000 ≤ (rget r a + k.signExtend 64).toNat && (rget r a + k.signExtend 64).toNat + 8 ≤ 0x80002000) = true then
    some (at_ st satp e ps u (i + 1) (rset r rd (s3%readPageU64 (s3%Stage3Pages.p1 ps)
      ((rget r a + k.signExtend 64).toNat - 0x80001000))) (c + 1)) else none) = _
  rw [hx, Nat.add_sub_cancel_left, hv, hr, ite_eq_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem s_sd {k : BitVec 12} {off : Nat} (hi : romAt i = some (.base (.sd a b k)))
    (hg : rget r a = x) (hx : (x + k.signExtend 64).toNat = 0x80001000 + off) (ho : off + 8 ≤ 4096) (hv : rget r b = v) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e (put ps off v) u (i + 1) r (c + 1)) := by
  subst hg; rw [s_eq, hi]
  change (let pg := ((rget r a + k.signExtend 64).toNat - 0x80000000) / 4096
    let o := ((rget r a + k.signExtend 64).toNat - 0x80000000) % 4096
    if (0x80000000 ≤ (rget r a + k.signExtend 64).toNat && (rget r a + k.signExtend 64).toNat + 8 ≤ 0x80010000 &&
       o + 8 ≤ 4096 && pg != 0 && s3%isValidS3Page pg && (STAGE3_PMPCFG0 == 0#64 || pg == 1)) = true then
      some (at_ st satp e (s3%Stage3Pages.set ps pg (s3%pageWriteU64 (s3%Stage3Pages.get ps pg) o (rget r b))) u (i + 1) r (c + 1))
    else none) = _
  dsimp only
  rw [hx, hv, show (0x80001000 + off - 0x80000000) / 4096 = 1 by omega,
    show (0x80001000 + off - 0x80000000) % 4096 = off by omega, ite_eq_left]
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl⟩, rfl⟩, Or.inr rfl⟩

theorem s_sb {k : BitVec 12} {z : BitVec 8} (hi : romAt i = some (.base (.sb a b k)))
    (hg : rget r a = x) (hx : x + k.signExtend 64 = UART0_BASE) (hy : rget r b = y) (hv : y.extractLsb' 0 8 = z) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps (u ++ [z]) (i + 1) r (c + 1)) := by
  subst hg; rw [s_eq, hi]
  change (match rget r a + k.signExtend 64 == UART0_BASE with
    | true => some (at_ st satp e ps (u ++ [(rget r b).extractLsb' 0 8]) (i + 1) r (c + 1)) | false => _) = _
  rw [hx, beq_self_eq_true, hy, hv]
end

theorem run_add {m n : Nat} {f f' : FS} {r : Option FS} (h : s3%s3TRun m f = some f') (hr : s3%s3TRun n f' = r) :
    s3%s3TRun (m + n) f = r := by
  induction m generalizing f with
  | zero => cases h; rw [Nat.zero_add]; exact hr
  | succ m ih =>
    rw [Nat.succ_add]
    change (match s3%s3TStep f with | some f' => s3%s3TRun m f' | none => none) = _ at h
    cases hs : s3%s3TStep f with
    | none => rw [hs] at h; cases h
    | some g => rw [hs] at h; exact run_succ hs (ih h)

/-- The two jumps to `wc_mac61`. -/
def changed (i : Nat) : Bool := i == 97 || i == 145

/-- `n` steps from `f` to `g`, none of which is one of the two jumps. -/
def Chain : Nat → FS → FS → Prop
  | 0, f, g => f = g
  | n + 1, f, g => ∃ f', s3%s3TStep f = some f' ∧ changed (s3%S3FastState.pcIdx f) = false ∧ Chain n f' g

theorem chain_succ {n : Nat} {f f' g : FS} (hc : changed (s3%S3FastState.pcIdx f) = false) (h : s3%s3TStep f = some f')
    (hr : Chain n f' g) : Chain (n + 1) f g := ⟨f', h, hc, hr⟩

theorem Chain.append {m n : Nat} {f g k : FS} (h : Chain m f g) (hr : Chain n g k) : Chain (m + n) f k := by
  induction m generalizing f with
  | zero => cases h; rw [Nat.zero_add]; exact hr
  | succ m ih => obtain ⟨f', a, b, h⟩ := h; rw [Nat.succ_add]; exact ⟨f', a, b, ih h⟩

theorem Chain.run {n : Nat} {f g : FS} (h : Chain n f g) : s3%s3TRun n f = some g := by
  induction n generalizing f with
  | zero => cases h; rfl
  | succ n ih => obtain ⟨f', a, _, h⟩ := h; exact run_succ a (ih h)

/-- The send call up to the jump to the tag. -/
theorem send_head (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x5 x6 x7
  x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 k1 k2 : BitVec 64) (h1 :
  s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x20 = k1) (h2 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x28 = k2) : Chain 15 (at_
  st SATP_DOMA e ps u 82 (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 0x3#64 x18 x19 x20 x21 x22 x23 x24
  x25 x26 x27 x28 x29 x30 x31) c) (at_ st SATP_DOMA (legalEpc ((e + 0x4#64))) ps u 97 (R x0 x1 x2 x3 x4 0x80001170#64
  0x0#64 0x0#64 x8 x9 x10 x11 x12 x13 x14 x15 x16 0x3#64 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 k1 k2 x10 x31) (c + 15))
  :=
  chain_succ rfl (s_mcause rfl rfl) <|
  chain_succ rfl (s_addi (x := 0x8#64) (y := 0xFFFFFFFFFFFFFFF8#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  chain_succ rfl (s_rmepc rfl rfl) <|
  chain_succ rfl (s_addi (x := e) (y := 0x4#64) (v := (e + 0x4#64)) rfl rfl (by decide) rfl rfl) <|
  chain_succ rfl (s_wmepc (x := (e + 0x4#64)) rfl rfl rfl) <|
  chain_succ rfl (s_addi (x := 0x3#64) (y := 0xFFFFFFFFFFFFFFFD#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_rsatp rfl rfl) <|
  chain_succ rfl (s_andi (x := 0x8000100000080008#64) (y := 0x1#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  chain_succ rfl (s_auipc (v := 0x80001170#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_ld (x := 0x80001170#64) (off := 0x20) rfl rfl (by decide) (by decide) h1 rfl) <|
  chain_succ rfl (s_ld (x := 0x80001170#64) (off := 0x28) rfl rfl (by decide) (by decide) h2 rfl) <|
  chain_succ rfl (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  chain_succ rfl (s_addi (x := x10) (y := 0x0#64) (v := x10) rfl rfl (by decide) (BitVec.add_zero _) rfl) <| rfl

/-- The verify call up to the jump to the tag. -/
theorem verify_head (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x5 x6
  x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 k1 k2 m t : BitVec 64) (h1
  : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x20 = k1) (h2 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x28 = k2) (h3 :
  s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x40 = m) (h4 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x48 = t) : Chain 17 (at_ st
  SATP_DOMB e ps u 82 (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 0x4#64 x18 x19 x20 x21 x22 x23 x24 x25
  x26 x27 x28 x29 x30 x31) c) (at_ st SATP_DOMB (legalEpc ((e + 0x4#64))) ps u 145 (R x0 x1 x2 x3 x4 t 0x1#64 0x1#64 x8 x9
  x10 x11 x12 x13 x14 x15 x16 0x4#64 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 k1 k2 ((m ^^^ x10)) x31) (c + 17)) :=
  chain_succ rfl (s_mcause rfl rfl) <|
  chain_succ rfl (s_addi (x := 0x8#64) (y := 0xFFFFFFFFFFFFFFF8#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  chain_succ rfl (s_rmepc rfl rfl) <|
  chain_succ rfl (s_addi (x := e) (y := 0x4#64) (v := (e + 0x4#64)) rfl rfl (by decide) rfl rfl) <|
  chain_succ rfl (s_wmepc (x := (e + 0x4#64)) rfl rfl rfl) <|
  chain_succ rfl (s_addi (x := 0x4#64) (y := 0xFFFFFFFFFFFFFFFD#64) (v := 0x1#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_rsatp rfl rfl) <|
  chain_succ rfl (s_andi (x := 0x800020000008000B#64) (y := 0x1#64) (v := 0x1#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_bne_not (x := 0x1#64) rfl rfl rfl) <|
  chain_succ rfl (s_auipc (v := 0x80001170#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_ld (x := 0x80001170#64) (off := 0x20) rfl rfl (by decide) (by decide) h1 rfl) <|
  chain_succ rfl (s_ld (x := 0x80001170#64) (off := 0x28) rfl rfl (by decide) (by decide) h2 rfl) <|
  chain_succ rfl (s_bne (t := 142) (x := 0x1#64) (y := 0x0#64) rfl rfl rfl (by decide) (by decide) (by decide)) <|
  chain_succ rfl (s_ld (x := 0x80001170#64) (off := 0x40) rfl rfl (by decide) (by decide) h3 rfl) <|
  chain_succ rfl (s_xor (x := m) (y := x10) (v := (m ^^^ x10)) rfl rfl rfl rfl rfl) <|
  chain_succ rfl (s_ld (x := 0x80001170#64) (off := 0x48) rfl rfl (by decide) (by decide) h4 rfl) <| rfl

/-- `wc_mac61` up to its last comparison: the tag of `t5` with the keys `t3` and `t4`. -/
theorem mac_run (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x5 x6 x7
  x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 k1 k2 m : BitVec 64) : Chain 13 (at_
  st satp e ps u 198 (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
  x27 k1 k2 m x31) c) (at_ st satp e ps u 211 (R x0 x1 x2 x3 x4 x5 (((((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m)
  <<< 3) ||| ((k1 * m) >>> 61))) + k2) &&& 0x1FFFFFFFFFFFFFFF#64) + (((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m)
  <<< 3) ||| ((k1 * m) >>> 61))) + k2) >>> 61))) ((((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 *
  m) >>> 61))) + k2) >>> 61)) x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 k1 k2 (((k1 *
  m) >>> 61)) 0x1FFFFFFFFFFFFFFF#64) (c + 13)) :=
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0xFFFFFFFFFFFFFFFF#64) (v := 0xFFFFFFFFFFFFFFFF#64) rfl rfl (by decide) (by
    decide) rfl) <|
  chain_succ rfl (s_srli (x := 0xFFFFFFFFFFFFFFFF#64) (v := 0x1FFFFFFFFFFFFFFF#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_mul (x := k1) (y := m) (v := (k1 * m)) rfl rfl rfl rfl rfl) <|
  chain_succ rfl (s_mulhu (x := k1) (y := m) (v := (hi k1 m)) rfl rfl rfl rfl rfl) <|
  chain_succ rfl (s_slli (x := (hi k1 m)) (v := ((hi k1 m) <<< 3)) rfl rfl rfl rfl) <|
  chain_succ rfl (s_srli (x := (k1 * m)) (v := ((k1 * m) >>> 61)) rfl rfl rfl rfl) <|
  chain_succ rfl (s_or (x := ((hi k1 m) <<< 3)) (y := ((k1 * m) >>> 61)) (v := (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61)))
    rfl rfl rfl rfl rfl) <|
  chain_succ rfl (s_and (x := (k1 * m)) (y := 0x1FFFFFFFFFFFFFFF#64) (v := ((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64)) rfl rfl
    rfl rfl rfl) <|
  chain_succ rfl (s_add (x := ((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64)) (y := (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) (v :=
    (((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61)))) rfl rfl rfl rfl rfl) <|
  chain_succ rfl (s_add (x := (((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61)))) (y :=
    k2) (v := ((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2)) rfl rfl rfl rfl
    rfl) <|
  chain_succ rfl (s_srli (x := ((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2))
    (v := (((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2) >>> 61)) rfl rfl rfl
    rfl) <|
  chain_succ rfl (s_and (x := ((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2))
    (y := 0x1FFFFFFFFFFFFFFF#64) (v := (((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>>
    61))) + k2) &&& 0x1FFFFFFFFFFFFFFF#64)) rfl rfl rfl rfl rfl) <|
  chain_succ rfl (s_add (x := (((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2)
    &&& 0x1FFFFFFFFFFFFFFF#64)) (y := (((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61)))
    + k2) >>> 61)) (v := ((((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2) &&&
    0x1FFFFFFFFFFFFFFF#64) + (((((k1 * m) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 m) <<< 3) ||| ((k1 * m) >>> 61))) + k2)
    >>> 61))) rfl rfl rfl rfl rfl) <| rfl

/-- The verify call after the tag, if the two tags are equal. -/
theorem verify_yes (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x7 x8
  x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 t : BitVec 64) : Chain 21
  (at_ st satp e ps u 146 (R x0 x1 x2 x3 x4 t t x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
  x26 x27 x28 x29 x30 x31) c) (at_ st satp e ps ((((u ++ [0x4D#8]) ++ [0x41#8]) ++ [0x43#8]) ++ [0x5F#8]) 170 (R x0 0x0#64
  x2 x3 x4 0x0#64 0x0#64 0x0#64 x8 x9 0x1#64 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 0x0#64
  0x0#64 0x0#64 0x0#64) (c + 21)) :=
  chain_succ rfl (s_bne_not (x := t) rfl rfl rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x1#64) (v := 0x1#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_lui (v := 0x5F434000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x5F434000#64) (y := 0x14D#64) (v := 0x5F43414D#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_jal (t := 154) rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_lui (v := 0x10000000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F43414D#64) (z := 0x4D#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_srli (x := 0x5F43414D#64) (v := 0x5F4341#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F4341#64) (z := 0x41#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_srli (x := 0x5F4341#64) (v := 0x5F43#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F43#64) (z := 0x43#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_srli (x := 0x5F43#64) (v := 0x5F#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F#64) (z := 0x5F#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <| rfl

/-- The verify call after the tag, if they differ. -/
theorem verify_no (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x5 x6 x7
  x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : BitVec 64) (h : x6 ≠ x5)
  : Chain 20 (at_ st satp e ps u 146 (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
  x23 x24 x25 x26 x27 x28 x29 x30 x31) c) (at_ st satp e ps ((((u ++ [0x52#8]) ++ [0x45#8]) ++ [0x4A#8]) ++ [0x5F#8]) 170
  (R x0 0x0#64 x2 x3 x4 0x0#64 0x0#64 0x0#64 x8 x9 0x0#64 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
  x27 0x0#64 0x0#64 0x0#64 0x0#64) (c + 20)) :=
  chain_succ rfl (s_bne (t := 151) (x := x6) (y := x5) rfl rfl rfl h (by decide) (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_lui (v := 0x5F4A4000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x5F4A4000#64) (y := 0x552#64) (v := 0x5F4A4552#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_lui (v := 0x10000000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F4A4552#64) (z := 0x52#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_srli (x := 0x5F4A4552#64) (v := 0x5F4A45#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F4A45#64) (z := 0x45#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_srli (x := 0x5F4A45#64) (v := 0x5F4A#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F4A#64) (z := 0x4A#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_srli (x := 0x5F4A#64) (v := 0x5F#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F#64) (z := 0x5F#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <| rfl

/-- The kernel refuses a call. -/
theorem refuse (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8
  x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : BitVec 64) : Chain 10 (at_
  st satp e ps u 171 (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
  x27 x28 x29 x30 x31) c) (at_ st satp e ps u 170 (R x0 0x0#64 x2 x3 x4 0x0#64 0x0#64 0x0#64 x8 x9 0xFFFFFFFFFFFFFFFF#64
  x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 0x0#64 0x0#64 0x0#64 0x0#64) (c + 10)) :=
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0xFFFFFFFFFFFFFFFF#64) (v := 0xFFFFFFFFFFFFFFFF#64) rfl rfl (by decide) (by
    decide) rfl) <|
  chain_succ rfl (s_jal (t := 162) rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <| rfl

/-- The send call after the tag: message and tag go to the mailbox, `IPC_` to the UART, and `B` gets an empty register file. -/
theorem send_tail (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x1 x2 x3 x4 x6 x7 x8
  x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : BitVec 64) : Chain 52 (at_
  st SATP_DOMA e ps u 98 (R x0 x1 x2 x3 x4 0x80001170#64 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
  x23 x24 x25 x26 x27 x28 x29 x30 x31) c) (at_ st SATP_DOMB 0x4000#64 (put (put ps 0x40 x10) 0x48 x6) ((((u ++ [0x49#8])
  ++ [0x50#8]) ++ [0x43#8]) ++ [0x5F#8]) 170 (R x0 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
  0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64) (c + 52)) :=
  chain_succ rfl (s_sd (x := 0x80001170#64) (off := 0x40) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_sd (x := 0x80001170#64) (off := 0x48) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_lui (v := 0x10000000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x49#64) (v := 0x49#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x49#64) (z := 0x49#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x50#64) (v := 0x50#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x50#64) (z := 0x50#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x43#64) (v := 0x43#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x43#64) (z := 0x43#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x5F#64) (v := 0x5F#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_sb (x := 0x10000000#64) (y := 0x5F#64) (z := 0x5F#8) rfl rfl (by decide) rfl (by decide)) <|
  chain_succ rfl (s_lui (v := 0xFFFFFFFF80002000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_slli (x := 0xFFFFFFFF80002000#64) (v := 0x8000200000000000#64) rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_lui (v := 0x80000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_or (x := 0x8000200000000000#64) (y := 0x80000#64) (v := 0x8000200000080000#64) rfl rfl rfl (by decide) rfl) <|
  chain_succ rfl (s_ori (x := 0x8000200000080000#64) (y := 0xB#64) (v := 0x800020000008000B#64) rfl rfl (by decide) (by decide)
      rfl) <|
  chain_succ rfl (s_wsatp (x := 0x800020000008000B#64) (v := SATP_DOMB) rfl rfl (by decide)) <|
  chain_succ rfl (s_fence rfl) <|
  chain_succ rfl (s_lui (v := 0x4000#64) rfl (by decide) rfl) <|
  chain_succ rfl (s_wmepc (x := 0x4000#64) (v := 0x4000#64) rfl rfl (by decide)) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_jal (t := 162) rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  chain_succ rfl (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <| rfl


/-- `wc_mac61` returns the tag of `rv64mMersenne61Mac` in `t1`. -/
theorem mac (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c t : Nat) (ht : t < 214) (x0 x2
  x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x31 k1 k2 m : BitVec 64) :
  ∃ n c' y7 y30, n ≤ 16 ∧ Chain n (at_ st satp e ps u 198 (R x0 (pcOf t) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 k1 k2 m x31) c) (at_ st satp e ps u t (R x0 (pcOf t) x2 x3 x4 x5
  (rv64mMersenne61Mac k1 k2 m) y7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 k1 k2 y30
  p61) c') := by
  have a := mac_run st satp e ps u c x0 (pcOf t) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
    x23 x24 x25 x26 x27 x31 k1 k2 m
  have hv : rv64mMersenne61Mac k1 k2 m = if BitVec.ult (fold k1 k2 m) p61 then fold k1 k2 m else fold k1 k2 m - p61 := rfl
  have b := fun rf c h h' => s_bltu (st := st) (satp := satp) (e := e) (ps := ps) (u := u) (i := 211)
    (r := rf) (c := c) (a := 6#5) (b := 31#5) (x := fold k1 k2 m) (y := p61) rfl h h' (by decide) (by decide)
  have hr : (pcOf t + (0#12).signExtend 64) &&& ~~~1#64 = pcOf t := by
    have : ∀ t : Fin 214, (pcOf t.1 + (0#12).signExtend 64) &&& ~~~1#64 = pcOf t.1 := by decide +kernel
    exact this ⟨t, ht⟩
  rw [hv]
  cases hu : BitVec.ult (fold k1 k2 m) p61
  · rw [hu] at b
    exact ⟨_, _, _, _, Nat.le_refl 16, a.append (chain_succ rfl (b _ _ rfl rfl)
      (chain_succ rfl (s_sub (i := 212) (x := fold k1 k2 m) (y := p61) rfl rfl rfl rfl rfl)
        (chain_succ rfl (s_ret (x := pcOf t) (t := t) rfl rfl hr ht) (n := 0) rfl)))⟩
  · rw [hu] at b
    exact ⟨_, _, _, _, by decide, a.append (chain_succ rfl (b _ _ rfl rfl)
      (chain_succ rfl (s_ret (x := pcOf t) (t := t) rfl rfl hr ht) (n := 0) rfl))⟩

end PhysProofOS.Isolation.Steps
