import PhysProofOS.IsolationDefs

/-!
# PhysProofOS.IsolationSend — what program `A` passes on to program `B`

The kernel's answer to `SYS_IPC_SEND_MAC`, computed with free registers and free memory. The machine in which `B` starts holds the
message, its tag, and nothing else of `A` outside `A`'s own memory.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc

private abbrev FS := s3%S3FastState
private abbrev Pages := s3%Stage3Pages
private abbrev Regs := s3%RegFile32

/-- A kernel state of the send call. `st` gives what does not change on the way. -/
private def at_ (st : Stage3State) (satp mepc : BitVec 64) (ps : Pages) (uart : List (BitVec 8)) (idx : Nat) (regs : Regs)
    (cyc : Nat) : FS :=
  s3%S3FastState.mk st.pmpaddr7 st.mtval CAUSE_ECALL_U st.mmuWalks cyc uart false STAGE3_PMPCFG0 st.pmpaddr0 st.pmpaddr1
    st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 mepc st.mtvec satp ps 0x0000000A00000000#64 idx regs st.aux

/-- The register file with these values. -/
private def R (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
    x30 x31 : BitVec 64) : Regs :=
  s3%RPair.mk
    (s3%RPair.mk
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x0 x1) (s3%RPair.mk x2 x3)) (s3%RPair.mk (s3%RPair.mk x4 x5) (s3%RPair.mk x6 x7)))
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x8 x9) (s3%RPair.mk x10 x11)) (s3%RPair.mk (s3%RPair.mk x12 x13) (s3%RPair.mk x14 x15))))
    (s3%RPair.mk
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x16 x17) (s3%RPair.mk x18 x19)) (s3%RPair.mk (s3%RPair.mk x20 x21) (s3%RPair.mk x22 x23)))
      (s3%RPair.mk (s3%RPair.mk (s3%RPair.mk x24 x25) (s3%RPair.mk x26 x27)) (s3%RPair.mk (s3%RPair.mk x28 x29) (s3%RPair.mk x30 x31))))

/-- An 8-byte store to the page of the keys and the mailbox. -/
private def put (ps : Pages) (off : Nat) (v : BitVec 64) : Pages :=
  s3%Stage3Pages.set ps 1 (s3%pageWriteU64 (s3%Stage3Pages.get ps 1) off v)

private theorem run_succ {n : Nat} {f f' : FS} {r : Option FS} (h : s3%s3TStep f = some f') (hr : s3%s3TRun n f' = r) :
    s3%s3TRun (n + 1) f = r := by
  change (match s3%s3TStep f with | some f' => s3%s3TRun n f' | none => none) = r
  rw [h]; exact hr

private def p61 : BitVec 64 := (-1#64) >>> 3
/-- The steps of `rv64mMersenne61Mac`: the two halves of the product, the sum, and the sum folded once. -/
private def lo (k1 m : BitVec 64) : BitVec 64 := k1 * m
private def hi (k1 m : BitVec 64) : BitVec 64 := BitVec.ofNat 64 ((k1.toNat * m.toNat) >>> 64)
private def s2 (k1 k2 m : BitVec 64) : BitVec 64 := (lo k1 m &&& p61) + ((hi k1 m <<< 3) ||| (lo k1 m >>> 61)) + k2
private def fold (k1 k2 m : BitVec 64) : BitVec 64 := (s2 k1 k2 m &&& p61) + (s2 k1 k2 m >>> 61)

private def romAt (i : Nat) : Option Stage3Instr := s3%InstrTree.get s3%s3RomInstrs i
private def pcOf (i : Nat) : BitVec 64 := MROM_BASE + BitVec.ofNat 64 (4 * i)
private def rget (r : Regs) (i : BitVec 5) : BitVec 64 := s3%RegFile32.get r i
private def rset (r : Regs) (i : BitVec 5) (v : BitVec 64) : Regs := s3%RegFile32.set r i v

section
variable {st : Stage3State} {satp e : BitVec 64} {ps : Pages} {u : List (BitVec 8)} {i : Nat} {r r' : Regs} {c : Nat}
  {rd a b : BitVec 5} {x y v w : BitVec 64}

private theorem s_eq (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (i : Nat) (r : Regs) (c : Nat) :
    s3%s3TStep (at_ st satp e ps u i r c) = (match romAt i with
      | none => none
      | some ins => match s3%s3EvalAlu (pcOf i) r ins with
        | some (rd, v) => some (at_ st satp e ps u (i + 1) (rset r rd v) (c + 1))
        | none => match s3%s3ClassifyMOp ins with
          | none => none
          | some op => s3%s3TExecM (at_ st satp e ps u i r c) (pcOf i) op) := rfl

private theorem s_alu {ins : Stage3Instr} (hi : romAt i = some ins) (hv : s3%s3EvalAlu (pcOf i) r ins = some (rd, v))
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi]; dsimp only; rw [hv]; dsimp only; rw [hr]

private theorem s_addi {k : BitVec 12} (hi : romAt i = some (.base (.addi rd a k))) (hx : rget r a = x)
    (hy : k.signExtend 64 = y) (hv : x + y = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_andi {k : BitVec 12} (hi : romAt i = some (.base (.andi rd a k))) (hx : rget r a = x)
    (hy : k.signExtend 64 = y) (hv : x &&& y = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_ori {k : BitVec 12} (hi : romAt i = some (.base (.ori rd a k))) (hx : rget r a = x)
    (hy : k.signExtend 64 = y) (hv : x ||| y = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_slli {k : BitVec 6} (hi : romAt i = some (.base (.slli rd a k))) (hx : rget r a = x)
    (hv : x <<< k.toNat = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hv; rfl) hr
private theorem s_srli {k : BitVec 6} (hi : romAt i = some (.base (.srli rd a k))) (hx : rget r a = x)
    (hv : x >>> k.toNat = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hv; rfl) hr
private theorem s_lui {k : BitVec 20} (hi : romAt i = some (.base (.lui rd k))) (hv : (k ++ 0#12).signExtend 64 = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hv; rfl) hr
private theorem s_auipc {k : BitVec 20} (hi : romAt i = some (.base (.auipc rd k)))
    (hv : pcOf i + (k ++ 0#12).signExtend 64 = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hv; rfl) hr
private theorem s_mul (hi : romAt i = some (.mul rd a b)) (hx : rget r a = x) (hy : rget r b = y) (hv : x * y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_mulhu (hi : romAt i = some (.mulhu rd a b)) (hx : rget r a = x) (hy : rget r b = y)
    (hv : BitVec.ofNat 64 ((x.toNat * y.toNat) >>> 64) = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_add (hi : romAt i = some (.base (.add rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x + y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_sub (hi : romAt i = some (.base (.sub rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x - y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_or (hi : romAt i = some (.base (.or rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x ||| y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr
private theorem s_and (hi : romAt i = some (.base (.and rd a b))) (hx : rget r a = x) (hy : rget r b = y) (hv : x &&& y = v)
    (hr : rset r rd v = r') : s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) :=
  s_alu hi (by subst hx hy hv; rfl) hr

private theorem s_mcause (hi : romAt i = some (.base (.csrrs rd 0#5 CSR_MCAUSE))) (hr : rset r rd CAUSE_ECALL_U = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi, ← hr]; rfl
private theorem s_rmepc (hi : romAt i = some (.base (.csrrs rd 0#5 CSR_MEPC))) (hr : rset r rd e = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi, ← hr]; rfl
private theorem s_rsatp (hi : romAt i = some (.base (.csrrs rd 0#5 CSR_SATP))) (hr : rset r rd satp = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  rw [s_eq, hi, ← hr]; rfl
private theorem s_wmepc (hi : romAt i = some (.base (.csrrw 0#5 a CSR_MEPC))) (hx : rget r a = x) (hv : legalEpc x = v) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp v ps u (i + 1) r (c + 1)) := by
  subst hx hv; rw [s_eq, hi]; rfl
private theorem s_wsatp (hi : romAt i = some (.base (.csrrw 0#5 a CSR_SATP))) (hx : rget r a = x) (hv : legalSatp satp x = v) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st v e ps u (i + 1) r (c + 1)) := by
  subst hx hv; rw [s_eq, hi]; rfl
private theorem s_fence (hi : romAt i = some (.sfenceVma a b)) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r (c + 1)) := by
  rw [s_eq, hi]; rfl

private theorem jump {t : Nat} {tgt : BitVec 64} (ht : tgt = pcOf t) (h : t < 214) :
    s3%s3TJump (at_ st satp e ps u i r c) tgt r' = some (at_ st satp e ps u t r' (c + 1)) := by
  have hn : tgt.toNat = 0x80000000 + 4 * t := by
    rw [ht, pcOf, show MROM_BASE = 0x80000000#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  change (if (0x80000000 ≤ tgt.toNat && tgt.toNat < 0x80001000 && (tgt.toNat - 0x80000000) % 4 == 0) = true then
    some (at_ st satp e ps u ((tgt.toNat - 0x80000000) / 4) r' (c + 1)) else none) = _
  rw [hn, show (0x80000000 + 4 * t - 0x80000000) / 4 = t by omega, ite_eq_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega

private theorem s_jal {t : Nat} {o : BitVec 21} (hi : romAt i = some (.base (.jal rd o))) (ht : pcOf i + o.signExtend 64 = pcOf t)
    (h : t < 214) (hr : rset r rd (pcOf i + 4#64) = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u t r' (c + 1)) := by
  rw [s_eq, hi]
  change s3%s3TJump (at_ st satp e ps u i r c) (pcOf i + o.signExtend 64) (rset r rd (pcOf i + 4#64)) = _
  rw [hr]; exact jump ht h
private theorem s_ret {t : Nat} (hi : romAt i = some (.base (.jalr 0#5 a 0#12)))
    (hg : rget r a = x) (hx : (x + (0#12).signExtend 64) &&& ~~~1#64 = pcOf t) (h : t < 214) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u t r (c + 1)) := by
  subst hg; rw [s_eq, hi]
  exact jump (r' := r) hx h
private theorem s_bne_not {o : BitVec 13} (hi : romAt i = some (.base (.bne a b o))) (hx : rget r a = x) (hy : rget r b = x) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r (c + 1)) := by
  rw [s_eq, hi]
  change (match rget r a != rget r b with | true => _ | false => _) = _
  rw [hx, hy, bne_self_eq_false]; rfl

private theorem s_bltu {o : BitVec 13} (hi : romAt i = some (.base (.bltu a b o))) (hx : rget r a = x) (hy : rget r b = y)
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

private theorem s_ld {k : BitVec 12} {off : Nat} (hi : romAt i = some (.base (.ld rd a k)))
    (hg : rget r a = x) (hx : (x + k.signExtend 64).toNat = 0x80001000 + off) (ho : off + 8 ≤ 4096)
    (hv : s3%readPageU64 (s3%Stage3Pages.p1 ps) off = v) (hr : rset r rd v = r') :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps u (i + 1) r' (c + 1)) := by
  subst hg; rw [s_eq, hi]
  change (if (0x80001000 ≤ (rget r a + k.signExtend 64).toNat && (rget r a + k.signExtend 64).toNat + 8 ≤ 0x80002000) = true then
    some (at_ st satp e ps u (i + 1) (rset r rd (s3%readPageU64 (s3%Stage3Pages.p1 ps)
      ((rget r a + k.signExtend 64).toNat - 0x80001000))) (c + 1)) else none) = _
  rw [hx, Nat.add_sub_cancel_left, hv, hr, ite_eq_left]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem s_sd {k : BitVec 12} {off : Nat} (hi : romAt i = some (.base (.sd a b k)))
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

private theorem s_sb {k : BitVec 12} {z : BitVec 8} (hi : romAt i = some (.base (.sb a b k)))
    (hg : rget r a = x) (hx : x + k.signExtend 64 = UART0_BASE) (hv : (rget r b).extractLsb' 0 8 = z) :
    s3%s3TStep (at_ st satp e ps u i r c) = some (at_ st satp e ps (u ++ [z]) (i + 1) r (c + 1)) := by
  subst hg; rw [s_eq, hi]
  change (match rget r a + k.signExtend 64 == UART0_BASE with
    | true => some (at_ st satp e ps (u ++ [(rget r b).extractLsb' 0 8]) (i + 1) r (c + 1)) | false => _) = _
  rw [hx, beq_self_eq_true, hv]
end

private theorem run1 (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (k1 k2 x0 x1 x2 x3 x4 x5
      x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : BitVec 64)
    (h1 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x20 = k1) (h2 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x28 = k2) :
    s3%s3TRun 29 (at_ st SATP_DOMA e ps u 82 (R x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 0x3#64 x18 x19 x20
      x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) c) =
      some (at_ st SATP_DOMA (legalEpc (e + 0x4#64)) ps u 211 (R x0 0x80000188#64 x2 x3 x4 0x80001170#64 (fold k1 k2 x10)
      ((s2 k1 k2 x10) >>> 61) x8 x9 x10 x11 x12 x13 x14 x15 x16 0x3#64 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 k1 k2 ((lo k1
      x10) >>> 61) 0x1FFFFFFFFFFFFFFF#64) (c + 29)) :=
  run_succ (s_mcause rfl rfl) <|
  run_succ (s_addi (x := 0x8#64) (y := 0xFFFFFFFFFFFFFFF8#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  run_succ (s_rmepc rfl rfl) <|
  run_succ (s_addi (x := e) (y := 0x4#64) (v := (e + 0x4#64)) rfl rfl (by decide) rfl rfl) <|
  run_succ (s_wmepc (x := (e + 0x4#64)) rfl rfl rfl) <|
  run_succ (s_addi (x := 0x3#64) (y := 0xFFFFFFFFFFFFFFFD#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_rsatp rfl rfl) <|
  run_succ (s_andi (x := 0x8000100000080008#64) (y := 0x1#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  run_succ (s_auipc (v := 0x80001170#64) rfl (by decide) rfl) <|
  run_succ (s_ld (x := 0x80001170#64) (off := 32) rfl rfl (by decide) (by decide) h1 rfl) <|
  run_succ (s_ld (x := 0x80001170#64) (off := 40) rfl rfl (by decide) (by decide) h2 rfl) <|
  run_succ (s_bne_not (x := 0x0#64) rfl rfl rfl) <|
  run_succ (s_addi (x := x10) (y := 0x0#64) (v := x10) rfl rfl (by decide) (BitVec.add_zero _) rfl) <|
  run_succ (s_jal (t := 198) rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0xFFFFFFFFFFFFFFFF#64) (v := 0xFFFFFFFFFFFFFFFF#64) rfl rfl (by decide) (by decide)
      rfl) <|
  run_succ (s_srli (x := 0xFFFFFFFFFFFFFFFF#64) (v := 0x1FFFFFFFFFFFFFFF#64) rfl rfl (by decide) rfl) <|
  run_succ (s_mul (x := k1) (y := x10) (v := (lo k1 x10)) rfl rfl rfl rfl rfl) <|
  run_succ (s_mulhu (x := k1) (y := x10) (v := (hi k1 x10)) rfl rfl rfl rfl rfl) <|
  run_succ (s_slli (x := (hi k1 x10)) (v := ((hi k1 x10) <<< 3)) rfl rfl rfl rfl) <|
  run_succ (s_srli (x := (lo k1 x10)) (v := ((lo k1 x10) >>> 61)) rfl rfl rfl rfl) <|
  run_succ (s_or (x := ((hi k1 x10) <<< 3)) (y := ((lo k1 x10) >>> 61)) (v := (((hi k1 x10) <<< 3) ||| ((lo k1 x10) >>> 61)))
      rfl rfl rfl rfl rfl) <|
  run_succ (s_and (x := (lo k1 x10)) (y := 0x1FFFFFFFFFFFFFFF#64) (v := ((lo k1 x10) &&& 0x1FFFFFFFFFFFFFFF#64)) rfl rfl rfl
      rfl rfl) <|
  run_succ (s_add (x := ((lo k1 x10) &&& 0x1FFFFFFFFFFFFFFF#64)) (y := (((hi k1 x10) <<< 3) ||| ((lo k1 x10) >>> 61))) (v :=
      (((lo k1 x10) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 x10) <<< 3) ||| ((lo k1 x10) >>> 61)))) rfl rfl rfl rfl rfl) <|
  run_succ (s_add (x := (((lo k1 x10) &&& 0x1FFFFFFFFFFFFFFF#64) + (((hi k1 x10) <<< 3) ||| ((lo k1 x10) >>> 61)))) (y := k2)
      (v := (s2 k1 k2 x10)) rfl rfl rfl rfl rfl) <|
  run_succ (s_srli (x := (s2 k1 k2 x10)) (v := ((s2 k1 k2 x10) >>> 61)) rfl rfl rfl rfl) <|
  run_succ (s_and (x := (s2 k1 k2 x10)) (y := 0x1FFFFFFFFFFFFFFF#64) (v := ((s2 k1 k2 x10) &&& 0x1FFFFFFFFFFFFFFF#64)) rfl
      rfl rfl rfl rfl) <|
  run_succ (s_add (x := ((s2 k1 k2 x10) &&& 0x1FFFFFFFFFFFFFFF#64)) (y := ((s2 k1 k2 x10) >>> 61)) (v := (fold k1 k2 x10))
      rfl rfl rfl rfl rfl) <| rfl

private theorem run3 (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat) (x0 x2 x3 x4 x6 x7 x8 x9
      x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : BitVec 64) :
    s3%s3TRun 53 (at_ st SATP_DOMA e ps u 213 (R x0 0x80000188#64 x2 x3 x4 0x80001170#64 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) c) =
      some (at_ st SATP_DOMB 0x4000#64 (put (put ps 0x40 x10) 0x48 x6) ((((u ++ [0x49#8]) ++ [0x50#8]) ++ [0x43#8]) ++
      [0x5F#8]) 170 (R x0 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64) (c + 53)) :=
  run_succ (s_ret (x := 0x80000188#64) (t := 98) rfl rfl (by decide) (by decide)) <|
  run_succ (s_sd (x := 0x80001170#64) (off := 0x40) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_sd (x := 0x80001170#64) (off := 0x48) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_lui (v := 0x10000000#64) rfl (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x49#64) (v := 0x49#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_sb (x := 0x10000000#64) (z := 0x49#8) rfl rfl (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x50#64) (v := 0x50#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_sb (x := 0x10000000#64) (z := 0x50#8) rfl rfl (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x43#64) (v := 0x43#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_sb (x := 0x10000000#64) (z := 0x43#8) rfl rfl (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x5F#64) (v := 0x5F#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_sb (x := 0x10000000#64) (z := 0x5F#8) rfl rfl (by decide) rfl) <|
  run_succ (s_lui (v := 0xFFFFFFFF80002000#64) rfl (by decide) rfl) <|
  run_succ (s_slli (x := 0xFFFFFFFF80002000#64) (v := 0x8000200000000000#64) rfl rfl (by decide) rfl) <|
  run_succ (s_lui (v := 0x80000#64) rfl (by decide) rfl) <|
  run_succ (s_or (x := 0x8000200000000000#64) (y := 0x80000#64) (v := 0x8000200000080000#64) rfl rfl rfl (by decide) rfl) <|
  run_succ (s_ori (x := 0x8000200000080000#64) (y := 0xB#64) (v := 0x800020000008000B#64) rfl rfl (by decide) (by decide)
      rfl) <|
  run_succ (s_wsatp (x := 0x800020000008000B#64) (v := SATP_DOMB) rfl rfl (by decide)) <|
  run_succ (s_fence rfl) <|
  run_succ (s_lui (v := 0x4000#64) rfl (by decide) rfl) <|
  run_succ (s_wmepc (x := 0x4000#64) (v := 0x4000#64) rfl rfl (by decide)) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_jal (t := 162) rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <|
  run_succ (s_addi (x := 0x0#64) (y := 0x0#64) (v := 0x0#64) rfl rfl (by decide) (by decide) rfl) <| rfl

private theorem run_add {m n : Nat} {f f' : FS} {r : Option FS} (h : s3%s3TRun m f = some f') (hr : s3%s3TRun n f' = r) :
    s3%s3TRun (m + n) f = r := by
  induction m generalizing f with
  | zero => cases h; rw [Nat.zero_add]; exact hr
  | succ m ih =>
    rw [Nat.succ_add]
    change (match s3%s3TStep f with | some f' => s3%s3TRun m f' | none => none) = _ at h
    cases hs : s3%s3TStep f with
    | none => rw [hs] at h; cases h
    | some g => rw [hs] at h; exact run_succ hs (ih h)

/-- The whole call, from the entry of the kernel to its `mret`. -/
private theorem send_run (st : Stage3State) (e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (c : Nat)
    (h1 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x20 = STAGE3_WC_K1) (h2 : s3%readPageU64 (s3%Stage3Pages.p1 ps) 0x28 = STAGE3_WC_K2)
    (r : BitVec 5 → BitVec 64) (h7 : r 17#5 = SYS_IPC_SEND_MAC) : ∃ n u' c',
    s3%s3TRun n (at_ st SATP_DOMA e ps u 82 (s3%RegFile32.ofFun r) c) =
      some (at_ st SATP_DOMB DOMB_VA_CODE
        (put (put ps 0x40 (r 10#5)) 0x48 (rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5))) u' 170
        (R (r 0#5) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
           0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64) c') := by
  have a := run1 st e ps u c _ _ (r 0#5) (r 1#5) (r 2#5) (r 3#5) (r 4#5) (r 5#5) (r 6#5) (r 7#5) (r 8#5) (r 9#5) (r 10#5)
    (r 11#5) (r 12#5) (r 13#5) (r 14#5) (r 15#5) (r 16#5) (r 18#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 23#5) (r 24#5)
    (r 25#5) (r 26#5) (r 27#5) (r 28#5) (r 29#5) (r 30#5) (r 31#5) h1 h2
  have hR : s3%RegFile32.ofFun r = R (r 0#5) (r 1#5) (r 2#5) (r 3#5) (r 4#5) (r 5#5) (r 6#5) (r 7#5) (r 8#5) (r 9#5)
      (r 10#5) (r 11#5) (r 12#5) (r 13#5) (r 14#5) (r 15#5) (r 16#5) 3#64 (r 18#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5)
      (r 23#5) (r 24#5) (r 25#5) (r 26#5) (r 27#5) (r 28#5) (r 29#5) (r 30#5) (r 31#5) := by
    rw [show 3#64 = r 17#5 from h7.symm]; rfl
  rw [hR]
  have ht : rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5) =
      if BitVec.ult (fold STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5)) p61 then fold STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5)
      else fold STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5) - p61 := rfl
  have b := fun rf c h h' => s_bltu (st := st) (satp := SATP_DOMA) (e := legalEpc (e + 4#64)) (ps := ps) (u := u) (i := 211)
    (r := rf) (c := c) (a := 6#5) (b := 31#5) (x := fold STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5)) (y := p61) rfl h h'
    (by decide) (by decide)
  rw [ht]
  cases hu : BitVec.ult (fold STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5)) p61
  · rw [hu] at b
    exact ⟨_, _, _, run_add a (run_succ (b _ _ rfl rfl)
      (run_succ (s_sub (i := 212) (x := fold STAGE3_WC_K1 STAGE3_WC_K2 (r 10#5)) (y := p61) rfl rfl rfl rfl rfl) (run3 ..)))⟩
  · rw [hu] at b
    exact ⟨_, _, _, run_add a (run_succ (b _ _ rfl rfl) (run3 ..))⟩

/-! ### The memory that the kernel finds -/

private theorem writeU64_miss (m : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 64) (k : BitVec 64)
    (ha : a.toNat + 7 < 2 ^ 64) (h : k.toNat < a.toNat) : writeU64 m a v k = m k := by
  have h0 : (k == a) = false := beq_eq_false_iff_ne.mpr fun e => by subst e; omega
  have hj : ∀ j : Nat, j < 8 → (k == a + BitVec.ofNat 64 j) = false := fun j hj => beq_eq_false_iff_ne.mpr fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  simp only [writeU64, writeByte, h0, hj 1 (by decide), hj 2 (by decide), hj 3 (by decide), hj 4 (by decide), hj 5 (by decide),
    hj 6 (by decide), hj 7 (by decide), Bool.false_eq_true, ↓reduceIte]

private theorem rom_of {st : Stage3State} (h : KernelOk .A st) : stage3RomLoaded st.mem := by
  intro off hOff
  generalize hx : BitVec.ofNat 64 (0x80000000 + off) = a
  have hn : a.toNat = 0x80000000 + off := by rw [← hx, BitVec.toNat_ofNat]; omega
  have hc : (a == STAGE3_VAULT_CANARY_ADDR) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl
    have : (STAGE3_VAULT_CANARY_ADDR).toNat = 0x80001000 := by decide
    omega
  have hlt : a.toNat < 0x80001000 := by omega
  have hb : bootMem a = resetMem a := by
    unfold bootMem
    repeat rw [writeU64_miss _ _ _ _ (by decide) (Nat.lt_of_lt_of_le hlt (by decide))]
    unfold writeByte; rw [hc]; rfl
  rw [h.mem a, hb]
  · rfl
  · show ((0x80000000#64 ≤ a && a < 0x80010000#64 : Bool)) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ofNat]; omega
  · show ((_ ≤ a && a ≤ _ : Bool) || (_ ≤ a && a ≤ _ : Bool)) = false
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · show ((_ ≤ a && a ≤ _ : Bool) || (_ ≤ a && a ≤ _ : Bool)) = false
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega
  · simp only [inMailbox, Bool.and_eq_false_iff, decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat]; omega

/-- The two keys are where the boot has put them. -/
private theorem keys {st : Stage3State} (h : KernelOk .A st) :
    readU64 st.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1 ∧ readU64 st.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2 := by
  have g : ∀ a, (inDram a && !Dom.A.own a && !Dom.B.own a && !inMailbox a) = true → st.mem a = bootMem a := fun a ha => by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact h.mem a ha.1.1.1 ha.1.1.2 ha.1.2 ha.2
  constructor <;>
  · simp only [readU64]
    repeat rw [g _ (by decide)]
    decide

private theorem mretAt : s3%WordTree.get s3%s3RomTree 170 = some encMret := by rfl

private theorem fast_inv (st : Stage3State) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (r : Regs) (c : Nat)
    (hP : stage3PmpActive st) (h0 : s3%Stage3Pages.p0 ps = s3%fastRomPage s3%s3RomTree) :
    s3%S3FastInv (at_ st satp e ps u 170 r c) := by
  refine ⟨h0, Or.inr ?_, ?_⟩
  · exact ⟨rfl, hP.2⟩
  · change (0x0000000A00000000#64).getLsbD 17 = false
    decide

/-- **What `A` passes on to `B`.** After `SYS_IPC_SEND_MAC` program `B` starts at its first instruction with all registers zero.
    The memory differs from the one before the call in the message, the number that `A` had in `a0`, and in its tag. -/
theorem sendResult : SendResult := by
  intro st n hT hH hU
  have hAB : (SATP_DOMA : BitVec 64) ≠ SATP_DOMB := by decide
  have hB : (runStage3 n st).satp = SATP_DOMB := hU.satp
  obtain ⟨hc, h7⟩ : st.mcause = CAUSE_ECALL_U ∧ st.regs 17#5 = SYS_IPC_SEND_MAC := by
    rcases hH.done with h | h | h
    · exact absurd (h.2.2.1.symm.trans hB) hAB
    · exact absurd (h.1.satp.symm.trans hB) hAB
    · exact ⟨h.2.1, h.2.2.1⟩
  have hK := hT.toKernelOk
  have hR := rom_of hK
  have hE : Stage3EcallEntry st := ⟨hT.pc, hT.priv, hK.running, hK.x0, hR, hK.pmp, hT.mstatus, hc⟩
  have hM := s3%mkPageMem_s3PagesOf st.mem hR
  have ⟨k1, k2⟩ := keys hK
  rw [← hM] at k1 k2
  rw [s3%readU64_mkPageMem_aligned _ 1 0x20 _ (by decide) (by decide) (by decide)] at k1
  rw [s3%readU64_mkPageMem_aligned _ 1 0x28 _ (by decide) (by decide) (by decide)] at k2
  obtain ⟨m, u, c, hr⟩ := send_run st st.mepc (s3%s3PagesOf st.mem) st.uartTx st.mcycle k1 k2 st.regs h7
  have hS : s3%s3OfState st = at_ st SATP_DOMA st.mepc (s3%s3PagesOf st.mem) st.uartTx 82 (s3%RegFile32.ofFun st.regs)
      st.mcycle := by
    change s3%S3FastState.mk st.pmpaddr7 st.mtval st.mcause st.mmuWalks st.mcycle st.uartTx st.halted st.pmpcfg0 st.pmpaddr0
      st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.mepc st.mtvec st.satp _ st.mstatus 82 _
      st.aux = _
    rw [hc, hK.running.1, hK.pmp.1, show st.satp = SATP_DOMA from hK.satp, hT.mstatus]; rfl
  rw [← hS, s3%s3TRun_eq] at hr
  have hI : s3%S3FastInv (s3%s3OfState st) := by
    refine ⟨rfl, Or.inr ?_, ?_⟩
    · rw [s3%s3OfState_toStage3State st hE]; exact hK.pmp
    · change st.mstatus.getLsbD 17 = false
      rw [hT.mstatus]; decide
  have ⟨e, hm⟩ := s3%s3FastRun_runStage3 m _ _ hI hr
  rw [s3%s3OfState_toStage3State st hE] at e hm
  have hL := s3%runStage3_succ_last m st
  rw [e, s3%s3Fast_mret_general _ rfl (fast_inv _ _ _ _ _ _ _ hK.pmp rfl) mretAt rfl] at hL
  have hn : n = m + 1 := by
    rcases Nat.lt_trichotomy n (m + 1) with h | h | h
    · exact absurd ((hm n (Nat.le_of_lt_succ h)).symm.trans hU.priv) (by decide)
    · exact h
    · have := hH.mode _ h
      rw [hL] at this
      exact absurd (show PRIV_U = PRIV_M from this) (by decide)
  rw [hn, hL]
  refine ⟨show legalEpc DOMB_VA_CODE = DOMB_VA_CODE by decide, ?_, rfl, rfl, rfl, ?_⟩
  · change (s3%RegFile32.get (R (st.regs 0#5) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64)) = _
    rw [hK.x0]
    exact s3%RegFile32.get_ofFun (fun _ => 0#64) rfl
  · conv => rhs; rw [← hM]
    rw [s3%mkPageMem_writeU64 _ STAGE3_IPC_MSG_ADDR 1 0x40 _ rfl (by decide) (by decide) (by decide),
      s3%mkPageMem_writeU64 _ STAGE3_IPC_TAG_ADDR 1 0x48 _ rfl (by decide) (by decide) (by decide)]
    rfl

end PhysProofOS.Isolation
