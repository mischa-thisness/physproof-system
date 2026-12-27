import PhysProofOS.IsolationLimits
import PhysProofOS.StrictMacStep

/-!
# PhysProofOS.StrictMac — which changed messages the kernel confirms, and a kernel that confirms none

`B` never gets the message of `A`. It calls `SYS_IPC_VERIFY_MAC` with a mask in `a0`, and the kernel answers whether the stored tag
fits the stored message XOR the mask. So a mask that is not 0 asks about a changed message.

**The published kernel**, `bootStage3SuperoptRom`:

* `verify_answer`: the answer for every machine state in which the call begins, for any keys and any contents of the mailbox.
* `confirmed_exactly`: if the mailbox holds a message `m` with its tag, the kernel confirms `m'` if and only if `m'` and `m` leave the
  same remainder modulo `P61 = 2^61 - 1`.
* `remainder_list`: these are the numbers `r`, `r + P61`, ..., `r + 7 * P61`, where `r` is that remainder, and also `r + 8 * P61` if `r`
  is less than 8. So for every message the kernel confirms 7 or 8 changed ones.
* `example_confirmed`: the message 1 with the bits 0 and 61 flipped, which is `2^61`, is confirmed.

**The second kernel**, `bootStage3StrictRom`, does not compute a tag for a message that is `P61` or more:

* `strict_send`: a message less than `P61` is passed on as before.
* `strict_send_refused`: any other message is refused with -1 in `a0`, and `A` goes on.
* `strict_verify`: the answer to `SYS_IPC_VERIFY_MAC` in every state.
* `strict_confirms_only_the_message`: if the mailbox holds a message less than `P61` with its tag, the kernel answers 1 if and only if
  the mask is 0.

  The limit on the message is needed: if the mailbox held `2^61` with its tag, this kernel would confirm 1. `strict_send` never stores
  such a message.

The price: a message has 61 bits instead of 64, without the value `P61` itself. A kernel that decides by a 61-bit tag alone needs such
a limit, because there are more 64-bit messages than tags. A changed message of `P61` or more gives -1 and no text, not 0 and `REJ_`.

`PhysProofOS.StrictMacBoot` has runs of the second kernel from reset.

What is not proved here: the theorems of `PhysProofOS.Isolation` are about the published kernel only. So nothing here says that,
for any two programs, the boot of the second kernel sets up the keys and the protection that the statements assume, or that the mailbox
stays as it is between the call of `A` and that of `B`. The statements are about its two calls in the
model `stepStage3`, one call at a time, and don't cover timing. Nothing has been proved about the second kernel on the circuit.
-/

namespace PhysProofOS.Isolation

open PhysProofISA.Rv64
open PhysProofISA.Sv39Mmu
open PhysProofISA.Stage3Isa
open PhysProofOS.Stage3Sv39Ipc
open Steps

/-! ### What the statements say -/

/-- The kernel handles the call that begins in `st` and returns to the program that made it, with `a0` as the answer and `text` on the
    UART. It takes at most 70 instructions, all in machine mode. The program goes on after its `ecall`, in the same address space, with
    the same memory. Its registers are the same, except for `a0` and the kernel's scratch registers, which are 0. -/
def Returns (st : Stage3State) (a0 : BitVec 64) (text : List (BitVec 8)) : Prop :=
  ∃ n, n ≤ 70 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧
    let st' := runStage3 n st
    st'.privMode = PRIV_U ∧ st'.halted = false ∧ st'.pc = legalEpc (st.mepc + 4#64) ∧ st'.satp = st.satp ∧ st'.mem = st.mem ∧ stage3PmpActive st' ∧
    st'.uartTx = st.uartTx ++ text ∧
    ∀ r, readReg3 st' r = if r == 10#5 then a0 else if stage3KernelScratch r then 0#64 else st.regs r

/-- `MAC_` -/
def textMac : List (BitVec 8) := [0x4D#8, 0x41#8, 0x43#8, 0x5F#8]
/-- `REJ_` -/
def textRej : List (BitVec 8) := [0x52#8, 0x45#8, 0x4A#8, 0x5F#8]

/-- The tag of the message `m`, with the keys and the arithmetic of the kernel. -/
def tagOf (m : BitVec 64) : BitVec 64 := rv64mMersenne61Mac STAGE3_WC_K1 STAGE3_WC_K2 m

/-- The kernel's protected page holds its two keys, and the mailbox holds the message `m` with its tag. -/
structure Holds (st : Stage3State) (m : BitVec 64) : Prop where
  k1  : readU64 st.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1
  k2  : readU64 st.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2
  msg : readU64 st.mem STAGE3_IPC_MSG_ADDR = m
  tag : readU64 st.mem STAGE3_IPC_TAG_ADDR = tagOf m

/-- The machine has just taken an `ecall` into `bootStage3StrictRom`: `Stage3EcallEntry` with the second kernel in the first page. -/
structure StrictEntry (st : Stage3State) : Prop where
  pc      : st.pc = 0x80000148#64
  priv    : st.privMode = PRIV_M
  running : st.halted = false ∧ st.trapped = false
  x0      : st.regs 0#5 = 0#64
  rom     : ∀ off : Nat, off < 4096 → st.mem (BitVec.ofNat 64 (0x80000000 + off)) =
              initStage3Mem bootStage3StrictRom [] [] (BitVec.ofNat 64 (0x80000000 + off))
  pmp     : stage3PmpActive st
  mstatus : st.mstatus = 0x0000000A00000000#64
  mcause  : st.mcause = CAUSE_ECALL_U

/-! ### Both kernels at the entry and at the return -/

private def entryAt (st : Stage3State) (satp : BitVec 64) : FS :=
  at_ st satp st.mepc (s3%s3PagesOf st.mem) st.uartTx 82 (s3%RegFile32.ofFun st.regs) st.mcycle

private theorem entry_eq {st : Stage3State} (h : Stage3EcallEntry st) :
    s3%S3FastState.toStage3State (entryAt st st.satp) = st ∧ s3%S3FastInv (entryAt st st.satp) := by
  have hS : s3%s3OfState st = entryAt st st.satp := by
    change s3%S3FastState.mk st.pmpaddr7 st.mtval st.mcause st.mmuWalks st.mcycle st.uartTx st.halted st.pmpcfg0 st.pmpaddr0
      st.pmpaddr1 st.pmpaddr2 st.pmpaddr3 st.pmpaddr4 st.pmpaddr5 st.pmpaddr6 st.mepc st.mtvec st.satp _ st.mstatus 82 _
      st.aux = _
    rw [h.mcause, h.running.1, h.pmp.1, h.mstatus]; rfl
  have e := s3%s3OfState_toStage3State st h
  rw [← hS]
  refine ⟨e, rfl, Or.inr ?_, ?_⟩
  · rw [e]; exact h.pmp
  · change st.mstatus.getLsbD 17 = false; rw [h.mstatus]; decide

private theorem read_page {st : Stage3State} (h : Stage3EcallEntry st) {a : BitVec 64} (off : Nat) (h1 : off + 8 ≤ 4096)
    (h2 : a.toNat = 0x80000000 + 4096 * 1 + off) : s3%readPageU64 (s3%Stage3Pages.p1 (s3%s3PagesOf st.mem)) off = readU64 st.mem a := by
  conv => rhs; rw [← s3%mkPageMem_s3PagesOf st.mem h.rom]
  exact (s3%readU64_mkPageMem_aligned _ 1 off a (by decide) h1 h2).symm

private theorem mretAt : s3%WordTree.get s3%s3RomTree 170 = some encMret := by rfl

/-- The registers that a call gives back. -/
private theorem regs_back {st : Stage3State} (h0 : st.regs 0#5 = 0#64) (a0 : BitVec 64) (r : BitVec 5) :
    rget (R (st.regs 0#5) 0#64 (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) 0#64 0#64 0#64 (st.regs 8#5) (st.regs 9#5) a0 (st.regs 11#5)
      (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5) (st.regs 16#5) (st.regs 17#5) (st.regs 18#5) (st.regs 19#5)
      (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5) (st.regs 25#5) (st.regs 26#5) (st.regs 27#5) 0#64 0#64
      0#64 0#64) r = if r == 10#5 then a0 else if stage3KernelScratch r then 0#64 else st.regs r :=
  congrFun (s3%RegFile32.get_ofFun (fun r => if r == 10#5 then a0 else if stage3KernelScratch r then 0#64 else st.regs r) h0) r

/-- The state after the `mret` of a call that returns to its caller. -/
private def Back (st : Stage3State) (a0 : BitVec 64) (u : List (BitVec 8)) (c : Nat) : FS :=
  at_ st st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf st.mem) u 170
    (R (st.regs 0#5) 0#64 (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) 0#64 0#64 0#64 (st.regs 8#5) (st.regs 9#5) a0 (st.regs 11#5)
      (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5) (st.regs 16#5) (st.regs 17#5) (st.regs 18#5) (st.regs 19#5)
      (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5) (st.regs 25#5) (st.regs 26#5) (st.regs 27#5) 0#64 0#64
      0#64 0#64) c

private theorem inv_170 {st : Stage3State} (hp : stage3PmpActive st) (satp e : BitVec 64) (ps : Pages) (u : List (BitVec 8)) (r : Regs)
    (c : Nat) (h0 : s3%Stage3Pages.p0 ps = s3%fastRomPage s3%s3RomTree) : s3%S3FastInv (at_ st satp e ps u 170 r c) :=
  ⟨h0, Or.inr ⟨rfl, hp.2⟩, by change (0x0000000A00000000#64).getLsbD 17 = false; decide⟩

private theorem returns_old {st : Stage3State} (h : Stage3EcallEntry st) {a0 : BitVec 64} {text : List (BitVec 8)} {n c : Nat}
    (hn : n ≤ 69) (hr : s3%s3TRun n (entryAt st st.satp) = some (Back st a0 (st.uartTx ++ text) c)) : Returns st a0 text := by
  obtain ⟨e, hi⟩ := entry_eq h
  rw [s3%s3TRun_eq] at hr
  have ⟨x, y⟩ := s3%s3FastRun_runStage3 n _ _ hi hr
  rw [e] at x y
  have z := s3%runStage3_succ_last n st
  rw [x, s3%s3Fast_mret_general (Back st a0 (st.uartTx ++ text) c) rfl (inv_170 h.pmp _ _ _ _ _ _ rfl) mretAt rfl] at z
  refine ⟨n + 1, by omega, fun k hk => y k (by omega), ?_⟩
  rw [z]
  exact ⟨rfl, rfl, s3%legalEpc_idem _, rfl, s3%mkPageMem_s3PagesOf st.mem h.rom, ⟨rfl, h.pmp.2⟩, rfl,
    fun r => (s3%readReg3_toStage3State (Back st a0 (st.uartTx ++ text) c) r).trans (regs_back h.x0 a0 r)⟩

/-- The same machine with the published kernel in the first page. -/
private def published (st : Stage3State) : Stage3State := { st with mem := fun a => if inKernelCode a then resetMem a else st.mem a }

private theorem code_of {off : Nat} (h : off < 4096) : inKernelCode (BitVec.ofNat 64 (0x80000000 + off)) = true := by
  simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat]; omega

private theorem swap_published {st : Stage3State} (h : StrictEntry st) : swap (published st) = st := by
  have : swapRom (published st).mem = st.mem := by
    funext a
    unfold swapRom published; dsimp only
    cases ha : inKernelCode a
    · rfl
    · have hb := ha
      simp only [inKernelCode, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat] at hb
      have e : a = BitVec.ofNat 64 (0x80000000 + (a.toNat - 0x80000000)) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
      have := h.rom (a.toNat - 0x80000000) (by omega)
      rw [← e] at this; exact this.symm
  unfold swap; rw [this]; rfl

private theorem published_entry {st : Stage3State} (h : StrictEntry st) : Stage3EcallEntry (published st) :=
  ⟨h.pc, h.priv, h.running, h.x0, fun off ho => by
    show (if inKernelCode _ then resetMem _ else _) = _
    rw [code_of ho]; rfl, h.pmp, h.mstatus, h.mcause⟩

private theorem published_read {st : Stage3State} (h : StrictEntry st) {a : BitVec 64} (h1 : 0x80001000 ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ 0x80010000) : readU64 (published st).mem a = readU64 st.mem a := by
  conv => rhs; rw [← swap_published h]
  exact (swap_read64 _ h1 h2).symm

/-- The last instruction of a call of the second kernel. -/
private theorem strict_mret {f : FS} (hi : s3%S3FastInv f) (hh : s3%S3FastState.halted f = false) (hp : s3%S3FastState.pcIdx f = 170)
    (hm : s3%S3FastState.mstatus f = 0x0000000A00000000#64) : stepStage3 (swap (s3%S3FastState.toStage3State f)) =
      swap { s3%S3FastState.toStage3State f with pc := legalEpc (s3%S3FastState.mepc f), privMode := PRIV_U,
                                                 mstatus := 0x0000000A00000080#64, mcycle := s3%S3FastState.mcycle f + 1 } := by
  rw [mret_swap hi hh hp, s3%s3Fast_mret_general f hh hi (by rw [hp]; exact mretAt) hm]

private theorem returns_strict {st : Stage3State} (h : StrictEntry st) {a0 : BitVec 64} {text : List (BitVec 8)} {n c : Nat}
    (hn : n ≤ 69) (hr : Go n (entryAt (published st) st.satp) (Back (published st) a0 (st.uartTx ++ text) c)) : Returns st a0 text := by
  have hE := published_entry h
  obtain ⟨e, hi⟩ := entry_eq hE
  have e : s3%S3FastState.toStage3State (entryAt (published st) st.satp) = published st := e
  obtain ⟨x, i2, y⟩ := hr hi
  rw [e, swap_published h] at x y
  have z := s3%runStage3_succ_last n st
  rw [x, strict_mret i2 rfl rfl rfl] at z
  refine ⟨n + 1, by omega, fun k hk => y k (by omega), ?_⟩
  rw [z]
  refine ⟨rfl, rfl, s3%legalEpc_idem _, rfl, ?_, ⟨rfl, h.pmp.2⟩, rfl,
    fun r => (s3%readReg3_toStage3State (Back (published st) a0 (st.uartTx ++ text) c) r).trans (regs_back (st := published st) h.x0 a0 r)⟩
  change swapRom (s3%mkPageMem (s3%s3PagesOf (published st).mem)) = _
  rw [s3%mkPageMem_s3PagesOf _ hE.rom]
  exact congrArg Stage3State.mem (swap_published h)

/-! ### The verify call -/

private theorem regs_in (r : BitVec 5 → BitVec 64) (v : BitVec 64) (h : r 17#5 = v) : s3%RegFile32.ofFun r =
    R (r 0#5) (r 1#5) (r 2#5) (r 3#5) (r 4#5) (r 5#5) (r 6#5) (r 7#5) (r 8#5) (r 9#5) (r 10#5) (r 11#5) (r 12#5) (r 13#5) (r 14#5)
      (r 15#5) (r 16#5) v (r 18#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 23#5) (r 24#5) (r 25#5) (r 26#5) (r 27#5) (r 28#5) (r 29#5)
      (r 30#5) (r 31#5) := by rw [← h]; rfl

/-- The registers of the verify call at the jump to the tag, and after it. -/
private def vregs (r : BitVec 5 → BitVec 64) (x1 t x6 x7 k1 k2 x30 x31 : BitVec 64) : Regs :=
  R (r 0#5) x1 (r 2#5) (r 3#5) (r 4#5) t x6 x7 (r 8#5) (r 9#5) (r 10#5) (r 11#5) (r 12#5) (r 13#5) (r 14#5) (r 15#5) (r 16#5) 4#64
    (r 18#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 23#5) (r 24#5) (r 25#5) (r 26#5) (r 27#5) k1 k2 x30 x31

section
variable {st : Stage3State}

private theorem verify1 (h : Stage3EcallEntry st) (hB : st.satp = SATP_DOMB) (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    Chain 17 (entryAt st st.satp) (at_ st st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf st.mem) st.uartTx 145
      (vregs st.regs (st.regs 1#5) (readU64 st.mem STAGE3_IPC_TAG_ADDR) 1#64 1#64 (readU64 st.mem STAGE3_VAULT_K1_ADDR)
        (readU64 st.mem STAGE3_VAULT_K2_ADDR) (readU64 st.mem STAGE3_IPC_MSG_ADDR ^^^ st.regs 10#5) (st.regs 31#5)) (st.mcycle + 17)) := by
  unfold entryAt vregs
  rw [hB, regs_in st.regs 4#64 h7]
  exact verify_head (h1 := read_page h 0x20 (by decide) (by decide)) (h2 := read_page h 0x28 (by decide) (by decide))
    (h3 := read_page h 0x40 (by decide) (by decide)) (h4 := read_page h 0x48 (by decide) (by decide)) ..

/-- From the tag to the end. -/
private theorem verify2 (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) (t k1 k2 m x31 : BitVec 64) (c : Nat) :
    ∃ n c', n ≤ 37 ∧ Chain n (at_ st st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf st.mem) st.uartTx 198
        (vregs st.regs (pcOf 146) t 1#64 1#64 k1 k2 m x31) c)
      (Back st (if rv64mMersenne61Mac k1 k2 m = t then 1#64 else 0#64)
        (st.uartTx ++ if rv64mMersenne61Mac k1 k2 m = t then textMac else textRej) c') := by
  obtain ⟨n, c', y7, y30, hn, hm⟩ := mac st st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf st.mem) st.uartTx c 146 (by decide)
    (st.regs 0#5) (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) t 1#64 1#64 (st.regs 8#5) (st.regs 9#5) (st.regs 10#5) (st.regs 11#5)
    (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5) (st.regs 16#5) 4#64 (st.regs 18#5) (st.regs 19#5) (st.regs 20#5)
    (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5) (st.regs 25#5) (st.regs 26#5) (st.regs 27#5) x31 k1 k2 m
  unfold Back
  rw [show st.regs 17#5 = 4#64 from h7]
  by_cases e : rv64mMersenne61Mac k1 k2 m = t
  · refine ⟨n + 21, c' + 21, by omega, ?_⟩
    rw [e] at hm
    rw [ite_eq_left e, ite_eq_left e, show st.uartTx ++ textMac = (((st.uartTx ++ [0x4D#8]) ++ [0x41#8]) ++ [0x43#8]) ++ [0x5F#8] by
      simp [textMac]]
    exact hm.append (verify_yes ..)
  · refine ⟨n + 20, c' + 20, by omega, ?_⟩
    rw [ite_eq_right e, ite_eq_right e, show st.uartTx ++ textRej = (((st.uartTx ++ [0x52#8]) ++ [0x45#8]) ++ [0x4A#8]) ++ [0x5F#8] by
      simp [textRej]]
    exact hm.append (verify_no (h := e) ..)

/-- **What the published kernel answers**, for every machine state in which `B` calls `SYS_IPC_VERIFY_MAC`, any keys and any contents
    of the mailbox: 1 if the stored message XOR `a0` has the stored tag, and otherwise 0. -/
theorem verify_answer (h : Stage3EcallEntry st) (hB : st.satp = SATP_DOMB) (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    let ok := rv64mMersenne61Mac (readU64 st.mem STAGE3_VAULT_K1_ADDR) (readU64 st.mem STAGE3_VAULT_K2_ADDR)
      (readU64 st.mem STAGE3_IPC_MSG_ADDR ^^^ st.regs 10#5) = readU64 st.mem STAGE3_IPC_TAG_ADDR
    Returns st (if ok then 1#64 else 0#64) (if ok then textMac else textRej) := by
  obtain ⟨n, c, hn, hc⟩ := verify2 h7 (readU64 st.mem STAGE3_IPC_TAG_ADDR) (readU64 st.mem STAGE3_VAULT_K1_ADDR)
    (readU64 st.mem STAGE3_VAULT_K2_ADDR) (readU64 st.mem STAGE3_IPC_MSG_ADDR ^^^ st.regs 10#5) (st.regs 31#5) (st.mcycle + 17 + 1)
  exact returns_old h (n := 17 + (n + 1)) (by omega) (run_add (verify1 h hB h7).run
    (run_succ (s_jal (t := 198) rfl (by decide) (by decide) rfl) hc.run))

/-- **What the second kernel answers**, for every such state: -1 if the stored message XOR `a0` is `P61` or more, and otherwise the
    same as the published one. -/
theorem strict_verify (h : StrictEntry st) (hB : st.satp = SATP_DOMB) (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) :
    let m' := readU64 st.mem STAGE3_IPC_MSG_ADDR ^^^ st.regs 10#5
    let ok := rv64mMersenne61Mac (readU64 st.mem STAGE3_VAULT_K1_ADDR) (readU64 st.mem STAGE3_VAULT_K2_ADDR) m' =
      readU64 st.mem STAGE3_IPC_TAG_ADDR
    Returns st (if BitVec.ult m' P61 then (if ok then 1#64 else 0#64) else -1#64)
      (if BitVec.ult m' P61 then (if ok then textMac else textRej) else []) := by
  have hE := published_entry h
  have v := (verify1 hE hB h7).go
  rw [published_read h (by decide) (by decide), published_read h (by decide) (by decide), published_read h (by decide) (by decide),
    published_read h (by decide) (by decide)] at v
  dsimp only
  generalize readU64 st.mem STAGE3_VAULT_K1_ADDR = k1 at *
  generalize readU64 st.mem STAGE3_VAULT_K2_ADDR = k2 at *
  generalize readU64 st.mem STAGE3_IPC_TAG_ADDR = t at *
  have hw : (published st).regs = st.regs := rfl
  rw [hw] at v
  generalize readU64 st.mem STAGE3_IPC_MSG_ADDR ^^^ st.regs 10#5 = m at *
  obtain ⟨n1, c1, hn1, g⟩ := check (i := 145) rfl (published st) st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf (published st).mem)
    st.uartTx (st.mcycle + 17) (st.regs 0#5) (st.regs 1#5) (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) t 1#64 1#64 (st.regs 8#5)
    (st.regs 9#5) (st.regs 10#5) (st.regs 11#5) (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5) (st.regs 16#5) 4#64
    (st.regs 18#5) (st.regs 19#5) (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5) (st.regs 25#5)
    (st.regs 26#5) (st.regs 27#5) k1 k2 m (st.regs 31#5)
  cases hu : BitVec.ult m P61 with
  | true =>
    rw [hu] at g
    obtain ⟨n, c, hn, hc⟩ := verify2 (st := published st) h7 t k1 k2 m P61 c1
    exact returns_strict h (n := 17 + (n1 + n)) (by omega) (v.append (g.append hc.go))
  | false =>
    rw [hu] at g
    refine returns_strict h (n := 17 + (n1 + 10)) (c := c1 + 10) (by omega) (v.append (g.append ?_))
    unfold Back
    rw [show (published st).regs 17#5 = 4#64 from h7]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact (refuse ..).go
end

/-! ### The send call of the second kernel -/

private theorem send1 {st : Stage3State} (h : Stage3EcallEntry st) (hA : st.satp = SATP_DOMA) (h7 : st.regs 17#5 = SYS_IPC_SEND_MAC) :
    Chain 15 (entryAt st st.satp) (at_ st st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf st.mem) st.uartTx 97
      (R (st.regs 0#5) (st.regs 1#5) (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) 0x80001170#64 0#64 0#64 (st.regs 8#5) (st.regs 9#5)
        (st.regs 10#5) (st.regs 11#5) (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5) (st.regs 16#5) 3#64 (st.regs 18#5)
        (st.regs 19#5) (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5) (st.regs 25#5) (st.regs 26#5)
        (st.regs 27#5) (readU64 st.mem STAGE3_VAULT_K1_ADDR) (readU64 st.mem STAGE3_VAULT_K2_ADDR) (st.regs 10#5) (st.regs 31#5))
      (st.mcycle + 15)) := by
  unfold entryAt
  rw [hA, regs_in st.regs 3#64 h7]
  exact send_head (h1 := read_page h 0x20 (by decide) (by decide)) (h2 := read_page h 0x28 (by decide) (by decide)) ..

section
variable {st : Stage3State}

/-- **The second kernel refuses a message of `P61` or more**: `A` goes on with -1 in `a0`, and nothing has been stored or sent. -/
theorem strict_send_refused (h : StrictEntry st) (hA : st.satp = SATP_DOMA) (h7 : st.regs 17#5 = SYS_IPC_SEND_MAC)
    (hm : BitVec.ult (st.regs 10#5) P61 = false) : Returns st (-1#64) [] := by
  have v := (send1 (published_entry h) hA h7).go
  obtain ⟨n1, c1, hn1, g⟩ := check (i := 97) rfl (published st) st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf (published st).mem)
    st.uartTx (st.mcycle + 15) (st.regs 0#5) (st.regs 1#5) (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) 0x80001170#64 0#64 0#64
    (st.regs 8#5) (st.regs 9#5) (st.regs 10#5) (st.regs 11#5) (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5)
    (st.regs 16#5) 3#64 (st.regs 18#5) (st.regs 19#5) (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5)
    (st.regs 25#5) (st.regs 26#5) (st.regs 27#5) (readU64 (published st).mem STAGE3_VAULT_K1_ADDR)
    (readU64 (published st).mem STAGE3_VAULT_K2_ADDR) (st.regs 10#5) (st.regs 31#5)
  rw [hm] at g
  refine returns_strict h (n := 15 + (n1 + 10)) (c := c1 + 10) (by omega) (v.append (g.append ?_))
  unfold Back
  rw [show (published st).regs 17#5 = 3#64 from h7, List.append_nil]
  exact (refuse ..).go

private theorem zero_regs {x0 : BitVec 64} (h : x0 = 0#64) (r : BitVec 5) : rget (R x0
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64) r = 0#64 := by
  subst h; exact congrFun (s3%RegFile32.get_ofFun (fun _ => 0#64) rfl) r

/-- The machine at the `mret` of the send call. -/
private def Sent (st : Stage3State) (c : Nat) : FS := at_ st SATP_DOMB 0x4000#64
  (put (put (s3%s3PagesOf st.mem) 0x40 (st.regs 10#5)) 0x48 (tagOf (st.regs 10#5)))
  ((((st.uartTx ++ [0x49#8]) ++ [0x50#8]) ++ [0x43#8]) ++ [0x5F#8]) 170 (R (st.regs 0#5)
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64) c

private theorem regs_after (f : FS) (p : BitVec 64) (v : BitVec 2) (w : BitVec 64) (c : Nat) (r : BitVec 5) :
    readReg3 (swap { s3%S3FastState.toStage3State f with pc := p, privMode := v, mstatus := w, mcycle := c }) r =
      readReg3 (s3%S3FastState.toStage3State f) r := rfl

private theorem sent_regs {st : Stage3State} (h : st.regs 0#5 = 0#64) (c : Nat) (r : BitVec 5) :
    readReg3 (s3%S3FastState.toStage3State (Sent st c)) r = 0#64 := by
  rw [s3%readReg3_toStage3State]; exact zero_regs h r

/-- **The second kernel passes on a message less than `P61`** as the published one does: after at most 100 instructions in machine mode
    `B` starts at its first instruction with all registers 0, the mailbox holds the message and its tag, and the rest of the memory is
    as before. -/
theorem strict_send (h : StrictEntry st) (hA : st.satp = SATP_DOMA) (h7 : st.regs 17#5 = SYS_IPC_SEND_MAC)
    (hm : BitVec.ult (st.regs 10#5) P61 = true) (k1 : readU64 st.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (k2 : readU64 st.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2) :
    ∃ n, n ≤ 100 ∧ (∀ k, k < n → (runStage3 k st).privMode = PRIV_M) ∧
      let st' := runStage3 n st
      st'.privMode = PRIV_U ∧ st'.halted = false ∧ st'.pc = DOMB_VA_CODE ∧ st'.satp = SATP_DOMB ∧ (∀ r, readReg3 st' r = 0#64) ∧ stage3PmpActive st' ∧
      st'.uartTx = st.uartTx ++ [0x49#8, 0x50#8, 0x43#8, 0x5F#8] ∧
      st'.mem = writeU64 (writeU64 st.mem STAGE3_IPC_MSG_ADDR (st.regs 10#5)) STAGE3_IPC_TAG_ADDR (tagOf (st.regs 10#5)) := by
  have hE := published_entry h
  have v := (send1 hE hA h7).go
  rw [published_read h (by decide) (by decide), published_read h (by decide) (by decide), k1, k2] at v
  obtain ⟨n1, c1, hn1, g⟩ := check (i := 97) rfl (published st) st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf (published st).mem)
    st.uartTx (st.mcycle + 15) (st.regs 0#5) (st.regs 1#5) (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) 0x80001170#64 0#64 0#64
    (st.regs 8#5) (st.regs 9#5) (st.regs 10#5) (st.regs 11#5) (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5)
    (st.regs 16#5) 3#64 (st.regs 18#5) (st.regs 19#5) (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5)
    (st.regs 25#5) (st.regs 26#5) (st.regs 27#5) STAGE3_WC_K1 STAGE3_WC_K2 (st.regs 10#5) (st.regs 31#5)
  rw [hm] at g
  obtain ⟨n2, c2, y7, y30, hn2, hc⟩ := mac (published st) st.satp (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf (published st).mem) st.uartTx
    c1 98 (by decide) (st.regs 0#5) (st.regs 2#5) (st.regs 3#5) (st.regs 4#5) 0x80001170#64 0#64 0#64
    (st.regs 8#5) (st.regs 9#5) (st.regs 10#5) (st.regs 11#5) (st.regs 12#5) (st.regs 13#5) (st.regs 14#5) (st.regs 15#5)
    (st.regs 16#5) 3#64 (st.regs 18#5) (st.regs 19#5) (st.regs 20#5) (st.regs 21#5) (st.regs 22#5) (st.regs 23#5) (st.regs 24#5)
    (st.regs 25#5) (st.regs 26#5) (st.regs 27#5) P61 STAGE3_WC_K1 STAGE3_WC_K2 (st.regs 10#5)
  rw [show (published st).satp = SATP_DOMA from hA] at v
  rw [hA] at g hc
  have all := v.append (g.append (hc.go.append (send_tail (published st) (legalEpc (st.mepc + 4#64)) (s3%s3PagesOf (published st).mem)
    st.uartTx c2 ..).go))
  obtain ⟨e, hi⟩ := entry_eq hE
  rw [show (published st).satp = SATP_DOMA from hA] at e hi
  have all : Go (15 + (n1 + (n2 + 52))) (entryAt (published st) SATP_DOMA) (Sent (published st) (c2 + 52)) := all
  obtain ⟨x, i2, y⟩ := all hi
  rw [e, swap_published h] at x y
  have z := s3%runStage3_succ_last (15 + (n1 + (n2 + 52))) st
  rw [x, strict_mret i2 rfl rfl rfl] at z
  refine ⟨15 + (n1 + (n2 + 52)) + 1, by omega, fun k hk => y k (by omega), ?_⟩
  rw [z]
  refine ⟨rfl, rfl, show legalEpc 0x4000#64 = DOMB_VA_CODE by decide, rfl, fun r => ?_, ⟨rfl, h.pmp.2⟩, ?_, ?_⟩
  · exact (regs_after _ _ _ _ _ r).trans (sent_regs (st := published st) h.x0 (c2 + 52) r)
  · change (((st.uartTx ++ [0x49#8]) ++ [0x50#8]) ++ [0x43#8]) ++ [0x5F#8] = _
    simp
  · change swapRom (s3%mkPageMem (put (put (s3%s3PagesOf (published st).mem) 0x40 (st.regs 10#5)) 0x48 (tagOf (st.regs 10#5)))) = _
    have w1 := s3%mkPageMem_writeU64 (s3%s3PagesOf (published st).mem) STAGE3_IPC_MSG_ADDR 1 0x40 (st.regs 10#5) rfl (by decide)
      (by decide) (by decide)
    have w2 := s3%mkPageMem_writeU64 (put (s3%s3PagesOf (published st).mem) 0x40 (st.regs 10#5)) STAGE3_IPC_TAG_ADDR 1 0x48
      (tagOf (st.regs 10#5)) rfl (by decide) (by decide) (by decide)
    refine (congrArg swapRom (w2.symm.trans (congrArg (fun m => writeU64 m STAGE3_IPC_TAG_ADDR (tagOf (st.regs 10#5))) w1.symm))).trans ?_
    rw [← swap_write64 _ (by decide) (by decide), ← swap_write64 _ (by decide) (by decide), s3%mkPageMem_s3PagesOf _ hE.rom,
      show swapRom (published st).mem = st.mem from congrArg Stage3State.mem (swap_published h)]
end

/-- After such a call the mailbox holds the message with its tag, as `strict_confirms_only_the_message` asks for. -/
theorem holds_after_send {st st' : Stage3State} {m : BitVec 64} (k1 : readU64 st.mem STAGE3_VAULT_K1_ADDR = STAGE3_WC_K1)
    (k2 : readU64 st.mem STAGE3_VAULT_K2_ADDR = STAGE3_WC_K2)
    (h : st'.mem = writeU64 (writeU64 st.mem STAGE3_IPC_MSG_ADDR m) STAGE3_IPC_TAG_ADDR (tagOf m)) : Holds st' m where
  k1 := by rw [h, readU64_off (by decide) (by decide) (by decide), readU64_off (by decide) (by decide) (by decide), k1]
  k2 := by rw [h, readU64_off (by decide) (by decide) (by decide), readU64_off (by decide) (by decide) (by decide), k2]
  msg := by rw [h, readU64_off (by decide) (by decide) (by decide), readU64_on]
  tag := by rw [h, readU64_on]

/-! ### Which changed messages are confirmed -/

private theorem xor_eq_iff (m x : BitVec 64) : m ^^^ x = m ↔ x = 0#64 := by
  constructor
  · intro h
    have := congrArg (m ^^^ ·) h
    simpa [← BitVec.xor_assoc] using this
  · rintro rfl; simp

/-- **Exactly these changed messages pass.** The mailbox holds the message `m` with its tag, and `B` asks about `m ^^^ a0`. The published
    kernel confirms it if and only if it leaves the same remainder as `m` modulo `2^61 - 1`. Every number is `m ^^^ a0` for some `a0`,
    so `B` can ask about any changed message. -/
theorem confirmed_exactly {st : Stage3State} {m : BitVec 64} (h : Stage3EcallEntry st) (hB : st.satp = SATP_DOMB)
    (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) (hh : Holds st m) :
    let same := (m ^^^ st.regs 10#5).toNat % (2 ^ 61 - 1) = m.toNat % (2 ^ 61 - 1)
    Returns st (if same then 1#64 else 0#64) (if same then textMac else textRej) := by
  have := verify_answer h hB h7
  dsimp only at this ⊢
  rw [hh.k1, hh.k2, hh.msg, hh.tag] at this
  simpa only [tagOf, mac_same_iff] using this

/-- The numbers with the same remainder as `m`: `r + k * (2^61 - 1)` for `k` from 0 to 7, where `r` is the remainder, and also for `k = 8`
    if `r` is less than 8. One of them is `m` itself, so 7 or 8 others have the tag of `m`. -/
theorem remainder_list (m m' : BitVec 64) : m'.toNat % (2 ^ 61 - 1) = m.toNat % (2 ^ 61 - 1) ↔
    ∃ k, (k < 8 ∨ k = 8 ∧ m.toNat % (2 ^ 61 - 1) < 8) ∧ m'.toNat = m.toNat % (2 ^ 61 - 1) + k * (2 ^ 61 - 1) := by
  have := m'.isLt
  constructor
  · intro h
    exact ⟨m'.toNat / (2 ^ 61 - 1), by omega, by omega⟩
  · rintro ⟨k, hk, h⟩
    omega

/-- **An example.** The message is 1, and `B` asks about `2^61`: the bits 0 and 61 are flipped. The published kernel answers 1 and
    sends `MAC_`. `tampered_message_accepted` is a whole run from reset in which this happens. -/
theorem example_confirmed {st : Stage3State} (h : Stage3EcallEntry st) (hB : st.satp = SATP_DOMB)
    (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) (hh : Holds st 1#64) (h10 : st.regs 10#5 = 0x2000000000000001#64) :
    Returns st 1#64 textMac := by
  have := confirmed_exactly h hB h7 hh
  dsimp only at this
  have e : (1#64 ^^^ st.regs 10#5).toNat % (2 ^ 61 - 1) = (1#64).toNat % (2 ^ 61 - 1) := by rw [h10]; decide
  rwa [ite_eq_left e, ite_eq_left e] at this

/-- Two different messages less than `P61` have different tags. -/
theorem other_tag {m x : BitVec 64} (hm : BitVec.ult m P61 = true) (hx : BitVec.ult (m ^^^ x) P61 = true) (h0 : ¬ x = 0#64) :
    ¬ tagOf (m ^^^ x) = tagOf m := by
  intro e
  have e := (mac_same_iff _ _).mp e
  have hp : P61.toNat = 2 ^ 61 - 1 := rfl
  simp only [BitVec.ult, decide_eq_true_eq, hp] at hx hm
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm] at e
  exact h0 ((xor_eq_iff _ _).mp (BitVec.eq_of_toNat_eq e))

/-- **The second kernel confirms only the message itself.** The mailbox holds a message `m` less than `2^61 - 1` with its tag, and `B`
    asks about `m ^^^ a0`. The kernel answers 1 if that is `m`, 0 if it is another number less than `2^61 - 1`, and -1 if it is larger. -/
theorem strict_confirms_only_the_message {st : Stage3State} {m : BitVec 64} (h : StrictEntry st) (hB : st.satp = SATP_DOMB)
    (h7 : st.regs 17#5 = SYS_IPC_VERIFY_MAC) (hh : Holds st m) (hm : BitVec.ult m P61 = true) :
    Returns st (if st.regs 10#5 = 0#64 then 1#64 else if BitVec.ult (m ^^^ st.regs 10#5) P61 then 0#64 else -1#64)
      (if st.regs 10#5 = 0#64 then textMac else if BitVec.ult (m ^^^ st.regs 10#5) P61 then textRej else []) := by
  have := strict_verify h hB h7
  dsimp only at this
  rw [hh.k1, hh.k2, hh.msg, hh.tag, ← tagOf] at this
  by_cases h0 : st.regs 10#5 = 0#64
  · rw [h0, BitVec.xor_zero, hm] at this
    simpa only [h0, ↓reduceIte] using this
  · rw [ite_eq_right h0, ite_eq_right h0]
    cases hu : BitVec.ult (m ^^^ st.regs 10#5) P61 with
    | false => simp only [hu, Bool.false_eq_true, ↓reduceIte] at this ⊢; exact this
    | true =>
      have hne := other_tag hm hu h0
      simp only [hu, hne, ↓reduceIte] at this ⊢; exact this

end PhysProofOS.Isolation
