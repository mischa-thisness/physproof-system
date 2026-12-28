import PhysProofOS.BootProof
import PhysProofOS.SecurityProof

/-!
# PhysProofOS.Stage1RustcRom — First Verified Kernel Image Containing Real `rustc`-Compiled Rust

Addresses `docs/ROADMAP.md` step 3: replaces the hand-assembled Stage-1 M-mode trap handler with
the exact, unmodified RV64GC machine words emitted by pinned `rustc 1.100.0`
(`--target riscv64gc-unknown-none-elf`, `RUSTFLAGS="-C target-feature=-c,-zca"`, `opt-level = 2`,
`codegen-units = 1`, 0 relocations) for `rv64_stage1_trap_handler` in
`os/firmware/rv64-bin/src/lib.rs`, and proves:

1. `isolation_rustc_traps_and_boots_ok`: `bootIsolationRustcRom` (25-insn M-mode boot prologue +
   19-insn `rustc`-compiled trap handler = 44 insns / 176 B) satisfies the full Stage-1 contract
   `BootProof.passesIsolationContract` on the fixed 3-instruction U-mode payload
   `umodeAttackPayload` (GPR scrub, locked 4-entry PMP `0x9B9D_1818`, U-mode vault read trapped
   with `mcause = 5` / `mtval = 0x8000_1000`, Secret Vault `0xA5` preserved, `"PMP_OK\n"` emitted
   on UART0, clean `wfi` halt in 45 cycles).
2. `isolation_rustc_equiv_baseline` & `isolation_rustc_equiv_superopt`: same final
   `observeIsolation` state as `bootIsolationRom` and `bootIsolationSuperoptRom` for that fixed
   3-instruction U-mode program `umodeAttackPayload`.
3. `rustc_handler_load_fault`, `rustc_handler_other_cause`, `rustc_handler_halts_preserves_mem_pmp`:
   universal symbolic verification of the 19 `rustc`-compiled handler words in `stepSecure` over
   ALL arbitrary `mcause`, `mepc`, `mtval`, `mstatus` (with `MPRV = 0`), `regs`, `mem`, `uartTx`,
   `mcycle`, and `aux`: preserves `mem` (including Secret Vault) and locked PMP unconditionally,
   halts in M-mode (`a0`/`a1`/`a2` are modified and the handler never returns), and emits
   `"PMP_OK\n"` iff `mcause = CAUSE_LOAD_FAULT` (`5`). `handler_entry_reached` witnesses that
   booting `bootIsolationRustcRom` reaches `Stage1HandlerEntry` at cycle 27 (non-vacuity).
4. `mutant_rustc_rom_fails_contract`: 1-byte mutation in the `rustc` handler (`mcause` check
   `5 → 6`) breaks `passesIsolationContract`. Note: `passesIsolationContract` alone does not catch
   removing the `mcause` branch (word 2, `bne`), whereas `rustc_handler_other_cause` does.

## Honest Scope & Limits

- Only the M-mode trap handler (`0x8000_0064..0x8000_00AC`, 19 insns / 76 B) is compiled by
  `rustc`; the 25-insn reset/PMP/CSR boot prologue (`0x8000_0000..0x8000_0060`) remains
  hand-assembled (`bootIsolationSuperoptRom.take 25`).
- `isolation_rustc_traps_and_boots_ok` and the two equivalence theorems are about the single fixed
  3-instruction U-mode program `umodeAttackPayload`; universal behavior across arbitrary trap
  entries is covered by `rustc_handler_load_fault` and `rustc_handler_other_cause`.
- Execution is verified in `PhysProofISA.Rv64.stepSecure` (one hart, no interrupts, no caches,
  one cycle per instruction); `stepSecure` stops permanently at `wfi`, whereas on real hardware
  `wfi` may return and execute the trailing `jal zero, -4` loop (word 18, never executed in the
  proof). Timing and QEMU peripheral internals are not modeled.
- Byte-for-byte parity with live `rustc 1.100.0` output is checked by
  `os/scripts/extract_rustc_rv64.py --verify-against PhysProofOS/Stage1RustcRom.lean`.
-/

namespace PhysProofOS.Stage1RustcRom

open PhysProofISA.Rv64
open PhysProofOS.BootProof
open PhysProofOS.SecurityProof

/-! ### Section 1: Exact `rustc 1.100.0` Machine Words for `rv64_stage1_trap_handler` -/

/-- Exact `rustc 1.100.0 --target riscv64gc-unknown-none-elf` (`-C target-feature=-c,-zca`)
    machine code for `rv64_stage1_trap_handler` (19 insns, 76 bytes, 0 relocations,
    SHA-256 `525adf71ff7c0e637b67ff21e071688196b2956c1dfa6f6f7b337d0ee93493f4`). -/
def rv64_stage1_trap_handler_words : List (BitVec 32) := [
  0x34202573#32,  -- +00: csrrs a0, mcause, zero
  0x00500593#32,  -- +04: addi a1, zero, 5
  0x02B51E63#32,  -- +08: bne a0, a1, +60
  0x10000537#32,  -- +0c: lui a0, 0x10000
  0x05000593#32,  -- +10: addi a1, zero, 80 ('P')
  0x04D00613#32,  -- +14: addi a2, zero, 77 ('M')
  0x00B50023#32,  -- +18: sb a1, 0(a0)
  0x00C50023#32,  -- +1c: sb a2, 0(a0)
  0x00B50023#32,  -- +20: sb a1, 0(a0)
  0x05F00593#32,  -- +24: addi a1, zero, 95 ('_')
  0x04F00613#32,  -- +28: addi a2, zero, 79 ('O')
  0x00B50023#32,  -- +2c: sb a1, 0(a0)
  0x00C50023#32,  -- +30: sb a2, 0(a0)
  0x04B00593#32,  -- +34: addi a1, zero, 75 ('K')
  0x00A00613#32,  -- +38: addi a2, zero, 10 ('\n')
  0x00B50023#32,  -- +3c: sb a1, 0(a0)
  0x00C50023#32,  -- +40: sb a2, 0(a0)
  0x10500073#32,  -- +44: wfi
  0xFFDFF06F#32   -- +48: jal zero, -4
]

/-- 25-instruction Stage-1 M-mode boot prologue (`0x8000_0000..0x8000_0060`): writes Secret Vault
    canary `0xA5`, sets `mtvec = 0x8000_0064`, locks 4-entry PMP, clears `mstatus.MPP`, scrubs
    dirty GPRs, and executes `mret` to `0x8000_2000`. -/
def bootIsolationPrologue : List (BitVec 32) :=
  bootIsolationSuperoptRom.take 25

/-- Stage-1 Kernel ROM with real `rustc`-compiled M-mode trap handler spliced at `0x8000_0064`
    (44 instructions / 176 bytes total: 25 prologue + 19 `rustc` trap handler). -/
def bootIsolationRustcRom : List (BitVec 32) :=
  bootIsolationPrologue ++ rv64_stage1_trap_handler_words

/-- Address in `mtvec`: first instruction of the `rustc`-compiled Stage-1 trap handler. -/
def STAGE1_HANDLER_ENTRY : BitVec 64 := 0x80000064#64

theorem isolation_rustc_rom_layout :
    bootIsolationPrologue.length = 25 ∧
    rv64_stage1_trap_handler_words.length = 19 ∧
    bootIsolationRustcRom.length = 44 ∧
    bootIsolationRustcRom.drop 25 = rv64_stage1_trap_handler_words := by
  decide

/-! ### Section 2: End-to-End Stage-1 Contract Proof on `bootIsolationRustcRom` -/

set_option maxRecDepth 16384 in
/-- End-to-end Stage-1 isolation contract holds directly on `bootIsolationRustcRom` containing
    the exact `rustc 1.100.0` trap handler words. -/
theorem isolation_rustc_traps_and_boots_ok :
    passesIsolationContract bootIsolationRustcRom = true ∧
    observeIsolation (runSecure 64 (mkSecureState bootIsolationRustcRom umodeAttackPayload)) =
      expectedIsolationObs := by
  decide

/-- Bit-for-bit observational equivalence between `bootIsolationRustcRom` and `bootIsolationRom`. -/
theorem isolation_rustc_equiv_baseline :
    observeIsolation (runSecure 64 (mkSecureState bootIsolationRustcRom umodeAttackPayload)) =
      observeIsolation (runSecure 64 (mkSecureState bootIsolationRom umodeAttackPayload)) := by
  rw [isolation_rustc_traps_and_boots_ok.2, isolation_baseline_traps_and_boots_ok.2]

/-- Bit-for-bit observational equivalence between `bootIsolationRustcRom` and `bootIsolationSuperoptRom`. -/
theorem isolation_rustc_equiv_superopt :
    observeIsolation (runSecure 64 (mkSecureState bootIsolationRustcRom umodeAttackPayload)) =
      observeIsolation (runSecure 64 (mkSecureState bootIsolationSuperoptRom umodeAttackPayload)) := by
  rw [isolation_rustc_traps_and_boots_ok.2, isolation_superopt_traps_and_boots_ok.2]

/-! ### Section 3: Negative Control (1-Byte Mutation in `rustc` Handler) -/

/-- 1-byte mutation in word 1 of `rv64_stage1_trap_handler_words`: `addi a1, zero, 5` changed to
    `addi a1, zero, 6`, so `CAUSE_LOAD_FAULT = 5` skips UART output. -/
def bootIsolationRustcMutantRom : List (BitVec 32) :=
  bootIsolationPrologue ++ rv64_stage1_trap_handler_words.set 1 0x00600593#32

set_option maxRecDepth 16384 in
/-- Negative control: flipping 1 byte of the `rustc` handler breaks `passesIsolationContract`. -/
theorem mutant_rustc_rom_fails_contract :
    passesIsolationContract bootIsolationRustcMutantRom = false ∧
    (runSecure 64 (mkSecureState bootIsolationRustcMutantRom umodeAttackPayload)).uartTx = [] := by
  decide

/-! ### Section 4: Universal Symbolic Verification of `rv64_stage1_trap_handler_words` -/

/-- The 19 `rustc`-emitted handler words are loaded at `0x8000_0064..0x8000_00AC`. -/
def HandlerLoaded (mem : BitVec 64 → BitVec 8) : Prop :=
  ∀ i : Fin rv64_stage1_trap_handler_words.length,
    readU32 mem (STAGE1_HANDLER_ENTRY + BitVec.ofNat 64 (4 * i.val)) =
      rv64_stage1_trap_handler_words[i]

/-- Arbitrary M-mode state at entry to the `rustc`-compiled Stage-1 trap handler (`0x8000_0064`).
    `regs`, `mem`, `mcause`, `mepc`, `mtval`, `mtvec`, `satp`, `mcycle`, `uartTx`, `aux`, and all
    `mstatus` bits except `MPRV` are universally quantified. -/
structure Stage1HandlerEntry (st : SecureState) : Prop where
  pc       : st.pc = STAGE1_HANDLER_ENTRY
  privMode : st.privMode = PRIV_M
  halted   : st.halted = false
  trapped  : st.trapped = false
  mprv     : st.mstatus.getLsbD 17 = false
  pmp      : stage1PmpActive st
  loaded   : HandlerLoaded st.mem

@[reducible] private def mstate (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (m : BitVec 64 → BitVec 8) (epc ms tvec tval satp cause : BitVec 64)
    (c : Nat) (u : List (BitVec 8)) (aux : Stage3Aux) : SecureState :=
  { pc := pc, regs := r, mem := m
    pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0, pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2, pmpaddr3 := STAGE1_PMPADDR3
    mstatus := ms, mtvec := tvec, mepc := epc, mcause := cause, mtval := tval, satp := satp
    mcycle := c, privMode := PRIV_M, uartTx := u, halted := false, trapped := false, aux := aux }

private def setReg (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v : BitVec 64) :
    BitVec 5 → BitVec 64 :=
  fun k => if k == d then v else r k

private def getReg (r : BitVec 5 → BitVec 64) (k : BitVec 5) : BitVec 64 :=
  if k == 0#5 then 0#64 else r k

private def fetchOk (pc : BitVec 64) : Bool :=
  pmpAllowRange (mstate pc (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0 0 [] {}) pc 4 PMP_X &&
    inDramRange pc 4

private def Fetches (m : BitVec 64 → BitVec 8) (pc : BitVec 64) (i : Instr) : Prop :=
  fetchOk pc = true ∧ decode (readU32 m pc) = i

section Steps

variable {pc epc ms tvec tval satp cause : BitVec 64} {r : BitVec 5 → BitVec 64}
  {m : BitVec 64 → BitVec 8} {c : Nat} {u : List (BitVec 8)} {aux : Stage3Aux}

private theorem stepSecure_fetch {i : Instr} (h : Fetches m pc i) :
    decode (readU32 m pc) = i ∧
    (pmpAllowRange (mstate pc r m epc ms tvec tval satp cause c u aux) pc 4 PMP_X &&
      inDramRange pc 4) = true :=
  ⟨h.2, h.1⟩

local macro "exec " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    have hf := (stepSecure_fetch (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
      (satp := satp) (cause := cause) (c := c) (u := u) (aux := aux) $h)
    unfold stepSecure SecureState.stopped
    simp only [Bool.or_self, hf.2, Bool.not_true, hf.1]
    simp [$ts,*]))

private theorem step_read_mcause {d : BitVec 5} (h : Fetches m pc (.csrrs d 0#5 CSR_MCAUSE))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d cause) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readCsrSecure, hd, csrPriv, csrMinPriv, csrExists, CSR_SATP, CSR_MCAUSE,
    CSR_MSTATUS, CSR_MISA, CSR_MTVEC, CSR_MEPC, PRIV_M, funext_iff, setReg]

private theorem step_addi {d s : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.addi d s i))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d (getReg r s + i.signExtend 64))
        m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readRegSecure, hd, getReg, funext_iff, setReg]

private theorem step_lui {d : BitVec 5} {i : BitVec 20} (h : Fetches m pc (.lui d i))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d ((i ++ 0#12).signExtend 64))
        m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, hd, funext_iff, setReg]

private theorem step_bne {a b : BitVec 5} {o : BitVec 13} (h : Fetches m pc (.bne a b o))
    (hAl : jumpMisaligned (pc + o.signExtend 64) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (if getReg r a == getReg r b then pc + 4#64 else pc + o.signExtend 64)
        r m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [readRegSecure, getReg, hAl]

private theorem view_mstate (hMp : ms.getLsbD 17 = false) :
    (mstate pc r m epc ms tvec tval satp cause c u aux).dataView =
      mstate pc r m epc ms tvec tval satp cause c u aux := by
  unfold SecureState.dataView; rw [effectivePriv_of_mprv hMp]

private theorem step_sb_uart {s t : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.sb s t i))
    (ha : getReg r s + i.signExtend 64 = UART0_BASE) (hMp : ms.getLsbD 17 = false) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) r m epc ms tvec tval satp cause (c + 1)
        (u ++ [(getReg r t).extractLsb' 0 8]) aux := by
  have hstore : storeByteSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) UART0_BASE
      ((getReg r t).extractLsb' 0 8) =
      some (mstate pc r m epc ms tvec tval satp cause (c + 1)
        (u ++ [(getReg r t).extractLsb' 0 8]) aux) := by
    have hp : pmpAllowRange (mstate 0 (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0 0 [] {})
        UART0_BASE 1 PMP_W = true := by
      decide +kernel
    have hp' : pmpAllowRange (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux)
        UART0_BASE 1 PMP_W = true := hp
    unfold storeByteSecure
    rw [view_mstate hMp]
    simp [hp']
  have ha' : readRegSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) s +
      i.signExtend 64 = UART0_BASE := ha
  have ht : readRegSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) t = getReg r t := rfl
  have hf := stepSecure_fetch (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
    (satp := satp) (cause := cause) (c := c) (u := u) (aux := aux) h
  unfold stepSecure SecureState.stopped
  simp only [hf.2, Bool.not_true, hf.1, ha', ht, hstore]
  simp

private theorem step_wfi (h : Fetches m pc .wfi) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      { mstate (pc + 4#64) r m epc ms tvec tval satp cause (c + 1) u aux with halted := true } := by
  exec h [wfiIllegal, PRIV_M, PRIV_U, PRIV_S]

end Steps

private theorem fetch_word {m : BitVec 64 → BitVec 8} (hL : HandlerLoaded m)
    (i : Fin rv64_stage1_trap_handler_words.length) (pc : BitVec 64) (ins : Instr)
    (hpc : STAGE1_HANDLER_ENTRY + BitVec.ofNat 64 (4 * i.val) = pc := by decide)
    (hfok : fetchOk pc = true := by decide)
    (hdec : decode (rv64_stage1_trap_handler_words[i]) = ins := by decide) :
    Fetches m pc ins := by
  refine ⟨hfok, ?_⟩
  rw [← hpc, hL i, hdec]

private theorem state_as_mstate {st : SecureState} (h : Stage1HandlerEntry st) :
    st = mstate STAGE1_HANDLER_ENTRY st.regs st.mem st.mepc st.mstatus st.mtvec st.mtval
      st.satp st.mcause st.mcycle st.uartTx st.aux := by
  rcases h with ⟨hpc, hpriv, hhalt, htrap, _, ⟨hcfg, ha0, ha1, ha2, ha3⟩, _⟩
  cases st
  simp only [mstate] at hpc hpriv hhalt htrap hcfg ha0 ha1 ha2 ha3 ⊢
  subst hpc; subst hpriv; subst hhalt; subst htrap
  subst hcfg; subst ha0; subst ha1; subst ha2; subst ha3
  rfl

/-- Universal theorem 1: for EVERY M-mode state entering `rv64_stage1_trap_handler` with
    `mcause = CAUSE_LOAD_FAULT` (`5`), executing 18 steps of the `rustc`-compiled handler halts
    cleanly in M-mode, appends `"PMP_OK\n"` to `uartTx`, and leaves `mem` (including Secret Vault)
    and locked PMP CSRs completely unchanged. -/
theorem rustc_handler_load_fault {st : SecureState} (h : Stage1HandlerEntry st)
    (hCause : st.mcause = CAUSE_LOAD_FAULT) :
    let st' := runSecure 18 st
    st'.halted = true ∧
    st'.trapped = false ∧
    st'.privMode = PRIV_M ∧
    st'.uartTx = st.uartTx ++ expectedUartPmpOk ∧
    st'.mem = st.mem ∧
    stage1PmpActive st' := by
  have hEq := state_as_mstate h
  have hL := h.loaded
  have hMprv := h.mprv
  -- Pre-fetch all 18 executed instructions (words 0..17) from the rustc handler
  have f0  := fetch_word hL ⟨0, by decide⟩  0x80000064#64 (.csrrs 10#5 0#5 CSR_MCAUSE)
  have f1  := fetch_word hL ⟨1, by decide⟩  0x80000068#64 (.addi 11#5 0#5 5#12)
  have f2  := fetch_word hL ⟨2, by decide⟩  0x8000006C#64 (.bne 10#5 11#5 60#13)
  have f3  := fetch_word hL ⟨3, by decide⟩  0x80000070#64 (.lui 10#5 0x10000#20)
  have f4  := fetch_word hL ⟨4, by decide⟩  0x80000074#64 (.addi 11#5 0#5 0x050#12)
  have f5  := fetch_word hL ⟨5, by decide⟩  0x80000078#64 (.addi 12#5 0#5 0x04D#12)
  have f6  := fetch_word hL ⟨6, by decide⟩  0x8000007C#64 (.sb 10#5 11#5 0#12)
  have f7  := fetch_word hL ⟨7, by decide⟩  0x80000080#64 (.sb 10#5 12#5 0#12)
  have f8  := fetch_word hL ⟨8, by decide⟩  0x80000084#64 (.sb 10#5 11#5 0#12)
  have f9  := fetch_word hL ⟨9, by decide⟩  0x80000088#64 (.addi 11#5 0#5 0x05F#12)
  have f10 := fetch_word hL ⟨10, by decide⟩ 0x8000008C#64 (.addi 12#5 0#5 0x04F#12)
  have f11 := fetch_word hL ⟨11, by decide⟩ 0x80000090#64 (.sb 10#5 11#5 0#12)
  have f12 := fetch_word hL ⟨12, by decide⟩ 0x80000094#64 (.sb 10#5 12#5 0#12)
  have f13 := fetch_word hL ⟨13, by decide⟩ 0x80000098#64 (.addi 11#5 0#5 0x04B#12)
  have f14 := fetch_word hL ⟨14, by decide⟩ 0x8000009C#64 (.addi 12#5 0#5 0x00A#12)
  have f15 := fetch_word hL ⟨15, by decide⟩ 0x800000A0#64 (.sb 10#5 11#5 0#12)
  have f16 := fetch_word hL ⟨16, by decide⟩ 0x800000A4#64 (.sb 10#5 12#5 0#12)
  have f17 := fetch_word hL ⟨17, by decide⟩ 0x800000A8#64 .wfi
  -- Step through all 18 instructions symbolically
  dsimp only
  have hRun : runSecure 18 st =
      { mstate (0x800000A8#64 + 4#64)
          (setReg (setReg (setReg (setReg (setReg (setReg (setReg (setReg (setReg st.regs 10#5 st.mcause)
            11#5 (getReg (setReg st.regs 10#5 st.mcause) 0#5 + (5#12).signExtend 64))
            10#5 ((0x10000#20 ++ 0#12).signExtend 64))
            11#5 (0#64 + (0x050#12).signExtend 64))
            12#5 (0#64 + (0x04D#12).signExtend 64))
            11#5 (0#64 + (0x05F#12).signExtend 64))
            12#5 (0#64 + (0x04F#12).signExtend 64))
            11#5 (0#64 + (0x04B#12).signExtend 64))
            12#5 (0#64 + (0x00A#12).signExtend 64))
          st.mem st.mepc st.mstatus st.mtvec st.mtval st.satp st.mcause (st.mcycle + 18)
          (st.uartTx ++ expectedUartPmpOk) st.aux with halted := true } := by
    rw [hEq]
    unfold STAGE1_HANDLER_ENTRY runSecure
    rw [step_read_mcause f0]
    change runSecure 17 (mstate 0x80000068#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f1]
    change runSecure 16 (mstate 0x8000006C#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_bne f2]
    have hCmp : (getReg (setReg (setReg st.regs 10#5 st.mcause) 11#5 (getReg (setReg st.regs 10#5 st.mcause) 0#5 + (5#12).signExtend 64)) 10#5 ==
        getReg (setReg (setReg st.regs 10#5 st.mcause) 11#5 (getReg (setReg st.regs 10#5 st.mcause) 0#5 + (5#12).signExtend 64)) 11#5) = true := by
      simp [getReg, setReg, hCause, CAUSE_LOAD_FAULT]
    rw [hCmp]; simp only [↓reduceIte]
    change runSecure 15 (mstate 0x80000070#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_lui f3]
    change runSecure 14 (mstate 0x80000074#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f4]
    change runSecure 13 (mstate 0x80000078#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f5]
    change runSecure 12 (mstate 0x8000007C#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f6 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 11 (mstate 0x80000080#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f7 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 10 (mstate 0x80000084#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f8 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 9 (mstate 0x80000088#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f9]
    change runSecure 8 (mstate 0x8000008C#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f10]
    change runSecure 7 (mstate 0x80000090#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f11 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 6 (mstate 0x80000094#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f12 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 5 (mstate 0x80000098#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f13]
    change runSecure 4 (mstate 0x8000009C#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f14]
    change runSecure 3 (mstate 0x800000A0#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f15 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 2 (mstate 0x800000A4#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_sb_uart f16 (by simp [getReg, setReg, UART0_BASE]) hMprv]
    change runSecure 1 (mstate 0x800000A8#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_wfi f17]
    simp [runSecure, getReg, setReg, expectedUartPmpOk, List.append_assoc, Nat.add_assoc]
  rw [hRun]
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Universal theorem 2: for EVERY M-mode state entering `rv64_stage1_trap_handler` with
    `mcause ≠ CAUSE_LOAD_FAULT`, executing 4 steps of the `rustc`-compiled handler branches past
    UART directly to `wfi`, halts cleanly in M-mode, emits NO UART bytes, and leaves `mem` and
    locked PMP CSRs completely unchanged. -/
theorem rustc_handler_other_cause {st : SecureState} (h : Stage1HandlerEntry st)
    (hCause : st.mcause ≠ CAUSE_LOAD_FAULT) :
    let st' := runSecure 4 st
    st'.halted = true ∧
    st'.trapped = false ∧
    st'.privMode = PRIV_M ∧
    st'.uartTx = st.uartTx ∧
    st'.mem = st.mem ∧
    stage1PmpActive st' := by
  have hEq := state_as_mstate h
  have hL := h.loaded
  have f0  := fetch_word hL ⟨0, by decide⟩  0x80000064#64 (.csrrs 10#5 0#5 CSR_MCAUSE)
  have f1  := fetch_word hL ⟨1, by decide⟩  0x80000068#64 (.addi 11#5 0#5 5#12)
  have f2  := fetch_word hL ⟨2, by decide⟩  0x8000006C#64 (.bne 10#5 11#5 60#13)
  have f17 := fetch_word hL ⟨17, by decide⟩ 0x800000A8#64 .wfi
  dsimp only
  have hRun : runSecure 4 st =
      { mstate (0x800000A8#64 + 4#64)
          (setReg (setReg st.regs 10#5 st.mcause) 11#5
            (getReg (setReg st.regs 10#5 st.mcause) 0#5 + (5#12).signExtend 64))
          st.mem st.mepc st.mstatus st.mtvec st.mtval st.satp st.mcause (st.mcycle + 4)
          st.uartTx st.aux with halted := true } := by
    rw [hEq]
    unfold STAGE1_HANDLER_ENTRY runSecure
    rw [step_read_mcause f0]
    change runSecure 3 (mstate 0x80000068#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_addi f1]
    change runSecure 2 (mstate 0x8000006C#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_bne f2]
    have hCmp : (getReg (setReg (setReg st.regs 10#5 st.mcause) 11#5 (getReg (setReg st.regs 10#5 st.mcause) 0#5 + (5#12).signExtend 64)) 10#5 ==
        getReg (setReg (setReg st.regs 10#5 st.mcause) 11#5 (getReg (setReg st.regs 10#5 st.mcause) 0#5 + (5#12).signExtend 64)) 11#5) = false := by
      simp only [getReg, setReg, beq_iff_eq]
      simp [CAUSE_LOAD_FAULT] at hCause ⊢
      exact hCause
    rw [hCmp]; simp only [Bool.false_eq_true, ↓reduceIte]
    change runSecure 1 (mstate 0x800000A8#64 _ _ _ _ _ _ _ _ _ _ _) = _
    unfold runSecure
    rw [step_wfi f17]
    simp [runSecure, Nat.add_assoc]
  rw [hRun]
  exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Combined universal specification of `rv64_stage1_trap_handler_words`: for ANY `mcause`, the
    `rustc`-compiled handler halts in M-mode within 18 cycles, preserves all memory and locked PMP
    registers (modifying `a0`/`a1`/`a2` and never returning), and emits `"PMP_OK\n"` iff
    `mcause = CAUSE_LOAD_FAULT`. -/
theorem rustc_handler_halts_preserves_mem_pmp {st : SecureState} (h : Stage1HandlerEntry st) :
    ∃ k ≤ 18,
      let st' := runSecure k st
      st'.halted = true ∧
      st'.trapped = false ∧
      st'.privMode = PRIV_M ∧
      st'.mem = st.mem ∧
      stage1PmpActive st' ∧
      st'.uartTx = if st.mcause == CAUSE_LOAD_FAULT then st.uartTx ++ expectedUartPmpOk else st.uartTx := by
  by_cases hc : st.mcause = CAUSE_LOAD_FAULT
  · refine ⟨18, by omega, ?_⟩
    have hr := rustc_handler_load_fault h hc
    refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, ?_⟩
    simp [hc, hr.2.2.2.1]
  · refine ⟨4, by omega, ?_⟩
    have hr := rustc_handler_other_cause h hc
    refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2, ?_⟩
    simp [hc, hr.2.2.2.1]

set_option maxRecDepth 16384 in
/-- Non-vacuity witness: booting `bootIsolationRustcRom` with `umodeAttackPayload` reaches a
    state satisfying `Stage1HandlerEntry` at cycle 27 (immediately after the U-mode PMP fault). -/
theorem handler_entry_reached :
    Stage1HandlerEntry (runSecure 27 (mkSecureState bootIsolationRustcRom umodeAttackPayload)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · unfold stage1PmpActive; decide
  · unfold HandlerLoaded; decide

end PhysProofOS.Stage1RustcRom
