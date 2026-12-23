import PhysProofOS.Microkernel

/-!
# PhysProofOS.MicrokernelHandler — the trap handler in the superopt Stage-2 ROM words

`PhysProofOS.Microkernel` defines `handleEcallModel`, a Lean function that says what a syscall does,
and proves security theorems about it. This file connects that model to the machine code: it runs the
handler words of `bootMicrokernelSuperoptRom` in the instruction-level machine (`stepSecure`) on
arbitrary register and memory contents.

- `superopt_handler_refines_model`: from every state that satisfies `HandlerEntry` with a pending
  `ecall`, the ROM words compute exactly `handleEcallModel`: the same complete machine state, after
  the same number of clock cycles. `a7`, the capability mask, the pad byte and all other registers and
  memory bytes are arbitrary, so no value of `a7` and no capability mask is left out.
- `superopt_handler_halts_on_fault`: on every other trap from user mode the ROM halts and never
  returns to user mode.
- `superopt_rom_runs_model`: a run of the machine through user code, the hardware trap, the handler
  and `mret` passes through every state of `runMicrokernel`.
- `superopt_rom_noninterference`: noninterference for the ROM words. User mode learns nothing from
  the vault except the capability mask and, if it calls `SYS_OTP_SEAL`, the pad byte.
- `superopt_boot_is_ready`, `superopt_boot_reaches_handler`: a boot of the shipped ROM from reset
  reaches states that satisfy the hypotheses, so the theorems above are not vacuous. The first one
  holds for every user program, the second one is about the shipped program.

## What is not covered

- Only `bootMicrokernelSuperoptRom`. The baseline ROM and the Stage-3 ROMs have other handlers. For
  the baseline ROM there is only the finite set of test runs in `passesMicrokernelContract`.
- The two handler theorems start at the first handler instruction, after the hardware trap.
  `superopt_rom_runs_model` adds the trap itself.
- Between handler entry and `mret` the scratch registers do depend on the vault. The noninterference
  theorem compares states only at the points of `runMicrokernel`: user mode, and trap entry.
- The machine is `SecureState`: one hart, no interrupts, no caches, one cycle per instruction. Timing
  on real hardware is not modelled.
-/

namespace PhysProofOS.MicrokernelHandler

open PhysProofISA.Rv64
open PhysProofOS.SecurityProof
open PhysProofOS.Microkernel

/-! ### The hypotheses -/

/-- Address in `mtvec`: the first handler instruction, word 29 of the ROM. -/
def HANDLER_ENTRY : BitVec 64 := 0x80000074#64

/-- The words of the superopt ROM are in memory at the reset address. -/
def RomLoaded (mem : BitVec 64 → BitVec 8) : Prop :=
  ∀ i : Fin bootMicrokernelSuperoptRom.length,
    readU32 mem (MROM_BASE + BitVec.ofNat 64 (4 * i.val)) = bootMicrokernelSuperoptRom[i]

/-- The machine has just trapped from user mode to the first instruction of the handler. Registers,
    vault, user memory, `mcause`, `mepc`, `mtval`, `mtvec`, `satp`, the CSRs in `aux`, every `mstatus`
    bit but `MPP` and `MPRV`, the UART history and the cycle counter are arbitrary. -/
structure HandlerEntry (st : SecureState) : Prop where
  pc       : st.pc = HANDLER_ENTRY
  privMode : st.privMode = PRIV_M
  /-- `mstatus.MPP`: the trap came from user mode, so `mret` returns there. -/
  mpp      : st.mstatus.extractLsb' 11 2 = PRIV_U
  halted   : st.halted = false
  /-- No trap has happened while no handler was installed. -/
  trapped  : st.trapped = false
  /-- `mstatus.MPRV` is 0, so the handler loads and stores with the rights of M-mode. `mret` to user
      mode clears the bit and user mode cannot set it. With `MPRV = 1` the handler would use the rights
      of user mode, and its loads from the vault would trap. -/
  mprv     : st.mstatus.getLsbD 17 = false
  pmp      : stage1PmpActive st
  rom      : RomLoaded st.mem

/-! ### Symbolic execution of single instructions in M-mode -/

/-- A running M-mode state with the Stage-1 PMP, written out field by field. The parameters are the
    fields that are arbitrary. -/
@[reducible] private def mstate (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (m : BitVec 64 → BitVec 8)
    (epc ms tvec tval satp cause : BitVec 64) (c : Nat) (u : List (BitVec 8)) (aux : Stage3Aux) : SecureState :=
  { pc := pc, regs := r, mem := m
    pmpcfg0 := STAGE1_PMPCFG0, pmpaddr0 := STAGE1_PMPADDR0, pmpaddr1 := STAGE1_PMPADDR1
    pmpaddr2 := STAGE1_PMPADDR2, pmpaddr3 := STAGE1_PMPADDR3
    mstatus := ms, mtvec := tvec, mepc := epc, mcause := cause, mtval := tval, satp := satp
    mcycle := c, privMode := PRIV_M, uartTx := u, halted := false, trapped := false, aux := aux }

/-- Register file `r` with register `d` set to `v`. -/
private def setReg (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun k => if k == d then v else r k

/-- Register read with `x0 = 0`. -/
private def getReg (r : BitVec 5 → BitVec 64) (k : BitVec 5) : BitVec 64 :=
  if k == 0#5 then 0#64 else r k

private theorem setReg_apply (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v : BitVec 64) (k : BitVec 5) :
    setReg r d v k = if k == d then v else r k := rfl

private theorem setReg_setReg (r : BitVec 5 → BitVec 64) (d : BitVec 5) (v w : BitVec 64) :
    setReg (setReg r d v) d w = setReg r d w := by
  funext k; simp only [setReg]; split <;> rfl

/-- M-mode may fetch the instruction at `pc`. -/
private def fetchOk (pc : BitVec 64) : Bool :=
  pmpAllowRange (mstate pc (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0 0 [] {}) pc 4 PMP_X && inDramRange pc 4

/-- With `MPRV = 0` M-mode may access the byte `a` with `access`, and `a` is DRAM, not a UART register. -/
private def dramOk (access : BitVec 8) (a : BitVec 64) : Bool :=
  pmpAllowRange (mstate 0 (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0 0 [] {}) a 1 access &&
    !(UART0_BASE <= a && a < UART0_BASE + 8#64) && !(a == UART0_BASE) && inDram a

/-- The word at `pc` is executable and decodes to `i`. -/
private def Fetches (m : BitVec 64 → BitVec 8) (pc : BitVec 64) (i : Instr) : Prop :=
  fetchOk pc = true ∧ decode (readU32 m pc) = i

section Instructions

variable {pc epc ms tvec tval satp cause : BitVec 64} {r : BitVec 5 → BitVec 64}
  {m : BitVec 64 → BitVec 8} {c : Nat} {u : List (BitVec 8)} {aux : Stage3Aux}

private theorem stepSecure_fetch {i : Instr} (h : Fetches m pc i) :
    decode (readU32 m pc) = i ∧
    (pmpAllowRange (mstate pc r m epc ms tvec tval satp cause c u aux) pc 4 PMP_X && inDramRange pc 4) = true :=
  ⟨h.2, h.1⟩

/-- Unfold one `stepSecure` at the instruction given by `h` and simplify the result. -/
local macro "exec " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    have hf := (stepSecure_fetch (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
      (satp := satp) (cause := cause) (c := c) (u := u) (aux := aux) $h)
    unfold stepSecure SecureState.stopped
    simp only [Bool.or_self, hf.2, Bool.not_true, hf.1]
    simp [$ts,*]))

private theorem step_addi {d s : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.addi d s i))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d (getReg r s + i.signExtend 64)) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readRegSecure, hd, getReg, funext_iff, setReg]

private theorem step_andi {d s : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.andi d s i))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d (getReg r s &&& i.signExtend 64)) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readRegSecure, hd, getReg, funext_iff, setReg]

private theorem step_xor {d s t : BitVec 5} (h : Fetches m pc (.xor d s t))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d (getReg r s ^^^ getReg r t)) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readRegSecure, hd, getReg, funext_iff, setReg]

private theorem step_lui {d : BitVec 5} {i : BitVec 20} (h : Fetches m pc (.lui d i))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d ((i ++ 0#12).signExtend 64)) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, hd, funext_iff, setReg]

private theorem step_auipc {d : BitVec 5} {i : BitVec 20} (h : Fetches m pc (.auipc d i))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d (pc + (i ++ 0#12).signExtend 64)) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, hd, funext_iff, setReg]

private theorem step_beq {a b : BitVec 5} {o : BitVec 13} (h : Fetches m pc (.beq a b o))
    (hAl : jumpMisaligned (pc + o.signExtend 64) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (if getReg r a == getReg r b then pc + o.signExtend 64 else pc + 4#64)
        r m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [readRegSecure, getReg, hAl]

private theorem step_bne {a b : BitVec 5} {o : BitVec 13} (h : Fetches m pc (.bne a b o))
    (hAl : jumpMisaligned (pc + o.signExtend 64) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (if getReg r a == getReg r b then pc + 4#64 else pc + o.signExtend 64)
        r m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [readRegSecure, getReg, hAl]

/-- Unconditional jump (`jal x0`). -/
private theorem step_jump {o : BitVec 21} (h : Fetches m pc (.jal 0#5 o))
    (hAl : jumpMisaligned (pc + o.signExtend 64) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + o.signExtend 64) r m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, hAl]

private theorem step_read_mcause {d : BitVec 5} (h : Fetches m pc (.csrrs d 0#5 CSR_MCAUSE))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d cause) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readCsrSecure, hd, csrPriv, csrMinPriv, csrExists, CSR_SATP, CSR_MCAUSE, CSR_MSTATUS, CSR_MISA, CSR_MTVEC,
    CSR_MEPC, PRIV_M, funext_iff, setReg]

private theorem step_read_mepc {d : BitVec 5} (h : Fetches m pc (.csrrs d 0#5 CSR_MEPC))
    (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d epc) m epc ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readCsrSecure, hd, csrPriv, csrMinPriv, csrExists, CSR_SATP, CSR_MSTATUS, CSR_MISA, CSR_MTVEC, CSR_MEPC,
    PRIV_M, funext_iff, setReg]

private theorem step_write_mepc {s : BitVec 5} (h : Fetches m pc (.csrrw 0#5 s CSR_MEPC)) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) r m (legalEpc (getReg r s)) ms tvec tval satp cause (c + 1) u aux := by
  exec h [writeRegSecure, readRegSecure, writeCsrSecure, getReg, csrPriv, csrMinPriv, CSR_SATP, csrReadOnly, csrExists, CSR_MSTATUS,
    CSR_MTVEC, CSR_MEPC, PRIV_M]

private theorem step_mret (h : Fetches m pc .mret) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      { mstate (legalEpc epc) r m epc (mstatusMret ms) tvec tval satp cause (c + 1) u aux with
          privMode := ms.extractLsb' 11 2 } := by
  exec h []

/-- With `MPRV = 0` loads and stores use the mode that the machine is in. -/
private theorem view_mstate (hMp : ms.getLsbD 17 = false) :
    (mstate pc r m epc ms tvec tval satp cause c u aux).dataView =
      mstate pc r m epc ms tvec tval satp cause c u aux := by
  unfold SecureState.dataView; rw [effectivePriv_of_mprv hMp]

private theorem step_lbu {d s : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.lbu d s i))
    (a : BitVec 64) (ha : getReg r s + i.signExtend 64 = a) (hok : dramOk PMP_R a = true)
    (hMp : ms.getLsbD 17 = false) (hd : (d == 0#5) = false := by decide) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) (setReg r d ((m a).zeroExtend 64)) m epc ms tvec tval satp cause (c + 1) u aux := by
  have hload : loadByteSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) a = some (m a) := by
    simp only [dramOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hp : pmpAllowRange (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) a 1 PMP_R = true := hok.1.1.1
    have hu := hok.1.1.2
    unfold loadByteSecure
    rw [view_mstate hMp]
    simp only [hp, hu, hok.2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have ha' : readRegSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) s + i.signExtend 64 = a := ha
  have hf := stepSecure_fetch (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
    (satp := satp) (cause := cause) (c := c) (u := u) (aux := aux) h
  unfold stepSecure SecureState.stopped
  simp only [hf.2, Bool.not_true, hf.1, ha', hload]
  simp [writeRegSecure, hd, funext_iff, setReg]

private theorem step_sb {s t : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.sb s t i))
    (a : BitVec 64) (ha : getReg r s + i.signExtend 64 = a) (hok : dramOk PMP_W a = true) (hMp : ms.getLsbD 17 = false) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) r (writeByte m a ((getReg r t).extractLsb' 0 8))
        epc ms tvec tval satp cause (c + 1) u aux := by
  have hstore : storeByteSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) a
      ((getReg r t).extractLsb' 0 8) =
      some (mstate pc r (writeByte m a ((getReg r t).extractLsb' 0 8)) epc ms tvec tval satp cause (c + 1) u aux) := by
    simp only [dramOk, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      ne_eq, decide_eq_false_iff_not] at hok
    have hp : pmpAllowRange (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) a 1 PMP_W = true := hok.1.1.1
    have hu : ¬ (UART0_BASE < a ∧ a < UART0_BASE + 8#64) := fun hc =>
      hok.1.1.2.elim (fun hn => hn (BitVec.le_of_lt hc.1)) (fun hn => hn hc.2)
    unfold storeByteSecure
    rw [view_mstate hMp]
    simp [hp, hok.1.2, hu, hok.2]
  have ha' : readRegSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) s + i.signExtend 64 = a := ha
  have ht : readRegSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) t = getReg r t := rfl
  have hf := stepSecure_fetch (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
    (satp := satp) (cause := cause) (c := c) (u := u) (aux := aux) h
  unfold stepSecure SecureState.stopped
  simp only [hf.2, Bool.not_true, hf.1, ha', ht, hstore]
  simp

private theorem step_sb_uart {s t : BitVec 5} {i : BitVec 12} (h : Fetches m pc (.sb s t i))
    (ha : getReg r s + i.signExtend 64 = UART0_BASE) (hMp : ms.getLsbD 17 = false) :
    stepSecure (mstate pc r m epc ms tvec tval satp cause c u aux) =
      mstate (pc + 4#64) r m epc ms tvec tval satp cause (c + 1) (u ++ [(getReg r t).extractLsb' 0 8]) aux := by
  have hstore : storeByteSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) UART0_BASE
      ((getReg r t).extractLsb' 0 8) =
      some (mstate pc r m epc ms tvec tval satp cause (c + 1) (u ++ [(getReg r t).extractLsb' 0 8]) aux) := by
    have hp : pmpAllowRange (mstate 0 (fun _ => 0) (fun _ => 0) 0 0 0 0 0 0 0 [] {}) UART0_BASE 1 PMP_W = true := by
      decide +kernel
    have hp' : pmpAllowRange (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) UART0_BASE 1 PMP_W = true := hp
    unfold storeByteSecure
    rw [view_mstate hMp]
    simp [hp']
  have ha' : readRegSecure (mstate pc r m epc ms tvec tval satp cause (c + 1) u aux) s + i.signExtend 64 = UART0_BASE := ha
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

end Instructions

/-! ### The handler, decoded -/

/-- The handler of the superopt ROM (`0x74..0x124`), as decoded instructions.
    `x5 = t0`, `x6 = t1`, `x10 = a0`, `x11 = a1`, `x17 = a7`. -/
private structure HandlerCode (m : BitVec 64 → BitVec 8) : Prop where
  at74 : Fetches m 0x80000074#64 (.csrrs 5#5 0#5 CSR_MCAUSE)
  at78 : Fetches m 0x80000078#64 (.addi 5#5 5#5 0xFF8#12)       -- mcause - 8
  at7C : Fetches m 0x8000007C#64 (.bne 5#5 0#5 124#13)          -- not an ECALL: check_fault
  at80 : Fetches m 0x80000080#64 (.csrrs 5#5 0#5 CSR_MEPC)
  at84 : Fetches m 0x80000084#64 (.addi 5#5 5#5 4#12)
  at88 : Fetches m 0x80000088#64 (.csrrw 0#5 5#5 CSR_MEPC)
  at8C : Fetches m 0x8000008C#64 (.auipc 5#5 1#20)              -- t0 = 0x8000108C
  at90 : Fetches m 0x80000090#64 (.addi 6#5 17#5 0xFFF#12)      -- a7 - SYS_UART_PUTC
  at94 : Fetches m 0x80000094#64 (.bne 6#5 0#5 36#13)           -- check_otp
  at98 : Fetches m 0x80000098#64 (.lbu 5#5 5#5 0xF84#12)        -- capability mask
  at9C : Fetches m 0x8000009C#64 (.andi 5#5 5#5 1#12)
  atA0 : Fetches m 0x800000A0#64 (.beq 5#5 0#5 80#13)           -- eperm
  atA4 : Fetches m 0x800000A4#64 (.lui 5#5 0x10000#20)
  atA8 : Fetches m 0x800000A8#64 (.sb 5#5 10#5 0#12)            -- UART := a0
  atAC : Fetches m 0x800000AC#64 (.addi 10#5 0#5 0#12)
  atB0 : Fetches m 0x800000B0#64 (.addi 5#5 0#5 0#12)           -- ecall_ret_t0
  atB4 : Fetches m 0x800000B4#64 .mret
  atB8 : Fetches m 0x800000B8#64 (.addi 6#5 6#5 0xFFF#12)       -- check_otp: a7 - SYS_OTP_SEAL
  atBC : Fetches m 0x800000BC#64 (.bne 6#5 0#5 52#13)           -- eperm
  atC0 : Fetches m 0x800000C0#64 (.lbu 6#5 5#5 0xF84#12)        -- capability mask
  atC4 : Fetches m 0x800000C4#64 (.andi 6#5 6#5 2#12)
  atC8 : Fetches m 0x800000C8#64 (.beq 6#5 0#5 40#13)           -- eperm
  atCC : Fetches m 0x800000CC#64 (.lbu 6#5 5#5 0xF84#12)        -- capability mask
  atD0 : Fetches m 0x800000D0#64 (.andi 6#5 6#5 0xFFD#12)       -- remove CAP_OTP_SEAL
  atD4 : Fetches m 0x800000D4#64 (.sb 5#5 6#5 0xF84#12)
  atD8 : Fetches m 0x800000D8#64 (.lbu 6#5 5#5 0xF7C#12)        -- pad byte
  atDC : Fetches m 0x800000DC#64 (.sb 5#5 0#5 0xF7C#12)         -- pad := 0
  atE0 : Fetches m 0x800000E0#64 (.andi 10#5 10#5 0x0FF#12)
  atE4 : Fetches m 0x800000E4#64 (.xor 10#5 10#5 6#5)
  atE8 : Fetches m 0x800000E8#64 (.addi 6#5 0#5 0#12)           -- ecall_scrub_t1
  atEC : Fetches m 0x800000EC#64 (.jal 0#5 (-60#21))            -- ecall_ret_t0
  atF0 : Fetches m 0x800000F0#64 (.addi 10#5 0#5 0xFFF#12)      -- eperm
  atF4 : Fetches m 0x800000F4#64 (.jal 0#5 (-12#21))            -- ecall_scrub_t1
  atF8 : Fetches m 0x800000F8#64 (.addi 5#5 5#5 3#12)           -- check_fault: mcause - 5
  atFC : Fetches m 0x800000FC#64 (.bne 5#5 0#5 40#13)           -- not a load fault: halt_loop
  at100 : Fetches m 0x80000100#64 (.lui 10#5 0x10000#20)
  at104 : Fetches m 0x80000104#64 (.addi 11#5 0#5 0x05F#12)     -- '_'
  at108 : Fetches m 0x80000108#64 (.sb 10#5 11#5 0#12)
  at10C : Fetches m 0x8000010C#64 (.addi 11#5 0#5 0x04F#12)     -- 'O'
  at110 : Fetches m 0x80000110#64 (.sb 10#5 11#5 0#12)
  at114 : Fetches m 0x80000114#64 (.addi 11#5 0#5 0x04B#12)     -- 'K'
  at118 : Fetches m 0x80000118#64 (.sb 10#5 11#5 0#12)
  at11C : Fetches m 0x8000011C#64 (.addi 11#5 0#5 0x00A#12)     -- newline
  at120 : Fetches m 0x80000120#64 (.sb 10#5 11#5 0#12)
  at124 : Fetches m 0x80000124#64 .wfi                          -- halt_loop

private theorem handlerCode_of_romLoaded {m : BitVec 64 → BitVec 8} (h : RomLoaded m) :
    HandlerCode m := by
  have at_ : ∀ (i : Fin bootMicrokernelSuperoptRom.length) (pc : BitVec 64) (instr : Instr),
      MROM_BASE + BitVec.ofNat 64 (4 * i.val) = pc → fetchOk pc = true →
      decode bootMicrokernelSuperoptRom[i] = instr → Fetches m pc instr := by
    intro i pc instr hpc hok hdec
    exact ⟨hok, by rw [← hpc, h i]; exact hdec⟩
  constructor
  · exact at_ ⟨29, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨30, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨31, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨32, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨33, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨34, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨35, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨36, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨37, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨38, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨39, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨40, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨41, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨42, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨43, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨44, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨45, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨46, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨47, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨48, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨49, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨50, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨51, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨52, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨53, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨54, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨55, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨56, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨57, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨58, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨59, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨60, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨61, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨62, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨63, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨64, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨65, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨66, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨67, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨68, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨69, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨70, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨71, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨72, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)
  · exact at_ ⟨73, by decide⟩ _ _ (by decide) (by decide +kernel) (by decide +kernel)

/-! ### Running the handler, block by block -/

private theorem runSecure_succ {n : Nat} {s s' : SecureState} (h : stepSecure s = s') :
    runSecure (n + 1) s = runSecure n s' := by
  rw [← h]; rfl

/-- Run one instruction symbolically and tidy the new state. -/
local macro "step " h:term : tactic =>
  `(tactic| (
    rw [runSecure_succ $h]
    simp only [getReg, setReg_apply, setReg_setReg, BitVec.reduceAdd,
      BitVec.reduceSignExtend, BitVec.reduceAppend, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.add_assoc, Nat.reduceAdd]))

/-- Compute the address of a load or store from the register values. -/
local macro "address" : tactic =>
  `(tactic| simp [getReg, setReg_apply, VAULT_CAP_ADDR, VAULT_OTP_ADDR, UART0_BASE])

private theorem capByte_without_otp : ∀ caps : BitVec 8,
    (caps.zeroExtend 64 &&& 0xFFFFFFFFFFFFFFFD#64).extractLsb' 0 8 = caps &&& ~~~CAP_OTP_SEAL := by
  decide +kernel

section Blocks

variable {epc ms tvec tval satp cause : BitVec 64} {r : BitVec 5 → BitVec 64}
  {m : BitVec 64 → BitVec 8} {c : Nat} {u : List (BitVec 8)} {aux : Stage3Aux}

/-- `0x74..0x90`: check `mcause`, advance `mepc`, load the vault pointer, start decoding `a7`. -/
private theorem run_entry (h : HandlerCode m) (h8 : cause = 8#64) (n : Nat) :
    runSecure (n + 8) (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      runSecure n (mstate 0x80000094#64
        (setReg (setReg r 5#5 0x8000108C#64) 6#5 (r 17#5 + 0xFFFFFFFFFFFFFFFF#64))
        m (legalEpc (epc + 4#64)) ms tvec tval satp cause (c + 8) u aux) := by
  subst h8
  step (step_read_mcause h.at74)
  step (step_addi h.at78)
  step (step_bne h.at7C)
  step (step_read_mepc h.at80)
  step (step_addi h.at84)
  step (step_write_mepc h.at88)
  step (step_auipc h.at8C)
  step (step_addi h.at90)

/-- `0xB0..0xB4` (`ecall_ret_t0`): clear `t0` and return to user mode. -/
private theorem run_return (h : HandlerCode m) (hMpp : ms.extractLsb' 11 2 = PRIV_U) :
    runSecure 2 (mstate 0x800000B0#64 r m epc ms tvec tval satp cause c u aux) =
      { mstate (legalEpc epc) (setReg r 5#5 0#64) m epc (mstatusMret ms) tvec tval satp cause (c + 2) u aux with
          privMode := PRIV_U } := by
  step (step_addi h.atB0)
  rw [runSecure_succ (step_mret h.atB4), hMpp]
  rfl

/-- `0xE8..0xEC` (`ecall_scrub_t1`), then `run_return`: clear `t1` and `t0` and return. -/
private theorem run_scrub_return (h : HandlerCode m) (hMpp : ms.extractLsb' 11 2 = PRIV_U) :
    runSecure 4 (mstate 0x800000E8#64 r m epc ms tvec tval satp cause c u aux) =
      { mstate (legalEpc epc) (setReg (setReg r 6#5 0#64) 5#5 0#64) m epc (mstatusMret ms) tvec tval satp cause
          (c + 4) u aux with privMode := PRIV_U } := by
  step (step_addi h.atE8)
  step (step_jump h.atEC)
  exact run_return h hMpp

/-- `0xF0..0xF4` (`eperm`), then `run_scrub_return`: return -1. -/
private theorem run_eperm (h : HandlerCode m) (hMpp : ms.extractLsb' 11 2 = PRIV_U) :
    runSecure 6 (mstate 0x800000F0#64 r m epc ms tvec tval satp cause c u aux) =
      { mstate (legalEpc epc) (setReg (setReg (setReg r 10#5 (-1#64)) 6#5 0#64) 5#5 0#64) m epc
          (mstatusMret ms) tvec tval satp cause (c + 6) u aux with privMode := PRIV_U } := by
  step (step_addi h.atF0)
  step (step_jump h.atF4)
  exact run_scrub_return h hMpp

private theorem legalEpc_legalEpc (v : BitVec 64) : legalEpc (legalEpc v) = legalEpc v := by
  rw [legalEpc, legalEpc, BitVec.and_assoc, BitVec.and_self]

/-- The state after `mret` is `returnToUser` of the state at handler entry. -/
private theorem returnToUser_mstate {r' : BitVec 5 → BitVec 64} {v : BitVec 64} {k : Nat}
    (h10 : r' 10#5 = v) (h5 : r' 5#5 = 0#64) (h6 : r' 6#5 = 0#64)
    (hOther : ∀ i, i ≠ 5#5 → i ≠ 6#5 → i ≠ 10#5 → r' i = r i) :
    { mstate (legalEpc (legalEpc (epc + 4#64))) r' m (legalEpc (epc + 4#64)) (mstatusMret ms) tvec tval satp
        cause (c + k) u aux with privMode := PRIV_U } =
      returnToUser (mstate HANDLER_ENTRY r m epc ms tvec tval satp cause c u aux) v k := by
  simp only [returnToUser, writeRegSecure, legalEpc_legalEpc, BitVec.reduceBEq, Bool.false_eq_true,
    ↓reduceIte]
  congr 1
  funext i
  by_cases i6 : i = 6#5
  · subst i6; simpa using h6
  · by_cases i5 : i = 5#5
    · subst i5; simpa using h5
    · by_cases i10 : i = 10#5
      · subst i10; simpa using h10
      · simpa [i5, i6, i10] using hOther i i5 i6 i10

/-! ### The five outcomes -/

private theorem run_putc (h : HandlerCode m) (h8 : cause = 8#64) (hMp : ms.getLsbD 17 = false)
    (hMpp : ms.extractLsb' 11 2 = PRIV_U) (h7 : r 17#5 = 1#64)
    (hCap : ((m VAULT_CAP_ADDR).zeroExtend 64 &&& 1#64 == 0#64) = false) :
    runSecure 17 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      returnToUser (mstate 0x80000074#64 r m epc ms tvec tval satp cause c
        (u ++ [(r 10#5).extractLsb' 0 8]) aux) 0#64 17 := by
  rw [show (17 : Nat) = 9 + 8 from rfl, run_entry h h8, h7]
  step (step_bne h.at94)
  step (step_lbu h.at98 VAULT_CAP_ADDR (by address) (by decide +kernel) hMp)
  step (step_andi h.at9C)
  step (step_beq h.atA0)
  simp only [hCap, Bool.false_eq_true, ↓reduceIte]
  step (step_lui h.atA4)
  step (step_sb_uart h.atA8 (by address) hMp)
  step (step_addi h.atAC)
  rw [run_return h hMpp]
  exact returnToUser_mstate rfl rfl rfl (by intro i h5 h6 h10; simp [setReg, h5, h6, h10])

private theorem run_putc_denied (h : HandlerCode m) (h8 : cause = 8#64) (hMp : ms.getLsbD 17 = false)
    (hMpp : ms.extractLsb' 11 2 = PRIV_U) (h7 : r 17#5 = 1#64)
    (hCap : ((m VAULT_CAP_ADDR).zeroExtend 64 &&& 1#64 == 0#64) = true) :
    runSecure 18 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      returnToUser (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) (-1#64) 18 := by
  rw [show (18 : Nat) = 10 + 8 from rfl, run_entry h h8, h7]
  step (step_bne h.at94)
  step (step_lbu h.at98 VAULT_CAP_ADDR (by address) (by decide +kernel) hMp)
  step (step_andi h.at9C)
  step (step_beq h.atA0)
  simp only [hCap, ↓reduceIte]
  rw [run_eperm h hMpp]
  exact returnToUser_mstate rfl rfl rfl (by intro i h5 h6 h10; simp [setReg, h5, h6, h10])

private theorem run_seal (h : HandlerCode m) (m1 m2 : BitVec 64 → BitVec 8)
    (hm1 : m1 = writeByte m VAULT_CAP_ADDR (m VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL))
    (hm2 : m2 = writeByte m1 VAULT_OTP_ADDR 0#8) (h1 : HandlerCode m1) (h2 : HandlerCode m2)
    (h8 : cause = 8#64) (hMp : ms.getLsbD 17 = false) (hMpp : ms.extractLsb' 11 2 = PRIV_U) (h7 : r 17#5 = 2#64)
    (hCap : ((m VAULT_CAP_ADDR).zeroExtend 64 &&& 2#64 == 0#64) = false) :
    runSecure 25 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      returnToUser (mstate 0x80000074#64 r m2 epc ms tvec tval satp cause c u aux)
        ((r 10#5 &&& 0xFF#64) ^^^ (m VAULT_OTP_ADDR).zeroExtend 64) 25 := by
  have hPad : m1 VAULT_OTP_ADDR = m VAULT_OTP_ADDR := by
    subst hm1; simp [writeByte, VAULT_CAP_ADDR, VAULT_OTP_ADDR]
  rw [show (25 : Nat) = 17 + 8 from rfl, run_entry h h8, h7]
  step (step_bne h.at94)
  step (step_addi h.atB8)
  step (step_bne h.atBC)
  step (step_lbu h.atC0 VAULT_CAP_ADDR (by address) (by decide +kernel) hMp)
  step (step_andi h.atC4)
  step (step_beq h.atC8)
  simp only [hCap, Bool.false_eq_true, ↓reduceIte]
  step (step_lbu h.atCC VAULT_CAP_ADDR (by address) (by decide +kernel) hMp)
  step (step_andi h.atD0)
  step (step_sb h.atD4 VAULT_CAP_ADDR (by address) (by decide +kernel) hMp)
  rw [capByte_without_otp, ← hm1]
  step (step_lbu h1.atD8 VAULT_OTP_ADDR (by address) (by decide +kernel) hMp)
  step (step_sb h1.atDC VAULT_OTP_ADDR (by address) (by decide +kernel) hMp)
  rw [show (0#64 : BitVec 64).extractLsb' 0 8 = 0#8 from rfl, ← hm2, hPad]
  step (step_andi h2.atE0)
  step (step_xor h2.atE4)
  rw [run_scrub_return h2 hMpp]
  exact returnToUser_mstate rfl rfl rfl (by intro i h5 h6 h10; simp [setReg, h5, h6, h10])

private theorem run_seal_denied (h : HandlerCode m) (h8 : cause = 8#64) (hMp : ms.getLsbD 17 = false)
    (hMpp : ms.extractLsb' 11 2 = PRIV_U) (h7 : r 17#5 = 2#64)
    (hCap : ((m VAULT_CAP_ADDR).zeroExtend 64 &&& 2#64 == 0#64) = true) :
    runSecure 20 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      returnToUser (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) (-1#64) 20 := by
  rw [show (20 : Nat) = 12 + 8 from rfl, run_entry h h8, h7]
  step (step_bne h.at94)
  step (step_addi h.atB8)
  step (step_bne h.atBC)
  step (step_lbu h.atC0 VAULT_CAP_ADDR (by address) (by decide +kernel) hMp)
  step (step_andi h.atC4)
  step (step_beq h.atC8)
  simp only [hCap, ↓reduceIte]
  rw [run_eperm h hMpp]
  exact returnToUser_mstate rfl rfl rfl (by intro i h5 h6 h10; simp [setReg, h5, h6, h10])

private theorem run_unknown (h : HandlerCode m) (h8 : cause = 8#64)
    (hMpp : ms.extractLsb' 11 2 = PRIV_U)
    (h1 : r 17#5 ≠ 1#64) (h2 : r 17#5 ≠ 2#64) :
    runSecure 17 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      returnToUser (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) (-1#64) 17 := by
  have hne1 : (r 17#5 + 0xFFFFFFFFFFFFFFFF#64 == 0#64) = false := beq_false_of_ne fun he =>
    h1 (by have := congrArg (· + 1#64) he; simpa [BitVec.add_assoc] using this)
  have hne2 : (r 17#5 + 0xFFFFFFFFFFFFFFFE#64 == 0#64) = false := beq_false_of_ne fun he =>
    h2 (by have := congrArg (· + 2#64) he; simpa [BitVec.add_assoc] using this)
  rw [show (17 : Nat) = 9 + 8 from rfl, run_entry h h8]
  step (step_bne h.at94)
  simp only [hne1, Bool.false_eq_true, ↓reduceIte]
  step (step_addi h.atB8)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  step (step_bne h.atBC)
  simp only [hne2, Bool.false_eq_true, ↓reduceIte]
  rw [run_eperm h hMpp]
  exact returnToUser_mstate rfl rfl rfl (by intro i h5 h6 h10; simp [setReg, h5, h6, h10])

/-- `0x74..0x7C`, then `0xF8..0xFC`: not an `ecall`. -/
private theorem run_entry_fault (h : HandlerCode m) (h8 : cause ≠ 8#64) (n : Nat) :
    runSecure (n + 5) (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      runSecure n (mstate (if cause + 0xFFFFFFFFFFFFFFFB#64 == 0#64 then 0x80000100#64 else 0x80000124#64)
        (setReg r 5#5 (cause + 0xFFFFFFFFFFFFFFFB#64)) m epc ms tvec tval satp cause (c + 5) u aux) := by
  have hne : (cause + 0xFFFFFFFFFFFFFFF8#64 == 0#64) = false := beq_false_of_ne fun he =>
    h8 (by have := congrArg (· + 8#64) he; simpa [BitVec.add_assoc] using this)
  step (step_read_mcause h.at74)
  step (step_addi h.at78)
  step (step_bne h.at7C)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  step (step_addi h.atF8)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  step (step_bne h.atFC)

private theorem run_load_fault (h : HandlerCode m) (h5 : cause = 5#64) (hMp : ms.getLsbD 17 = false) :
    ∃ r', runSecure 15 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      { mstate 0x80000128#64 r' m epc ms tvec tval satp cause (c + 15)
          (u ++ [0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8]) aux with halted := true } := by
  subst h5
  rw [show (15 : Nat) = 10 + 5 from rfl, run_entry_fault h (by decide)]
  simp only [BitVec.reduceAdd, BitVec.reduceBEq, ↓reduceIte]
  step (step_lui h.at100)
  step (step_addi h.at104)
  step (step_sb_uart h.at108 (by address) hMp)
  step (step_addi h.at10C)
  step (step_sb_uart h.at110 (by address) hMp)
  step (step_addi h.at114)
  step (step_sb_uart h.at118 (by address) hMp)
  step (step_addi h.at11C)
  step (step_sb_uart h.at120 (by address) hMp)
  rw [runSecure_succ (step_wfi h.at124)]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private theorem run_other_trap (h : HandlerCode m) (h8 : cause ≠ 8#64) (h5 : cause ≠ 5#64) :
    ∃ r', runSecure 6 (mstate 0x80000074#64 r m epc ms tvec tval satp cause c u aux) =
      { mstate 0x80000128#64 r' m epc ms tvec tval satp cause (c + 6) u aux with halted := true } := by
  have hne : (cause + 0xFFFFFFFFFFFFFFFB#64 == 0#64) = false := beq_false_of_ne fun he =>
    h5 (by have := congrArg (· + 5#64) he; simpa [BitVec.add_assoc] using this)
  rw [show (6 : Nat) = 1 + 5 from rfl, run_entry_fault h h8]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [runSecure_succ (step_wfi h.at124)]
  exact ⟨_, rfl⟩

end Blocks

/-! ### The combined theorem -/

/-- User mode and the handler cannot overwrite the ROM: a write outside `0x8000_0000..0x8000_0FFF`
    leaves it loaded. -/
theorem RomLoaded.of_eq_on_rom {m m' : BitVec 64 → BitVec 8} (h : RomLoaded m)
    (hEq : ∀ a, inMModeRom a = true → m' a = m a) : RomLoaded m' := by
  intro i
  rw [← h i]
  have hi : i.val < 1024 := Nat.lt_trans i.isLt (by decide)
  have hIn : ∀ j : Nat, j < 4 →
      inMModeRom (MROM_BASE + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) = true := by
    intro j hj
    simp only [inMModeRom, MROM_BASE, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have h0 := hEq _ (hIn 0 (by decide))
  simp only [BitVec.add_zero] at h0
  simp only [readU32, h0, hEq _ (hIn 1 (by decide)), hEq _ (hIn 2 (by decide)), hEq _ (hIn 3 (by decide))]

private theorem capBit_uart : ∀ caps : BitVec 8,
    (caps.zeroExtend 64 &&& 1#64 == 0#64) = !((caps &&& CAP_UART_PUTC) != 0#8) := by
  decide +kernel

private theorem capBit_otp : ∀ caps : BitVec 8,
    (caps.zeroExtend 64 &&& 2#64 == 0#64) = !((caps &&& CAP_OTP_SEAL) != 0#8) := by
  decide +kernel

/-- **The ROM handler is the model.** From any state in which the superopt ROM has just trapped into
    its handler because of an `ecall` in user mode, the ROM words run for exactly
    `(ecallOutcome st).cycles` clock cycles (17 to 25) and then the complete machine state, every
    register, memory byte, CSR, UART byte and the cycle counter included, is `handleEcallModel st`.

    `st` is otherwise arbitrary, so this covers every value of `a7` and every capability mask: the
    five values of `EcallOutcome` are all there are.

    `HandlerEntry` contains `mstatus.MPRV = 0`: the handler reads the vault with the rights of M-mode. -/
theorem superopt_handler_refines_model (st : SecureState) (h : HandlerEntry st)
    (hCause : st.mcause = CAUSE_ECALL_U) :
    runSecure (ecallOutcome st).cycles st = handleEcallModel st := by
  obtain ⟨pc, r, m, cfg, a0, a1, a2, a3, ms, tvec, epc, cause, tval, satp, c, priv, u, hlt, trp, aux⟩ := st
  obtain ⟨hPc, hPriv, hMpp, hHalt, hTrap, hMprv, ⟨hp0, hp1, hp2, hp3, hp4⟩, hRom⟩ := h
  dsimp only at hPc hPriv hMpp hMprv hHalt hTrap hCause hp0 hp1 hp2 hp3 hp4 hRom
  subst hPc hPriv hCause hHalt hTrap hp0 hp1 hp2 hp3 hp4
  have hCode := handlerCode_of_romLoaded hRom
  have hRomWrite : ∀ (m' : BitVec 64 → BitVec 8) (a : BitVec 64) (v : BitVec 8), RomLoaded m' →
      inMModeRom a = false → RomLoaded (writeByte m' a v) := fun m' a v h ha =>
    h.of_eq_on_rom fun b hb => by
      have hne : (b == a) = false := beq_false_of_ne (by rintro rfl; rw [ha] at hb; cases hb)
      simp [writeByte, hne]
  have hRom1 := hRomWrite m VAULT_CAP_ADDR (m VAULT_CAP_ADDR &&& ~~~CAP_OTP_SEAL) hRom (by decide)
  have hRom2 := hRomWrite _ VAULT_OTP_ADDR 0#8 hRom1 (by decide)
  have hUart := capBit_uart (m VAULT_CAP_ADDR)
  have hOtp := capBit_otp (m VAULT_CAP_ADDR)
  -- the model evaluated in each of its five cases, next to the run of the ROM words
  unfold handleEcallModel
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, ecallOutcome, readRegSecure,
    BitVec.reduceBEq, Bool.false_eq_true, SYS_UART_PUTC, SYS_OTP_SEAL, beq_iff_eq, HANDLER_ENTRY]
  by_cases h1 : r 17#5 = 1#64
  · simp only [h1, ↓reduceIte]
    cases hc : (m VAULT_CAP_ADDR &&& CAP_UART_PUTC) != 0#8 <;> rw [hc] at hUart
    · exact run_putc_denied hCode rfl hMprv hMpp h1 hUart
    · exact run_putc hCode rfl hMprv hMpp h1 hUart
  · by_cases h2 : r 17#5 = 2#64
    · simp only [h2, ↓reduceIte, BitVec.reduceEq]
      cases hc : (m VAULT_CAP_ADDR &&& CAP_OTP_SEAL) != 0#8 <;> rw [hc] at hOtp
      · exact run_seal_denied hCode rfl hMprv hMpp h2 hOtp
      · exact run_seal hCode _ _ rfl rfl (handlerCode_of_romLoaded hRom1)
          (handlerCode_of_romLoaded hRom2) rfl hMprv hMpp h2 hOtp
    · simp only [h1, h2, ↓reduceIte]
      exact run_unknown hCode rfl hMpp h1 h2

private theorem runSecure_halted (n : Nat) (st : SecureState) (h : st.halted = true) :
    runSecure n st = st := by
  induction n with
  | zero => rfl
  | succ k ih => rw [runSecure_succ (show stepSecure st = st by unfold stepSecure SecureState.stopped; simp [h]), ih]

theorem runSecure_add (m n : Nat) (st : SecureState) :
    runSecure (m + n) st = runSecure n (runSecure m st) := by
  induction m generalizing st with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add]; exact ih (stepSecure st)

/-- **Every other trap ends the run.** If user mode trapped for any reason but `ecall`, the ROM
    halts within 15 clock cycles, still in machine mode, and never returns to user mode. It changes
    no memory. It prints `"_OK\n"` if the trap was a load access fault and nothing otherwise, so the
    output does not depend on the vault. Together with `superopt_handler_refines_model` this covers
    every trap from user mode.

    `HandlerEntry` contains `mstatus.MPRV = 0`: the handler prints with the rights of M-mode. -/
theorem superopt_handler_halts_on_fault (st : SecureState) (h : HandlerEntry st)
    (hCause : st.mcause ≠ CAUSE_ECALL_U) (n : Nat) :
    let st' := runSecure (15 + n) st
    st'.halted = true ∧ st'.privMode = PRIV_M ∧ st'.mem = st.mem ∧
    st'.uartTx = st.uartTx ++
      (if st.mcause = CAUSE_LOAD_FAULT then [0x5F#8, 0x4F#8, 0x4B#8, 0x0A#8] else []) := by
  obtain ⟨pc, r, m, cfg, a0, a1, a2, a3, ms, tvec, epc, cause, tval, satp, c, priv, u, hlt, trp, aux⟩ := st
  obtain ⟨hPc, hPriv, _, hHalt, hTrap, hMprv, ⟨hp0, hp1, hp2, hp3, hp4⟩, hRom⟩ := h
  dsimp only at hPc hPriv hMprv hHalt hTrap hCause hp0 hp1 hp2 hp3 hp4 hRom ⊢
  subst hPc hPriv hHalt hTrap hp0 hp1 hp2 hp3 hp4
  have hCode := handlerCode_of_romLoaded hRom
  by_cases h5 : cause = CAUSE_LOAD_FAULT
  · obtain ⟨r', hr⟩ := run_load_fault (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
      (satp := satp) (c := c) (u := u) (aux := aux) hCode h5 hMprv
    rw [runSecure_add, HANDLER_ENTRY, hr, runSecure_halted _ _ rfl]
    simp [h5]
  · obtain ⟨r', hr⟩ := run_other_trap (r := r) (epc := epc) (ms := ms) (tvec := tvec) (tval := tval)
      (satp := satp) (c := c) (u := u) (aux := aux) hCode hCause h5
    rw [show 15 + n = 6 + (9 + n) by omega, runSecure_add, HANDLER_ENTRY, hr, runSecure_halted _ _ rfl]
    simp [h5]

/-! ### From reset to user mode, and from user mode into the handler -/

/-- The superopt ROM runs a user program: it is loaded, its handler is installed, the Stage-1 PMP is
    active, `mstatus.MPRV` is 0 (M-mode loads and stores with its own rights), and the machine is
    either in user mode or at the handler entry after a trap from user mode. This is an invariant of
    `stepMicrokernel` (`SuperoptReady.step`), and every boot reaches it (`superopt_boot_is_ready`). -/
structure SuperoptReady (st : SecureState) : Prop where
  pmp     : stage1PmpActive st
  rom     : RomLoaded st.mem
  mtvec   : st.mtvec = HANDLER_ENTRY
  halted  : st.halted = false
  trapped : st.trapped = false
  mprv    : st.mstatus.getLsbD 17 = false
  mode    : st.privMode = PRIV_U ∨
    (st.privMode = PRIV_M ∧ st.pc = HANDLER_ENTRY ∧ st.mstatus.extractLsb' 11 2 = PRIV_U)

/-- A `SuperoptReady` state in machine mode satisfies the hypotheses of the two handler theorems,
    `MPRV = 0` included. -/
theorem SuperoptReady.handlerEntry {st : SecureState} (h : SuperoptReady st)
    (hM : st.privMode = PRIV_M) : HandlerEntry st := by
  rcases h.mode with hU | ⟨_, hPc, hMpp⟩
  · rw [hM] at hU; exact absurd hU (by decide)
  · exact ⟨hPc, hM, hMpp, h.halted, h.trapped, h.mprv, h.pmp, h.rom⟩

private theorem csrPriv_of_min (ms : BitVec 64) {csr : BitVec 12} (h : PRIV_U < csrMinPriv csr) :
    PRIV_U < csrPriv ms csr := by
  unfold csrPriv; split
  · decide
  · exact h

/-- The machine runs, and if it is in M-mode then because of a trap from user mode. -/
private def Running (st : SecureState) : Prop :=
  st.halted = false ∧ st.trapped = false ∧
    (st.privMode = PRIV_M → st.mstatus.extractLsb' 11 2 = PRIV_U) ∧ st.mstatus.getLsbD 17 = false

private theorem mpp_after_user_trap (ms : BitVec 64) :
    (mstatusTrap ms PRIV_U).extractLsb' 11 2 = PRIV_U := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp [mstatusTrap, PRIV_U]

private theorem mprv_after_trap (ms : BitVec 64) (p : BitVec 2) (h : ms.getLsbD 17 = false) :
    (mstatusTrap ms p).getLsbD 17 = false := by
  have h' : ms[17] = false := h
  unfold mstatusTrap
  simp [h']

private theorem mprv_after_mret (ms : BitVec 64) (h : ms.getLsbD 17 = false) :
    (mstatusMret ms).getLsbD 17 = false := by
  have h' : ms[17] = false := h
  unfold mstatusMret
  dsimp only
  split <;> simp [h']

private theorem running_trap {s : SecureState} (hT : s.mtvec ≠ 0#64) (hH : s.halted = false)
    (hTr : s.trapped = false) (hU : s.privMode = PRIV_U) (hMp : s.mstatus.getLsbD 17 = false)
    (cause tval : BitVec 64) :
    Running (trapSecure s cause tval) := by
  unfold trapSecure
  simp only [bne_iff_ne, ne_eq, hT, not_false_eq_true, ↓reduceIte, hU]
  exact ⟨hH, hTr, fun _ => mpp_after_user_trap _, mprv_after_trap _ _ hMp⟩

private theorem running_user {s : SecureState} (hH : s.halted = false) (hTr : s.trapped = false)
    (hU : s.privMode = PRIV_U) (hMp : s.mstatus.getLsbD 17 = false) : Running s :=
  ⟨hH, hTr, fun hM => absurd (hU.symm.trans hM) (by decide), hMp⟩

private theorem running_writeReg {s : SecureState} (hH : s.halted = false) (hTr : s.trapped = false)
    (hU : s.privMode = PRIV_U) (hMp : s.mstatus.getLsbD 17 = false) (r : BitVec 5) (v p : BitVec 64) :
    Running { writeRegSecure s r v with pc := p } := by
  apply running_user <;> (dsimp only; unfold writeRegSecure; split <;> assumption)

/-- One user-mode instruction leaves the machine running, and if it traps then `mstatus.MPP` records
    user mode. -/
private theorem running_after_user_step (st : SecureState) (hU : st.privMode = PRIV_U)
    (hH : st.halted = false) (hTr : st.trapped = false) (hT : st.mtvec ≠ 0#64)
    (hMp : st.mstatus.getLsbD 17 = false) : Running (stepSecure st) := by
  have trap := @running_trap (noRetire { st with mcycle := st.mcycle + 1 }) hT hH hTr hU hMp
  have reg := @running_writeReg { st with mcycle := st.mcycle + 1 } hH hTr hU hMp
  have same : ∀ p, Running { st with mcycle := st.mcycle + 1, pc := p } :=
    fun p => running_user hH hTr hU hMp
  unfold stepSecure
  rw [ite_eq_right (by simp [SecureState.stopped, hH])]
  split
  · exact running_trap hT hH hTr hU hMp _ _
  · dsimp only
    generalize decode (readU32 st.mem st.pc) = insn
    cases insn with
    | jal _ _ | jalr _ _ _ =>
      dsimp only
      split
      · exact trap _ _
      · exact reg _ _ _
    | beq _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
      dsimp only
      split
      · exact trap _ _
      · exact same _
    | lb _ _ _ | lbu _ _ _ | lh _ _ _ | lhu _ _ _ | lw _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only
      split
      · exact reg _ _ _
      · exact trap _ _
    | sb _ _ _ =>
      dsimp only
      split
      · rename_i st2 hs
        unfold storeByteSecure at hs
        split at hs
        · cases hs
        · split at hs
          · cases hs; exact running_user hH hTr hU hMp
          · split at hs
            · cases hs; exact running_user hH hTr hU hMp
            · split at hs
              · cases hs; exact running_user hH hTr hU hMp
              · cases hs
      · exact trap _ _
    | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
      dsimp only
      split
      · exact running_user hH hTr hU hMp
      · exact trap _ _
    | csrrw rd rs1 csr | csrrwi rd rs1 csr =>
      dsimp only
      split
      · exact trap _ _
      · rename_i hok
        rw [writeCsrSecure_umode_noop _ csr _ (fun hlt => hok (by simp [hU, csrPriv_of_min st.mstatus hlt]))]
        exact reg _ _ _
    | csrrs rd rs1 csr | csrrc rd rs1 csr | csrrsi rd rs1 csr | csrrci rd rs1 csr =>
      dsimp only
      split
      · exact trap _ _
      · rename_i hok
        split
        · rw [writeCsrSecure_umode_noop _ csr _ (fun hlt => hok (by simp [hU, csrPriv_of_min st.mstatus hlt]))]
          exact reg _ _ _
        · exact reg _ _ _
    | ecall | ebreak | illegal _ => exact trap _ _
    | wfi =>
      dsimp only
      rw [ite_eq_left (by simp [wfiIllegal, hU])]
      exact trap _ _
    | mret =>
      dsimp only
      rw [ite_eq_left (by rw [hU]; decide)]
      exact trap _ _
    | _ => exact reg _ _ _

/-- `SuperoptReady` is kept by every step of `runMicrokernel`. -/
theorem SuperoptReady.step {st : SecureState} (h : SuperoptReady st) :
    SuperoptReady (stepMicrokernel st) := by
  have hPmp := stepMicrokernel_preserves_stage1Pmp st h.pmp
  have hRom : RomLoaded (stepMicrokernel st).mem := h.rom.of_eq_on_rom fun a ha => by
    have hD : inUData a = false := by
      simp only [inMModeRom, inUData, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at ha ⊢
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left
      simp at ha ⊢
      omega
    rcases stepMicrokernel_vault st h.pmp a hD with h' | ⟨h', _⟩ | ⟨h', _⟩
    · exact h'
    · subst h'; exact absurd ha (by decide)
    · subst h'; exact absurd ha (by decide)
  rcases h.mode with hU | ⟨hM, hPc, hMpp⟩
  · have hStep : stepMicrokernel st = stepSecure st := by simp [stepMicrokernel, hU]
    have hRun := running_after_user_step st hU h.halted h.trapped (by rw [h.mtvec]; decide) h.mprv
    have hTouch := umode_cannot_escalate_or_touch_csrs st hU
    dsimp only at hTouch
    rw [hStep] at hPmp hRom ⊢
    refine ⟨hPmp, hRom, hTouch.2.2.2.2.2.1.trans h.mtvec, hRun.1, hRun.2.1, hRun.2.2.2, ?_⟩
    rcases hTouch.2.2.2.2.2.2.2 with hU' | ⟨_, hM', hPc', _⟩
    · exact Or.inl hU'
    · exact Or.inr ⟨hM', by rw [hPc', h.mtvec]; decide, hRun.2.2.1 hM'⟩
  · by_cases hP : ecallPending st = true
    · have hStep : stepMicrokernel st = handleEcallModel st := by
        simp [stepMicrokernel, hM, hP, PRIV_M, PRIV_U]
      rw [hStep] at hPmp hRom ⊢
      simp only [ecallPending, Bool.and_eq_true, beq_iff_eq] at hP
      have hKeep : ∀ (s : SecureState) (v : BitVec 64) (k : Nat),
          (returnToUser s v k).mtvec = s.mtvec ∧ (returnToUser s v k).halted = s.halted ∧
          (returnToUser s v k).trapped = s.trapped ∧ (returnToUser s v k).privMode = PRIV_U ∧
          (returnToUser s v k).mstatus = mstatusMret s.mstatus := by
        intro s v k; simp [returnToUser, writeRegSecure]
      have hAll : (handleEcallModel st).mtvec = st.mtvec ∧ (handleEcallModel st).halted = st.halted ∧
          (handleEcallModel st).trapped = st.trapped ∧ (handleEcallModel st).privMode = PRIV_U ∧
          (handleEcallModel st).mstatus = mstatusMret st.mstatus := by
        unfold handleEcallModel
        simp only [hP.1.1.1, hP.1.1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        split <;> exact hKeep _ _ _
      exact ⟨hPmp, hRom, hAll.1.trans h.mtvec, hAll.2.1.trans h.halted, hAll.2.2.1.trans h.trapped,
        by rw [hAll.2.2.2.2]; exact mprv_after_mret _ h.mprv, Or.inl hAll.2.2.2.1⟩
    · have hStep : stepMicrokernel st = st := by simp [stepMicrokernel, hM, hP, PRIV_M, PRIV_U]
      rw [hStep]; exact h

/-! ### The machine runs the model -/

/-- Clock cycles of the machine for one step of `runMicrokernel`: one user instruction, or one whole
    syscall. At a trap that is not an `ecall` the model stops, and so does this count. -/
def romSteps (st : SecureState) : Nat :=
  if st.privMode == PRIV_U then 1 else if ecallPending st then (ecallOutcome st).cycles else 0

/-- Clock cycles of the machine for `n` steps of `runMicrokernel`. -/
def romStepsUpTo : Nat → SecureState → Nat
  | 0, _ => 0
  | n + 1, st => romSteps st + romStepsUpTo n (stepMicrokernel st)

private theorem runSecure_romSteps (st : SecureState) (h : SuperoptReady st) :
    runSecure (romSteps st) st = stepMicrokernel st := by
  unfold romSteps stepMicrokernel
  split
  · rfl
  · rename_i hNotU
    have hM : st.privMode = PRIV_M := h.mode.elim (fun hU => absurd (by simp [hU]) hNotU) (·.1)
    split
    · rename_i hP
      simp only [ecallPending, Bool.and_eq_true, beq_iff_eq] at hP
      exact superopt_handler_refines_model st (h.handlerEntry hM) hP.1.1.2
    · rfl

/-- **The machine runs the model.** User instructions, the hardware trap, the handler words and
    `mret`, executed one clock cycle at a time, lead from `st` to every state of `runMicrokernel`.
    `SuperoptReady` contains `mstatus.MPRV = 0`: the handler reads the vault with the rights of M-mode. -/
theorem superopt_rom_runs_model (n : Nat) (st : SecureState) (h : SuperoptReady st) :
    runSecure (romStepsUpTo n st) st = runMicrokernel n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    show runSecure (romSteps st + romStepsUpTo k (stepMicrokernel st)) st = _
    rw [runSecure_add, runSecure_romSteps st h]
    exact ih _ h.step

private theorem SuperoptReady.of_lowEquiv {s1 s2 : SecureState} (h : SuperoptReady s1)
    (hLow : LowEquiv s1 s2) : SuperoptReady s2 where
  pmp := stage1PmpActive_of_lowEquiv hLow h.pmp
  rom := h.rom.of_eq_on_rom fun a ha => by
    refine (hLow.memNonVault a ?_).symm
    simp only [inMModeRom, inVault, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at ha ⊢
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left
    simp at ha ⊢
    omega
  mtvec := hLow.mtvec.symm.trans h.mtvec
  halted := hLow.halted.symm.trans h.halted
  trapped := hLow.trapped.symm.trans h.trapped
  mprv := by rw [← hLow.mstatus]; exact h.mprv
  mode := by rw [← hLow.privMode, ← hLow.pc, ← hLow.mstatus]; exact h.mode

private theorem romSteps_eq_of_lowEquiv {s1 s2 : SecureState} (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR) : romSteps s2 = romSteps s1 := by
  unfold romSteps
  rw [ecallPending_eq_of_lowEquiv hLow, ecallOutcome_eq_of_lowEquiv hLow hCaps, hLow.privMode]

/-- **Noninterference for the ROM words.** The same statement as `roundtrip_ecall_noninterference`,
    about the machine that executes the superopt ROM instead of the model.

    `s1` and `s2` agree outside the vault, have the same capability mask, and, if the run answers a
    `SYS_OTP_SEAL` call, the same pad byte. Then both machines need the same number of clock cycles
    for the first `n` steps, and after these cycles they still agree outside the vault. In particular
    user mode sees the same registers, memory and timing, and the UART output is the same.
    `SuperoptReady` contains `mstatus.MPRV = 0`: the handler reads the vault with the rights of M-mode. -/
theorem superopt_rom_noninterference (n : Nat) (s1 s2 : SecureState)
    (h1 : SuperoptReady s1) (hLow : LowEquiv s1 s2)
    (hCaps : s1.mem VAULT_CAP_ADDR = s2.mem VAULT_CAP_ADDR)
    (hPad : releasesPadWithin n s1 = true → s1.mem VAULT_OTP_ADDR = s2.mem VAULT_OTP_ADDR) :
    romStepsUpTo n s2 = romStepsUpTo n s1 ∧
    LowEquiv (runSecure (romStepsUpTo n s1) s1) (runSecure (romStepsUpTo n s1) s2) := by
  have h2 := h1.of_lowEquiv hLow
  have hSteps : romStepsUpTo n s2 = romStepsUpTo n s1 := by
    induction n generalizing s1 s2 with
    | zero => rfl
    | succ k ih =>
      have hNext : LowEquiv (stepMicrokernel s1) (stepMicrokernel s2) :=
        roundtrip_ecall_noninterference 1 s1 s2 h1.pmp h2.pmp hLow hCaps
          (fun h => hPad (by simp [releasesPadWithin] at h ⊢; exact Or.inl h))
      show romSteps s2 + _ = romSteps s1 + _
      rw [romSteps_eq_of_lowEquiv hLow hCaps]
      refine congrArg _ (ih _ _ h1.step hNext ?_ ?_ h2.step)
      · exact stepMicrokernel_caps_eq s1 s2 h1.pmp hLow hCaps
      · intro h
        exact stepMicrokernel_pad_eq s1 s2 h1.pmp hLow hCaps (hPad (by simp [releasesPadWithin, h]))
  refine ⟨hSteps, ?_⟩
  rw [superopt_rom_runs_model n s1 h1, ← hSteps, superopt_rom_runs_model n s2 h2]
  exact roundtrip_ecall_noninterference n s1 s2 h1.pmp h2.pmp hLow hCaps hPad

/-! ### Boot

The boot code runs for 29 clock cycles before it enters user mode. It loads nothing from memory, so
its run can be computed once, with an empty user program, and carried over to every other one. -/

/-- `s` with memory `m`. -/
private def withMem (m : BitVec 64 → BitVec 8) (s : SecureState) : SecureState := { s with mem := m }

private theorem ite_withMem {c : Prop} [Decidable c] {m : BitVec 64 → BitVec 8}
    {a b a' b' : SecureState} (ha : a' = withMem m a) (hb : b' = withMem m b) :
    (if c then a' else b') = withMem m (if c then a else b) := by
  split <;> assumption

private theorem writeReg_withMem (m : BitVec 64 → BitVec 8) (s : SecureState) (r : BitVec 5)
    (v : BitVec 64) : writeRegSecure (withMem m s) r v = withMem m (writeRegSecure s r v) := by
  unfold writeRegSecure; exact ite_withMem rfl rfl

private theorem trap_withMem (m : BitVec 64 → BitVec 8) (s : SecureState) (cause tval : BitVec 64) :
    trapSecure (withMem m s) cause tval = withMem m (trapSecure s cause tval) := by
  unfold trapSecure; exact ite_withMem rfl rfl

private theorem writeCsr_withMem (m : BitVec 64 → BitVec 8) (s : SecureState) (csr : BitVec 12)
    (v : BitVec 64) : writeCsrSecure (withMem m s) csr v = withMem m (writeCsrSecure s csr v) := by
  unfold writeCsrSecure
  repeat (first | rfl | apply ite_withMem)

private theorem writeReg_mem (s : SecureState) (r : BitVec 5) (v : BitVec 64) :
    (writeRegSecure s r v).mem = s.mem := by
  unfold writeRegSecure; split <;> rfl

private theorem trap_mem (s : SecureState) (cause tval : BitVec 64) :
    (trapSecure s cause tval).mem = s.mem := by
  unfold trapSecure; split <;> rfl

private theorem writeCsr_mem (s : SecureState) (csr : BitVec 12) (v : BitVec 64) :
    (writeCsrSecure s csr v).mem = s.mem := by
  have ite_mem : ∀ {c : Prop} [Decidable c] {a b : SecureState}, a.mem = s.mem → b.mem = s.mem →
      (if c then a else b).mem = s.mem := by
    intro c _ a b ha hb; split <;> assumption
  unfold writeCsrSecure
  repeat (first | rfl | apply ite_mem)

/-- Memory `m` holds the same bytes as `s.mem` below the user program. -/
private def SameBelowUser (s : SecureState) (m : BitVec 64 → BitVec 8) : Prop :=
  ∀ a, a < UCODE_BASE → m a = s.mem a

/-- The instructions that the boot code uses. None of them reads memory. -/
private def bootInstr : Instr → Bool
  | .lui _ _ | .auipc _ _ | .addi _ _ _ | .slli _ _ _ | .csrrw _ _ _ | .csrrc _ _ _ | .sb _ _ _
  | .mret => true
  | _ => false

private theorem store_withMem (m : BitVec 64 → BitVec 8) (s : SecureState) (pa : BitVec 64)
    (v : BitVec 8) (h : SameBelowUser s m) :
    (storeByteSecure s pa v = none ∧ storeByteSecure (withMem m s) pa v = none) ∨
    ∃ t m', storeByteSecure s pa v = some t ∧ storeByteSecure (withMem m s) pa v = some (withMem m' t) ∧
      SameBelowUser t m' := by
  by_cases h1 : (!pmpAllowRange s.dataView pa 1 PMP_W) = true
  · have h1' : (!pmpAllowRange (withMem m s).dataView pa 1 PMP_W) = true := h1
    left; unfold storeByteSecure; rw [ite_eq_left h1, ite_eq_left h1']; exact ⟨rfl, rfl⟩
  · have h1' : ¬ (!pmpAllowRange (withMem m s).dataView pa 1 PMP_W) = true := h1
    unfold storeByteSecure
    rw [ite_eq_right h1, ite_eq_right h1']
    split
    · exact Or.inr ⟨_, m, rfl, rfl, h⟩
    · split
      · exact Or.inr ⟨_, m, rfl, rfl, h⟩
      · split
        · refine Or.inr ⟨_, writeByte m pa v, rfl, rfl, fun a ha => ?_⟩
          simp only [writeByte]
          split
          · rfl
          · exact h a ha
        · exact Or.inl ⟨rfl, rfl⟩

/-- The machine is running and may fetch the instruction at `pc`, which is a boot instruction below
    the user program. -/
private def atBootInstr (s : SecureState) : Bool :=
  !s.stopped && (pmpAllowRange s s.pc 4 PMP_X && inDramRange s.pc 4) &&
  bootInstr (decode (readU32 s.mem s.pc)) &&
  decide (s.pc < UCODE_BASE) && decide (s.pc + 1#64 < UCODE_BASE) &&
  decide (s.pc + 2#64 < UCODE_BASE) && decide (s.pc + 3#64 < UCODE_BASE)

/-- The next `n` instructions are boot instructions. -/
private def bootCode : Nat → SecureState → Bool
  | 0, _ => true
  | n + 1, s => atBootInstr s && bootCode n (stepSecure s)

/-- A boot instruction does the same thing whatever the user program is. -/
private theorem step_withMem (s : SecureState) (m : BitVec 64 → BitVec 8)
    (h : SameBelowUser s m) (hB : atBootInstr s = true) :
    ∃ m', stepSecure (withMem m s) = withMem m' (stepSecure s) ∧ SameBelowUser (stepSecure s) m' := by
  have same : ∀ {t t' : SecureState}, t' = withMem m t → t.mem = s.mem →
      ∃ m', t' = withMem m' t ∧ SameBelowUser t m' :=
    fun ht hm => ⟨m, ht, by intro a ha; rw [hm]; exact h a ha⟩
  simp only [atBootInstr, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨hRun, hFetch⟩, hI⟩, h0⟩, h1⟩, h2⟩, h3⟩ := hB
  have hRun' : (withMem m s).stopped = false := hRun
  have hFetch' : (pmpAllowRange (withMem m s) (withMem m s).pc 4 PMP_X &&
      inDramRange (withMem m s).pc 4) = true := Bool.and_eq_true_iff.mpr hFetch
  replace hFetch : (pmpAllowRange s s.pc 4 PMP_X && inDramRange s.pc 4) = true :=
    Bool.and_eq_true_iff.mpr hFetch
  generalize hi : decode (readU32 s.mem s.pc) = i at hI
  have hWord : readU32 (withMem m s).mem (withMem m s).pc = readU32 s.mem s.pc := by
    show readU32 m s.pc = _
    simp only [readU32, h _ h0, h _ h1, h _ h2, h _ h3]
  have hi' : decode (readU32 (withMem m s).mem (withMem m s).pc) = i := by rw [hWord, hi]
  let s1 : SecureState := { s with mcycle := s.mcycle + 1 }
  cases i <;> simp only [bootInstr, Bool.false_eq_true] at hI
  all_goals
    unfold stepSecure
    simp only [hRun, hRun', hFetch, hFetch', hi, hi', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  case lui | auipc | addi | slli =>
    refine same ?_ (writeReg_mem s1 _ _)
    exact congrArg (fun t : SecureState => { t with pc := s.pc + 4#64 }) (writeReg_withMem m s1 _ _)
  case csrrw rd rs csr =>
    by_cases hc : (decide (s.privMode < csrPriv s.mstatus csr) || csrReadOnly csr || !csrExists csr) = true
    · have hc' : (decide ((withMem m s).privMode < csrPriv (withMem m s).mstatus csr) || csrReadOnly csr ||
          !csrExists csr) = true := hc
      rw [ite_eq_left hc, ite_eq_left hc']
      exact same (hWord ▸ trap_withMem m (noRetire s1) _ _) (trap_mem (noRetire s1) _ _)
    · have hc' : ¬ (decide ((withMem m s).privMode < csrPriv (withMem m s).mstatus csr) || csrReadOnly csr ||
          !csrExists csr) = true := hc
      rw [ite_eq_right hc, ite_eq_right hc']
      refine same ?_ ((writeCsr_mem _ _ _).trans (writeReg_mem s1 _ _))
      exact congrArg (fun t : SecureState => { t with pc := s.pc + 4#64 })
        ((congrArg (writeCsrSecure · csr (readRegSecure s1 rs)) (writeReg_withMem m s1 _ _)).trans
          (writeCsr_withMem m _ _ _))
  case csrrc rd rs csr =>
    by_cases hc : (decide (s.privMode < csrPriv s.mstatus csr) || rs != 0#5 && csrReadOnly csr ||
        !csrExists csr) = true
    · have hc' : (decide ((withMem m s).privMode < csrPriv (withMem m s).mstatus csr) || rs != 0#5 && csrReadOnly csr ||
          !csrExists csr) = true := hc
      rw [ite_eq_left hc, ite_eq_left hc']
      exact same (hWord ▸ trap_withMem m (noRetire s1) _ _) (trap_mem (noRetire s1) _ _)
    · have hc' : ¬ (decide ((withMem m s).privMode < csrPriv (withMem m s).mstatus csr) || rs != 0#5 && csrReadOnly csr ||
          !csrExists csr) = true := hc
      rw [ite_eq_right hc, ite_eq_right hc']
      by_cases h0 : (rs != 0#5) = true
      · simp only [h0, ↓reduceIte]
        refine same ?_ ((writeCsr_mem _ _ _).trans (writeReg_mem s1 _ _))
        exact congrArg (fun t : SecureState => { t with pc := s.pc + 4#64 })
          ((congrArg (writeCsrSecure · csr (readCsrSecure s1 csr &&& ~~~readRegSecure s1 rs))
            (writeReg_withMem m s1 _ _)).trans (writeCsr_withMem m _ _ _))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        refine same ?_ (writeReg_mem s1 _ _)
        exact congrArg (fun t : SecureState => { t with pc := s.pc + 4#64 }) (writeReg_withMem m s1 _ _)
  case sb rs1 rs2 imm =>
    let store : SecureState → SecureState := fun t =>
      match storeByteSecure t (readRegSecure s1 rs1 + imm.signExtend 64)
        ((readRegSecure s1 rs2).extractLsb' 0 8) with
      | some t' => { t' with pc := s.pc + 4#64 }
      | none => trapSecure (noRetire t) CAUSE_STORE_FAULT (readRegSecure s1 rs1 + imm.signExtend 64)
    show ∃ m', store (withMem m s1) = withMem m' (store s1) ∧ SameBelowUser (store s1) m'
    dsimp only [store]
    rcases store_withMem m s1 (readRegSecure s1 rs1 + imm.signExtend 64)
        ((readRegSecure s1 rs2).extractLsb' 0 8) h with ⟨hn, hn'⟩ | ⟨t, m', ht, ht', hm'⟩
    · rw [hn, hn']
      exact same (trap_withMem m (noRetire s1) _ _) (trap_mem (noRetire s1) _ _)
    · rw [ht, ht']
      exact ⟨m', rfl, hm'⟩
  case mret =>
    by_cases hc : (s.privMode != PRIV_M) = true
    · have hc' : ((withMem m s).privMode != PRIV_M) = true := hc
      rw [ite_eq_left hc, ite_eq_left hc']
      exact same (hWord ▸ trap_withMem m (noRetire s1) _ _) (trap_mem (noRetire s1) _ _)
    · have hc' : ¬ ((withMem m s).privMode != PRIV_M) = true := hc
      rw [ite_eq_right hc, ite_eq_right hc']
      exact same rfl rfl

private theorem runSecure_withMem (n : Nat) (s : SecureState) (m : BitVec 64 → BitVec 8)
    (h : SameBelowUser s m) (hB : bootCode n s = true) :
    ∃ m', runSecure n (withMem m s) = withMem m' (runSecure n s) ∧ SameBelowUser (runSecure n s) m' := by
  induction n generalizing s m with
  | zero => exact ⟨m, rfl, h⟩
  | succ k ih =>
    simp only [bootCode, Bool.and_eq_true] at hB
    obtain ⟨m1, hEq, hSame⟩ := step_withMem s m h hB.1
    show ∃ m', runSecure k (stepSecure (withMem m s)) = _ ∧ _
    rw [hEq]
    exact ih _ m1 hSame hB.2

/-- The first `BOOT_CYCLES` clock cycles after reset are boot code; the next instruction is the first
    one of the user program. -/
def BOOT_CYCLES : Nat := 29

/-- The boot run with an empty user program. -/
private def bootState : SecureState :=
  runSecure BOOT_CYCLES (mkSecureState bootMicrokernelSuperoptRom [])

private theorem initSecureMem_below (rom payload : List (BitVec 32)) (a : BitVec 64)
    (ha : a < UCODE_BASE) : initSecureMem rom payload a = initSecureMem rom [] a := by
  have hNone : ∀ ws, loadWordListByte UCODE_BASE ws a = none := by
    intro ws; unfold loadWordListByte; rw [ite_eq_left ha]
  unfold initSecureMem
  rw [hNone, hNone]

private theorem boot_withMem (payload : List (BitVec 32)) :
    ∃ m, runSecure BOOT_CYCLES (mkSecureState bootMicrokernelSuperoptRom payload) = withMem m bootState ∧
      SameBelowUser bootState m :=
  runSecure_withMem BOOT_CYCLES (mkSecureState bootMicrokernelSuperoptRom [])
    (initSecureMem bootMicrokernelSuperoptRom payload)
    (fun a ha => initSecureMem_below _ payload a ha) (by decide +kernel)

private theorem bootState_pmp : bootState.pmpcfg0 = STAGE1_PMPCFG0 ∧
    bootState.pmpaddr0 = STAGE1_PMPADDR0 ∧ bootState.pmpaddr1 = STAGE1_PMPADDR1 ∧
    bootState.pmpaddr2 = STAGE1_PMPADDR2 ∧ bootState.pmpaddr3 = STAGE1_PMPADDR3 := by
  decide +kernel

private theorem bootState_fields : bootState.mtvec = HANDLER_ENTRY ∧ bootState.halted = false ∧
    bootState.trapped = false ∧ bootState.mstatus.getLsbD 17 = false ∧ bootState.privMode = PRIV_U ∧ bootState.pc = UCODE_BASE ∧
    allRegsZero bootState = true ∧ bootState.mem VAULT_CANARY_ADDR = 0xA5#8 ∧
    bootState.mem VAULT_OTP_ADDR = 0x5A#8 ∧ bootState.mem VAULT_CAP_ADDR = 0x03#8 := by
  decide +kernel

private theorem bootState_rom : RomLoaded bootState.mem := by
  unfold RomLoaded; decide +kernel

/-- **Every boot reaches the hypotheses.** Whatever user program is loaded, 29 clock cycles after
    reset the machine that runs the shipped superopt ROM is in user mode at the first instruction of
    that program, in a state that satisfies `SuperoptReady`: all registers are zero and the vault
    holds the canary `0xA5`, the pad byte `0x5A` and the capability mask `0x03`. So the theorems of
    this file apply to every run of the shipped ROM. -/
theorem superopt_boot_is_ready (payload : List (BitVec 32)) :
    let st := runSecure BOOT_CYCLES (mkSecureState bootMicrokernelSuperoptRom payload)
    SuperoptReady st ∧ st.privMode = PRIV_U ∧ st.pc = UCODE_BASE ∧ allRegsZero st = true ∧
    st.mem VAULT_CANARY_ADDR = 0xA5#8 ∧ st.mem VAULT_OTP_ADDR = 0x5A#8 ∧
    st.mem VAULT_CAP_ADDR = 0x03#8 := by
  obtain ⟨m, hRun, hSame⟩ := boot_withMem payload
  have hPmp := bootState_pmp
  have hRom := bootState_rom
  have hRest := bootState_fields
  dsimp only
  rw [hRun]
  generalize bootState = b at hSame hPmp hRom hRest
  obtain ⟨hTvec, hHalt, hTrap, hMprv, hU, hPc, hRegs, hCanary, hOtp, hCaps⟩ := hRest
  refine ⟨⟨hPmp, hRom.of_eq_on_rom fun a ha => hSame a ?_, hTvec, hHalt, hTrap, hMprv, Or.inl hU⟩,
    hU, hPc, hRegs, ?_, ?_, ?_⟩
  · simp only [inMModeRom, Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def] at ha
    simp only [UCODE_BASE, BitVec.lt_def]
    simp at ha ⊢
    omega
  · exact (hSame _ (by decide)).trans hCanary
  · exact (hSame _ (by decide)).trans hOtp
  · exact (hSame _ (by decide)).trans hCaps

/-- The machine that runs the shipped superopt ROM from reset runs the model, for every user program
    and every number of steps. -/
theorem superopt_boot_runs_model (payload : List (BitVec 32)) (n : Nat) :
    let st := runSecure BOOT_CYCLES (mkSecureState bootMicrokernelSuperoptRom payload)
    runSecure (BOOT_CYCLES + romStepsUpTo n st) (mkSecureState bootMicrokernelSuperoptRom payload) =
      runMicrokernel n st := by
  dsimp only
  rw [runSecure_add]
  exact superopt_rom_runs_model n _ (superopt_boot_is_ready payload).1

/-- A boot of the shipped ROM with the shipped user program reaches the hypotheses of the handler
    theorem: 32 clock cycles after reset the program has executed its first `ecall`, a `SYS_OTP_SEAL`
    call with argument `0x09`, and the machine is at the handler entry. -/
theorem superopt_boot_reaches_handler :
    let st := runSecure 32 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)
    HandlerEntry st ∧ st.mcause = CAUSE_ECALL_U ∧ ecallOutcome st = .seal ∧
    readRegSecure st 10#5 = 0x09#64 := by
  have hSteps : runSecure 32 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload) =
      runMicrokernel 3 (runSecure BOOT_CYCLES
        (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)) := by
    have h := superopt_boot_runs_model umodeMicrokernelPayload 3
    dsimp only at h
    rw [← h]
    exact congrArg (runSecure · _) (by decide +kernel)
  have hReady : SuperoptReady
      (runSecure 32 (mkSecureState bootMicrokernelSuperoptRom umodeMicrokernelPayload)) := by
    rw [hSteps]
    exact (superopt_boot_is_ready umodeMicrokernelPayload).1.step.step.step
  dsimp only
  exact ⟨hReady.handlerEntry (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem handler_needs_mprv_zero_of (s : SecureState) (h : HandlerEntry s) (hC : s.mcause = CAUSE_ECALL_U)
    (hRun : (runSecure (ecallOutcome { s with mstatus := 0x20000#64 }).cycles
      { s with mstatus := 0x20000#64 }).privMode ≠ PRIV_U)
    (hModel : (handleEcallModel { s with mstatus := 0x20000#64 }).privMode = PRIV_U) :
    ∃ st : SecureState, st.pc = HANDLER_ENTRY ∧ st.privMode = PRIV_M ∧
      st.mstatus.extractLsb' 11 2 = PRIV_U ∧ st.halted = false ∧ st.trapped = false ∧
      stage1PmpActive st ∧ RomLoaded st.mem ∧ st.mcause = CAUSE_ECALL_U ∧
      runSecure (ecallOutcome st).cycles st ≠ handleEcallModel st :=
  ⟨{ s with mstatus := 0x20000#64 }, h.pc, h.privMode, (by decide : (0x20000#64).extractLsb' 11 2 = PRIV_U),
    h.halted, h.trapped, h.pmp, h.rom, hC, fun he => hRun ((congrArg SecureState.privMode he).trans hModel)⟩

/-- The field `mprv` of `HandlerEntry` is necessary: with every other hypothesis of
    `superopt_handler_refines_model`, but `MPRV = 1`, the ROM words do not compute the model. -/
theorem superopt_handler_needs_mprv_zero :
    ∃ st : SecureState, st.pc = HANDLER_ENTRY ∧ st.privMode = PRIV_M ∧
      st.mstatus.extractLsb' 11 2 = PRIV_U ∧ st.halted = false ∧ st.trapped = false ∧
      stage1PmpActive st ∧ RomLoaded st.mem ∧ st.mcause = CAUSE_ECALL_U ∧
      runSecure (ecallOutcome st).cycles st ≠ handleEcallModel st :=
  handler_needs_mprv_zero_of _ superopt_boot_reaches_handler.1 superopt_boot_reaches_handler.2.1
    (by decide +kernel) (by decide +kernel)

end PhysProofOS.MicrokernelHandler
