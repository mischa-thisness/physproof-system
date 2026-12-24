# Known differences between the ISA model and the RISC-V specification

The machine model in `isa/` is written by hand. This list was made by reading the model against the
Unprivileged ISA and the Privileged Architecture (version 1.12). Since then the model has been run step by step
against the simulator of the official Sail model ([below](#comparison-with-the-official-sail-model)). Both are tests,
so the list can still be incomplete. A theorem about the model says something about real hardware only where the two agree.

The table covers `PhysProofISA.Stage3Isa` (`stepStage3`), the model behind the Stage-3 kernel and
most SoC proofs. A row says so when it is about another model:

- `PhysProofISA.Rv64.step`: the first boot model.
- `PhysProofISA.Rv64.stepSecure`: the model of the Stage-1 and Stage-2 kernels, with traps and 4 PMP
  entries.
- `PhysProofISA.Sv39Mmu.translateSv39`: address translation on the state of `stepSecure`, used by the
  Stage-2B theorems. `stepSecure` itself does not call it.
- `PhysProofSoC.SocCore`: the model of the SoC core.
- `silicon/crates/soc-wasm`: the Rust version of the SoC core. No proof connects it to the Lean
  model. Its UART log keeps the first 65,536 bytes; `SocCore` keeps all.
- `metal/synth/vm-rv64-emu`: the emulator of the metal/ workspace. It has its own table below.

CI runs `stepStage3`, `SocCore`, the Rust version and the emulator on the same programs and accepts only
differences that are listed here ([`scripts/lockstep`](../scripts/lockstep/README.md)). That finds differences
between the models, not differences between all of them and the specification. For that,
another CI job compares `stepStage3` and `SocCore` with the Sail model (see the end of this file). The emulator of the public site (`physproof-live`) is not part of this comparison either and can differ in more points.

Status:

- **fixed**: the model now does what the specification says.
- **open**: the model still differs.
- **scope**: the difference stays on purpose. Theorems say nothing about a feature that is left out, unless the row names one.

When an entry changes status, change the row and name the theorem that checks the new behaviour. A
new difference gets the next free number; numbers are not reused.

## Differences

| ID | Specification | Model | Status | Consequence for the theorems |
|---|---|---|---|---|
| DEV-ISA-001 | If PMP entry `i` is locked and uses TOR, writes to `pmpaddr[i-1]` are ignored too. | Only the lock bit of the entry itself was checked. Now `pmpAddrLocked8` also checks the entry above (`writeCsr3_pmpaddr_locked`). | fixed | None for the shipped kernels: they lock NAPOT entries only. |
| DEV-ISA-002 | The fields of `pmpcfg` are WARL: bits 5 and 6 read as zero, and `R=0, W=1` is reserved. | `writePmpCfg0Locked` stored every unlocked byte as written, and an entry with `R=0, W=1` allowed writes. Now a write clears bits 5 and 6, and `R=0, W=1` becomes an entry without permissions (`legalPmpCfg`, `stepStage3_csrLegal`). | fixed | None for the shipped kernels: the values that they lock contain no reserved encoding. The Verilog tile `pp_pmp_lock_byte` still stores an unlocked byte as written; its theorem (SOC-002) is only about locked bytes. |
| DEV-ISA-003 | A page-table entry with a reserved bit set in `[63:54]` causes a page fault. | The walk ignored these bits. Now it ends in a page fault (`pteReserved`, `translateStage3_ok_not_reserved`). | fixed | Before the fix, a theorem that ends in a successful translation held on hardware only if these bits were zero. |
| DEV-ISA-004 | `D`, `A` and `U` are reserved in a non-leaf page-table entry; if one is set, the walk ends in a page fault. | The walk ignored them. Now it ends in a page fault (`translateStage3_ok_not_reserved`). | fixed | As for DEV-ISA-003. |
| DEV-ISA-005a | Each page that a misaligned access touches is translated on its own. An implementation may refuse misaligned accesses instead. | Only the first byte was translated, and the rest was taken from the next physical bytes. In the booted Stage-3 system an 8-byte load at the end of the Domain A data page returned bytes of Domain B. Now an access that crosses a page under Sv39 raises address-misaligned (`translateStage3_ok_no_page_cross`, `stage3_booted_page_straddle_traps`). | fixed | Before the fix, the isolation theorems about the translated address held only for the first byte of an access. `translateStage3_ok_bytewise` now extends the result to every byte. |
| DEV-ISA-005b | Without the C extension, a jump or taken branch to an address that is not a multiple of 4 raises instruction-address-misaligned, and `mepc` holds the address of the jump. | The jump succeeded, and the model executed the word at the misaligned address. Now the jump traps with cause 0 and the target in `mtval`, and no register changes (`stepStage3_misaligned_jump`). So `pc` is always a multiple of 4 (`stepStage3_pc_aligned`, `runStage3_pc_aligned`). `stepSecure` does the same (`stepSecure_pc_aligned`). | fixed | Theorems about code at an arbitrary address or with an arbitrary return address now assume that it is a multiple of 4, for example `splice_leaf_call_equiv`. |
| DEV-ISA-006 | `FENCE` has `funct3 = 0`. `funct3 = 1` is `FENCE.I` (Zifencei), and other values belong to other extensions or are reserved. | Every word with the opcode `0001111` executed as `fence`. Now only `funct3` 0 and 1 do, and the others are illegal (`decodeStage3_reserved_fence`). `fence` and `fence.i` advance `pc` and do nothing else. | fixed | Isolation was not affected, since such a word changed no register and no memory. For `stepSecure` see DEV-ISA-020. |
| DEV-ISA-007 | `mstatus` controls memory access (`MPRV`, `MXR`, `SUM`) and trapping (`TVM`, `TW`, `TSR`). | Only `SUM` had its effect; the other five bits were stored and read back. Now all six work. With `MPRV = 1` in M-mode, loads and stores are translated and checked by PMP with the rights of the mode in `MPP` (`dataView_mprv`; `load_ok` and `store_ok` for an access that succeeds, `load_faults` and `store_faults` for one that does not; for `MPP = U` without translation also `load_mprv_user` and `store_mprv_user`). With `MXR = 1` a load may read a page that is only executable (`page_read_iff`). In S-mode, `TVM` refuses accesses to `satp` and `sfence.vma`, `TW` refuses `wfi`, and `TSR` refuses `sret` (`satp_denied`, `sfence_denied`, `wfi_denied`, `sret_denied`). `stepSecure` has the same bits, as far as it has the instructions (`secure_load_mprv_user`, `secure_store_mprv_user`). | fixed | Theorems about M-mode code that loads or stores in an arbitrary state now assume `MPRV = 0`, for example `checkLoopCt_sound` and `superopt_handler_refines_model`; without this they are false. A machine that starts from reset has `MPRV = 0` until M-mode sets it, and the bit is never set below M-mode (`stepStage3_mprvOnlyM`). |
| DEV-ISA-008 | `mscratch`, `mie` and `mip` have to exist, and with S-mode and U-mode also `medeleg`, `mideleg`, `mcounteren`, `scounteren`, `menvcfg` and `senvcfg`. | These registers read 0, and a write was ignored. Now `mscratch` holds every value, and `menvcfg` and `senvcfg` hold bit 0, `FIOM` (`mscratch_read_back`, `envcfg_read_back`). The others still read 0 (`zero_csr`), and so do `mcountinhibit`, `mhpmcounter3` to `31` and `mhpmevent3` to `31`. The specification allows a constant 0 for all of these; for `mie` and `mip` it does because the bits of an interrupt that does not exist are 0 (DEV-ISA-015). An access to a CSR that does not exist did the same; now it is an illegal instruction (`csrExists`, `stepStage3_absent_csr`). | fixed | `FIOM` only changes the meaning of `fence`, which does nothing here. U-mode cannot reach any CSR (`csrExists_not_umode`). In particular the user counters `cycle`, `time` and `instret` do not exist, so U-mode has no clock. |
| DEV-ISA-009 | The opcode `custom-0` is reserved for vendor instructions. | `SocCore` decodes `pp.mac61` and `pp.zeroize` there and has the read-only CSRs `0xBC0` and `0xBC1`. In `Stage3Isa` the opcode is illegal and these CSRs do not exist. With such instructions the specification also asks for the bit `X` (23) in `misa`, but `SocCore` and the Rust version have the `misa` of `Stage3Isa`, without it. | scope | The instructions are allowed by the specification, but `SocCore` and `Stage3Isa` differ. The refinement theorems exclude these words by a premise (`isStandardStage3Step`, `StdFetch`). |
| DEV-ISA-010 | `ebreak` raises a breakpoint exception (cause 3). | It was decoded as illegal (cause 2, instruction word in `mtval`). Now cause 3 with `mtval = 0` (`stepStage3_ebreak`). | fixed | No shipped kernel uses `ebreak`. |
| DEV-ISA-011 | `misa` reports the extensions that are implemented. | It reported A, C, D, F and M. Now it reports I, M, S and U (`readCsr3_misa`). | fixed | No theorem and no boot ROM uses the value. |
| DEV-ISA-012 | The lowest-numbered PMP entry that matches any byte of an access has to match all its bytes, or the access fails. | Each byte was checked on its own. Now an aligned 8-byte access that is split between entries is refused (`pmpAllow8Range_split_dword`, `pmp_split_dword_access_fault`). | fixed | None for the shipped kernels: NAPOT entries never split an aligned 8-byte access (`pmpSplitsDword8_of_napotOnly`). |
| DEV-ISA-013 | The M extension has 13 instructions on RV64. | `Stage3Isa` decoded only `mul`, `mulhu`, `divu` and `remu`. Now it has all 13 (`decode_mulDiv`, `mulDiv_step`), and what the other nine compute is proved against the integers (`eval_eq_spec`). `misa` reports M. | fixed | The refinement theorems no longer exclude these words. The constant-time checker accepts `mulh`, `mulhsu` and `mulw`, for which `Zkt` requires a time that does not depend on the operands, and refuses the divisions. `stepSecure` has none of the 13 (DEV-ISA-020). |
| DEV-ISA-014 | S-mode has `sstatus`, `stvec`, `sscratch`, `sepc`, `scause`, `stval` and `sret`. | `Stage3Isa` had S-mode as a privilege level only. Now it has these CSRs and `sret`, as `SocCore` did before (`sstatus_read`, `sstatus_write`, `supervisor_read_back`, `sret_granted`). All traps go to M-mode, since `medeleg` is 0. | fixed | The refinement theorems no longer exclude these CSRs and `sret`. No theorem covers an S-mode kernel that handles its own traps: without delegation, `stvec` is never used. |
| DEV-ISA-015 | Interrupts. | Not modelled. `wfi` in M-mode, or in S-mode with `TW = 0`, stops the machine (`halted`). | scope | No theorem covers a trap that comes from outside the program. In the boot theorems `wfi` marks the end of the run. |
| DEV-ISA-016 | A trap jumps to the address in `mtvec`, also if it is 0. | If `mtvec = 0`, the machine stopped. Now it goes on in M-mode at address 0 like after any other trap (`trap_entry`, `trap_goes_on`), where the next fetch fails and traps again. The flag `trapped` records that such a trap happened; it is not part of the machine and changes nothing (`run_ignores_trapped`). The Rust version does the same, the emulator still stops (DEV-VM-009). | fixed | `trapped = false` at the end of a run still says that no trap happened before the firmware had set `mtvec`. Theorems with the premise `trapped = false` do not cover a machine after such a trap. |
| DEV-ISA-017 | `satp`, `mstatus`, `mepc` and `mtvec` are WARL. A `satp` write with an unsupported mode has no effect, `MPP` cannot hold an unsupported mode, the bits of `mstatus` for features that the machine does not have are read-only, and the low two bits of `mepc` read as zero without the C extension. | Values were stored as written, also `sstatus`, `stvec` and `sepc` in `SocCore`. `mret` with `MPP = 2` entered privilege mode 2. Now a write stores a legal value, the same one as in the Sail model (`legalSatp`, `legalMstatus`, `legalEpc`, `legalTvec`). `CsrLegal` says this for all CSRs with such a rule, also for `stvec`, `sepc`, `menvcfg` and `senvcfg`. It holds after reset (`csrLegal_reset`) and in every state that a program reaches (`runStage3_csrLegal`). | fixed | Theorems over arbitrary CSR values still cover states that hardware cannot reach. |
| DEV-ISA-018 | `mcycle` counts clock cycles and `minstret` counts retired instructions. Both can be written. | Both read the number of steps, and writes were ignored. Now `minstret` leaves out the steps that trap, and both can be written (`mcycle_write`, `minstret_write`). `counters_step` says what both do in every step of a running machine. `mcycle` advances by one per step. Only `stepSecure` does not count a step that ends in a fetch access fault. | fixed | How many cycles an instruction takes is up to the implementation, so one per step is allowed for a model without a clock. For `SocCore` see DEV-ISA-027. Theorems about `mcycle` in the state count steps of the model, not clock cycles of a chip; the value that a program reads also depends on what it wrote. |
| DEV-ISA-019 | The TLB may hold old translations until `sfence.vma`, and with them the results of older PMP checks. Other harts, caches and memory ordering have their own rules. | One hart with sequential memory and no TLB. A change to a page table or to PMP has effect at once; `fence` and `sfence.vma` only advance `pc` (`sfence.vma` traps in U-mode, and in S-mode with `TVM = 1`). | scope | This is one allowed behaviour. A missing `sfence.vma` in the firmware, after a change to a page table or to PMP, would not be noticed. |
| DEV-ISA-020 | (`stepSecure`) As above. | `stepSecure` ignores `satp`, has 4 PMP entries and has no `FENCE`, no `sfence.vma`, no `sret`, no RV64M and none of the `*w` instructions of RV64I. These words are illegal there. Its `misa` reports M all the same, because all models share the value. | scope | Stage-1 and Stage-2 theorems hold for `satp` in bare mode. `rtl_inst_refines_stepSecure` has this as a premise. Stage-1 or Stage-2 code that contains `FENCE` or `sfence.vma` traps in the model and not on hardware. |
| DEV-ISA-021 | (`step`) As above. | `step` covers the few instructions of the first boot ROM. It stores PMP registers but does not check accesses or lock bits, and any trap ends the run. | scope | Theorems about `step` say that the boot sequence runs. They say nothing about protection. |
| DEV-ISA-022 | (`SocCore`) Devices and extra checks on memory are up to the platform. | `SocCore` and the Rust version return 0 when a load outside M-mode reads the vault, even if PMP allows the load. In M-mode, 8-byte loads and stores from `0x10001000` to `0x10001047` reach the MAC unit and the vault zeroizer. With `MPRV = 1` the devices look at the mode in `MPP`, and the check for the vault at the mode of the machine. `Stage3Isa` has neither: the load returns the memory contents, and the device addresses raise an access fault. | scope | The check for the vault looks only at the first byte of a load. A misaligned load that starts below the vault returns the vault bytes that it reaches if PMP allows it, so PMP has to protect the vault. Stores to the vault and instruction fetches from it are not checked at all, only PMP stops them. Allowed by the specification, but `SocCore` and `Stage3Isa` differ. `isStandardStage3Step` excludes both cases by a premise. |
| DEV-ISA-023 | (`translateSv39`) If `A` is clear, or `D` is clear on a store, the access ends in a page fault or hardware sets the bit. | `translateSv39` does not look at `A`, `D` and `MXR`. It stays like this, because the vault theorem is stronger if it covers more translations. The strict translation of the same machine is `translateSv39Hw` in `isa/PhysProofISA/Sv39Hw.lean`. With `MXR = 0`, `translateSv39` accepts everything that the strict one accepts, with the same address (`translateSv39Hw_to_translateSv39`). For one byte, and if the PMP entries 4 to 7 are off, the strict one agrees with `translateStage3`, which is compared with the Sail model (`translateStage3_ok_iff_translateSv39Hw`). The Stage-3 kernel uses the entries 4 to 6, so this theorem does not cover its PMP layout. | scope | The vault theorem holds for the strict translation too, for every value of `MXR` and `SUM` (`sv39_hw_vault_unmapped_pmp_layered`). With `MXR = 1`, a page that is only executable can be read, which `translateSv39` does not show. |
| DEV-ISA-024 | If a part of a misaligned access faults, `mtval` is the address of that part. | `mtval` was the address of the whole access. Now it is the address of the first byte that PMP refuses (`load_fault_addr` and `store_fault_addr` without translation; in general `load_faults` and `store_faults` together with `faultAddr3_first`). For an aligned access, for a fault in the translation and for an access that is not completely in RAM it is the address of the access, as in the Sail model. | fixed | Which accesses fault, and with which cause, did not change. No shipped kernel reads `mtval`. |
| DEV-ISA-025 | `mcause` and `scause` have to hold only the numbers of traps that exist. What a write of another value does is left open. | Every value is stored. | scope | Allowed by the specification. Only code that writes these CSRs itself can see it. |
| DEV-ISA-026 | An `mret` or `sret` that enters a mode below M clears `MPRV`. | `MPRV` kept its value. Now it is cleared (`mstatusMret_mprv`; `SocCore` does the same for `sret`). | fixed | `MPRV` had no effect in the model at that time (DEV-ISA-007), so only a later read of `mstatus` differed. Now the bit is never set below M-mode (`stepStage3_mprvOnlyM`). |
| DEV-ISA-027 | (`SocCore`) `mcycle` counts clock cycles. | `SocCore` and the Rust version have a clock, and an instruction takes four cycles (`clkCount`). `mcycle` advances by one per instruction, as in `stepStage3`. | scope | The refinement to `stepStage3` needs this. A program cannot measure the time of the core with `mcycle`. The theorems about the timing of the core count clock cycles (steps of `rtlStep`, or `clkCount`), not `mcycle`. |

## Differences of the emulator `vm-rv64-emu`

The emulator runs the programs of `metal/`, and the fuzz test of their gates uses it as the oracle. This table lists
where it differs from `Stage3Isa`. No theorem is
about the emulator.

| ID | `Stage3Isa` | Emulator | Status | Consequence |
|---|---|---|---|---|
| DEV-VM-001 | Has `divu`, `remu`, `subw`, `sllw`, `srlw`, `sraw`, `slliw`, `srliw`, `sraiw`, `csrrsi`, `csrrci` and `sfence.vma`. | They are illegal instructions, as are the nine of DEV-ISA-013. | scope | A program that contains one traps. The emulator is not a complete RV64I machine. |
| DEV-VM-002 | Has S-mode as a privilege level. | Only M-mode and U-mode. `mret` with `MPP = 1` enters U-mode, and `sret` is an illegal instruction. | scope | The programs of `metal/` do not use S-mode. A machine without S-mode cannot hold this value in `MPP`. The emulator also accepts the addresses of the S-mode CSRs and of `medeleg`, `mideleg`, `menvcfg` and `senvcfg`, which read 0, and the S-mode fields of `mstatus` can be written but have no effect. |
| DEV-VM-003 | Translates addresses under Sv39. | `satp` can be written and read, but addresses are never translated. | scope | Only PMP protects memory in the emulator. A machine without address translation reads 0 from `satp`. |
| DEV-VM-004 | The UART is one transmit register at `0x10000000`, and register 5 reports an empty transmit queue. The other six registers read 0. | Register 0 and register 5 are the same, but the UART covers 4 KiB from `0x10000000`, takes accesses of every width, and returns what was written to the registers 1 to 4, 6 and 7. | scope | Up to the platform. |
| DEV-VM-005 | `misa` reports I, M, S and U. | `misa` reads 0. `minstret` did too and now counts as in the model, and both counters can be written. | scope | The specification allows 0 for `misa`. The programs of `metal/` do not read it. |
| DEV-VM-006 | `ebreak` sets `mtval` to 0. | `ebreak` sets `mtval` to its own address. | scope | The specification allows both. |
| DEV-VM-007 | `mstatus` is `0xa00001800` after reset: `MPP = 3`, 64-bit S-mode and U-mode. | `mstatus` is `0x200000000` after reset: `MPP = 0`, 64-bit U-mode and no S-mode, as in the Sail model without S-mode. | scope | The specification fixes only `MIE`, `MPRV` and `MBE` after reset, and they are 0 in both. The other fields have to hold legal values. The lockstep test starts the emulator with the value of `Stage3Isa`, so it does not show this. |
| DEV-VM-008 | RAM is 64 KiB from `0x80000000`. | RAM is 256 KiB by default. | scope | Up to the platform. The lockstep test creates the emulator with 64 KiB, so it does not show this. |
| DEV-VM-009 | A trap with `mtvec = 0` goes on at address 0. | The emulator stops there. `mepc`, `mcause` and `mtval` hold the trap, and `mcycle` counts the step. Nothing else changes, also not in further steps. | scope | The programs of `metal/` run without a trap handler, and the caller of the emulator reads the cause of the stop. Such a program is not compared after the trap. |

## Differences of the setup of the Sail simulator

| ID | Lean models | Simulator | Status | Consequence |
|---|---|---|---|---|
| DEV-SAIL-001 | The UART is one transmit register at `0x10000000`, and register 5 reports an empty transmit queue. | A region of memory is at least one page. The whole page from `0x10000000` can be read and written with every width, and reads return what was stored, at first 0. | scope | Up to the platform. The test checks that the simulator returns what was stored there. |

## Choices that the specification leaves open

These are not deviations. They are listed because other implementations, such as QEMU, can choose
differently.

| Topic | Model |
|---|---|
| Which legal value a write of an illegal one stores | That of the Sail model. `pmpcfg` with `R=0, W=1`: no permissions. `MPP = 2`: U-mode. `mtvec` with a reserved mode: the old mode. `satp` with an unsupported mode: nothing changes. |
| Misaligned loads and stores inside one page, in bare mode and in M-mode | They succeed. PMP is checked for each byte, as if the access was carried out as several smaller ones. |
| Misaligned accesses that cross a page under Sv39 | They raise address-misaligned (cause 4 or 6). A fetch cannot cross a page, because `pc` is a multiple of 4 (DEV-ISA-005b). A page or access fault on the first byte comes first. The Sail model carries out such an access in two parts, and it stores the first part even if the second one faults. If the address of a part is a multiple of its size, also of 5, 6 or 7 bytes, one PMP entry has to decide about the whole part. |
| `A` clear, or `D` clear on a store | Page fault. The walk does not write to the page table. |
| `mtval` | The faulting address for memory faults (DEV-ISA-024 for misaligned accesses), the target for misaligned jumps, the instruction word for illegal instructions, 0 for `ecall` and `ebreak`. |
| PMP entries | 8. The address and configuration registers of the entries 8 to 15 exist and read 0. |
| `mcycle` | One cycle per step, also for a step that traps. The first instruction after reset reads 1 from `mcycle` and `minstret`. |
| `mvendorid`, `marchid`, `mimpid`, `mhartid` | Read as 0. |
| `misa` | Read-only. |

## Comparison with the official Sail model

`scripts/lockstep/lockstep.py run --sail PATH` runs `stepStage3` and `SocCore` step by step against the simulator that is
built from the [official Sail model](https://github.com/riscv/sail-riscv). It compares the registers, the memory, the CSRs, the mode,
the traps and the next address after every step. Last run: 2026-12-23 with version 0.17.1, 328 fixed programs and 1500 random ones.
Every difference that it found is covered by an entry of this file. After most of these differences the machines are in different states, and
the rest of the program is not compared. So 278,654 of the 342,545 steps of `stepStage3` were compared, and 250,341 of the 340,717 of `SocCore`.
They were equal. The job `compare-with-sail` in `ci-silicon.yml` repeats this run on every change of the models or of the kernel images.

- The first runs found DEV-ISA-024, DEV-ISA-025 and DEV-ISA-026, that DEV-ISA-007 and DEV-ISA-017 also apply to CSRs of `SocCore`, and that
  DEV-ISA-019 also applies to PMP.
- The models agree with it in the points of the fixed entries. The comparison no longer accepts these differences, so a run fails if one comes back. The
  exception is DEV-ISA-005a, where both choices are allowed.
- Among the programs are reads of all 4096 CSR addresses, and loads, stores and returns with `MPRV`, `MXR`, `TVM`, `TW` and `TSR` in all modes.
- The entries that still appear are DEV-ISA-005a, DEV-ISA-019, DEV-ISA-025 and DEV-SAIL-001, and for `SocCore` also DEV-ISA-009 and DEV-ISA-022.
- `lockstep.py roms --sail PATH` runs the images of `os/build/`. All 12 behave in the same way up to their last instruction.

This is a test and no proof. It says nothing about programs that were not run. Not tested are interrupts and delegated traps, which the models do not have
and which `sail.py` switches off in the simulator, and the older models `Rv64.step`, `Rv64.stepSecure` and `Sv39Mmu.translateSv39`. A
proof would need the [Lean version](https://github.com/riscv/sail-riscv) of the Sail model and a theorem that relates `stepStage3` to it.
