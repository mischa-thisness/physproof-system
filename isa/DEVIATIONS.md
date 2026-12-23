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
between the models, not differences between all of them and the specification. The comparison with the Sail model
is not part of CI.

Status:

- **fixed**: the model now does what the specification says.
- **open**: the model still differs.
- **scope**: the feature is left out on purpose, and the theorems say nothing about it.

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
| DEV-ISA-007 | `mstatus` controls memory access (`MPRV`, `MXR`, `SUM`) and trapping (`TVM`, `TW`, `TSR`). | `SUM` has its effect. `MPRV`, `MXR`, `TVM`, `TW` and `TSR` are stored and read back but have none. Traps and returns now move the interrupt bits as specified (`MIE`, `MPIE`, and in `SocCore` `SIE` and `SPIE`), which was missing before; there are no interrupts (DEV-ISA-015). | open | Theorems about M-mode loads and stores hold on hardware only while `MPRV = 0`. With `MXR = 1` hardware can read pages that are executable only, while the model reports a page fault. PMP does not depend on `MXR`. With `TVM`, `TW` or `TSR` set, an access to `satp`, `sfence.vma`, `wfi` or `sret` in S-mode can trap on hardware and does not in the model. All five bits are 0 after reset. Only M-mode can set them, except that S-mode can set `MXR` through `sstatus` in `SocCore`. |
| DEV-ISA-008 | `mscratch`, `mie` and `mip` have to exist, and with S-mode and U-mode also `medeleg`, `mideleg`, `mcounteren`, `scounteren`, `menvcfg` and `senvcfg`. | These registers read 0, and a write is ignored. So do `mcountinhibit`, `mhpmcounter3` to `31` and `mhpmevent3` to `31`. The specification does not allow a constant 0 for `mscratch`, `mie` and `mip`, and also not for bit 0 (`FIOM`) of `menvcfg` and `senvcfg` on a machine with Sv39. For the others it does. An access to a CSR that does not exist did the same; now it is an illegal instruction (`csrExists`, `stepStage3_absent_csr`). | open | Firmware that uses `mscratch` cannot be verified with this model. `FIOM` only changes the meaning of `fence`, which does nothing here. U-mode cannot reach any CSR (`csrExists_not_umode`). In particular the user counters `cycle`, `time` and `instret` do not exist, so U-mode has no clock. |
| DEV-ISA-009 | The opcode `custom-0` is reserved for vendor instructions. | `SocCore` decodes `pp.mac61` and `pp.zeroize` there and has the read-only CSRs `0xBC0` and `0xBC1`. In `Stage3Isa` the opcode is illegal and these CSRs do not exist. | scope | Allowed by the specification, but `SocCore` and `Stage3Isa` differ. The refinement theorems exclude these words by a premise (`isStandardStage3Step`, `StdFetch`). |
| DEV-ISA-010 | `ebreak` raises a breakpoint exception (cause 3). | It was decoded as illegal (cause 2, instruction word in `mtval`). Now cause 3 with `mtval = 0` (`stepStage3_ebreak`). | fixed | No shipped kernel uses `ebreak`. |
| DEV-ISA-011 | `misa` reports the extensions that are implemented. | It reported A, C, D, F and M. Now it reports I, S and U (`readCsr3_misa`). | fixed | No theorem and no boot ROM uses the value. |
| DEV-ISA-012 | The lowest-numbered PMP entry that matches any byte of an access has to match all its bytes, or the access fails. | Each byte was checked on its own. Now an aligned 8-byte access that is split between entries is refused (`pmpAllow8Range_split_dword`, `pmp_split_dword_access_fault`). | fixed | None for the shipped kernels: NAPOT entries never split an aligned 8-byte access (`pmpSplitsDword8_of_napotOnly`). |
| DEV-ISA-013 | The M extension has 13 instructions on RV64. | `Stage3Isa` decodes `mul`, `mulhu`, `divu` and `remu`. The other nine (`mulh`, `mulhsu`, `div`, `rem`, `mulw`, `divw`, `divuw`, `remw`, `remuw`) are illegal there, but `SocCore` and the Rust version execute them. `misa` does not report M. | open | The refinement theorems exclude the nine words by a premise. No theorem says what they compute in `SocCore`. Compiled code that contains one traps in `Stage3Isa`. |
| DEV-ISA-014 | S-mode has `sstatus`, `stvec`, `sscratch`, `sepc`, `scause`, `stval` and `sret`. | `Stage3Isa` has S-mode as a privilege level only: these CSRs read 0 and `sret` is illegal. `SocCore` and the Rust version have them. All traps go to M-mode, since there is no `medeleg`. | open | No theorem covers an S-mode kernel that handles traps. The refinement theorems exclude these CSRs and `sret` by a premise. |
| DEV-ISA-015 | Interrupts. | Not modelled. `wfi` in M-mode or S-mode stops the machine (`halted`). | scope | No theorem covers a trap that comes from outside the program. In the boot theorems `wfi` marks the end of the run. |
| DEV-ISA-016 | A trap jumps to the address in `mtvec`, also if it is 0. | If `mtvec = 0`, the machine stops (`trapped`): `mepc`, `mcause` and `mtval` hold the trap, and no further step changes the state. The Rust version and the emulator do the same. | open | A trap before the firmware has set `mtvec` ends the run in the model. The Stage-3 boot theorem states `trapped = false`, so this does not happen in it. |
| DEV-ISA-017 | `satp`, `mstatus`, `mepc` and `mtvec` are WARL. A `satp` write with an unsupported mode has no effect, `MPP` cannot hold an unsupported mode, the bits of `mstatus` for features that the machine does not have are read-only, and the low two bits of `mepc` read as zero without the C extension. | Values were stored as written, also `sstatus`, `stvec` and `sepc` in `SocCore`. `mret` with `MPP = 2` entered privilege mode 2. Now a write stores a legal value, the same one as in the Sail model (`legalSatp`, `legalMstatus`, `legalEpc`, `legalTvec`). `CsrLegal` holds after reset (`csrLegal_reset`) and in every state that a program reaches (`runStage3_csrLegal`). | fixed | Theorems over arbitrary CSR values still cover states that hardware cannot reach. |
| DEV-ISA-018 | `mcycle` counts clock cycles and `minstret` counts retired instructions. Both can be written. | Both read the same counter. It advances by one per step, including steps that trap; only `stepSecure` does not count a step that ends in a fetch access fault. Writes are ignored. | open | Theorems about `mcycle` count steps of the model, not clock cycles. |
| DEV-ISA-019 | The TLB may hold old translations until `sfence.vma`, and with them the results of older PMP checks. Other harts, caches and memory ordering have their own rules. | One hart with sequential memory and no TLB. A change to a page table or to PMP has effect at once; `fence` and `sfence.vma` only advance `pc` (`sfence.vma` traps in U-mode). | scope | This is one allowed behaviour. A missing `sfence.vma` in the firmware, after a change to a page table or to PMP, would not be noticed. |
| DEV-ISA-020 | (`stepSecure`) As above. | `stepSecure` ignores `satp`, has 4 PMP entries and has no `FENCE`, no `sfence.vma`, no RV64M and none of the `*w` instructions of RV64I. These words are illegal there. | scope | Stage-1 and Stage-2 theorems hold for `satp` in bare mode. `rtl_inst_refines_stepSecure` has this as a premise. Stage-1 or Stage-2 code that contains `FENCE` or `sfence.vma` traps in the model and not on hardware. |
| DEV-ISA-021 | (`step`) As above. | `step` covers the few instructions of the first boot ROM. It stores PMP registers but does not check accesses or lock bits, and any trap ends the run. | scope | Theorems about `step` say that the boot sequence runs. They say nothing about protection. |
| DEV-ISA-022 | (`SocCore`) Devices and extra checks on memory are up to the platform. | `SocCore` and the Rust version return 0 when a load outside M-mode reads the vault, even if PMP allows the load. In M-mode, 8-byte loads and stores from `0x10001000` to `0x10001047` reach the MAC unit and the vault zeroizer. `Stage3Isa` has neither: the load returns the memory contents, and the device addresses raise an access fault. | scope | The check for the vault looks only at the first byte of a load. A misaligned load that starts below the vault returns the vault bytes that it reaches if PMP allows it, so PMP has to protect the vault. Stores to the vault and instruction fetches from it are not checked at all, only PMP stops them. Allowed by the specification, but `SocCore` and `Stage3Isa` differ. `isStandardStage3Step` excludes both cases by a premise. |
| DEV-ISA-023 | (`translateSv39`) If `A` is clear, or `D` is clear on a store, the access ends in a page fault or hardware sets the bit. | `translateSv39` does not look at `A` and `D` in the entry that maps the page. It has no access width, so its result is about one address. | open | The model translates addresses that hardware refuses. The Stage-2B theorems that start from a successful translation therefore cover more than hardware allows. |
| DEV-ISA-024 | If a part of a misaligned access faults, `mtval` is the address of that part. | `mtval` is the address of the whole access. | open | Which accesses fault, and with which cause, is the same. A trap handler that reads `mtval` can see a lower address, by up to 7 bytes. No shipped kernel reads `mtval`. |
| DEV-ISA-025 | `mcause` and `scause` have to hold only the numbers of traps that exist. What a write of another value does is left open. | Every value is stored. | scope | Allowed by the specification. Only code that writes these CSRs itself can see it. |
| DEV-ISA-026 | An `mret` or `sret` that enters a mode below M clears `MPRV`. | `MPRV` kept its value. Now it is cleared (`mstatusMret_mprv`; `SocCore` does the same for `sret`). | fixed | `MPRV` has no effect in the model (DEV-ISA-007), so only a later read of `mstatus` differed. |

## Differences of the emulator `vm-rv64-emu`

The emulator runs the programs of `metal/`, and the fuzz test of their gates uses it as the oracle. This table lists
where it differs from `Stage3Isa`. For DEV-ISA-008, `mscratch` holds every value in the emulator, `mie` keeps only the bits
3, 7 and 11, and `mip` is always 0. These are legal values for a machine without S-mode (DEV-VM-002), and the Sail model
without S-mode gives the same. No theorem is about the emulator.

| ID | `Stage3Isa` | Emulator | Status | Consequence |
|---|---|---|---|---|
| DEV-VM-001 | Has `divu`, `remu`, `subw`, `sllw`, `srlw`, `sraw`, `slliw`, `srliw`, `sraiw`, `csrrsi`, `csrrci` and `sfence.vma`. | They are illegal instructions, as are the nine of DEV-ISA-013. | scope | A program that contains one traps. The emulator is not a complete RV64I machine. |
| DEV-VM-002 | Has S-mode as a privilege level. | Only M-mode and U-mode. `mret` with `MPP = 1` enters U-mode. | scope | The programs of `metal/` do not use S-mode. A machine without S-mode cannot hold this value in `MPP`. The emulator also accepts the addresses of the S-mode CSRs and of `medeleg` and `mideleg`, which do not exist on such a machine, and the S-mode fields of `mstatus` can be written. |
| DEV-VM-003 | Translates addresses under Sv39. | `satp` can be written and read, but addresses are never translated. | scope | Only PMP protects memory in the emulator. A machine without address translation reads 0 from `satp`. |
| DEV-VM-004 | The UART is one transmit register at `0x10000000`. | The UART covers 4 KiB from `0x10000000`, takes accesses of every width, returns what was written to its first 8 registers, and reports an empty transmit queue in register 5. | scope | Up to the platform. |
| DEV-VM-005 | `misa` reports I, S and U, and `minstret` counts steps. | Both read 0. | open | 0 is allowed for `misa`, not for `minstret` after an instruction. The programs of `metal/` read neither. |
| DEV-VM-006 | `ebreak` sets `mtval` to 0. | `ebreak` sets `mtval` to its own address. | scope | The specification allows both. |
| DEV-VM-007 | `mstatus` is `0xa00001800` after reset: `MPP = 3`, 64-bit S-mode and U-mode. | `mstatus` is `0x200000000` after reset: `MPP = 0`, 64-bit U-mode and no S-mode, as in the Sail model without S-mode. | scope | The specification fixes only `MIE`, `MPRV` and `MBE` after reset, and they are 0 in both. The other fields have to hold legal values. The lockstep test starts the emulator with the value of `Stage3Isa`, so it does not show this. |
| DEV-VM-008 | RAM is 64 KiB from `0x80000000`. | RAM is 256 KiB by default. | scope | Up to the platform. The lockstep test creates the emulator with 64 KiB, so it does not show this. |

## Differences of the setup of the Sail simulator

| ID | Lean models | Simulator | Status | Consequence |
|---|---|---|---|---|
| DEV-SAIL-001 | The UART is one transmit register at `0x10000000`, and register 5 reports an empty transmit queue. | A region of memory is at least one page. The whole page from `0x10000000` can be read and written with every width, and reads return what was stored, at first 0. | scope | Up to the platform. Only a byte that is stored at `0x10000000` is compared. |

## Choices that the specification leaves open

These are not deviations. They are listed because other implementations, such as QEMU, can choose
differently.

| Topic | Model |
|---|---|
| Which legal value a write of an illegal one stores | That of the Sail model. `pmpcfg` with `R=0, W=1`: no permissions. `MPP = 2`: U-mode. `mtvec` with a reserved mode: the old mode. `satp` with an unsupported mode: nothing changes. |
| Misaligned loads and stores inside one page, in bare mode and in M-mode | They succeed. PMP is checked for each byte, as if the access was carried out as several smaller ones. |
| Misaligned accesses that cross a page under Sv39 | They raise address-misaligned (cause 4 or 6). A fetch cannot cross a page, because `pc` is a multiple of 4 (DEV-ISA-005b). A page or access fault on the first byte comes first. The Sail model carries out such an access in two parts, and it stores the first part even if the second one faults. |
| `A` clear, or `D` clear on a store | Page fault. The walk does not write to the page table. |
| `mtval` | The faulting address for memory faults, the target for misaligned jumps, the instruction word for illegal instructions, 0 for `ecall` and `ebreak`. |
| PMP entries | 8. The address and configuration registers of the entries 8 to 15 exist and read 0. |
| `mvendorid`, `marchid`, `mimpid`, `mhartid` | Read as 0. |
| `misa` | Read-only. |

## Comparison with the official Sail model

`scripts/lockstep/lockstep.py run --sail PATH` runs `stepStage3` and `SocCore` step by step against the simulator that is
built from the [official Sail model](https://github.com/riscv/sail-riscv). It compares the registers, the memory, the CSRs, the mode,
the traps and the next address after every step. Last run: 2026-12-22 with version 0.17.1, 153 fixed programs and 1500 random ones.
Every difference that it found is covered by an entry of this file. After most of these differences the machines are in different states, and
the rest of the program is not compared. So about 70% of the 286,000 steps were compared: 200,000 of `stepStage3` and 197,000 of `SocCore`. They were
equal apart from the CSRs that the models ignore (DEV-ISA-008).

- The first runs found DEV-ISA-024, DEV-ISA-025 and DEV-ISA-026, that DEV-ISA-007 and DEV-ISA-017 also apply to CSRs of `SocCore`, and that
  DEV-ISA-019 also applies to PMP.
- The models agree with it in the points of the fixed entries. The comparison no longer accepts these differences, so a run fails if one comes back. The
  exception is DEV-ISA-005a, where both choices are allowed.
  Among the programs are reads of all 4096 CSR addresses.
- It confirms the open entries 007, 008, 013, 014, 016, 018 and 024.
- The nine instructions of DEV-ISA-013, which no theorem covers, give the same results in `SocCore`.
- `lockstep.py roms --sail PATH` runs the images of `os/build/`. All of them behave in the same way up to their last instruction.

This is a test and no proof. It says nothing about programs that were not run. Only a few programs reach `MPRV`, `MXR`, `TVM`, `TW` and `TSR` of
DEV-ISA-007. Not tested are writes to `mcountinhibit` and the `mhpm` registers of DEV-ISA-008, interrupts and delegated traps, which `sail.py` does not
support, and the older models `Rv64.step`, `Rv64.stepSecure` and `Sv39Mmu.translateSv39`. A proof would need the
[Lean version](https://github.com/riscv/sail-riscv) of the Sail model and a theorem that relates `stepStage3` to it.
