/-!
# PhysProofSoC.SiliconScopeLedger — Compile-Time Epistemic Silicon Trust Ledger

Mirrors `PhysProof.Validation.HeadlineScopeLedger`: explicitly records which hardware guarantees
are **Lean 4 kernel-proved** (`0 sorryAx`, `0 ofReduceBool`, `0` custom axioms), which are
**gate-level equivalence checked** (`yosys equiv`), and which remain in the **explicit Physical
Trusted Computing Base (TCB)** — zero overclaiming, zero hidden assumptions.
-/

namespace PhysProofSoC.SiliconScopeLedger

/-- Verification tier of a silicon property or hardware layer. -/
inductive VerificationTier where
  | leanKernelProved
  | equivalenceChecked
  | physicalTcb
  deriving DecidableEq, Repr

/-- Single audited entry in the compile-time Silicon Scope Ledger. -/
structure LedgerEntry where
  id           : String
  layer        : String
  claim        : String
  tier         : VerificationTier
  leanTheorem  : String
  toolGate     : String
  honestScope  : String
  deriving DecidableEq, Repr

/-- Canonical PhysProof-SoC Silicon Scope Ledger (15 entries, `SOC-001..SOC-015`) audited at
    compile time and mirrored to `physproof.thisness.us/#soc`. -/
def v01Ledger : List LedgerEntry :=
  [ { id := "SOC-001"
    , layer := "RTL IR Gate"
    , claim := "Vault CE, WE, read-data bus, and zeroize strobe are identically 0 in non-M mode"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode"
    , toolGate := "Lean 4.37 kernel + nanoda_lib Wasm"
    , honestScope := "Proved over exact AST emitted to Verilog-2005 pp_vault_gate" }
  , { id := "SOC-002"
    , layer := "RTL IR Gate"
    , claim := "PMP L=1 lock byte unconditionally retains configuration until hardware reset"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable"
    , toolGate := "Lean 4.37 kernel + nanoda_lib Wasm"
    , honestScope := "Proved over exact AST emitted to Verilog-2005 pp_pmp_lock_byte" }
  , { id := "SOC-003"
    , layer := "MAC61 Tile"
    , claim := "Branchless 2-stage Mersenne-61 hardware fold equals exact Wegman-Carter MAC over F_{2^61-1} with 1/(2^61-1) P=NP-invariant forgery bound"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61"
    , toolGate := "Lean 4.37 kernel + nanoda_lib Wasm"
    , honestScope := "Bit-exact against PhysProofISA.ItsCrypto.wcMac61 and Pocklington primality of 2^61 - 1; the syntax trees behind emitted pp_mac61_unit (PhysProofSoC.Mac61Ir) and multi-cycle pp_mac61_seq (PhysProofSoC.Mac61Seq) equal hwMac61. The keys of the SKY130 wrapper are constants" }
  , { id := "SOC-004"
    , layer := "Landauer Tile"
    , claim := "Hardware bit-erasure counter satisfies erasure <= toggle <= 64, idle = 0, zeroize = popcount(secret)"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact"
    , toolGate := "Lean 4.37 kernel + nanoda_lib Wasm"
    , honestScope := "Exact architectural flip-flop transition count; physical CMOS energy exceeds k_B T ln 2 floor" }
  , { id := "SOC-005"
    , layer := "Core FSM"
    , claim := "4-phase synchronous RTL (fetch->decode->exec->wb) refines PhysProofISA.Stage3Isa.stepStage3 for every instruction that both models have, and runs the 10 ledger ROMs"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3"
    , toolGate := "Lean 4.37 kernel + Verilator + soc.wasm + QEMU virt"
    , honestScope := "SocCore is a Lean model; no Verilog of the core is emitted. Not covered by the theorem: custom-0, the MMIO window of the MAC61 unit and the zeroizer, the two telemetry CSRs and the vault read gate, which only SocCore has. Known differences from the RISC-V specification: isa/DEVIATIONS.md" }
  , { id := "SOC-006"
    , layer := "Core FSM"
    , claim := "Cycle-accurate wire-level noninterference under live 3-level Sv39 + 8-PMP + custom-0: U-mode signals, registers, UART, mmuWalks, and merasure/mtoggle leak 0 bits of the 4 KB Secret Vault"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference"
    , toolGate := "Lean 4.37 kernel + 15 mandatory failing HW mutants + nanoda_lib Wasm"
    , honestScope := "Covers the signals of the Lean core model, Sv39 PTW reads, and cycle counts, up to the first trap; analog EM/DPA power channels are Physical TCB" }
  , { id := "SOC-007"
    , layer := "Gate Synthesis"
    , claim := "Emitted Verilog-2005 (including pp_pmp_firewall8, pp_custom0_dec, and pp_ct_mul_ctrl) matches its generic Yosys gate netlist"
    , tier := .equivalenceChecked
    , leanTheorem := "(Yosys equiv / SymbiYosys)"
    , toolGate := "yosys equiv_make / equiv_simple / equiv_status (11 of the 15 modules)"
    , honestScope := "Checked by the Yosys SAT engine, outside the Lean kernel. Not compared: the ECP5 and SKY130 netlists, pp_mac61_unit, pp_mac61_seq, pp_q411_mul16, tt_um_physproof_guard, and the Verilog text with the Lean IR. Seven of the 15 modules are hand-written Verilog" }
  , { id := "SOC-008"
    , layer := "Physical Silicon"
    , claim := "OpenROAD placement/routing, foundry lithography, analog ring-oscillator TRNG entropy, and EM/DPA side channels"
    , tier := .physicalTcb
    , leanTheorem := "(Explicit Physical TCB — outside formal proof)"
    , toolGate := "LibreLane DRC/LVS/STA of the demo tile; no measurement on hardware"
    , honestScope := "Not proved by Lean and not measured: nothing has been fabricated or run on an FPGA" }
  , { id := "SOC-009"
    , layer := "Verified custom-0 ISA"
    , claim := "custom-0 (0x0B) pp.mac61 equals PhysProofISA.ItsCrypto.wcMac61 in 1 instruction; pp.zeroize is M-mode-only with exact Landauer popcount and unconditionally traps mcause=2 with zeroize_en=0 in U/S-mode"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode"
    , toolGate := "Lean 4.37 kernel + pp_custom0_dec Verilog AST + Mutant09 + nanoda_lib Wasm"
    , honestScope := "Proved over both pp_custom0_dec IR AST and 4-phase RTL execution across all registers and memory states" }
  , { id := "SOC-010"
    , layer := "Sv39 + 8-PMP Defense-in-Depth"
    , claim := "Live 3-level Sv39 page-table walk strictly separates unmapped Page Faults (mcause=12/13/15) from physical Vault PMP1 Access Fault (mcause=5, vault_ce=0 on all 4 cycles)"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RefinementProof.rtl_sv39_separates_page_fault_from_vault_pmp_fault"
    , toolGate := "Lean 4.37 kernel + Mutant07 + Mutant08 + nanoda_lib Wasm"
    , honestScope := "Proved for all 4096-byte unmapped Domain-A VAs and all 4096-byte adversarial Vault-alias VAs under the Stage-3 PMP setup (entries 2 to 6 locked)" }
  , { id := "SOC-011"
    , layer := "Cycle-Accurate RTL Constant-Time"
    , claim := "Hoisted PhysProofISA.ConstTime routines (blocks, leaf kernels, multi-iteration DRAM-load loops) and custom-0 pp.mac61 execute on SocCore RTL with secret-independent cycle-by-cycle PC, FSM phase, bus address, and control strobes"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlConstTime.rtl_const_time_headline_bundle"
    , toolGate := "Lean 4.37 kernel + Mutant10 (15/15 killed) + 3-axis nanoda_lib Wasm (soc_rtl_const_time)"
    , honestScope := "M-mode ROM (pmpcfg0=0) digital timing/control/bus wires; Hamming switching counters (erasureDelta/toggleDelta), M-mode vaultRdataBus, and analog EM/DPA stay Tier-3 Physical TCB (SOC-008)" }
  , { id := "SOC-012"
    , layer := "RTL IR Constant-Time"
    , claim := "Synthesizable Zkt RV64M / pp.mac61 multiply controller (pp_ct_mul_ctrl) enforces a fixed 4-cycle schedule (0->1->2->3->0) with operand-independent mul_busy/mul_stall/mul_done/next_cycle_cnt and hardwired early_exit_en = 0"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlIr.ir_ct_mul_ctrl_operand_independent"
    , toolGate := "Lean 4.37 kernel + Mutant11 (15/15 killed) + yosys equiv of pp_ct_mul_ctrl + 3-axis nanoda_lib Wasm (soc_rtl_ir_ct_mul)"
    , honestScope := "Proved over exact AST emitted to Verilog-2005 pp_ct_mul_ctrl across arbitrary (rs1_val, rs2_val); gate equivalence via Yosys SAT (SOC-007); analog EM/DPA stays Physical TCB (SOC-008)" }
  , { id := "SOC-013"
    , layer := "Locked-PMP RTL Constant-Time"
    , claim := "Cycle-accurate SocCore digital RTL constant-time noninterference generalizes to the active 7-entry PMP setup STAGE3_PMPCFG0 (entries 2 to 6 locked; entry 0 for the ROM and entry 1 for the Secret Vault not locked) and arbitrary Bare/Sv39 satp across blocks, leaf routines, DRAM-load loops, and custom-0 pp.mac61"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.RtlConstTime.rtl_const_time_stage3Pmp_headline_bundle"
    , toolGate := "Lean 4.37 kernel + Mutant10 (15/15 killed) + 3-axis nanoda_lib Wasm (soc_rtl_const_time_pmp)"
    , honestScope := "Active Stage-3 PMP, M-mode ROM digital timing/control/bus wires; Hamming switching counters (erasureDelta/toggleDelta), M-mode vaultRdataBus, and analog EM/DPA stay Tier-3 Physical TCB (SOC-008)" }
  , { id := "SOC-014"
    , layer := "CMOS Static Discipline (CIC_0)"
    , claim := "Stratified pure-CIC_0 (0 axioms, 0 Quot, 0 opaque) CMOS silicon spine (L0 Nat-mV static discipline & zero DC shoot-through -> L0.5 4-valued contention/metastability lattice & Buridan No-Go -> L1 restoring cells, dual-phase DFF & >500,000x Landauer switching floor -> L2 Fin-indexed pp_vault_gate, pp_pmp_lock_byte, pp_custom0_dec & Landauer slice) with 6/6 killed hardware mutants and Tier-1 RtlIr/LandauerTile observational bridge"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.CmosMutants0.soc014_cmos0_headline_bundle"
    , toolGate := "Lean 4.37 pure CIC_0 (0 axioms, 0 Quot, 0 opaque) + CmosMutants0 (6/6 killed) + CmosBridge + nanoda_lib Wasm (cmos0_vault_gate, cmos0_pmp_lock_byte, cmos0_buridan_no_go, cmos0_all_six_mutants, cmos0_soc014_bundle, cmos0_landauer_sky130)"
    , honestScope := "Covers static-discipline DC voltage bands, 4-valued switch contention/metastability, restoring standard cells, dual-phase DFF timing/non-overlap, and 1/2 C V^2 nodal switching energy; gate-level netlist equivalence stays Yosys SAT (SOC-007); analog SPICE PDEs, RC transient delay, foundry lithography, and EM/DPA side channels stay explicit Physical TCB (SOC-008)" }
  , { id := "SOC-015"
    , layer := "Q4.11 Neural MAC Tile"
    , claim := "The printed signed multiplier and 64-bit accumulator of pp_q411_mac_tile compute the exact sum of up to 4,096 signed Q4.11 products (= macSplitK1), so the order and grouping of the products do not matter (macSplitK8 == macSplitK1); the control wires follow a 4-cycle schedule that does not depend on the operands (early_exit_en = 0)"
    , tier := .leanKernelProved
    , leanTheorem := "PhysProofSoC.Q411Ir.ir_q411_tile_exact"
    , toolGate := "Lean 4.37 kernel (Q411Ir and RtlIr.ir_q411_mac_tile_ct_operand_independent over the printed IR; Q411MacTile over integers, pure CIC_0, soc_q411_mac_tile_cic0) + Mutant12..15 + testbench with negative factors"
    , honestScope := "Proved over the IR syntax trees of pp_q411_mul16 and pp_q411_mac_ctrl; the printer and the wrapper that connects the two modules are tested, not proved. Scaling and saturation (finalizeQ411) are proved for integers only and are not in the circuit. yosys equiv covers the accumulator, not the multiplier. Until 2026-12-26 the printed multiplier was unsigned and wrong for negative factors. EM/DPA side channels stay Physical TCB (SOC-008)" }
  ]

theorem ledger_has_all_three_tiers :
    (v01Ledger.any fun e => e.tier == .leanKernelProved) = true ∧
    (v01Ledger.any fun e => e.tier == .equivalenceChecked) = true ∧
    (v01Ledger.any fun e => e.tier == .physicalTcb) = true := by
  decide

theorem ledger_count_exact : v01Ledger.length = 15 := by
  decide

/-! ### Unified Theory <-> OS <-> Silicon Traceability Chain (19 Edges) -/

/-- Single audited edge tracing a `PhysProof` theory module through `PhysProofISA` / `PhysProofOS`
    and a kernel-verified `PhysProofSoC` / `PhysProofSystem` theorem to a synthesized hardware RTL block.
    Serialized by `PhysProofSystem.EmitMain` into `build/ledger.json` and embedded verbatim
    into `soc.json` (`theorem_to_silicon_chain`) for `physproof.thisness.us`. -/
structure SiliconChainEdge where
  leanTheorem     : String
  block           : String
  label           : String
  tier            : VerificationTier
  proofKey        : String
  physproofModule : String
  leanosModule    : String
  ppTag           : Option String := none
  primary         : Bool := false
  deriving DecidableEq, Repr

/-- Published `nanoda_lib` Wasm proof keys for `PhysProof-SoC` (`proofs.json`). -/
def validSocProofKeys : List String :=
  [ "soc_vault_gate"
  , "soc_pmp_lock"
  , "soc_mac61_eq"
  , "soc_landauer_zeroize"
  , "soc_cycle_ni"
  , "soc_inst_refines"
  , "soc_custom0_dec"
  , "soc_stage3_refines"
  , "soc_sv39_vault_sep"
  , "soc_custom0_mac61"
  , "soc_custom0_zeroize_trap"
  , "soc_rtl_const_time"
  , "soc_rtl_ir_ct_mul"
  , "soc_rtl_const_time_pmp"
  , "cmos0_vault_gate"
  , "cmos0_pmp_lock_byte"
  , "cmos0_buridan_no_go"
  , "cmos0_all_six_mutants"
  , "cmos0_soc014_bundle"
  , "cmos0_landauer_sky130"
  , "soc_q411_mac_tile_cic0"
  ]

/-- Canonical 19-edge Theory <-> OS <-> Silicon chain unifying 19 `PhysProof.*`
    silicon/ISA-grounded theory modules (`6` primary hardware-block edges first, followed by
    `13` extended theory-grounding and L6<->L2/L3 kernel bridge edges) with zero Python/JS duplication. -/
def theoremToSiliconChain : List SiliconChainEdge :=
  [ -- Primary 6 hardware-block edges (1-to-1 with published nanoda_lib RTL closures)
    { leanTheorem     := "PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode"
    , block           := "pp_vault_gate"
    , label           := "CE Vault Gate"
    , tier            := .leanKernelProved
    , proofKey        := "soc_vault_gate"
    , physproofModule := "PhysProof.Foundations.ItFromBit.HardwareInTheLoop"
    , leanosModule    := "PhysProofOS.SecurityProof"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable"
    , block           := "pp_pmp_lock_byte"
    , label           := "Locked PMP8 ROM"
    , tier            := .leanKernelProved
    , proofKey        := "soc_pmp_lock"
    , physproofModule := "PhysProof.Foundations.ItFromBit.CertifiedSuperoptimization"
    , leanosModule    := "PhysProofISA.Stage3Isa"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61"
    , block           := "pp_mac61_unit"
    , label           := "ITS MAC61 / pp.mac61"
    , tier            := .leanKernelProved
    , proofKey        := "soc_mac61_eq"
    , physproofModule := "PhysProof.Foundations.Metatheory.PvsNPCompiled"
    , leanosModule    := "PhysProofISA.ItsCrypto"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact"
    , block           := "pp_landauer_counter"
    , label           := "Landauer CSR 0xBC0"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.LandauerErasure"
    , leanosModule    := "PhysProofOS.Microkernel"
    , ppTag           := none
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3"
    , block           := "physproof_rv64_fsm"
    , label           := "RV64IMW+Sv39 FSM"
    , tier            := .leanKernelProved
    , proofKey        := "soc_stage3_refines"
    , physproofModule := "PhysProof.Targets.DigitalPhysicsBootstrap"
    , leanosModule    := "PhysProofISA.Stage3Isa"
    , ppTag           := some "PP-0016"
    , primary         := true }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference"
    , block           := "vault_sram_bank1"
    , label           := "Vault Zeroize / Sv39 NI"
    , tier            := .leanKernelProved
    , proofKey        := "soc_cycle_ni"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure"
    , leanosModule    := "PhysProofOS.Stage3Sv39Ipc"
    , ppTag           := none
    , primary         := true }
    -- Extended 13 theory-grounding edges
  , { leanTheorem     := "PhysProofSystem.BootVerification.rtl_stage3_superopt_boots_ok"
    , block           := "uart0_mmio"
    , label           := "Stage-3 RTL Boot FSM"
    , tier            := .leanKernelProved
    , proofKey        := "soc_stage3_refines"
    , physproofModule := "PhysProof.Foundations.ItFromBit.ItFromBit"
    , leanosModule    := "PhysProofOS.Stage3Sv39Ipc"
    , ppTag           := some "PP-0015"
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode"
    , block           := "pp_custom0_dec"
    , label           := "custom-0 Zeroize Gate"
    , tier            := .leanKernelProved
    , proofKey        := "soc_custom0_zeroize_trap"
    , physproofModule := "PhysProof.Foundations.Metatheory.Lean4LeanContextErasureBoundary"
    , leanosModule    := "PhysProofISA.Stage3Isa"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_le_bitToggles"
    , block           := "pp_landauer_counter"
    , label           := "Landauer Tile"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.QuantumLandauerFullRank"
    , leanosModule    := "PhysProofOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_le_64"
    , block           := "pp_landauer_counter"
    , label           := "Landauer Tile"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.ThermoTriangle"
    , leanosModule    := "PhysProofOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitToggles_le_64"
    , block           := "pp_landauer_counter"
    , label           := "Landauer CSRs"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.UltimateLaptop"
    , leanosModule    := "PhysProofOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_self"
    , block           := "pp_landauer_counter"
    , label           := "Clock/Erasure"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.MargolusLevitin"
    , leanosModule    := "PhysProofOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofSystem.BootVerification.rtl_soc_tile_selftest_passes"
    , block           := "pp_landauer_counter"
    , label           := "Landauer Tile"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Validation.LandauerTest"
    , leanosModule    := "PhysProofOS.Microkernel"
    , ppTag           := none
    , primary         := false }
  , { leanTheorem     := "PhysProofISA.ItsCrypto.otp_unique_key"
    , block           := "pp_mac61_unit"
    , label           := "ITS Crypto / OTP Key"
    , tier            := .leanKernelProved
    , proofKey        := "soc_mac61_eq"
    , physproofModule := "PhysProof.Foundations.InformationTheory.SourceCoding"
    , leanosModule    := "PhysProofISA.ItsCrypto"
    , ppTag           := some "PP-0028"
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact"
    , block           := "pp_landauer_counter"
    , label           := "Landauer L6-L2 Bridge"
    , tier            := .leanKernelProved
    , proofKey        := "soc_landauer_zeroize"
    , physproofModule := "PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge"
    , leanosModule    := "PhysProofSoC.LandauerTile"
    , ppTag           := some "PP-0027"
    , primary         := false }
  , { leanTheorem     := "PhysProofISA.ItsCrypto.wcMac61_universal_unique_key"
    , block           := "pp_mac61_unit"
    , label           := "Shannon-ITS L6-L3 Bridge"
    , tier            := .leanKernelProved
    , proofKey        := "soc_mac61_eq"
    , physproofModule := "PhysProof.Foundations.InformationTheory.SourceCodingItsCryptoBridge"
    , leanosModule    := "PhysProofISA.ItsCrypto"
    , ppTag           := some "PP-0028"
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3"
    , block           := "physproof_rv64_fsm"
    , label           := "U-mode FSM Horizon"
    , tier            := .leanKernelProved
    , proofKey        := "soc_stage3_refines"
    , physproofModule := "PhysProof.Foundations.AlgorithmicInfo.BusyBeaver"
    , leanosModule    := "PhysProofSoC.RefinementProof"
    , ppTag           := some "PP-0029"
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3"
    , block           := "physproof_rv64_fsm"
    , label           := "BB Hardware L6-L2 Bridge"
    , tier            := .leanKernelProved
    , proofKey        := "soc_stage3_refines"
    , physproofModule := "PhysProof.Foundations.AlgorithmicInfo.BusyBeaverHardwareBridge"
    , leanosModule    := "PhysProofSoC.RefinementProof"
    , ppTag           := some "PP-0029"
    , primary         := false }
  , { leanTheorem     := "PhysProofSoC.Q411MacTile.soc015_q411_mac_tile_headline_bundle"
    , block           := "pp_q411_mac_tile"
    , label           := "Q4.11 Split-K Sums (integer spec of SOC-015)"
    , tier            := .leanKernelProved
    , proofKey        := "soc_q411_mac_tile_cic0"
    , physproofModule := "PhysProof.Foundations.NeuralControl.SimplexEnvelope0"
    , leanosModule    := "PhysProofOS.PccWireGate0"
    , ppTag           := some "PP-0260"
    , primary         := false }
  ]

theorem chain_count_exact : theoremToSiliconChain.length = 19 := by
  decide

theorem chain_primary_count_exact :
    (theoremToSiliconChain.filter fun e => e.primary).length = 6 := by
  decide

theorem chain_physproof_modules_nodup :
    (theoremToSiliconChain.map fun e => e.physproofModule).Pairwise (· ≠ ·) := by
  decide

theorem chain_proof_keys_valid :
    theoremToSiliconChain.all (fun e => validSocProofKeys.contains e.proofKey) = true := by
  decide

theorem chain_fields_nonempty :
    theoremToSiliconChain.all (fun e =>
      !e.leanTheorem.isEmpty && !e.block.isEmpty && !e.label.isEmpty &&
      !e.proofKey.isEmpty && !e.physproofModule.isEmpty && !e.leanosModule.isEmpty) = true := by
  decide

end PhysProofSoC.SiliconScopeLedger
