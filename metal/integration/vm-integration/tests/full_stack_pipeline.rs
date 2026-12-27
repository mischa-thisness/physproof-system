//! Full-Stack Cross-Track Integration Tests for Verified Metal v0.3.0:
//! 1. Real 32-bit RV64IM machine code -> `vm-isa-rv64` lifter -> `metal-smt` 64-bit `QF_BV`
//!    refutation -> real binary `.lrat` proof -> packed `.pcbm` v1 bundle -> `stage0-lrat-check`
//!    admission -> cycle-accurate locked-PMP RV64IM boot (`"VM_PCBM_OK\n"`).
//! 2. Real RV64IM machine-code binary mutant rejected statically by `verify_bundle_with_oracle`, and bad
//!    memory and loop obligations refuted by the `metal-smt` oracles of all three ISAs.
//! 3. Active Angluin $L^*$ peripheral learning (`AppleDcpDartOracle`, `VirtioNetOracle`,
//!    `NvmeQueueOracle`) + QEMU/`m1n1` trace import -> `.hcd` contract -> `metal-smt` 64-bit
//!    IOMMU `LRAT` verification + rogue-DMA counterexample refutation.

use vm_integration::{MetalSmtRv64Oracle, verify_hcd_iommu_contract};
use vm_rv64_emu::decode::{Instruction, encode_const};
use vm_rv64_emu::exec::{HaltReason, Rv64Emulator};
use vm_rv64_emu::kernel::{
    EXPECTED_KERNEL_UART_OUTPUT, PCBM_ECALL_EXIT, STAGE0_MONITOR_BASE,
    verified_uart_packet_kernel_pcbm, verified_uart_packet_kernel_spec,
    verified_uart_packet_kernel_text,
};
use vm_rv64_emu::verify::{VerifyConfig, VerifyError, verify_bundle_with_oracle};
use vm_pcbm_format::{PcbmBundle, encode_pcbm};
use vm_trace_learn::{
    AppleDcpDartOracle, LearnHcdConfig, NvmeQueueOracle, VirtioNetOracle,
    import_m1n1_hypervisor_log, import_qemu_mmio_log, learn_and_emit_hcd,
};

#[test]
fn full_stack_rv64_binary_to_metal_smt_lrat_pcbm_and_locked_pmp_boot() {
    // 1. Parse the real compiled 33-instruction RV64IM kernel `.pcbm` v1 bundle
    let raw_pcbm = verified_uart_packet_kernel_pcbm();
    let bundle = PcbmBundle::parse(&raw_pcbm).expect("canonical RV64IM .pcbm must parse");

    // 2. Lift raw 32-bit machine words AND prove EVERY memory access & loop bound inside
    //    `metal-smt` (64-bit QF_BV + 2WL CDCL + independent binary `stage0-lrat-check`)!
    let oracle = MetalSmtRv64Oracle::new();
    let cfg = VerifyConfig::default();
    let report = verify_bundle_with_oracle(&bundle, &cfg, &oracle)
        .expect("verified RV64IM kernel must pass abstract + metal-smt LRAT oracle");

    let proof_bundle = oracle.take_proof_bundle();
    assert!(
        proof_bundle.memory_proofs >= 2,
        "expected >=2 lifted RV64IM memory obligations proved in metal-smt"
    );
    assert!(
        proof_bundle.loop_proofs >= 1,
        "expected >=1 lifted RV64IM loop termination bound proved in metal-smt"
    );
    assert!(
        proof_bundle.total_lrat_steps > 0 && !proof_bundle.combined_lrat_binary.is_empty(),
        "metal-smt must emit non-empty binary LRAT proof certificate"
    );
    assert_eq!(report.oracle_proof_id, Some(proof_bundle.total_lrat_steps as u64));

    // Every obligation keeps its own proof: length, then the binary LRAT of the certificate.
    assert_eq!(proof_bundle.certs.len(), proof_bundle.memory_proofs + proof_bundle.loop_proofs);
    let mut rest = proof_bundle.combined_lrat_binary.as_slice();
    for cert in &proof_bundle.certs {
        let (len, tail) = rest.split_first_chunk::<4>().expect("length of the next proof");
        let (proof, tail) = tail.split_at(u32::from_le_bytes(*len) as usize);
        assert_eq!(proof, cert.to_binary().expect("binary LRAT"));
        rest = tail;
    }
    assert!(rest.is_empty());

    // 3. Repackage `.text` + the binary `.lrat` proofs of all obligations into a full Proof-Carrying `.pcbm` bundle!
    let text_bytes = verified_uart_packet_kernel_text();
    let spec = verified_uart_packet_kernel_spec();
    let full_pcbm_bytes =
        encode_pcbm(&spec, &text_bytes, &proof_bundle.combined_lrat_binary).expect("encode .pcbm");
    let full_bundle = PcbmBundle::parse(&full_pcbm_bytes).expect("parse full .pcbm with LRAT");
    assert_eq!(full_bundle.proof, proof_bundle.combined_lrat_binary.as_slice());

    // 4. Independently verify the binary LRAT proofs via `stage0-lrat-check`
    for cert in &proof_bundle.certs {
        cert.verify_binary()
            .expect("stage0-lrat-check must verify every embedded binary LRAT proof");
    }

    // 5. Boot the verified `.pcbm` payload on our cycle-accurate RV64IM + locked NAPOT PMP CPU!
    let mut cpu = Rv64Emulator::new();
    let outcome = cpu.run_umode_payload(
        full_bundle.text,
        full_bundle.header.entry_offset,
        42,
        16,
        full_bundle.header.wcet_cycles as u64,
    );
    assert_eq!(
        outcome.halt,
        HaltReason::UmodeEcall { syscall_id: PCBM_ECALL_EXIT, exit_code: 0 }
    );
    assert_eq!(outcome.uart_tx.as_slice(), EXPECTED_KERNEL_UART_OUTPUT);
}

#[test]
fn full_stack_rejects_real_rv64_machine_code_mutant_via_verifier() {
    // Rogue binary attempting a direct write into Stage-0 Monitor RAM 0x8000_0000. LUI sign-extends on
    // RV64, so the address is built by a shift.
    let words = [
        encode_const(Instruction::Addi { rd: 5, rs1: 0, imm: 1 }),
        encode_const(Instruction::Slli { rd: 5, rs1: 5, shamt: 31 }),
        encode_const(Instruction::Sw { rs1: 5, rs2: 0, imm: 0 }),
        encode_const(Instruction::Addi { rd: 17, rs1: 0, imm: PCBM_ECALL_EXIT as i32 }),
        encode_const(Instruction::Ecall),
    ];

    let mut text = Vec::new();
    for w in words {
        text.extend_from_slice(&w.to_le_bytes());
    }
    let spec = verified_uart_packet_kernel_spec();
    let raw = encode_pcbm(&spec, &text, &[]).expect("encode rogue .pcbm");
    let bundle = PcbmBundle::parse(&raw).expect("parse rogue .pcbm");

    let oracle = MetalSmtRv64Oracle::new();
    let res = verify_bundle_with_oracle(&bundle, &VerifyConfig::default(), &oracle);
    // The abstract verifier refuses while it lifts the store and does not ask the oracle, see the
    // `metal_smt_*_oracle_refutes_bad_obligations` tests for that.
    assert!(
        matches!(res, Err(VerifyError::MonitorVaultViolation { .. })),
        "rogue Stage-0 write RV64IM binary must be statically rejected before boot: {res:?}"
    );
}

#[test]
fn metal_smt_rv64_oracle_refutes_bad_obligations() {
    use vm_rv64_emu::verify::{
        AuthorizedRegion, LoopObligation, MemoryObligation, SmtRefutationOracle,
    };
    let raw = verified_uart_packet_kernel_pcbm();
    let bundle = PcbmBundle::parse(&raw).expect("canonical .pcbm must parse");
    let cfg = VerifyConfig::default();
    let oracle = MetalSmtRv64Oracle::new();
    let report = verify_bundle_with_oracle(&bundle, &cfg, &oracle).expect("canonical kernel");
    let ask = |mem: &[MemoryObligation], loops: &[LoopObligation]| {
        oracle.verify_obligations(&bundle, cfg.code_base, mem, loops)
    };
    let arena = *report
        .memory_obligations
        .iter()
        .find(|ob| ob.region == AuthorizedRegion::Arena)
        .expect("the kernel uses its arena");
    assert!(ask(&[arena], &report.loop_obligations).is_ok());

    // Straddles the end of the arena, starts below it, wraps around 2^64: each violates one part of the query.
    let arena_end = bundle.header.arena_base + bundle.header.arena_size;
    for (addr_min, addr_max) in [
        (arena.addr_min, arena_end),
        (bundle.header.arena_base - 1, arena.addr_max),
        (u64::MAX, u64::MAX),
    ] {
        let bad = MemoryObligation { addr_min, addr_max, ..arena };
        assert_eq!(ask(&[bad], &[]), Err(VerifyError::OracleRefuted { pc: arena.pc }));
    }

    // Inside the authorized region, but the monitor window covers the arena.
    let vault = MetalSmtRv64Oracle::with_monitor_window(bundle.header.arena_base, bundle.header.arena_size);
    assert_eq!(
        vault.verify_obligations(&bundle, cfg.code_base, &[arena], &[]),
        Err(VerifyError::OracleRefuted { pc: arena.pc })
    );

    // One iteration more than the cycle budget allows.
    let bad_loop = LoopObligation {
        max_iterations: bundle.header.wcet_cycles as u64 + 1,
        ..report.loop_obligations[0]
    };
    assert_eq!(
        ask(&[], &[bad_loop]),
        Err(VerifyError::OracleRefuted { pc: bad_loop.back_edge_pc })
    );
}

#[test]
fn metal_smt_aarch64_oracle_refutes_bad_obligations() {
    use vm_integration::MetalSmtAarch64Oracle;
    use vm_isa_aarch64::verify::{
        AuthorizedRegion, LoopObligation, MemoryObligation, SmtRefutationOracle, VerifyConfig,
        VerifyError, verify_bundle_with_oracle,
    };
    let raw = vm_isa_aarch64::kernel::verified_aarch64_uart_kernel_vmp_pcbm();
    let bundle = PcbmBundle::parse(&raw).expect("canonical .pcbm must parse");
    let cfg = VerifyConfig::default();
    let oracle = MetalSmtAarch64Oracle::new();
    let report = verify_bundle_with_oracle(&bundle, &cfg, &oracle).expect("canonical kernel");
    let ask = |mem: &[MemoryObligation], loops: &[LoopObligation]| {
        oracle.verify_obligations(&bundle, cfg.code_base, mem, loops)
    };
    let arena = *report
        .memory_obligations
        .iter()
        .find(|ob| ob.region == AuthorizedRegion::Arena)
        .expect("the kernel uses its arena");
    assert!(ask(&[arena], &report.loop_obligations).is_ok());

    // Straddles the end of the arena, starts below it, wraps around 2^64: each violates one part of the query.
    let arena_end = bundle.header.arena_base + bundle.header.arena_size;
    for (addr_min, addr_max) in [
        (arena.addr_min, arena_end),
        (bundle.header.arena_base - 1, arena.addr_max),
        (u64::MAX, u64::MAX),
    ] {
        let bad = MemoryObligation { addr_min, addr_max, ..arena };
        assert_eq!(ask(&[bad], &[]), Err(VerifyError::OracleRefuted { pc: arena.pc }));
    }

    // Inside the authorized region, but the monitor window covers the arena.
    let vault = MetalSmtAarch64Oracle::with_monitor_window(bundle.header.arena_base, bundle.header.arena_size);
    assert_eq!(
        vault.verify_obligations(&bundle, cfg.code_base, &[arena], &[]),
        Err(VerifyError::OracleRefuted { pc: arena.pc })
    );

    // One iteration more than the cycle budget allows.
    let bad_loop = LoopObligation {
        max_iterations: bundle.header.wcet_cycles as u64 + 1,
        ..report.loop_obligations[0]
    };
    assert_eq!(
        ask(&[], &[bad_loop]),
        Err(VerifyError::OracleRefuted { pc: bad_loop.back_edge_pc })
    );
}

#[test]
fn metal_smt_x86_64_oracle_refutes_bad_obligations() {
    use vm_integration::MetalSmtX86_64Oracle;
    use vm_isa_x86_64::verify::{
        AuthorizedRegion, LoopObligation, MemoryObligation, SmtRefutationOracle, VerifyConfig,
        VerifyError, verify_bundle_with_oracle,
    };
    let raw = vm_isa_x86_64::kernel::verified_x86_64_dma_vmx_kernel_vmp_pcbm();
    let bundle = PcbmBundle::parse(&raw).expect("canonical .pcbm must parse");
    let cfg = VerifyConfig::default();
    let oracle = MetalSmtX86_64Oracle::new();
    let report = verify_bundle_with_oracle(&bundle, &cfg, &oracle).expect("canonical kernel");
    let ask = |mem: &[MemoryObligation], loops: &[LoopObligation]| {
        oracle.verify_obligations(&bundle, cfg.code_base, cfg.vtd_dma_base, cfg.vtd_dma_size, mem, loops)
    };
    let arena = *report
        .memory_obligations
        .iter()
        .find(|ob| ob.region == AuthorizedRegion::Arena)
        .expect("the kernel uses its arena");
    assert!(ask(&[arena], &report.loop_obligations).is_ok());

    // Straddles the end of the arena, starts below it, wraps around 2^64: each violates one part of the query.
    let arena_end = bundle.header.arena_base + bundle.header.arena_size;
    for (addr_min, addr_max) in [
        (arena.addr_min, arena_end),
        (bundle.header.arena_base - 1, arena.addr_max),
        (u64::MAX, u64::MAX),
    ] {
        let bad = MemoryObligation { addr_min, addr_max, ..arena };
        assert_eq!(ask(&[bad], &[]), Err(VerifyError::OracleRefuted { pc: arena.pc }));
    }

    // Inside the authorized region, but the monitor window covers the arena.
    let vault = MetalSmtX86_64Oracle::with_monitor_window(bundle.header.arena_base, bundle.header.arena_size);
    assert_eq!(
        vault.verify_obligations(&bundle, cfg.code_base, cfg.vtd_dma_base, cfg.vtd_dma_size, &[arena], &[]),
        Err(VerifyError::OracleRefuted { pc: arena.pc })
    );

    // One iteration more than the cycle budget allows.
    let bad_loop = LoopObligation {
        max_iterations: bundle.header.wcet_cycles as u64 + 1,
        ..report.loop_obligations[0]
    };
    assert_eq!(
        ask(&[], &[bad_loop]),
        Err(VerifyError::OracleRefuted { pc: bad_loop.back_edge_pc })
    );
}

#[test]
fn hcd_iommu_aperture_must_not_reach_into_the_monitor() {
    let prof = VirtioNetOracle::profile();
    let mut contract =
        learn_and_emit_hcd(&mut VirtioNetOracle::new(), &[], &LearnHcdConfig::from_profile(&prof)).contract;
    assert!(verify_hcd_iommu_contract(&contract).is_ok());

    contract.iommu_aperture_size = 0x1_0000;
    // Directly behind the monitor.
    contract.iommu_aperture_base = STAGE0_MONITOR_BASE + 0x1_0000;
    assert!(verify_hcd_iommu_contract(&contract).is_ok());
    // Covers the top 4 KiB, or only the last byte, of the monitor; the descriptor ring itself lies behind it.
    for base in [STAGE0_MONITOR_BASE + 0xF000, STAGE0_MONITOR_BASE + 0xFFFF] {
        contract.iommu_aperture_base = base;
        assert!(verify_hcd_iommu_contract(&contract).is_err(), "aperture at {base:#x}");
    }
    // Ends one byte inside the monitor; the ring lies below it.
    contract.iommu_aperture_base = STAGE0_MONITOR_BASE - 0xFFFF;
    assert!(verify_hcd_iommu_contract(&contract).is_err());
}

#[test]
fn full_stack_trace2fsm_lstar_to_hcd_to_metal_smt_iommu_lrat_proofs() {
    // 1. Apple Silicon M4 DCP+DART: import m1n1 hypervisor log + active Angluin L* -> metal-smt
    let m1n1_log = "\
[   0.000100] W.4 0x231c00000 = 0x00000001
[   0.000180] R.4 0x231c00008 -> 0x00000000
[   0.000240] R.4 0x231c00008 -> 0x00000001
[   0.000310] DART map 0x80200000 size 0x100000
[   0.000450] W.8 0x231c00040 = 0x80201000
[   0.000600] W.4 0x231c00080 = 0x00000001
[   0.000720] R.4 0x231c00014 -> 0x00000005
[   0.000790] W.4 0x231c00014 = 0x00000005
";
    let mut apple_oracle = AppleDcpDartOracle::new();
    let apple_prof = AppleDcpDartOracle::profile();
    let apple_events = import_m1n1_hypervisor_log(
        m1n1_log,
        apple_prof.mmio_base,
        apple_prof.iommu_aperture_base,
    );
    assert!(apple_events.len() >= 7);

    let apple_cfg = LearnHcdConfig::from_profile(&apple_prof);
    let apple_learned = learn_and_emit_hcd(&mut apple_oracle, &apple_events, &apple_cfg);
    assert_eq!(apple_learned.machine.num_states(), 8);
    assert!(apple_learned.machine.is_minimal());

    let apple_smt = verify_hcd_iommu_contract(&apple_learned.contract)
        .expect("Apple DCP+DART .hcd IOMMU contract must prove UNSAT + LRAT in metal-smt");
    assert!(apple_smt.iommu_lrat_binary_bytes > 0);
    assert_eq!(apple_smt.rogue_dma_counterexample_addr, STAGE0_MONITOR_BASE);

    // 2. VirtIO-Net (QEMU log import + active L*) -> metal-smt
    let qemu_log = "\
virtio_mmio_write offset 0x070 val 0x1
virtio_mmio_read offset 0x070 val 0x1
virtio_mmio_write offset 0x080 val 0x80201000
virtio_mmio_write offset 0x050 val 0x1
virtio_mmio_read offset 0x060 val 0x1
virtio_mmio_write offset 0x064 val 0x1
";
    let mut virtio_oracle = VirtioNetOracle::new();
    let virtio_prof = VirtioNetOracle::profile();
    let virtio_events = import_qemu_mmio_log(
        qemu_log,
        virtio_prof.mmio_base,
        virtio_prof.iommu_aperture_base,
    );
    assert!(virtio_events.len() >= 6);

    let virtio_cfg = LearnHcdConfig::from_profile(&virtio_prof);
    let virtio_learned = learn_and_emit_hcd(&mut virtio_oracle, &virtio_events, &virtio_cfg);
    assert_eq!(virtio_learned.machine.num_states(), 7);
    let virtio_smt = verify_hcd_iommu_contract(&virtio_learned.contract)
        .expect("VirtIO-Net .hcd IOMMU contract must prove UNSAT + LRAT in metal-smt");
    assert_eq!(virtio_smt.rogue_dma_counterexample_addr, STAGE0_MONITOR_BASE);

    // 3. NVMe SQ/CQ -> active L* -> metal-smt
    let mut nvme_oracle = NvmeQueueOracle::new();
    let nvme_prof = NvmeQueueOracle::profile();
    let nvme_cfg = LearnHcdConfig::from_profile(&nvme_prof);
    let nvme_learned = learn_and_emit_hcd(&mut nvme_oracle, &[], &nvme_cfg);
    assert_eq!(nvme_learned.machine.num_states(), 8);
    let nvme_smt = verify_hcd_iommu_contract(&nvme_learned.contract)
        .expect("NVMe .hcd IOMMU contract must prove UNSAT + LRAT in metal-smt");
    assert_eq!(nvme_smt.rogue_dma_counterexample_addr, STAGE0_MONITOR_BASE);
}

#[test]
fn stage0_in_tcb_vcg_to_cnf_and_vmp_lrat_admits_kernel_and_rejects_dummy_cnf_and_code_mutants() {
    use stage0_lrat_check::{
        VmpError, encode_vmp_into, verify_vmp_container_against_vcg_cnf,
    };
    use vm_isa_rv64::decode::reg;
    use vm_rv64_emu::kernel::{
        KERNEL_CLAMP_INSN_IDX, KERNEL_UART_BASE_INSN_IDX, ROGUE_PMIC_MMIO_BASE,
        STAGE0_MONITOR_SIZE, UMODE_CODE_BASE, verified_uart_packet_kernel_vmp_pcbm,
        verified_uart_packet_kernel_words,
    };
    use vm_isa_rv64::stage0_vcg::{
        STAGE0_VCG_PACKED_CNF_LEN, Stage0VcgError, emit_rv64_stage0_vcg_packed_cnf,
    };
    use vm_pcbm_format::{PCBM_HEADER_CRC_LEN, crc32_ieee};

    // 1. Canonical 270-byte VMP-carrying .pcbm passes full Stage-0 M-mode VCG -> CNF + LRAT gate!
    let raw_pcbm = verified_uart_packet_kernel_vmp_pcbm();
    let bundle = PcbmBundle::parse(&raw_pcbm).expect("canonical VMP .pcbm must parse");
    let mut vcg_cnf = [0u8; STAGE0_VCG_PACKED_CNF_LEN];
    let (num_vars, num_clauses, cnf_len) = emit_rv64_stage0_vcg_packed_cnf(
        &bundle.header,
        bundle.text,
        UMODE_CODE_BASE,
        STAGE0_MONITOR_BASE,
        STAGE0_MONITOR_SIZE,
        &mut vcg_cnf,
    )
    .expect("Stage-0 VCG must discharge all 6 kernel invariants");
    assert_eq!((num_vars, num_clauses, cnf_len), (6, 7, 19));

    let text_crc = crc32_ieee(bundle.text);
    let hdr_crc = crc32_ieee(&raw_pcbm[..PCBM_HEADER_CRC_LEN]);
    verify_vmp_container_against_vcg_cnf(
        bundle.proof,
        text_crc,
        hdr_crc,
        num_vars,
        &vcg_cnf[..cnf_len],
    )
    .expect("Stage-0 VCG-bound VMP1 LRAT proof must verify");

    // 2. Dummy-CNF forgery attack: valid text_crc + valid hdr_crc + valid LRAT of [[1], [-1]] -> REJECTED!
    let dummy_clauses: [&[i32]; 2] = [&[1], &[-1]];
    let dummy_lrat: [u8; 6] = [b'a', 3, 0, 1, 2, 0];
    let mut forged_vmp = [0u8; 96];
    let forged_vmp_len = encode_vmp_into(
        num_vars,
        &dummy_clauses,
        &dummy_lrat,
        text_crc,
        hdr_crc,
        &mut forged_vmp,
    )
    .expect("encode forged dummy-CNF VMP1");
    assert_eq!(
        verify_vmp_container_against_vcg_cnf(
            &forged_vmp[..forged_vmp_len],
            text_crc,
            hdr_crc,
            num_vars,
            &vcg_cnf[..cnf_len],
        ),
        Err(VmpError::ExpectedCnfMismatch)
    );

    // 3. Machine-code Mutant A: replace `ANDI t0, a0, 0x3F` clamp with `ADDI t0, a0, 0` -> REJECTED by Stage-0 VCG!
    let mut unclamped_words = verified_uart_packet_kernel_words();
    unclamped_words[KERNEL_CLAMP_INSN_IDX] =
        encode_const(Instruction::Addi { rd: reg::T0, rs1: reg::A0, imm: 0 });
    let mut unclamped_text = Vec::new();
    for w in unclamped_words {
        unclamped_text.extend_from_slice(&w.to_le_bytes());
    }
    let unclamped_raw =
        encode_pcbm(&verified_uart_packet_kernel_spec(), &unclamped_text, &[]).unwrap();
    let unclamped_bundle = PcbmBundle::parse(&unclamped_raw).unwrap();
    assert!(matches!(
        emit_rv64_stage0_vcg_packed_cnf(
            &unclamped_bundle.header,
            unclamped_bundle.text,
            UMODE_CODE_BASE,
            STAGE0_MONITOR_BASE,
            STAGE0_MONITOR_SIZE,
            &mut vcg_cnf,
        ),
        Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })
    ));

    // 4. Machine-code Mutant B: replace authorized UART0 `0x1000_0000` with rogue PMIC `0x1001_0000` -> REJECTED!
    let mut rogue_mmio_words = verified_uart_packet_kernel_words();
    rogue_mmio_words[KERNEL_UART_BASE_INSN_IDX] =
        encode_const(Instruction::Lui { rd: reg::T3, imm: ROGUE_PMIC_MMIO_BASE as i32 });
    let mut rogue_text = Vec::new();
    for w in rogue_mmio_words {
        rogue_text.extend_from_slice(&w.to_le_bytes());
    }
    let rogue_raw = encode_pcbm(&verified_uart_packet_kernel_spec(), &rogue_text, &[]).unwrap();
    let rogue_bundle = PcbmBundle::parse(&rogue_raw).unwrap();
    assert!(matches!(
        emit_rv64_stage0_vcg_packed_cnf(
            &rogue_bundle.header,
            rogue_bundle.text,
            UMODE_CODE_BASE,
            STAGE0_MONITOR_BASE,
            STAGE0_MONITOR_SIZE,
            &mut vcg_cnf,
        ),
        Err(Stage0VcgError::UnauthorizedMemoryWindow { .. })
    ));
}

#[test]
fn full_stack_aarch64_memory_and_loop_obligations_proved_by_metal_smt() {
    use vm_integration::MetalSmtAarch64Oracle;
    use vm_isa_aarch64::kernel::verified_aarch64_uart_kernel_vmp_pcbm;
    use vm_isa_aarch64::verify::{
        VerifyConfig as A64VerifyConfig, verify_bundle_with_oracle as a64_verify_with_oracle,
    };

    let raw_pcbm = verified_aarch64_uart_kernel_vmp_pcbm();
    let bundle = PcbmBundle::parse(&raw_pcbm).expect("canonical AArch64 VMP .pcbm must parse");

    // Lift raw A64 machine words and prove EVERY memory access & loop bound in `metal-smt` + `stage0-lrat-check`!
    let oracle = MetalSmtAarch64Oracle::new();
    let report = a64_verify_with_oracle(&bundle, &A64VerifyConfig::default(), &oracle)
        .expect("verified AArch64 kernel must pass abstract + metal-smt LRAT oracle");
    let smt_proofs = oracle.take_proof_bundle();
    assert!(smt_proofs.memory_proofs >= 7);
    assert_eq!(smt_proofs.loop_proofs, 1);
    assert!(smt_proofs.total_lrat_steps > 0);
    assert_eq!(report.oracle_proof_id, Some(smt_proofs.total_lrat_steps as u64));
}

#[test]
fn full_stack_x86_64_memory_dma_and_loop_obligations_proved_by_metal_smt() {
    use vm_integration::MetalSmtX86_64Oracle;
    use vm_isa_x86_64::kernel::verified_x86_64_dma_vmx_kernel_vmp_pcbm;
    use vm_isa_x86_64::verify::{
        VerifyConfig as X86VerifyConfig, verify_bundle_with_oracle as x86_verify_with_oracle,
    };

    let raw_pcbm = verified_x86_64_dma_vmx_kernel_vmp_pcbm();
    let bundle = PcbmBundle::parse(&raw_pcbm).expect("canonical x86_64 VMP .pcbm must parse");

    // Lift raw x86_64 machine bytes and prove EVERY EPT memory, VT-d DMA, and loop obligation
    //    inside `metal-smt` `QF_BV` + `stage0-lrat-check`!
    let oracle = MetalSmtX86_64Oracle::new();
    let report = x86_verify_with_oracle(&bundle, &X86VerifyConfig::default(), &oracle)
        .expect("verified x86_64 kernel must pass constant-time + LFENCE + metal-smt LRAT oracle");
    let smt_proofs = oracle.take_proof_bundle();
    assert!(smt_proofs.memory_proofs >= 11);
    assert_eq!(smt_proofs.loop_proofs, 1);
    assert!(smt_proofs.total_lrat_steps > 0);
    assert_eq!(report.oracle_proof_id, Some(smt_proofs.total_lrat_steps as u64));
}

#[test]
fn full_stack_interleaved_bbc_four_twins_hcd1() {
    use vm_trace_learn::{
        BbcConfig, Smmuv3VtdOracle, VirtioBlkOracle, learn_and_emit_hcd_bbc, verify_hcd1_binary,
    };

    // Learn all 4 device twins via Interleaved BBC Active L* -> verify HCD1 & metal-smt IOMMU LRAT
    let mut vnet = VirtioNetOracle::new();
    let vnet_b = learn_and_emit_hcd_bbc(
        &mut vnet,
        &[],
        &LearnHcdConfig::from_profile(&VirtioNetOracle::profile()),
        &BbcConfig::default(),
    );
    assert!(vnet_b.violations.is_empty());
    assert_eq!(verify_hcd1_binary(&vnet_b.hcd1_binary).unwrap().0, 7);
    assert!(verify_hcd_iommu_contract(&vnet_b.hcd.contract).is_ok());

    let mut vblk = VirtioBlkOracle::new();
    let vblk_b = learn_and_emit_hcd_bbc(
        &mut vblk,
        &[],
        &LearnHcdConfig::from_profile(&VirtioBlkOracle::profile()),
        &BbcConfig::strict_non_reentrant(),
    );
    assert!(vblk_b.violations.is_empty());
    assert_eq!(verify_hcd1_binary(&vblk_b.hcd1_binary).unwrap().0, 8);
    assert!(verify_hcd_iommu_contract(&vblk_b.hcd.contract).is_ok());

    let mut nvme = NvmeQueueOracle::new();
    let nvme_b = learn_and_emit_hcd_bbc(
        &mut nvme,
        &[],
        &LearnHcdConfig::from_profile(&NvmeQueueOracle::profile()),
        &BbcConfig::default(),
    );
    assert!(nvme_b.violations.is_empty());
    assert_eq!(verify_hcd1_binary(&nvme_b.hcd1_binary).unwrap().0, 8);
    assert!(verify_hcd_iommu_contract(&nvme_b.hcd.contract).is_ok());

    let mut smmu = Smmuv3VtdOracle::new();
    let smmu_b = learn_and_emit_hcd_bbc(
        &mut smmu,
        &[],
        &LearnHcdConfig::from_profile(&Smmuv3VtdOracle::profile()),
        &BbcConfig::two_deep_pipeline(),
    );
    assert!(smmu_b.violations.is_empty());
    assert!(smmu_b.bbc_telemetry.bbc_spurious_cex_refined >= 1);
    assert_eq!(verify_hcd1_binary(&smmu_b.hcd1_binary).unwrap().0, 8);
    assert!(verify_hcd_iommu_contract(&smmu_b.hcd.contract).is_ok());
}
