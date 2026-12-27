use vm_trace_learn::{
    AppleDcpDartOracle, BuggyDeviceMutant, BuggyMutantKind, HwAction, LStarConfig, LStarLearner, LearnHcdConfig,
    MealyOracle, Smmuv3VtdOracle, classify_vmt_events, import_m1n1_hypervisor_log, import_qemu_mmio_log,
    learn_and_emit_hcd,
};
use vmt_format::{HcdInvariantKind, HcdRegisterClass, VmtEvent};

const MMIO: u64 = 0x2_31C0_0000;
const IOMMU: u64 = 0x8020_0000;

#[test]
fn iommu_reads_unmaps_and_faults_are_not_maps() {
    let qemu = |line: &str| import_qemu_mmio_log(line, 0x1000_1000, IOMMU);
    for line in [
        "virtio_iommu_unmap domain=1 virt_start=0x1000 virt_end=0x1fff",
        "vtd_dmar_fault sid 0x8 fault 5 addr 0x1000",
        "vtd_ir_remap index 3 addr 0x1000 data 0x5",
        // A map without a value must not get one.
        "iommu_map addr 0x10",
    ] {
        assert_eq!(qemu(line), [], "{line}");
    }
    for line in ["vtd_reg_read addr 0x4 val 0x5", "smmuv3_read_mmio offset 0x4 val 0x5 size 4"] {
        let ev = qemu(line)[0];
        assert!(!ev.is_write() && !ev.is_iommu_map(), "{line}");
        assert_eq!(ev.value, 5);
    }
    for line in [
        "vtd_reg_write addr 0x4 val 0x80200003",
        "virtio_iommu_map domain=1 virt_start=0x0 virt_end=0xfff phys_start=0x80200003 flags=3",
    ] {
        let ev = qemu(line)[0];
        assert!(ev.is_write() && ev.is_iommu_map(), "{line}");
        assert_eq!(ev.value, 0x8020_0003);
    }

    let m1n1 = |line: &str| import_m1n1_hypervisor_log(line, MMIO, IOMMU);
    for line in ["DART unmap iova=0x80200000 size=0x4000", "DART fault addr=0x80200000", "DART map"] {
        assert_eq!(m1n1(line), [], "{line}");
    }
    assert!(m1n1("DART map 0x80200000 -> 0x80300000 (0x4000)")[0].is_iommu_map());
    // The size is not the physical address.
    assert_eq!(m1n1("DART map 0x80200000 size 0x100000")[0].value, 0x8020_0003);
}

fn passive(log: &str) -> vm_trace_learn::PassiveTraceAnalysis {
    let events: Vec<VmtEvent> = import_m1n1_hypervisor_log(log, MMIO, IOMMU);
    classify_vmt_events(&events, MMIO, IOMMU, 0x10_0000)
}

#[test]
fn rogue_dma_pointers_outside_the_old_range_are_counted() {
    for line in [
        "W.8 0x231c00040 = 0x100000000",
        "W.8 0x231c00040 = 0x90000000",
        "W.4 0x231c00040 = 0x90000000",
        "W.8 0x231c00040 = 0x40000000",
        "W.8 0x231c00040 = 0x80000000",
    ] {
        let a = passive(line);
        assert_eq!(a.registers[0].class, HcdRegisterClass::DmaRingBase, "{line}");
        assert_eq!(a.iommu_violations, 1, "{line}");
    }
    for line in ["W.4 0x231c00014 = 0x460000", "W.4 0x231c00014 = 0x460001", "W.8 0x231c00040 = 0x80201000"] {
        assert_eq!(passive(line).iommu_violations, 0, "{line}");
    }
}

#[test]
fn narrow_registers_keep_their_width() {
    for width in [1u8, 2, 4, 8] {
        assert_eq!(passive(&format!("R.{width} 0x231c00004 -> 0x1")).registers[0].width_bytes, width);
    }
}

#[test]
fn a_faulty_device_gets_no_invariant_that_its_table_contradicts() {
    let cfg = LearnHcdConfig::from_profile(&Smmuv3VtdOracle::profile());
    let clean = learn_and_emit_hcd(&mut Smmuv3VtdOracle::new(), &[], &cfg);
    assert_eq!(clean.contract.invariants.len(), 6);
    assert_eq!(clean.broken_invariants, []);

    let mut device = BuggyDeviceMutant::new(BuggyMutantKind::RogueIommuFaultBypass);
    let faulty = learn_and_emit_hcd(&mut device, &[], &cfg);
    assert_eq!(
        faulty.broken_invariants,
        [HcdInvariantKind::IommuDmaContainment, HcdInvariantKind::FaultTransitionGuard]
    );
    assert_eq!(faulty.contract.invariants.len(), 4);
    assert!(faulty.contract.invariants.iter().all(|inv| !faulty.broken_invariants.contains(&inv.kind)));
}

#[test]
fn a_counterexample_left_at_the_round_limit_is_reported() {
    let learn = |max_rounds| {
        LStarLearner::new(LStarConfig { max_rounds, ..LStarConfig::default() })
            .learn(&mut AppleDcpDartOracle::new(), HwAction::all())
    };
    assert_eq!(learn(64).unresolved_counterexample, None);
    let cut = learn(1);
    let word = cut.unresolved_counterexample.expect("one round is too few for this device");
    assert_ne!(cut.machine.run(&word), AppleDcpDartOracle::new().query(&word));
}
