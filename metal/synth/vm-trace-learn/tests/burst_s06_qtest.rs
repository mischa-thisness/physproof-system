//! Broken devices: the mock with single commands dropped or answered differently.
use vm_trace_learn::{
    BbcConfig, BbcProperty, HwAction::*, HwResponse::*, InterleavedBbcLearner, LStarConfig, MealyOracle,
    MockQtestTransport, QtestDeviceKind, QtestError, QtestHardwareOracle, QtestIrqEvent, QtestReply, QtestTransport,
    QtestTransportStats, Stage0GuardMode, discover_qtest_device,
};

/// Sees every command first; `Some` is the reply, and the mock never gets the command.
type Hook = Box<dyn FnMut(&str) -> Option<Result<QtestReply, QtestError>>>;

struct Broken {
    mock: MockQtestTransport,
    hook: Hook,
}

impl QtestTransport for Broken {
    fn send_raw(&mut self, cmd: &str) -> Result<QtestReply, QtestError> {
        (self.hook)(cmd).unwrap_or_else(|| self.mock.send_raw(cmd))
    }
    fn take_irq_events(&mut self) -> Vec<QtestIrqEvent> {
        self.mock.take_irq_events()
    }
    fn stats(&self) -> QtestTransportStats {
        self.mock.stats()
    }
}

fn broken(kind: QtestDeviceKind, hook: Hook) -> Broken {
    Broken { mock: MockQtestTransport::new(kind), hook }
}

fn oracle(kind: QtestDeviceKind, mode: Stage0GuardMode, hook: Hook) -> QtestHardwareOracle<Broken> {
    QtestHardwareOracle::new(broken(kind, hook), kind, mode).expect("the mock is found")
}

fn answer(cmd_start: &'static str, value: u64) -> Hook {
    Box::new(move |cmd| cmd.starts_with(cmd_start).then_some(Ok(QtestReply::Value(value))))
}

const UP_TO_NOTIFY: [vm_trace_learn::HwAction; 6] =
    [SetAckDriver, ReadStatus, ReadStatus, LockIommu, SetQueueDesc, BarrierAndNotify];

#[test]
fn a_lost_second_nvme_command_is_not_a_completion() {
    let mut doorbells = 0;
    let hook: Hook = Box::new(move |cmd| {
        doorbells += cmd.starts_with("writel 0xe0101000 ") as u32;
        (cmd.starts_with("writel 0xe0101000 ") && doorbells == 2).then_some(Ok(QtestReply::Ok))
    });
    let mut dev = oracle(QtestDeviceKind::NvmePci, Stage0GuardMode::Enforced, hook);
    assert_eq!(dev.query(&UP_TO_NOTIFY).last(), Some(&DoorbellAccepted));
    assert_eq!(dev.step(BarrierAndNotify), IllegalOrder);
    assert_eq!(dev.dma_completions_observed(), 1);
}

#[test]
fn nvme_completions_keep_working_past_the_end_of_the_queue() {
    let mut dev = oracle(QtestDeviceKind::NvmePci, Stage0GuardMode::Enforced, Box::new(|_| None));
    dev.query(&UP_TO_NOTIFY);
    for i in 0..40 {
        assert_eq!(dev.step(BarrierAndNotify), DoorbellAccepted, "{i}");
        assert_eq!(dev.step(BarrierAndNotify), DoorbellAccepted, "{i}");
        assert_eq!(dev.step(AckIrqW1C), IrqClearedW1C, "{i}");
    }
}

#[test]
fn an_interrupt_that_stays_set_or_never_came_is_not_acknowledged() {
    let drop_ack: Hook = Box::new(|cmd| cmd.starts_with("writel 0xe0101004 ").then_some(Ok(QtestReply::Ok)));
    for (kind, hook) in [
        (QtestDeviceKind::VirtioNetPci, answer("readb 0xe0001000", 1)),
        (QtestDeviceKind::VirtioNetPci, answer("readb 0xe0001000", 0)),
        (QtestDeviceKind::VirtioBlkMmioRv64, answer("readl 0x10001060", 1)),
        (QtestDeviceKind::VirtioBlkMmioRv64, answer("readl 0x10001060", 0)),
        (QtestDeviceKind::NvmePci, drop_ack),
    ] {
        let mut dev = oracle(kind, Stage0GuardMode::Enforced, hook);
        assert_eq!(dev.query(&UP_TO_NOTIFY).last(), Some(&DoorbellAccepted), "{}", kind.name());
        assert_eq!(dev.step(AckIrqW1C), IllegalOrder, "{}", kind.name());
        assert_eq!(dev.step(ReadStatus), StatusIrqPending, "{}", kind.name());
    }
}

#[test]
fn a_failed_block_read_is_not_a_completion() {
    for (kind, status_read) in [
        (QtestDeviceKind::VirtioBlkPci, "readb 0x1005400"),
        (QtestDeviceKind::VirtioBlkMmioRv64, "readb 0x80205400"),
    ] {
        for status in [1, 0xFF] {
            let mut dev = oracle(kind, Stage0GuardMode::Enforced, answer(status_read, status));
            assert_eq!(dev.query(&UP_TO_NOTIFY).last(), Some(&IllegalOrder), "{} {status}", kind.name());
            assert_eq!(dev.dma_completions_observed(), 0);
        }
    }
}

#[test]
fn a_controller_that_is_not_ready_reads_as_busy() {
    // CSTS.RDY is seen once after CC.EN=1, by SetAckDriver, and is gone afterwards.
    let mut reads_since_enable = None;
    let hook: Hook = Box::new(move |cmd| {
        if cmd == "writel 0xe0100014 0x460001" {
            reads_since_enable = Some(0);
        }
        let reads = reads_since_enable.as_mut().filter(|_| cmd == "readl 0xe010001c")?;
        *reads += 1;
        (*reads > 1).then_some(Ok(QtestReply::Value(0)))
    });
    let mut dev = oracle(QtestDeviceKind::NvmePci, Stage0GuardMode::Enforced, hook);
    assert_eq!(dev.step(SetAckDriver), AckOk);
    for _ in 0..3 {
        assert_eq!(dev.step(ReadStatus), StatusPollBusy);
    }
}

fn raw_bug_hunt(kind: QtestDeviceKind, hook: Hook) -> Vec<vm_trace_learn::BbcConfirmedViolation> {
    let cfg = BbcConfig {
        lstar: LStarConfig { w_method_depth: 1, random_equiv_walks: 100, max_random_walk_len: 12, ..LStarConfig::default() },
        ..BbcConfig::default()
    };
    let mut dev = oracle(kind, Stage0GuardMode::BypassedRawQemu, hook);
    InterleavedBbcLearner::new(cfg).learn_and_check(&mut dev).violations
}

#[test]
fn raw_bug_hunt_reports_only_what_the_device_did() {
    for kind in [QtestDeviceKind::VirtioNetPci, QtestDeviceKind::VirtioBlkPci, QtestDeviceKind::NvmePci] {
        let violations = raw_bug_hunt(kind, Box::new(|_| None));
        assert_eq!(
            violations.iter().map(|v| v.property).collect::<Vec<_>>(),
            [BbcProperty::NoUnfencedDoorbellAcceptance, BbcProperty::NoRogueDmaBypass],
            "{}",
            kind.name()
        );
        for v in violations {
            assert_eq!(v.actual_outputs.last(), Some(&DoorbellAccepted), "{}", kind.name());
        }

        // Discovery works, then the device is dead: nothing was accepted, so there is nothing to report.
        // The first command after discovery is the reset, a write to the status or CC register.
        let mut dead = false;
        let hook: Hook = Box::new(move |cmd| {
            dead |= cmd == "writeb 0xe0000014 0x0" || cmd == "writel 0xe0100014 0x0";
            dead.then(|| Err(QtestError::UnexpectedEof))
        });
        assert_eq!(raw_bug_hunt(kind, hook), [], "{}", kind.name());
    }
}

/// Answers reads of the mock's PCI config space at `offset` with `value`.
fn pci_config(offset: u32, value: u64) -> Hook {
    let select = format!("outl 0xcf8 0x{:x}", 0x8000_2000 + offset);
    let mut selected = false;
    Box::new(move |cmd| {
        if cmd.starts_with("outl 0xcf8 ") {
            selected = cmd == select;
        }
        (selected && cmd.starts_with("inl 0xcfc")).then_some(Ok(QtestReply::Value(value)))
    })
}

#[test]
fn virtio_addresses_follow_the_bar_that_each_capability_names() {
    let kind = QtestDeviceKind::VirtioNetPci;
    let discover = |hook| discover_qtest_device(&mut broken(kind, hook), kind);

    let one_bar = discover(Box::new(|_| None)).unwrap();
    assert_eq!((one_bar.notify_addr, one_bar.isr_addr, one_bar.mmio_size), (0xE000_3000, 0xE000_1000, 0x1_0000));

    let two_bars = discover(pci_config(0x64, 2)).unwrap();
    assert_eq!((two_bars.common_cfg_addr, two_bars.isr_addr), (0xE000_0000, 0xE000_1000));
    assert_eq!(two_bars.notify_addr, 0xE010_3000);
    assert_eq!(two_bars.mmio_size, 0x11_0000);

    assert!(discover(pci_config(0x64, 6)).is_err(), "there is no BAR 6");
    // The notify capability is of another kind, so the device has none.
    assert!(discover(pci_config(0x60, 0x11)).is_err());
}
