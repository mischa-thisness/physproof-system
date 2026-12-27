//! A DART map line records the physical address, wherever it stands in the line.

use vm_trace_learn::import_m1n1_hypervisor_log;

#[test]
fn dart_map_records_the_physical_address_not_the_iova() {
    for line in [
        "DART map iova=0x80200000 pa=0x900000000 size=0x4000",
        "DART map pa=0x900000000 iova=0x80200000 size=0x4000",
        "DART map 0x80200000 -> 0x900000000 (0x4000)",
    ] {
        let events = import_m1n1_hypervisor_log(line, 0x2_31C0_0000, 0x8020_0000);
        assert_eq!(events.len(), 1, "{line}");
        assert_eq!(events[0].value, 0x9_0000_0003, "{line}");
    }
}
