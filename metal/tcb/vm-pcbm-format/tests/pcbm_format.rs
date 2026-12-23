use vm_pcbm_format::{
    CAP_DMA_ENABLED, CAP_IOMMU_LOCKED, CAP_UART_MMIO, CAP_WX_STRICT, ISA_RV64GC, IsaId,
    PCBM_HEADER_SIZE, PCBM_MAGIC, PCBM_VERSION_1, PcbmBundle, PcbmError, PcbmHeader, PcbmSpec,
    crc32_ieee, crc32_ieee_two, encode_pcbm_into,
};

fn encode_pcbm(spec: &PcbmSpec, text: &[u8], proof: &[u8]) -> Result<Vec<u8>, PcbmError> {
    let mut buf = vec![0u8; PCBM_HEADER_SIZE + text.len() + proof.len()];
    let n = encode_pcbm_into(spec, text, proof, &mut buf)?;
    buf.truncate(n);
    Ok(buf)
}

fn sample_spec() -> PcbmSpec {
    PcbmSpec {
        isa_id: ISA_RV64GC,
        entry_offset: 0,
        wcet_cycles: 4096,
        cap_flags: CAP_UART_MMIO | CAP_WX_STRICT,
        arena_base: 0x8003_0000,
        arena_size: 0x0001_0000,
        mmio_base: 0x1000_0000,
        mmio_size: 0x0000_1000,
    }
}

#[test]
fn crc32_matches_ieee_standard_check_vector() {
    assert_eq!(crc32_ieee(b""), 0x0000_0000);
    assert_eq!(crc32_ieee(b"123456789"), 0xCBF4_3926);
    assert_eq!(crc32_ieee_two(b"1234", b"56789"), 0xCBF4_3926);
}

#[test]
fn roundtrip_encode_and_parse_succeeds() {
    let text = [0x13, 0x00, 0x00, 0x00, 0x73, 0x00, 0x00, 0x00];
    let proof = [0x4C, 0x52, 0x41, 0x54];
    let blob = encode_pcbm(&sample_spec(), &text, &proof).expect("encode valid bundle");
    assert_eq!(blob.len(), PCBM_HEADER_SIZE + text.len() + proof.len());

    let parsed = PcbmBundle::parse(&blob).expect("parse valid bundle");
    assert_eq!(parsed.header.magic, PCBM_MAGIC);
    assert_eq!(parsed.header.version, PCBM_VERSION_1);
    assert_eq!(parsed.header.isa(), Ok(IsaId::Rv64gc));
    assert_eq!(parsed.header.text_size, 8);
    assert_eq!(parsed.header.proof_size, 4);
    assert_eq!(parsed.text, &text);
    assert_eq!(parsed.proof, &proof);
    assert_eq!(parsed.entry_pc(0x8002_0000), Some(0x8002_0000));
    assert_eq!(parsed.text_word_count(), 2);
}

#[test]
fn rejects_dma_without_mandatory_iommu_lock() {
    let mut spec = sample_spec();
    spec.cap_flags = CAP_DMA_ENABLED | CAP_WX_STRICT;
    let text = [0x13, 0x00, 0x00, 0x00];
    assert_eq!(encode_pcbm(&spec, &text, &[]), Err(PcbmError::DmaWithoutIommuLock));

    let hdr = PcbmHeader::build_const(spec, &text, &[]);
    let mut raw = Vec::new();
    raw.extend_from_slice(&hdr.to_le_bytes());
    raw.extend_from_slice(&text);
    assert_eq!(PcbmBundle::parse(&raw), Err(PcbmError::DmaWithoutIommuLock));

    spec.cap_flags |= CAP_IOMMU_LOCKED;
    let ok = encode_pcbm(&spec, &text, &[]).expect("DMA + IOMMU_LOCKED valid");
    assert!(PcbmBundle::parse(&ok).is_ok());
}

#[test]
fn rejects_overlapping_arena_and_mmio_windows() {
    let mut spec = sample_spec();
    spec.mmio_base = 0x8003_8000;
    spec.mmio_size = 0x0000_1000;
    let text = [0x13, 0x00, 0x00, 0x00];
    assert_eq!(encode_pcbm(&spec, &text, &[]), Err(PcbmError::OverlappingRegions));

    let hdr = PcbmHeader::build_const(spec, &text, &[]);
    let mut raw = Vec::new();
    raw.extend_from_slice(&hdr.to_le_bytes());
    raw.extend_from_slice(&text);
    assert_eq!(PcbmBundle::parse(&raw), Err(PcbmError::OverlappingRegions));

    spec.mmio_base = 0x8004_0000;
    let ok = encode_pcbm(&spec, &text, &[]).expect("adjacent windows valid");
    assert!(PcbmBundle::parse(&ok).is_ok());
}

#[test]
fn rejects_corrupted_header_and_payload_crcs() {
    let text = [0x13, 0x00, 0x00, 0x00, 0x73, 0x00, 0x00, 0x00];
    let mut blob = encode_pcbm(&sample_spec(), &text, &[1, 2, 3, 4]).unwrap();

    blob[56] ^= 0x01;
    assert!(matches!(PcbmBundle::parse(&blob), Err(PcbmError::HeaderCrcMismatch { .. })));
    blob[56] ^= 0x01;

    blob[PCBM_HEADER_SIZE] ^= 0x80;
    assert!(matches!(PcbmBundle::parse(&blob), Err(PcbmError::PayloadCrcMismatch { .. })));
    blob[PCBM_HEADER_SIZE] ^= 0x80;

    blob[0] = b'X';
    assert_eq!(PcbmBundle::parse(&blob), Err(PcbmError::InvalidMagic));
}

#[test]
fn rejects_alignment_and_bounds_violations() {
    let spec = sample_spec();
    assert_eq!(encode_pcbm(&spec, &[0x13, 0x00, 0x00], &[]), Err(PcbmError::InvalidTextSize(3)));
    assert_eq!(encode_pcbm(&spec, &[], &[]), Err(PcbmError::InvalidTextSize(0)));
    let mut bad_entry = spec;
    bad_entry.entry_offset = 2;
    assert_eq!(encode_pcbm(&bad_entry, &[0x13, 0x00, 0x00, 0x00], &[]), Err(PcbmError::InvalidEntryOffset(2)));
    bad_entry.entry_offset = 4;
    assert_eq!(encode_pcbm(&bad_entry, &[0x13, 0x00, 0x00, 0x00], &[]), Err(PcbmError::InvalidEntryOffset(4)));
    let mut bad_wcet = spec;
    bad_wcet.wcet_cycles = 0;
    assert_eq!(encode_pcbm(&bad_wcet, &[0x13, 0x00, 0x00, 0x00], &[]), Err(PcbmError::InvalidWcet(0)));
    let mut blob = encode_pcbm(&spec, &[0x13, 0x00, 0x00, 0x00], &[]).unwrap();
    blob.push(0xAA);
    assert!(matches!(PcbmBundle::parse(&blob), Err(PcbmError::TrailingBytes { .. })));
}

#[test]
fn no_std_fixed_buffer_encoder_works() {
    let text = [0x13, 0x00, 0x00, 0x00];
    let mut buf = [0u8; PCBM_HEADER_SIZE + 4];
    let n = encode_pcbm_into(&sample_spec(), &text, &[], &mut buf).unwrap();
    assert_eq!(n, PCBM_HEADER_SIZE + 4);
    assert!(PcbmBundle::parse(&buf[..n]).is_ok());

    let mut tiny = [0u8; 16];
    assert!(matches!(
        encode_pcbm_into(&sample_spec(), &text, &[], &mut tiny),
        Err(PcbmError::OutputBufferTooSmall { .. })
    ));
}
