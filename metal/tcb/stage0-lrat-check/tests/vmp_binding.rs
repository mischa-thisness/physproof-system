use stage0_lrat_check::{
    VmpError, encode_packed_cnf_into, encode_vmp_into, verify_vmp_container_against_vcg_cnf,
};

#[test]
fn vcg_bound_vmp_accepts_genuine_cnf_and_rejects_dummy_cnf_forgery() {
    let text_crc = 0x1122_3344u32;
    let hdr_crc = 0x5566_7788u32;

    let vcg_clauses: [&[i32]; 7] = [
        &[1], &[2], &[3], &[4], &[5], &[6], &[-1, -2, -3, -4, -5, -6],
    ];
    let vcg_lrat: [u8; 11] = [b'a', 8, 0, 1, 2, 3, 4, 5, 6, 7, 0];

    let mut expected_cnf = [0u8; 64];
    let cnf_len = encode_packed_cnf_into(6, &vcg_clauses, &mut expected_cnf).unwrap();

    let mut genuine_vmp = [0u8; 128];
    let vmp_len = encode_vmp_into(6, &vcg_clauses, &vcg_lrat, text_crc, hdr_crc, &mut genuine_vmp).unwrap();

    let hdr = verify_vmp_container_against_vcg_cnf(
        &genuine_vmp[..vmp_len],
        text_crc,
        hdr_crc,
        6,
        &expected_cnf[..cnf_len],
    )
    .unwrap();
    assert_eq!(hdr.num_orig_clauses, 7);

    let dummy_clauses: [&[i32]; 2] = [&[1], &[-1]];
    let dummy_lrat: [u8; 6] = [b'a', 3, 0, 1, 2, 0];
    let mut forged_vmp = [0u8; 128];
    let forged_len = encode_vmp_into(6, &dummy_clauses, &dummy_lrat, text_crc, hdr_crc, &mut forged_vmp).unwrap();

    assert_eq!(
        verify_vmp_container_against_vcg_cnf(
            &forged_vmp[..forged_len],
            text_crc,
            hdr_crc,
            6,
            &expected_cnf[..cnf_len],
        ),
        Err(VmpError::ExpectedCnfMismatch)
    );
}
