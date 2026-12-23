use vm_pcbm_auth::{
    ENGINE_ATTEST_PUBKEY, P61, PCA1_BASE_LEN, PCA1_DUAL_LEN, PcbmAuthError, WcP61Key,
    encode_dual_envelope_into, encode_wc61_envelope_into, p61_add, p61_mul,
    verify_authenticated_pcbm, verify_wc61_pcbm, wc_mac61_block,
};
use vm_pcbm_format::{
    CAP_UART_MMIO, CAP_WX_STRICT, ISA_RV64GC, PCBM_HEADER_SIZE, PcbmBundle, PcbmError, PcbmSpec,
    encode_pcbm_into,
};

fn encode_pcbm(spec: &PcbmSpec, text: &[u8], proof: &[u8]) -> Result<Vec<u8>, PcbmError> {
    let mut buf = vec![0u8; PCBM_HEADER_SIZE + text.len() + proof.len()];
    let n = encode_pcbm_into(spec, text, proof, &mut buf)?;
    buf.truncate(n);
    Ok(buf)
}

fn test_key() -> WcP61Key {
    WcP61Key {
        key_id: 0x0102_0304_0506_0708,
        k1_a: 0x1337_cafe_babe_1234,
        k2_a: 0x0fed_cba9_8765_4321,
        k1_b: 0x1a2b_3c4d_5e6f_7789,
        k2_b: 0x0555_aaaa_3333_cccc,
    }
}

fn sample_pcbm() -> Vec<u8> {
    let spec = PcbmSpec {
        isa_id: ISA_RV64GC,
        entry_offset: 0,
        wcet_cycles: 256,
        cap_flags: CAP_UART_MMIO | CAP_WX_STRICT,
        arena_base: 0x8003_0000,
        arena_size: 0x0001_0000,
        mmio_base: 0x1000_0000,
        mmio_size: 0x0000_1000,
    };
    let text = [0x13, 0x00, 0x00, 0x00, 0x73, 0x00, 0x00, 0x00];
    encode_pcbm(&spec, &text, &[1, 2, 3, 4]).unwrap()
}

#[test]
fn p61_field_arithmetic_matches_big_integer_reference() {
    let cases = [
        (0u64, 0u64),
        (1, P61 - 1),
        (P61 - 1, P61 - 1),
        (0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321),
        (1u64 << 60, 1u64 << 60),
        (P61 - 2, P61 - 3),
    ];
    for (a, b) in cases {
        let exact_mul = (((a as u128) * (b as u128)) % (P61 as u128)) as u64;
        assert_eq!(p61_mul(a, b), exact_mul);
        let exact_add = (((a as u128) + (b as u128)) % (P61 as u128)) as u64;
        assert_eq!(p61_add(a, b), exact_add);
        let k2 = (a ^ b) & (P61 - 1);
        let exact_wc = (((a as u128) * (b as u128) + (k2 as u128)) % (P61 as u128)) as u64;
        assert_eq!(wc_mac61_block(a, k2, b), exact_wc);
    }
}

#[test]
fn wc61_envelope_roundtrip_and_single_bit_tamper_rejection() {
    let pcbm = sample_pcbm();
    let key = test_key();
    let mut env = vec![0u8; pcbm.len() + PCA1_BASE_LEN];
    let n = encode_wc61_envelope_into(&pcbm, &key, &mut env).unwrap();
    assert_eq!(n, pcbm.len() + PCA1_BASE_LEN);

    // Raw PcbmBundle::parse fails closed on unstripped PCA1 trailer
    assert!(matches!(PcbmBundle::parse(&env), Err(PcbmError::TrailingBytes { .. })));

    let auth = verify_wc61_pcbm(&env, &key).expect("valid WC-P61 envelope verifies");
    assert_eq!(auth.raw_pcbm, pcbm.as_slice());
    assert_eq!(auth.trailer.key_id, key.key_id);
    assert!(auth.trailer.ed25519.is_none());

    // Every single bit flip in header, payload, or trailer must fail closed!
    for byte_idx in [0, 32, 72, pcbm.len() + 6, pcbm.len() + 16, pcbm.len() + 24] {
        let mut bad = env.clone();
        bad[byte_idx] ^= 0x01;
        assert!(verify_wc61_pcbm(&bad, &key).is_err(), "bit flip at {byte_idx} escaped!");
    }

    // Wrong key rejected
    let mut wrong_key = key;
    wrong_key.k1_a ^= 1;
    assert_eq!(verify_wc61_pcbm(&env, &wrong_key), Err(PcbmAuthError::MacMismatch));
}

#[test]
fn dual_ed25519_envelope_pins_engine_attest_pubkey_and_fails_closed() {
    let pcbm = sample_pcbm();
    let key = test_key();
    let fake_sig = [0x42u8; 64];
    let mut env = vec![0u8; pcbm.len() + PCA1_DUAL_LEN];
    let n = encode_dual_envelope_into(&pcbm, &key, &ENGINE_ATTEST_PUBKEY, &fake_sig, &mut env).unwrap();
    assert_eq!(n, pcbm.len() + PCA1_DUAL_LEN);

    // Missing Ed25519 hook fails closed even if WC-P61 MAC is valid
    assert_eq!(
        verify_wc61_pcbm(&env, &key),
        Err(PcbmAuthError::Ed25519VerifierMissing)
    );

    // Hook returning true accepts when pubkey matches ENGINE_ATTEST_PUBKEY
    let auth = verify_authenticated_pcbm(
        &env,
        &key,
        true,
        &ENGINE_ATTEST_PUBKEY,
        Some(|pk: &[u8; 32], msg: &[u8], sig: &[u8; 64]| {
            pk == &ENGINE_ATTEST_PUBKEY && msg == pcbm.as_slice() && sig == &fake_sig
        }),
    )
    .expect("dual envelope with valid hook verifies");
    assert!(auth.trailer.ed25519.is_some());

    // Hook returning false fails closed
    assert_eq!(
        verify_authenticated_pcbm(
            &env,
            &key,
            true,
            &ENGINE_ATTEST_PUBKEY,
            Some(|_: &[u8; 32], _: &[u8], _: &[u8; 64]| false),
        ),
        Err(PcbmAuthError::Ed25519SignatureInvalid)
    );

    // Wrong pubkey rejected before hook
    let mut bad_pk = ENGINE_ATTEST_PUBKEY;
    bad_pk[0] ^= 0xff;
    let mut bad_env = vec![0u8; pcbm.len() + PCA1_DUAL_LEN];
    encode_dual_envelope_into(&pcbm, &key, &bad_pk, &fake_sig, &mut bad_env).unwrap();
    assert_eq!(
        verify_authenticated_pcbm(
            &bad_env,
            &key,
            true,
            &ENGINE_ATTEST_PUBKEY,
            Some(|_: &[u8; 32], _: &[u8], _: &[u8; 64]| true),
        ),
        Err(PcbmAuthError::Ed25519PubkeyMismatch)
    );
}
