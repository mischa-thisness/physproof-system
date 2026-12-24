use vm_pcbm_auth::{
    AUTH_FLAG_ED25519, AUTH_FLAG_WC_P61, ENGINE_ATTEST_PUBKEY, P61, PCA1_BASE_LEN, PCA1_DUAL_LEN,
    PCA1_ED25519_DOMAIN, PCA1_HEADER_LEN, PcbmAuthError, WcP61Key, build_pca1_header,
    ed25519_signing_chunks, encode_dual_envelope_into, encode_ed25519_transcript_into,
    encode_wc61_envelope_into, p61_add, p61_mul, verify_authenticated_pcbm, verify_wc61_pcbm,
    wc_mac61_block,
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

    let expected_hdr = build_pca1_header(AUTH_FLAG_WC_P61 | AUTH_FLAG_ED25519, key.key_id);
    let mut expected_transcript = vec![0u8; PCA1_ED25519_DOMAIN.len() + PCA1_HEADER_LEN + pcbm.len()];
    let tlen = encode_ed25519_transcript_into(
        AUTH_FLAG_WC_P61 | AUTH_FLAG_ED25519,
        key.key_id,
        &pcbm,
        &mut expected_transcript,
    )
    .unwrap();
    assert_eq!(tlen, expected_transcript.len());

    // Hook returning true accepts when pubkey matches ENGINE_ATTEST_PUBKEY and transcript binds domain || hdr || raw_pcbm
    let auth = verify_authenticated_pcbm(
        &env,
        &key,
        true,
        &ENGINE_ATTEST_PUBKEY,
        Some(|pk: &[u8; 32], chunks: &[&[u8]], sig: &[u8; 64]| {
            let flat: Vec<u8> = chunks.iter().flat_map(|c| c.iter().copied()).collect();
            pk == &ENGINE_ATTEST_PUBKEY
                && chunks == [PCA1_ED25519_DOMAIN.as_slice(), expected_hdr.as_slice(), pcbm.as_slice()]
                && flat == expected_transcript
                && sig == &fake_sig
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
            Some(|_: &[u8; 32], _: &[&[u8]], _: &[u8; 64]| false),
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
            Some(|_: &[u8; 32], _: &[&[u8]], _: &[u8; 64]| true),
        ),
        Err(PcbmAuthError::Ed25519PubkeyMismatch)
    );
}

/// Deterministic mock signature over domain-separated transcript bytes for header-swap negative tests.
fn mock_sign_transcript(pk: &[u8; 32], transcript: &[u8]) -> [u8; 64] {
    let mut sig = [0u8; 64];
    for (i, b) in pk.iter().enumerate() {
        sig[i] = *b;
    }
    let mut h1: u64 = 0xcbf2_9ce4_8422_2325;
    let mut h2: u64 = 0x1000_0000_01b3_9e37;
    for (idx, &b) in transcript.iter().enumerate() {
        h1 = (h1 ^ (b as u64)).wrapping_mul(0x0000_0100_0000_01b3);
        h2 = (h2 ^ ((b as u64).wrapping_add(idx as u64))).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    sig[32..40].copy_from_slice(&h1.to_le_bytes());
    sig[40..48].copy_from_slice(&h2.to_le_bytes());
    sig[48..56].copy_from_slice(&(transcript.len() as u64).to_le_bytes());
    sig
}

fn mock_verify_chunks(pk: &[u8; 32], chunks: &[&[u8]], sig: &[u8; 64]) -> bool {
    let flat: Vec<u8> = chunks.iter().flat_map(|c| c.iter().copied()).collect();
    &mock_sign_transcript(pk, &flat) == sig
}

#[test]
fn header_swap_negative_mutant_rejects_tampered_version_flags_and_key_id() {
    let pcbm = sample_pcbm();
    let key_a = test_key();
    let mut key_b = key_a;
    key_b.key_id ^= 0x0000_0000_0000_0001; // different key_id (re-wrapped with attacker-known symmetric key)

    let dual_flags = AUTH_FLAG_WC_P61 | AUTH_FLAG_ED25519;
    let mut signed_transcript = vec![0u8; PCA1_ED25519_DOMAIN.len() + PCA1_HEADER_LEN + pcbm.len()];
    encode_ed25519_transcript_into(dual_flags, key_a.key_id, &pcbm, &mut signed_transcript).unwrap();
    let valid_sig_a = mock_sign_transcript(&ENGINE_ATTEST_PUBKEY, &signed_transcript);

    // Positive control: authentic dual envelope for key_a verifies cleanly
    let mut env_a = vec![0u8; pcbm.len() + PCA1_DUAL_LEN];
    encode_dual_envelope_into(&pcbm, &key_a, &ENGINE_ATTEST_PUBKEY, &valid_sig_a, &mut env_a).unwrap();
    assert!(verify_authenticated_pcbm(
        &env_a,
        &key_a,
        true,
        &ENGINE_ATTEST_PUBKEY,
        Some(mock_verify_chunks),
    )
    .is_ok());

    // Negative Mutant 1 (key_id header-swap): re-wrap same raw_pcbm + valid_sig_a under key_b.
    // WC-P61 MAC passes for key_b, so ONLY Ed25519 header binding stops the attack!
    let mut swapped_env = vec![0u8; pcbm.len() + PCA1_DUAL_LEN];
    encode_dual_envelope_into(&pcbm, &key_b, &ENGINE_ATTEST_PUBKEY, &valid_sig_a, &mut swapped_env).unwrap();
    assert_eq!(
        verify_authenticated_pcbm(
            &swapped_env,
            &key_b,
            true,
            &ENGINE_ATTEST_PUBKEY,
            Some(mock_verify_chunks),
        ),
        Err(PcbmAuthError::Ed25519SignatureInvalid),
        "key_id header-swap attack escaped Ed25519 verification!"
    );

    // Negative Mutant 2 (legacy raw_pcbm-only signature without domain + PCA1 header): MUST fail!
    let raw_only_sig = mock_sign_transcript(&ENGINE_ATTEST_PUBKEY, &pcbm);
    let mut raw_sig_env = vec![0u8; pcbm.len() + PCA1_DUAL_LEN];
    encode_dual_envelope_into(&pcbm, &key_a, &ENGINE_ATTEST_PUBKEY, &raw_only_sig, &mut raw_sig_env).unwrap();
    assert_eq!(
        verify_authenticated_pcbm(
            &raw_sig_env,
            &key_a,
            true,
            &ENGINE_ATTEST_PUBKEY,
            Some(mock_verify_chunks),
        ),
        Err(PcbmAuthError::Ed25519SignatureInvalid),
        "legacy raw_pcbm-only signature escaped domain-separated header binding!"
    );

    // Negative Mutant 3 (version / flags / key_id byte tamper):
    // Every single bit flip in PCA1 header bytes [4..16] (version, flags, key_id) must:
    //   (a) break Ed25519 signature verification over ed25519_signing_chunks, AND
    //   (b) fail closed in verify_authenticated_pcbm.
    let base_hdr = build_pca1_header(dual_flags, key_a.key_id);
    for hdr_idx in [4usize, 5, 6, 7, 8, 12, 15] {
        let mut tampered_hdr = base_hdr;
        tampered_hdr[hdr_idx] ^= 0x01;
        let tampered_chunks = ed25519_signing_chunks(&tampered_hdr, &pcbm);
        assert!(
            !mock_verify_chunks(&ENGINE_ATTEST_PUBKEY, &tampered_chunks, &valid_sig_a),
            "tampering PCA1 header byte {hdr_idx} (version/flags/key_id) did not invalidate Ed25519 signature!"
        );

        let mut tampered_env = env_a.clone();
        tampered_env[pcbm.len() + hdr_idx] ^= 0x01;
        assert!(
            verify_authenticated_pcbm(
                &tampered_env,
                &key_a,
                true,
                &ENGINE_ATTEST_PUBKEY,
                Some(mock_verify_chunks),
            )
            .is_err(),
            "tampered envelope header byte {hdr_idx} escaped verify_authenticated_pcbm!"
        );
    }
}
