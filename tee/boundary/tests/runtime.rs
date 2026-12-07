use confined_boundary::{binding_payload, same_digest, Completion, Gate, RequestDisposition};

fn running() -> Gate {
    let mut gate = Gate::new();
    assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(gate.enter_handler());
    gate
}

#[test]
fn rejected_or_unadmitted_request_never_enters_handler() {
    let mut rejected = Gate::new();
    assert!(!rejected.admit(RequestDisposition::Reject));
    assert!(!rejected.enter_handler());
    assert!(!rejected.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(rejected.finish(Completion::Complete(1), 8, 8).is_none());
    let mut unadmitted = Gate::new();
    assert!(!unadmitted.enter_handler());
    assert!(!unadmitted.admit(RequestDisposition::DecryptedAndWellFormed));
}

#[test]
fn failure_is_absorbing_from_every_phase() {
    for phase in 0..3 {
        let mut gate = Gate::new();
        if phase >= 1 {
            assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));
        }
        if phase >= 2 {
            assert!(gate.enter_handler());
        }
        gate.fail();
        assert!(!gate.admit(RequestDisposition::DecryptedAndWellFormed));
        assert!(!gate.enter_handler());
        assert!(gate.finish(Completion::Complete(0), 0, 0).is_none());
    }
}

#[test]
fn success_selects_only_current_prefix_once() {
    let mut gate = running();
    let buffer = [b'o', b'k', b's', b'e', b'c', b'r', b'e', b't'];
    let release = gate
        .finish(Completion::Complete(2), buffer.len(), buffer.len())
        .unwrap();
    let (code, body) = release.select(&buffer).unwrap();
    assert_eq!((code, body), (0, &b"ok"[..]));
    assert!(gate.finish(Completion::Complete(8), 8, 8).is_none());
    assert!(!gate.enter_handler());
    assert!(!gate.admit(RequestDisposition::DecryptedAndWellFormed));
}

#[test]
fn errors_and_invalid_success_never_select_written_secrets() {
    let cases = [
        (Completion::Rejected, 8, 8, 1),
        (Completion::Cancelled, 8, 8, 2),
        (Completion::Failed, 8, 8, 3),
        (Completion::Complete(5), 4, 8, 3),
        (Completion::Complete(8), 8, 4, 3),
        (Completion::Complete(usize::MAX), 8, 8, 3),
    ];
    for (completion, initialized, capacity, expected_code) in cases {
        let release = running().finish(completion, initialized, capacity).unwrap();
        assert_eq!(
            release.select(b"secrets!").unwrap(),
            (expected_code, &b""[..])
        );
    }
}

#[test]
fn malformed_selector_slice_is_rejected() {
    let release = running().finish(Completion::Complete(8), 8, 8).unwrap();
    assert!(release.select(b"short").is_none());
}

#[test]
fn repeated_admission_or_entry_closes_gate() {
    let mut gate = Gate::new();
    assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(!gate.admit(RequestDisposition::DecryptedAndWellFormed));
    assert!(!gate.enter_handler());
    let mut gate = running();
    assert!(!gate.enter_handler());
    assert!(gate.finish(Completion::Complete(1), 1, 1).is_none());
}

#[test]
fn binding_uses_each_field_in_exact_order() {
    let nonce = core::array::from_fn(|i| i as u8);
    let key = core::array::from_fn(|i| (i + 32) as u8);
    let deployment = core::array::from_fn(|i| (i + 64) as u8);
    let payload = binding_payload(&nonce, &key, &deployment);
    assert_eq!(payload, core::array::from_fn::<_, 96, _>(|i| i as u8));
    assert!(same_digest(&nonce, &nonce));
    for i in 0..32 {
        let mut changed = nonce;
        changed[i] ^= 1;
        assert!(!same_digest(&nonce, &changed));
    }
}

#[test]
fn record_validation_rejects_wrong_id_status_role_and_error_body() {
    use confined_boundary::records::{validate_request, validate_response};
    let mut request = [0u8; 10];
    request[0] = 1;
    assert!(validate_request(&request, 1));
    assert!(!validate_request(&request, 0));
    assert!(!validate_request(&request[..8], 1));
    request[0] = 2;
    assert!(!validate_request(&request, 1));

    let id = [4u8; 8];
    let mut response = [0u8; 11];
    response[0] = 2;
    response[1..9].copy_from_slice(&id);
    assert_eq!(validate_response(&response, &id, 1), Some(0));
    assert_eq!(validate_response(&response, &[5; 8], 1), None);
    assert_eq!(validate_response(&response, &id, 0), None);
    for status in 1..=3 {
        response[9] = status;
        assert_eq!(validate_response(&response, &id, 1), None);
        assert_eq!(validate_response(&response[..10], &id, 1), Some(status));
    }
    response[9] = 4;
    assert_eq!(validate_response(&response[..10], &id, 1), None);
    response[9] = 0;
    response[0] = 1;
    assert_eq!(validate_response(&response[..10], &id, 1), None);
}

#[test]
fn application_envelope_decodes_exact_big_endian_count_and_limits() {
    use confined_boundary::records::inference_tokens;
    assert_eq!(
        inference_tokens(b"ZNR1\x01\x02\x03\x04x", 1, u32::MAX),
        Some(0x01020304)
    );
    assert_eq!(
        inference_tokens(b"ZNR1\xff\xff\xff\xff", 0, u32::MAX),
        Some(u32::MAX)
    );
    assert_eq!(inference_tokens(b"ZNR1\0\0\0\0", 0, 256), None);
    assert_eq!(inference_tokens(b"ZNR1\0\0\x01\x01", 0, 256), None);
    assert_eq!(inference_tokens(b"ZNR1\0\0\x01\0", 0, 256), Some(256));
    assert_eq!(inference_tokens(b"ZNR1\0\0\0\x01x", 0, 256), None);
    assert_eq!(inference_tokens(b"ZNR2\0\0\0\x01", 0, 256), None);
    assert_eq!(inference_tokens(b"ZNR1\0\0\0", 0, 256), None);
}
