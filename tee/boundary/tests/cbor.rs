use confined_boundary::attestation_parser::{decode, fresh_timestamp, MAX_DOCUMENT};

fn head(out: &mut Vec<u8>, major: u8, value: usize, width: usize) {
    if width == 0 && value < 24 {
        out.push(major * 32 + value as u8);
        return;
    }
    let width = if width == 0 { 1 } else { width };
    out.push(major * 32 + match width { 1 => 24, 2 => 25, 4 => 26, 8 => 27, _ => panic!() });
    out.extend_from_slice(&(value as u64).to_be_bytes()[8 - width..]);
}

fn envelope(width: usize, tagged: bool, payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    if tagged { head(&mut out, 6, 18, width); }
    head(&mut out, 4, 4, width);
    head(&mut out, 2, 4, width);
    out.extend_from_slice(&[0xa1, 1, 0x38, 0x22]);
    head(&mut out, 5, 0, width);
    head(&mut out, 2, payload.len(), width);
    out.extend_from_slice(payload);
    head(&mut out, 2, 96, width);
    out.extend_from_slice(&[0x79; 96]);
    out
}

#[test]
fn definite_widths_and_optional_tag_preserve_original_borrowed_bytes() {
    for width in [0, 1, 2, 4, 8] {
        for tagged in [false, true] {
            let data = envelope(width, tagged, &[0xa1, 1, 2]);
            let parsed = decode(&data).unwrap();
            assert_eq!(parsed.protected, [0xa1, 1, 0x38, 0x22]);
            assert_eq!(parsed.payload, [0xa1, 1, 2]);
            assert_eq!(parsed.signature, [0x79; 96]);
            for field in [parsed.protected, parsed.payload, parsed.signature] {
                let start = field.as_ptr() as usize - data.as_ptr() as usize;
                assert!(start + field.len() <= data.len());
                assert_eq!(&data[start..start + field.len()], field);
            }
        }
    }
}

#[test]
fn all_prefix_truncations_trailing_data_and_wrong_structure_are_rejected() {
    let data = envelope(0, true, &[0xa0]);
    for cut in 0..data.len() {
        assert!(decode(&data[..cut]).is_none(), "truncation at {cut}");
    }
    let mut trailing = data.clone();
    trailing.push(0);
    assert!(decode(&trailing).is_none());
    // Tag 18, arity 4, bytes4, algorithm map bytes, empty map, bytes1/map,
    // bytes96. Change each security-relevant part without touching the signature.
    for (offset, replacement) in [
        (0, 0xd1), (1, 0x83), (1, 0x85), (2, 0x64), (3, 0xa2),
        (4, 2), (5, 0x18), (6, 0x23), (7, 0x80), (7, 0xa1),
        (8, 0x61), (8, 0x40), (9, 0x80), (10, 0x78), (11, 95), (11, 97),
    ] {
        let mut bad = data.clone();
        bad[offset] = replacement;
        assert!(decode(&bad).is_none(), "mutation at {offset} to {replacement:#x}");
    }
    let mut nested_tag = vec![0xd2];
    nested_tag.extend_from_slice(&data);
    assert!(decode(&nested_tag).is_none());
}

#[test]
fn reserved_indefinite_and_overflowing_lengths_fail_closed() {
    for additional in [28, 29, 30, 31] {
        let mut bytes = envelope(0, false, &[0xa0]);
        bytes[0] = 4 * 32 + additional;
        assert!(decode(&bytes).is_none());
    }
    let mut large = vec![0x84, 0x44, 0xa1, 1, 0x38, 0x22, 0xa0, 0x5b];
    large.extend_from_slice(&u64::MAX.to_be_bytes());
    assert!(decode(&large).is_none());
    // A non-minimal 64-bit argument remains valid if its value is bounded.
    assert!(decode(&envelope(8, true, &[0xa0])).is_some());
    let mut indefinite = vec![0x9f];
    indefinite.extend_from_slice(&envelope(0, false, &[0xa0])[1..]);
    indefinite.push(0xff);
    assert!(decode(&indefinite).is_none());
}

#[test]
fn evidence_size_limit_is_exact_and_payload_contents_are_not_claimed_valid() {
    let prefix_overhead = envelope(8, true, &[0xa0]).len() - 1;
    let payload = vec![0xa0; MAX_DOCUMENT - prefix_overhead];
    // The payload starts as a map but deliberately contains trailing objects.
    // Outer parsing borrows it; the separate document decoder must reject it.
    let mut bytes = envelope(8, true, &payload);
    assert_eq!(bytes.len(), MAX_DOCUMENT);
    assert!(decode(&bytes).is_some());
    bytes.push(0);
    assert!(decode(&bytes).is_none());
}

#[test]
fn timestamp_boundaries_match_existing_saturating_policy() {
    for now in [0, 1, 301, 1_790_000_000, u64::MAX / 1000, u64::MAX / 1000 + 1, u64::MAX] {
        for timestamp in [0, 1, 30_000, 30_001, 300_000, 300_001, u64::MAX - 1, u64::MAX]
            .into_iter()
            .chain(now.checked_mul(1000).into_iter().flat_map(|ms| {
                [ms.saturating_sub(300_001), ms.saturating_sub(300_000),
                 ms, ms.saturating_add(30_000), ms.saturating_add(30_001)]
            }))
        {
            let old = now.checked_mul(1000).is_some_and(|ms| timestamp != 0
                && timestamp <= ms.saturating_add(30_000)
                && ms.saturating_sub(timestamp) <= 300_000);
            assert_eq!(fresh_timestamp(timestamp, now), old, "timestamp {timestamp}, now {now}");
        }
    }
}
