//! Runtime boundary cases for the checked restricted certificate profile.
//! Synthetic signatures/points test parsing and policy only, never cryptography.
use confined_boundary::{attestation_der as der, attestation_path as path};

fn tlv(tag: u8, value: &[u8]) -> Vec<u8> {
    let mut out = vec![tag];
    match value.len() {
        n @ 0..=127 => out.push(n as u8),
        n @ 128..=255 => out.extend([0x81, n as u8]),
        n => out.extend([0x82, (n >> 8) as u8, n as u8]),
    }
    out.extend(value);
    out
}

fn period(a: (u8, &[u8]), b: (u8, &[u8])) -> Option<(u64, u64)> {
    let bytes = tlv(48, &[tlv(a.0, a.1), tlv(b.0, b.1)].concat());
    let span = der::read(&bytes, 0, 48).unwrap();
    path::validity_period(&bytes, &span)
}

fn extension(id: u8, critical: bool, value: &[u8]) -> Vec<u8> {
    let mut content = tlv(6, &[85, 29, id]);
    if critical { content.extend([1, 1, 255]); }
    content.extend(tlv(4, value));
    tlv(48, &content)
}

fn extensions(ca: bool) -> Vec<u8> {
    [
        extension(19, true, &tlv(48, if ca { &[1, 1, 255] } else { &[] })),
        extension(15, true, &tlv(3, if ca { &[2, 4] } else { &[7, 128] })),
    ].concat()
}

fn certificate(serial: &[u8], r: &[u8], s: &[u8], exts: &[u8]) -> Vec<u8> {
    certificate_with_point(serial, r, s, exts, &[vec![4], vec![7; 96]].concat())
}

fn certificate_with_point(serial: &[u8], r: &[u8], s: &[u8], exts: &[u8], point: &[u8]) -> Vec<u8> {
    let algorithm = tlv(48, &tlv(6, &[42, 134, 72, 206, 61, 4, 3, 3]));
    let name = tlv(48, &tlv(49, &tlv(48, &[tlv(6, &[85, 4, 3]), tlv(12, b"test")].concat())));
    let mut tbs = tlv(160, &[2, 1, 2]);
    tbs.extend(tlv(2, serial));
    tbs.extend(&algorithm);
    tbs.extend(&name);
    tbs.extend(tlv(48, &[tlv(23, b"700101000000Z"), tlv(23, b"700102000000Z")].concat()));
    tbs.extend(&name);
    let key_algorithm = tlv(48, &[6, 7, 42, 134, 72, 206, 61, 2, 1, 6, 5, 43, 129, 4, 0, 34]);
    tbs.extend(tlv(48, &[key_algorithm, tlv(3, &[&[0], point].concat())].concat()));
    tbs.extend(tlv(163, &tlv(48, exts)));
    let signature = tlv(48, &[tlv(2, r), tlv(2, s)].concat());
    tlv(48, &[tlv(48, &tbs), algorithm, tlv(3, &[vec![0], signature].concat())].concat())
}

#[test]
fn certificate_public_keys_require_canonical_field_coordinates() {
    use confined_boundary::p384_signature::FIELD_PRIME;

    let mut last = FIELD_PRIME;
    last[47] -= 1;
    let mut above = FIELD_PRIME;
    for byte in above.iter_mut().rev() {
        let (next, carry) = byte.overflowing_add(1);
        *byte = next;
        if !carry { break; }
    }
    let check = |point: &[u8], expected| {
        let cert = certificate_with_point(&[1], &[1], &[2], &extensions(false), point);
        assert_eq!(path::profile(&cert).is_some(), expected, "{point:?}");
    };
    let values = [([0; 48], true), (last, true), (FIELD_PRIME, false),
                  (above, false), ([255; 48], false)];
    for (x, x_ok) in values {
        for prefix in [2u8, 3u8] {
            check(&[&[prefix], &x[..]].concat(), x_ok);
        }
        for (y, y_ok) in values {
            check(&[&[4], &x[..], &y[..]].concat(), x_ok && y_ok);
        }
    }
    for (prefix, len) in [(0, 0), (2, 47), (3, 49), (4, 48), (4, 95), (6, 96), (7, 96)] {
        check(&[&[prefix], vec![0; len].as_slice()].concat(), false);
    }
}

#[test]
fn dates_match_unix_epochs_across_century_and_encoding_boundaries() {
    let cases: &[(u8, &[u8], u64)] = &[
        (23, b"700101000000Z", 0),
        (23, b"991231235959Z", 946_684_799),
        (23, b"000229000000Z", 951_782_400),
        (23, b"491231235959Z", 2_524_607_999),
        (24, b"20500101000000Z", 2_524_608_000),
        (24, b"21000301000000Z", 4_107_542_400),
        (24, b"24000229000000Z", 13_574_563_200),
        (24, b"99991231235959Z", 253_402_300_799),
    ];
    for &(tag, bytes, seconds) in cases {
        assert_eq!(period((tag, bytes), (tag, bytes)), Some((seconds, seconds)), "{bytes:?}");
    }
}

#[test]
fn dates_reject_invalid_calendar_values_and_noncanonical_encodings() {
    let invalid: &[(u8, &[u8])] = &[
        (23, b"691231235959Z"), (23, b"500101000000Z"),
        (23, b"010229000000Z"), (24, b"21000229000000Z"),
        (23, b"000230000000Z"), (23, b"000431000000Z"),
        (23, b"000001000000Z"), (23, b"001301000000Z"),
        (23, b"000100000000Z"), (23, b"000101240000Z"),
        (23, b"000101006000Z"), (23, b"000101000060Z"),
        (23, b"000101000000z"), (23, b"000101000000+0000"),
        (23, b"0001010000Z"), (23, b"000101000000.0Z"),
        (23, b"0a0101000000Z"), (24, b"20491231235959Z"),
        (24, b"00000101000000Z"), (24, b"100000101000000Z"),
        (22, b"700101000000Z"),
    ];
    for &(tag, bytes) in invalid {
        assert_eq!(period((tag, bytes), (tag, bytes)), None, "{tag}: {bytes:?}");
    }
}

#[test]
fn validity_requires_order_and_exactly_two_times() {
    assert_eq!(period((23, b"700102000000Z"), (23, b"700101000000Z")), None);
    for content in [
        tlv(23, b"700101000000Z"),
        [tlv(23, b"700101000000Z"), tlv(23, b"700102000000Z"), vec![0]].concat(),
        [tlv(23, b"700101000000Z"), tlv(23, b"700102000000Z"), tlv(23, b"700103000000Z")].concat(),
    ] {
        let bytes = tlv(48, &content);
        let span = der::read(&bytes, 0, 48).unwrap();
        assert!(path::validity_period(&bytes, &span).is_none());
    }
}

#[test]
fn canonical_signature_scalars_are_left_padded_without_signedness_aliases() {
    let cases = [vec![1], vec![0, 128], vec![127; 48], [vec![0], vec![128; 48]].concat()];
    for scalar in cases {
        let bytes = certificate(&[1], &scalar, &scalar, &extensions(false));
        let profile = path::profile(&bytes).unwrap();
        let magnitude = if scalar[0] == 0 { &scalar[1..] } else { &scalar[..] };
        let mut expected = [0; 48];
        expected[48 - magnitude.len()..].copy_from_slice(magnitude);
        assert_eq!(&profile.signature[..48], expected);
        assert_eq!(&profile.signature[48..], expected);
    }
}

#[test]
fn signature_scalars_reject_zero_negative_nonminimal_and_oversized_integers() {
    let invalid = [vec![], vec![0], vec![128], vec![255], vec![0, 1], vec![0, 0, 128], vec![1; 49], [vec![0], vec![128; 49]].concat()];
    for scalar in invalid {
        for (r, s) in [(&scalar[..], &[1][..]), (&[1][..], &scalar[..])] {
            assert!(path::profile(&certificate(&[1], r, s, &extensions(false))).is_none(), "{scalar:?}");
        }
    }
}

#[test]
fn serials_are_positive_minimal_and_bounded() {
    for serial in [vec![1], vec![0, 128], vec![127; 20], [vec![0], vec![128; 20]].concat()] {
        assert!(path::profile(&certificate(&serial, &[1], &[2], &extensions(false))).is_some());
    }
    for serial in [vec![], vec![0], vec![128], vec![0, 1], vec![1; 21], vec![1; 22]] {
        assert!(path::profile(&certificate(&serial, &[1], &[2], &extensions(false))).is_none());
    }
}

#[test]
fn extension_profile_rejects_duplicates_unknown_oids_and_invalid_constraints() {
    let valid = extensions(false);
    assert!(path::profile(&certificate(&[1], &[1], &[2], &valid)).is_some());
    let invalid = [
        [valid.clone(), extension(19, true, &tlv(48, &[]))].concat(),
        [valid.clone(), extension(15, false, &tlv(3, &[7, 128]))].concat(),
        [valid.clone(), extension(37, false, &tlv(48, &[]))].concat(),
        [valid.clone(), extension(37, true, &tlv(48, &[]))].concat(),
        [extension(19, false, &tlv(48, &[])), extension(15, true, &tlv(3, &[7, 128]))].concat(),
        [extension(19, true, &tlv(48, &[1, 1, 0])), extension(15, true, &tlv(3, &[7, 128]))].concat(),
        [extension(19, true, &tlv(48, &[])), extension(15, true, &tlv(3, &[7, 129]))].concat(),
        [extension(19, true, &tlv(48, &[1, 1, 255, 2, 1, 17])), extension(15, true, &tlv(3, &[2, 4]))].concat(),
        [valid.clone(), extension(14, false, &tlv(4, &[7; 19]))].concat(),
        [valid.clone(), extension(14, false, &tlv(4, &[7; 20])), extension(14, false, &tlv(4, &[7; 20]))].concat(),
    ];
    for (i, exts) in invalid.iter().enumerate() {
        assert!(path::profile(&certificate(&[1], &[1], &[2], exts)).is_none(), "extension case {i}");
    }
}

// A deliberate test double isolates date-policy behavior from curve/signature
// arithmetic; it does not authenticate the synthetic certificates above.
struct StructuralOnly;
impl path::Primitives for StructuralOnly {
    fn hash384(&self, _: &[u8]) -> Option<[u8; 48]> { Some([0; 48]) }
    fn verify_signature(&self, _: &[u8], _: &[u8; 48], _: &[u8]) -> bool { true }
}

#[test]
fn path_dates_include_both_endpoints_and_reject_later_time() {
    let root = certificate(&[1], &[1], &[2], &extensions(true));
    let leaf = certificate(&[2], &[1], &[2], &extensions(false));
    let chain = vec![root.as_slice()];
    for now in [0, 1, 86_399, 86_400] {
        assert!(path::verify(&StructuralOnly, &root, &leaf, &chain, now).is_ok());
    }
    assert!(matches!(path::verify(&StructuralOnly, &root, &leaf, &chain, 86_401), Err(path::Rejection::Time)));
}
