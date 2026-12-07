use confined_boundary::attestation_document::{parse, signature_structure};

fn head(major: u8, n: u64, width: usize) -> Vec<u8> {
    let width = if width != 0 { width } else if n < 24 { 0 } else if n < 256 { 1 }
        else if n < 65536 { 2 } else if n < 1u64 << 32 { 4 } else { 8 };
    let mut out = vec![major * 32 + match width { 0 => n as u8, 1 => 24, 2 => 25, 4 => 26, 8 => 27, _ => panic!() }];
    if width > 0 { out.extend_from_slice(&n.to_be_bytes()[8-width..]); }
    out
}
fn string(major: u8, bytes: &[u8], width: usize) -> Vec<u8> {
    let mut out = head(major, bytes.len() as u64, width);
    out.extend_from_slice(bytes);
    out
}
fn pcrs(indices: &[u64], width: usize) -> Vec<u8> {
    let mut out = head(5, indices.len() as u64, width);
    for &i in indices {
        out.extend(head(0, i, width));
        out.extend(string(2, &[i as u8 + 1; 48], width));
    }
    out
}
fn fields(width: usize) -> Vec<(&'static str, Vec<u8>)> {
    vec![
        ("module_id", string(3, "fixture-λ-🦉".as_bytes(), width)),
        ("timestamp", head(0, u64::MAX, 8)),
        ("digest", string(3, b"SHA384", width)),
        ("pcrs", pcrs(&[2, 0, 1], width)),
        ("certificate", string(2, &[0x30, 0x01, 0x99], width)),
        ("cabundle", [head(4, 2, width), string(2, &[0x30, 1], width), string(2, &[0x30, 2], width)].concat()),
        ("user_data", string(2, &[7; 32], width)),
    ]
}
fn document(fields: &[(&str, Vec<u8>)], width: usize) -> Vec<u8> {
    let mut out = head(5, fields.len() as u64, width);
    for (name, value) in fields {
        out.extend(string(3, name.as_bytes(), width));
        out.extend(value);
    }
    out
}
fn replaced(name: &str, value: Vec<u8>) -> Vec<u8> {
    let mut f = fields(0);
    f.iter_mut().find(|(key, _)| *key == name).unwrap().1 = value;
    document(&f, 0)
}

#[test]
fn exact_original_certificate_spans_and_indexed_claims() {
    let bytes = document(&fields(0), 0);
    let parsed = parse(&bytes).unwrap();
    assert_eq!(parsed.timestamp, u64::MAX);
    assert_eq!(parsed.report_data, [7; 32]);
    assert_eq!(parsed.pcrs, [[1; 48], [2; 48], [3; 48]]);
    assert_eq!(parsed.certificate, &[0x30, 1, 0x99]);
    assert_eq!(parsed.cabundle, vec![&[0x30, 1][..], &[0x30, 2][..]]);
    for original in std::iter::once(parsed.certificate).chain(parsed.cabundle) {
        let offset = original.as_ptr() as usize - bytes.as_ptr() as usize;
        assert_eq!(original, &bytes[offset..offset + original.len()]);
        assert!(offset + original.len() <= bytes.len());
    }
}

#[test]
fn all_definite_widths_arbitrary_key_order_and_optional_nulls() {
    for width in [0, 1, 2, 4, 8] {
        let mut f = fields(width);
        for optionals in 0..=2 {
            let bytes = document(&f, width);
            assert!(parse(&bytes).is_some(), "width {width}, optionals {optionals}");
            f.reverse();
            if optionals == 0 { f.push(("nonce", vec![246])); }
            if optionals == 1 { f.push(("public_key", vec![246])); }
        }
    }
    let all = (0..32).rev().collect::<Vec<_>>();
    assert!(parse(&replaced("pcrs", pcrs(&all, 8))).is_some());
}

#[test]
fn truncation_trailing_unknown_duplicate_and_missing_fields() {
    let bytes = document(&fields(0), 0);
    for len in 0..bytes.len() { assert!(parse(&bytes[..len]).is_none(), "prefix {len}"); }
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(parse(&trailing).is_none());
    for field in 0..7 {
        let mut f = fields(0);
        f.push(f[field].clone());
        assert!(parse(&document(&f, 0)).is_none(), "duplicate {field}");
        f.remove(field);
        f.remove(field);
        assert!(parse(&document(&f, 0)).is_none(), "missing {field}");
    }
    let mut unknown = fields(0);
    unknown.push(("extension", vec![246]));
    assert!(parse(&document(&unknown, 0)).is_none());
    for optional in ["nonce", "public_key"] {
        let mut f = fields(0);
        f.extend([(optional, vec![246]), (optional, vec![246])]);
        assert!(parse(&document(&f, 0)).is_none());
    }
    assert!(parse(&replaced("pcrs", pcrs(&[0, 1, 2, 1], 0))).is_none());
    assert!(parse(&replaced("pcrs", pcrs(&[0, 1, 3], 0))).is_none());
}

#[test]
fn strict_types_utf8_and_bounded_containers() {
    for module in [vec![0xc0, 0x80], vec![0xed, 0xa0, 0x80], vec![0xf4, 0x90, 0x80, 0x80], vec![0xe2, 0x82], vec![0x80]] {
        assert!(parse(&replaced("module_id", string(3, &module, 0))).is_none());
    }
    for module in ["\0", "é", "€", "\u{d7ff}", "\u{e000}", "\u{10000}", "\u{10ffff}"] {
        assert!(parse(&replaced("module_id", string(3, module.as_bytes(), 0))).is_some());
    }
    for (key, raw) in [
        ("timestamp", head(0, 0, 0)), ("timestamp", head(1, 1, 0)),
        ("timestamp", vec![0xfa, 0, 0, 0, 1]),
        ("digest", string(3, b"SHA256", 0)), ("digest", string(2, b"SHA384", 0)),
        ("module_id", string(2, b"fixture", 0)), ("module_id", string(3, &[], 0)),
        ("module_id", string(3, &[65; 257], 0)),
        ("certificate", string(2, &[], 0)), ("certificate", string(2, &[0; 1025], 0)),
        ("certificate", vec![0x81, 0]), ("cabundle", vec![0x80]),
        ("cabundle", [head(4, 17, 0), vec![0x41, 1].repeat(17)].concat()),
        ("user_data", vec![246]), ("user_data", string(2, &[7; 31], 0)),
        ("user_data", [head(4, 32, 0), vec![7; 32]].concat()),
        ("pcrs", pcrs(&[0, 1, 2, 32], 0)),
    ] { assert!(parse(&replaced(key, raw)).is_none(), "field {key}"); }
    assert!(parse(&replaced("module_id", string(3, &[65; 256], 0))).is_some());
    assert!(parse(&replaced("certificate", string(2, &[0; 1024], 0))).is_some());
    let mut zero = pcrs(&[0, 1, 2], 0);
    zero[4..52].fill(0);
    assert!(parse(&replaced("pcrs", zero)).is_none());
    assert!(parse(&head(5, u64::MAX, 8)).is_none());
    assert!(parse(&vec![0; 16385]).is_none());
}

#[test]
fn complete_nitro_map_accepts_one_final_break_after_nine_unique_fields() {
    let mut fields = fields(0);
    fields.extend([("public_key", vec![246]), ("nonce", vec![246])]);
    let encode = |fields: &[(&str, Vec<u8>)]| {
        let mut bytes = document(fields, 0);
        bytes[0] = 0xbf;
        bytes.push(0xff);
        bytes
    };
    let bytes = encode(&fields);
    let parsed = parse(&bytes).unwrap();
    assert_eq!(parsed.report_data, [7; 32]);
    assert_eq!(parsed.pcrs, [[1; 48], [2; 48], [3; 48]]);
    assert!(parse(&bytes[..bytes.len()-1]).is_none());
    let mut trailing = bytes.clone();
    trailing.push(0xff);
    assert!(parse(&trailing).is_none());
    assert!(parse(&encode(&fields[..8])).is_none());
    fields[8] = fields[7].clone();
    assert!(parse(&encode(&fields)).is_none());
}

#[test]
fn bounded_fields_and_null_only_optionals() {
    let bytes = document(&fields(0), 0);
    let mut indefinite = vec![0xbf];
    indefinite.extend_from_slice(&bytes[1..]);
    indefinite.push(0xff);
    assert!(parse(&indefinite).is_none());
    for key in ["module_id", "digest", "certificate", "user_data", "pcrs", "cabundle"] {
        let major = match key { "module_id" | "digest" => 3, "pcrs" => 5, "cabundle" => 4, _ => 2 };
        assert!(parse(&replaced(key, vec![major * 32 + 31, 0xff])).is_none());
    }
    for optional in ["nonce", "public_key"] {
        for value in [vec![0x40], vec![0xf7], vec![0xf8, 22]] {
            let mut f = fields(0);
            f.push((optional, value));
            assert!(parse(&document(&f, 0)).is_none());
        }
    }
}

#[test]
fn signature_structure_exact_bytes_at_every_length_transition() {
    let protected = [0xa1, 1, 0x38, 0x22];
    for len in [0, 1, 23, 24, 255, 256, 16384] {
        let payload = vec![0x91; len];
        let expected = [vec![0x84], string(3, b"Signature1", 0), string(2, &protected, 0), vec![0x40], string(2, &payload, 0)].concat();
        assert_eq!(signature_structure(&protected, &payload).unwrap(), expected);
    }
    assert!(signature_structure(&protected[..3], &[]).is_none());
    assert!(signature_structure(&protected, &vec![0; 16385]).is_none());
}
