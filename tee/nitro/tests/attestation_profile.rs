use confined_boundary::attestation_document::{parse, signature_structure};
use serde_bytes::ByteBuf;
use serde_cbor::Value;
use std::collections::BTreeMap;

#[test]
fn checked_signature_input_matches_independent_serde_encoding() {
    let protected = [0xa1, 1, 0x38, 0x22];
    for len in [0, 1, 23, 24, 25, 254, 255, 256, 257, 16384] {
        let payload = (0..len).map(|n| n as u8).collect::<Vec<_>>();
        let reference = serde_cbor::to_vec(&(
            "Signature1",
            ByteBuf::from(protected.to_vec()),
            ByteBuf::new(),
            ByteBuf::from(payload.clone()),
        )).unwrap();
        assert_eq!(signature_structure(&protected, &payload).unwrap(), reference);
    }
}

#[test]
fn serde_document_profile_accepts_break_terminated_maps_with_all_nine_fields() {
    let pcrs = (0..3).map(|i| (Value::Integer(i), Value::Bytes(vec![i as u8 + 1; 48]))).collect();
    let mut fields = BTreeMap::from([
        (Value::Text("module_id".into()), Value::Text("fixture".into())),
        (Value::Text("timestamp".into()), Value::Integer(u64::MAX.into())),
        (Value::Text("digest".into()), Value::Text("SHA384".into())),
        (Value::Text("pcrs".into()), Value::Map(pcrs)),
        (Value::Text("certificate".into()), Value::Bytes(vec![0x30, 0])),
        (Value::Text("cabundle".into()), Value::Array(vec![Value::Bytes(vec![0x30, 0])])),
        (Value::Text("user_data".into()), Value::Bytes(vec![7; 32])),
    ]);
    for optional in [None, Some("nonce"), Some("public_key")] {
        if let Some(name) = optional { fields.insert(Value::Text(name.into()), Value::Null); }
        let value = Value::Map(fields.clone());
        let definite = serde_cbor::to_vec(&value).unwrap();
        assert!(parse(&definite).is_some());
        let mut widened = vec![0xbb, 0, 0, 0, 0, 0, 0, 0, fields.len() as u8];
        widened.extend_from_slice(&definite[1..]);
        assert!(parse(&widened).is_some());
        let mut indefinite = vec![0xbf];
        indefinite.extend_from_slice(&definite[1..]);
        indefinite.push(0xff);
        assert_eq!(serde_cbor::from_slice::<Value>(&indefinite).unwrap(), value);
        assert_eq!(parse(&indefinite).is_some(), fields.len() == 9);
    }
}
