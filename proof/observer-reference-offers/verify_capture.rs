//! Consumes only fresh, local test-authority inputs made by the reference-offer example.
#![cfg(feature = "client")]
#![forbid(unsafe_code)]

use confined_boundary::{attestation_acceptance, attestation_document, attestation_parser, attestation_path,
                        nitro_client::Authority, offer};
use confined_nitro::config;
use serde_json::Value;
use std::{env, fs, path::Path};

#[allow(dead_code)]
#[path = "../src/verify.rs"]
mod selected_verifier;
#[allow(dead_code)]
#[path = "../examples/verify-public-offer/approval.rs"]
mod approval;

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn fixture_root(original_export: &Value) -> Vec<u8> {
    // Only the earlier successful generator export supplies the authority.
    // The observed offer under test cannot select this trust anchor.
    let hex = original_export["offer"].as_str().unwrap();
    let bytes: Vec<u8> = (0..hex.len()).step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect();
    let source = offer::decode(&bytes).unwrap();
    let envelope = attestation_parser::decode(source.evidence).unwrap();
    let document = attestation_document::parse(envelope.payload).unwrap();
    let [root] = document.cabundle.as_slice() else { panic!("expected one fixture CA") };
    root.to_vec()
}

#[test]
#[ignore = "run proof/observer-reference-offers/check.py to supply both generated offers and their captures"]
fn approve_captured_offers_with_original_fixture_authority() {
    let dir = env::var_os("ZDR_OBSERVER_REFERENCE_INPUTS").unwrap();
    let dir = Path::new(&dir);
    let original = read_json(&dir.join("original.json"));
    let framed = read_json(&dir.join("framed.json"));
    let root = fixture_root(&original);
    assert_eq!(fixture_root(&framed), root);
    for (name, source, other) in [("original", &original, &framed), ("framed", &framed, &original)] {
        let expected = &source["approval"];
        let time = expected["verification_time"].as_u64().unwrap();
        let challenge: [u8; 32] = fs::read(dir.join(format!("{name}.challenge"))).unwrap().try_into().unwrap();
        let observed = fs::read(dir.join(format!("{name}.offer"))).unwrap();
        let policy = source["policy"].as_str().unwrap().as_bytes();
        assert_eq!(approval::hex(&observed), source["offer"]);
        let verify = |p: &[u8], data: &[u8]| {
            approval::verify(p, challenge, approval::AtTime::fixture(time, root.clone()), data)
        };
        assert_eq!(serde_json::to_value(verify(policy, &observed).unwrap()).unwrap(), *expected);
        assert!(verify(other["policy"].as_str().unwrap().as_bytes(), &observed).is_err());
        let evidence = offer::decode(&observed).unwrap().evidence;
        let envelope = attestation_parser::decode(evidence).unwrap();
        let document = attestation_document::parse(envelope.payload).unwrap();
        let local = approval::AtTime::fixture(time, root.clone());
        let leaf = attestation_path::verify(
            &local, local.root(), document.certificate, &document.cabundle, time,
        ).unwrap();
        assert_eq!(approval::hex(leaf.point()), source["authorized_signer_point"]);
        let pcrs: [String; 3] = serde_json::from_value(source["pcrs"].clone()).unwrap();
        assert_eq!(document.pcrs.map(|pcr| approval::hex(&pcr)), pcrs);
        assert_eq!(approval::hex(&document.report_data), source["report_data"]);
        let aws = approval::AtTime::new(time);
        assert!(matches!(attestation_acceptance::verify(&aws, aws.root(), evidence, time),
                         Err(attestation_acceptance::Rejection::Path(_))));
        assert!(approval::verify(policy, challenge, aws, &observed).is_err());
    }
}
