// This module is compiled only by the verify-public-offer example's Rust tests.
use super::{approval::{self, AtTime}, config, Fixture, NOW};
use confined_boundary::{attestation_acceptance, attestation_document, attestation_parser, attestation_path,
                       nitro_client::Authority, offer};
use openssl::{bn::BigNumContext, ec::PointConversionForm, pkey::{Id, PKey}};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf};

fn policy(profile: &Value) -> config::ClientPolicy {
    config::ClientPolicy {
        manifest: config::Manifest {
            version: 1,
            executable_sha256: profile["service"]["sha256"].as_str().unwrap().into(),
            model_sha256: profile["model"]["sha256"].as_str().unwrap().into(),
            tokenizer_sha256: profile["tokenizer_sha256"].as_str().unwrap().into(),
            model_bytes: profile["model"]["bytes"].as_u64().unwrap().try_into().unwrap(),
        },
        pcr0: profile["pcrs"]["PCR0"].as_str().unwrap().into(),
        pcr1: profile["pcrs"]["PCR1"].as_str().unwrap().into(),
        pcr2: profile["pcrs"]["PCR2"].as_str().unwrap().into(),
    }
}

fn packaged(policy: &config::ClientPolicy) -> Vec<u8> {
    let mut raw = serde_json::to_vec_pretty(policy).unwrap();
    raw.push(b'\n');
    raw
}

#[test]
fn generated_report_for_each_measured_reference_release() {
    let input = env::var_os("ZDR_REFERENCE_QUALIFICATION").map(PathBuf::from).unwrap_or_else(||
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../assurance/evidence/reference-release-profiles.json"));
    let report: Value = serde_json::from_slice(&fs::read(input).unwrap()).unwrap();
    let qualified = report.get("qualification").unwrap_or(&report);
    assert_eq!(qualified["schema"], "reference-release-exercise-v1");
    assert_eq!(qualified["production_release"], false);
    assert_eq!(qualified["live_attestation_checked"], false);
    let profiles = &qualified["profiles"];
    let mut fixture = Fixture::new(); // Ephemeral test CA and report signer for this run.
    let ec = fixture.signer.ec_key().unwrap();
    let signer_point = ec.public_key().to_bytes(ec.group(), PointConversionForm::UNCOMPRESSED,
                                                &mut BigNumContext::new().unwrap()).unwrap();
    for (name, other) in [("original", "framed"), ("framed", "original")] {
        let profile = &profiles[name];
        let current = policy(profile);
        let opposite = policy(&profiles[other]);
        let raw_policy = packaged(&current);
        fixture.policy = serde_json::to_value(&current).unwrap();
        let nonce = format!("public test challenge: {}", profile["eif"]["sha256"].as_str().unwrap());
        let challenge: [u8; 32] = Sha256::digest(nonce.as_bytes()).into();
        let seed = Sha256::digest(format!("public test key: {name}").as_bytes());
        let test_key = PKey::private_key_from_raw_bytes(&seed, Id::X25519).unwrap();
        let responder: [u8; 32] = test_key.raw_public_key().unwrap().try_into().unwrap();
        let raw = fixture.signed_offer_for(NOW, challenge, responder);

        let returned = approval::verify(&raw_policy, challenge, fixture.authority(NOW), &raw).unwrap();
        assert_eq!(returned.challenge, approval::hex(&challenge));
        assert_eq!(returned.responder_key, approval::hex(&responder));

        let decoded = offer::decode(&raw).unwrap();
        let envelope = attestation_parser::decode(decoded.evidence).unwrap();
        let document = attestation_document::parse(envelope.payload).unwrap();
        let auth = fixture.authority(NOW);
        let leaf = attestation_path::verify(&auth, auth.root(), document.certificate, &document.cabundle, NOW).unwrap();
        assert_eq!(leaf.point(), signer_point);
        let signed = attestation_acceptance::verify(&auth, auth.root(), decoded.evidence, NOW).unwrap();
        let claims = signed.evidence();
        let expected = current.policy().unwrap();
        assert_eq!(claims.measurement, expected.measurement);
        assert_eq!(*claims.binding, document.report_data);
        for (i, pcr) in document.pcrs.iter().enumerate() {
            assert_eq!(approval::hex(pcr), profile["pcrs"][format!("PCR{i}")]);
        }

        let aws = AtTime::new(NOW);
        assert!(matches!(attestation_acceptance::verify(&aws, aws.root(), decoded.evidence, NOW),
                         Err(attestation_acceptance::Rejection::Path(_))));
        assert!(approval::verify(&raw_policy, challenge, aws, &raw).is_err());
        let mut different_challenge = challenge;
        different_challenge[0] ^= 1;
        assert!(approval::verify(&raw_policy, different_challenge, fixture.authority(NOW), &raw).is_err());
        assert!(approval::verify(&packaged(&opposite), challenge, fixture.authority(NOW), &raw).is_err());
        let same_build_other_pcrs = config::ClientPolicy {manifest: current.manifest.clone(), ..opposite};
        assert!(approval::verify(&packaged(&same_build_other_pcrs), challenge, fixture.authority(NOW), &raw).is_err());
        let same_pcrs_other_build = config::ClientPolicy {manifest: policy(&profiles[other]).manifest, ..current};
        assert!(approval::verify(&packaged(&same_pcrs_other_build), challenge, fixture.authority(NOW), &raw).is_err());

        // Optional public test evidence for the Python cross-check. No private signer or session key is exported.
        if let Some(out) = env::var_os("ZDR_REFERENCE_OFFER_OUTPUT") {
            let facts = json!({
                "approval": returned, "offer": approval::hex(&raw), "measurement": approval::hex(claims.measurement),
                "report_data": approval::hex(claims.binding), "pcrs": document.pcrs.map(|pcr| approval::hex(&pcr)),
                "authorized_signer_point": approval::hex(&signer_point), "verified_signer_point": approval::hex(leaf.point()),
                "deployment_fields": decoded.deployment.map(|field| approval::hex(&field)),
                "deployment_sha256": approval::hex(&expected.deployment.digest()),
                "policy": std::str::from_utf8(&raw_policy).unwrap()
            });
            fs::write(PathBuf::from(out).join(format!("{name}.json")), serde_json::to_vec(&facts).unwrap()).unwrap();
        }
    }
}
