use super::{approval::{self, AtTime}, config};
use confined_boundary::offer::{self, Offer};
use confined_tee::channel::report_binding;
use openssl::{
    asn1::Asn1Time, bn::BigNum, ec::{EcGroup, EcKey}, ecdsa::EcdsaSig, hash::MessageDigest, nid::Nid,
    pkey::{PKey, Private}, x509::{extension::{BasicConstraints, KeyUsage}, X509NameBuilder, X509},
};
use serde::Serialize;
use serde_bytes::ByteBuf;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

mod reference_releases;

const NOW: u64 = 1_790_000_000;
const CHALLENGE: [u8; 32] = [0x51; 32];
const RESPONDER: [u8; 32] = [0x42; 32];

fn certificate(key: &PKey<Private>, issuer: Option<(&X509, &PKey<Private>)>) -> X509 {
    let ca = issuer.is_none();
    let mut name = X509NameBuilder::new().unwrap();
    name.append_entry_by_text("CN", if ca { "offer test root" } else { "offer test leaf" }).unwrap();
    let name = name.build();
    let mut cert = X509::builder().unwrap();
    cert.set_version(2).unwrap();
    let serial = BigNum::from_u32(if ca { 1 } else { 2 }).unwrap().to_asn1_integer().unwrap();
    cert.set_serial_number(&serial).unwrap();
    cert.set_subject_name(&name).unwrap();
    cert.set_issuer_name(issuer.map(|(parent, _)| parent.subject_name()).unwrap_or(&name)).unwrap();
    cert.set_pubkey(key).unwrap();
    cert.set_not_before(&Asn1Time::from_unix(NOW as i64 - 3600).unwrap()).unwrap();
    cert.set_not_after(&Asn1Time::from_unix(NOW as i64 + 3600).unwrap()).unwrap();
    let mut constraints = BasicConstraints::new();
    constraints.critical();
    let mut usage = KeyUsage::new();
    usage.critical();
    if ca { constraints.ca(); usage.key_cert_sign(); } else { usage.digital_signature(); }
    cert.append_extension(constraints.build().unwrap()).unwrap();
    cert.append_extension(usage.build().unwrap()).unwrap();
    cert.sign(issuer.map(|(_, parent_key)| parent_key).unwrap_or(key), MessageDigest::sha384()).unwrap();
    cert.build()
}

#[derive(Serialize)]
struct Document<'a> {
    module_id: &'a str,
    digest: &'a str,
    timestamp: u64,
    pcrs: BTreeMap<usize, ByteBuf>,
    certificate: ByteBuf,
    cabundle: Vec<ByteBuf>,
    user_data: ByteBuf,
}

struct Fixture {
    policy: Value,
    root: Vec<u8>,
    leaf: Vec<u8>,
    signer: PKey<Private>,
}

impl Fixture {
    fn new() -> Self {
        let group = EcGroup::from_curve_name(Nid::SECP384R1).unwrap();
        let key = || PKey::from_ec_key(EcKey::generate(&group).unwrap()).unwrap();
        let authority = key();
        let root = certificate(&authority, None);
        let signer = key();
        let leaf = certificate(&signer, Some((&root, &authority)));
        let policy = json!({
            "manifest": {"version": 1, "executable_sha256": "e1".repeat(32), "model_sha256": "a2".repeat(32),
                         "tokenizer_sha256": "b3".repeat(32), "model_bytes": 1_192_099_840},
            "pcr0": "01".repeat(48), "pcr1": "02".repeat(48), "pcr2": "03".repeat(48)
        });
        Self { policy, root: root.to_der().unwrap(), leaf: leaf.to_der().unwrap(), signer }
    }

    fn signed_offer(&self, document_time: u64) -> Vec<u8> {
        self.signed_offer_for(document_time, CHALLENGE, RESPONDER)
    }

    fn signed_offer_for(&self, document_time: u64, challenge: [u8; 32], responder: [u8; 32]) -> Vec<u8> {
        let policy: config::ClientPolicy = serde_json::from_value(self.policy.clone()).unwrap();
        let id = policy.policy().unwrap().deployment;
        let document = Document {
            module_id: "fixture", digest: "SHA384", timestamp: 1000 * document_time,
            pcrs: [&policy.pcr0, &policy.pcr1, &policy.pcr2].into_iter().enumerate()
                .map(|(i, s)| (i, ByteBuf::from(config::hex::<48>(s).unwrap().to_vec()))).collect(),
            certificate: ByteBuf::from(self.leaf.clone()), cabundle: vec![ByteBuf::from(self.root.clone())],
            user_data: ByteBuf::from(report_binding(&challenge, &responder, &id).to_vec()),
        };
        let payload = ByteBuf::from(serde_cbor::to_vec(&document).unwrap());
        let protected = ByteBuf::from(vec![0xa1, 1, 0x38, 0x22]);
        let signed = serde_cbor::to_vec(&("Signature1", &protected, ByteBuf::new(), &payload)).unwrap();
        let hash = openssl::hash::hash(MessageDigest::sha384(), &signed).unwrap();
        let sig = EcdsaSig::sign(&hash, &self.signer.ec_key().unwrap()).unwrap();
        let mut signature = sig.r().to_vec_padded(48).unwrap();
        signature.extend(sig.s().to_vec_padded(48).unwrap());
        let evidence = serde_cbor::to_vec(&(protected, BTreeMap::<i32, i32>::new(), payload, ByteBuf::from(signature))).unwrap();
        let mut encoded = vec![0; offer::HEADER + evidence.len()];
        assert!(offer::encode(&mut encoded, Offer {
            key: responder, deployment: [id.executable, id.model, id.tokenizer, id.configuration],
            max_request: config::CHANNEL.max_request_bytes, max_response: config::CHANNEL.max_response_bytes,
            evidence: &evidence,
        }));
        encoded
    }

    fn authority(&self, time: u64) -> AtTime { AtTime::fixture(time, self.root.clone()) }
}

#[test]
fn signed_offer_matches_challenge_policy_and_trusted_time() {
    let fixture = Fixture::new();
    let raw = fixture.signed_offer(NOW);
    let policy = serde_json::to_vec(&fixture.policy).unwrap();
    let report = approval::verify(&policy, CHALLENGE, fixture.authority(NOW), &raw).unwrap();
    let policy_bytes: config::ClientPolicy = serde_json::from_value(fixture.policy.clone()).unwrap();
    let approved = policy_bytes.policy().unwrap();
    let expected: Value = serde_json::from_str(include_str!("measured-offer-test-values.json")).unwrap();
    assert_eq!(expected, json!({
        "configuration_sha256": approval::hex(&approved.deployment.configuration),
        "deployment_sha256": approval::hex(&approved.deployment.digest()),
        "approved_report_data": approval::hex(&report_binding(&CHALLENGE, &RESPONDER, &approved.deployment)),
        "approved_measurement": approval::hex(&approved.measurement),
    }));
    assert_eq!(serde_json::to_value(report).unwrap(), json!({
        "version": 1, "challenge": "51".repeat(32), "verification_time": NOW,
        "offer_sha256": approval::hex(&Sha256::digest(&raw)), "policy_sha256": approval::hex(&Sha256::digest(&policy)),
        "responder_key": "42".repeat(32), "max_request_bytes": 16_392, "max_response_bytes": 61_440,
    }));
    assert!(approval::verify(&policy, CHALLENGE, AtTime::new(NOW), &raw).is_err());
    assert!(approval::verify(&policy, [8; 32], fixture.authority(NOW), &raw).is_err());
    for time in [NOW - 30, NOW + 300] {
        assert!(approval::verify(&policy, CHALLENGE, fixture.authority(time), &raw).is_ok());
    }
    for time in [NOW - 31, NOW + 301] {
        assert!(approval::verify(&policy, CHALLENGE, fixture.authority(time), &raw).is_err());
    }
    // This signed document is fresh at the replay instant but both certs have expired.
    let expired = fixture.signed_offer(NOW + 3601);
    assert!(approval::verify(&policy, CHALLENGE, fixture.authority(NOW + 3601), &expired).is_err());

    for changed in ["measurement", "model"] {
        let mut wrong = fixture.policy.clone();
        match changed {
            "measurement" => wrong["pcr1"] = json!("04".repeat(48)),
            _ => wrong["manifest"]["model_sha256"] = json!("a4".repeat(32)),
        }
        assert!(approval::verify(&serde_json::to_vec(&wrong).unwrap(), CHALLENGE, fixture.authority(NOW), &raw).is_err());
    }
    // Responder key, deployment, configuration, both byte limits, and the COSE signature.
    for pos in [4, 36, 132, 167, 171, raw.len() - 1] {
        let mut changed = raw.clone();
        changed[pos] ^= 1;
        assert!(approval::verify(&policy, CHALLENGE, fixture.authority(NOW), &changed).is_err());
    }
    let mut extra = raw.clone();
    extra.push(0);
    for malformed in [&extra[..], &raw[1..], &raw[..raw.len() - 1]] {
        assert!(approval::verify(&policy, CHALLENGE, fixture.authority(NOW), malformed).is_err());
    }
}

#[test]
fn unbounded_readers_are_capped() {
    assert!(approval::read_bounded(std::io::repeat(42), approval::OFFER_LIMIT).is_err());
    assert!(approval::read_bounded(std::io::repeat(42), approval::POLICY_LIMIT).is_err());
    let exact = [8; 5];
    assert_eq!(approval::read_bounded(&exact[..], 5).unwrap(), exact);
}

#[test]
fn command_accepts_only_the_embedded_root() {
    use std::{ffi::OsString, fs::OpenOptions, io::Write};
    let fixture = Fixture::new();
    let raw = fixture.signed_offer(NOW);
    let path = std::env::temp_dir().join(format!("zdr-public-offer-policy-{}.json", std::process::id()));
    let mut file = OpenOptions::new().create_new(true).write(true).open(&path).unwrap();
    file.write_all(&serde_json::to_vec(&fixture.policy).unwrap()).unwrap();
    drop(file);
    let arguments = |challenge: &str, time: &str| {
        [path.clone().into_os_string(), OsString::from(challenge), OsString::from(time)].into_iter()
    };
    let challenge = approval::hex(&CHALLENGE);
    let now = NOW.to_string();
    let rejected = approval::run(arguments(&challenge, &now), &raw[..]);
    let nonhex = approval::run(arguments(&"+1".repeat(32), &now), &raw[..]);
    let signed_time = approval::run(arguments(&challenge, "-1"), &raw[..]);
    let overlong = approval::run(arguments(&challenge, &now), std::io::repeat(0));
    std::fs::remove_file(path).unwrap();
    assert_eq!(rejected.unwrap_err(), "Nitro evidence or client policy rejected the offer");
    assert_eq!(nonhex.unwrap_err(), "invalid challenge");
    assert_eq!(signed_time.unwrap_err(), "invalid Unix time");
    assert_eq!(overlong.unwrap_err(), "input too long");
}
