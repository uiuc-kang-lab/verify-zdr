use crate::{config, selected_verifier::NativeVerifier};
use confined_boundary::{
    attestation_acceptance, attestation_path, client, nitro_client::{Attested, Authority}, offer, policy,
};
use confined_tee::channel::noise_initiator;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{ffi::OsString, fs::File, io::Read, path::Path};
use zeroize::Zeroizing;

pub(super) const POLICY_LIMIT: usize = 16_384;
// The selected service's NSM response admits at most 12,262 document octets.
pub(super) const OFFER_LIMIT: usize = offer::HEADER + 12_262;

pub(super) fn read_bounded(reader: impl Read, limit: usize) -> Result<Vec<u8>, &'static str> {
    let mut data = Vec::new();
    reader.take(limit as u64 + 1).read_to_end(&mut data).map_err(|_| "read failed")?;
    if data.len() > limit { return Err("input too long"); }
    Ok(data)
}

pub(super) fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(2 * bytes.len());
    for &byte in bytes {
        out.push(char::from(DIGITS[(byte >> 4) as usize]));
        out.push(char::from(DIGITS[(byte & 15) as usize]));
    }
    out
}

#[derive(Serialize, Debug)]
pub(super) struct Receipt {
    pub version: u32,
    pub challenge: String,
    pub verification_time: u64,
    pub offer_sha256: String,
    pub policy_sha256: String,
    pub responder_key: String,
    pub max_request_bytes: u32,
    pub max_response_bytes: u32,
}

pub(super) struct AtTime {
    instant: u64,
    #[cfg(test)]
    fixture_root: Option<Vec<u8>>,
}

impl AtTime {
    pub(super) fn new(instant: u64) -> Self {
        Self { instant, #[cfg(test)] fixture_root: None }
    }

    #[cfg(test)]
    pub(super) fn fixture(instant: u64, root: Vec<u8>) -> Self {
        Self { instant, fixture_root: Some(root) }
    }
}

impl Authority for AtTime {
    fn now(&self) -> Option<u64> { Some(self.instant) }

    fn root(&self) -> &[u8] {
        #[cfg(test)]
        if let Some(root) = &self.fixture_root { return root; }
        NativeVerifier.root()
    }
}

impl attestation_path::Primitives for AtTime {
    fn hash384(&self, bytes: &[u8]) -> Option<[u8; 48]> { NativeVerifier.hash384(bytes) }

    fn verify_signature(&self, point: &[u8], digest: &[u8; 48], signature: &[u8]) -> bool {
        NativeVerifier.verify_signature(point, digest, signature)
    }
}

impl attestation_acceptance::Primitives for AtTime {
    fn hash256(&self, bytes: &[u8]) -> [u8; 32] { NativeVerifier.hash256(bytes) }
}

pub(super) fn verify(
    raw_policy: &[u8], challenge: [u8; 32], authority: AtTime, raw_offer: &[u8],
) -> Result<Receipt, &'static str> {
    if raw_policy.len() > POLICY_LIMIT || raw_offer.len() > OFFER_LIMIT { return Err("input too long"); }
    let client_policy: config::ClientPolicy = serde_json::from_slice(raw_policy).map_err(|_| "invalid policy")?;
    let trusted = client_policy.policy()?;
    let decoded = offer::decode(raw_offer).ok_or("invalid ZTO1 offer")?;
    if decoded.max_request != config::CHANNEL.max_request_bytes || decoded.max_response != config::CHANNEL.max_response_bytes {
        return Err("wrong service limits");
    }
    let deployment = [trusted.deployment.executable, trusted.deployment.model,
                      trusted.deployment.tokenizer, trusted.deployment.configuration];
    let expected = policy::Policy {
        platform: trusted.platform.as_bytes(), measurement: &trusted.measurement, deployment: &deployment,
    };
    let verification_time = authority.instant;
    let mut verifier = Attested {
        authority, noise: noise_initiator(Box::new(snow::resolvers::DefaultResolver)),
    };
    // This is the production approval routine. Its local first flight is dropped
    // without giving it to a transport or completing a handshake.
    let mut local_first = Zeroizing::new([0u8; 48]);
    client::approve(&mut verifier, expected, &challenge, raw_offer, &mut local_first)
        .ok_or("Nitro evidence or client policy rejected the offer")?;
    Ok(Receipt {
        version: 1, challenge: hex(&challenge), verification_time,
        offer_sha256: hex(&Sha256::digest(raw_offer)), policy_sha256: hex(&Sha256::digest(raw_policy)),
        responder_key: hex(&decoded.key), max_request_bytes: decoded.max_request, max_response_bytes: decoded.max_response,
    })
}

fn challenge_arg(raw: &OsString) -> Result<[u8; 32], &'static str> {
    let raw = raw.to_str().ok_or("invalid challenge")?;
    if !raw.bytes().all(|b| b.is_ascii_hexdigit()) { return Err("invalid challenge"); }
    config::hex(raw).map_err(|_| "invalid challenge")
}

pub(super) fn run(mut args: impl Iterator<Item = OsString>, input: impl Read) -> Result<Receipt, &'static str> {
    const USAGE: &str = "expected POLICY_JSON CHALLENGE_HEX UNIX_SECONDS and an unframed offer on stdin";
    let path = args.next().ok_or(USAGE)?;
    let challenge = challenge_arg(&args.next().ok_or(USAGE)?)?;
    let time = args.next().ok_or(USAGE)?;
    if args.next().is_some() { return Err(USAGE); }
    let time = time.to_str().ok_or("invalid Unix time")?;
    if time.is_empty() || !time.bytes().all(|b| b.is_ascii_digit()) { return Err("invalid Unix time"); }
    let instant = time.parse::<u64>().map_err(|_| "invalid Unix time")?;
    let policy = read_bounded(File::open(Path::new(&path)).map_err(|_| "policy open failed")?, POLICY_LIMIT)?;
    let offer = read_bounded(input, OFFER_LIMIT)?;
    verify(&policy, challenge, AtTime::new(instant), &offer)
}
