//! Offline approval of the captured ingress offer under independent measurements.
#![forbid(unsafe_code)]
use confined_nitro::config;
use confined_boundary::{client, nitro_client::Attested, offer, policy};
use confined_tee::channel::noise_initiator;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::io;
use zeroize::Zeroizing;

#[allow(dead_code)]
#[path = "../verify-public-offer/approval.rs"] mod approval;
#[allow(dead_code)]
#[path = "../../src/verify.rs"] mod selected_verifier;
#[allow(dead_code)]
#[path = "../../src/bin/recipient_origin/private_ingress.rs"] mod private_ingress;

fn run() -> Result<(), &'static str> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [exe,p0,p1,p2,challenge,time] = args.as_slice() else {
        return Err("expected executable, PCR0, PCR1, PCR2, challenge and observation time");
    };
    let policy = private_ingress::policy(config::hex(exe)?, [config::hex(p0)?, config::hex(p1)?, config::hex(p2)?])
        .map_err(|_| "invalid ingress policy")?;
    let deployment = [policy.deployment.executable, policy.deployment.model,
                      policy.deployment.tokenizer, policy.deployment.configuration];
    let expected = policy::Policy { platform: policy.platform.as_bytes(), measurement: &policy.measurement, deployment: &deployment };
    let raw = approval::read_bounded(io::stdin().lock(), approval::OFFER_LIMIT)?;
    let offered = offer::decode(&raw).ok_or("invalid offer")?;
    if offered.max_request != config::CHANNEL.max_request_bytes || offered.max_response != config::CHANNEL.max_response_bytes {
        return Err("unexpected offered limits");
    }
    let mut verifier = Attested { authority: approval::AtTime::new(time.parse().map_err(|_| "invalid time")?),
        noise: noise_initiator(Box::new(snow::resolvers::DefaultResolver)) };
    let mut first = Zeroizing::new([0;48]);
    client::approve(&mut verifier, expected, &config::hex(challenge)?, &raw, &mut first).ok_or("ingress policy rejected")?;
    println!("{}", json!({"offer_sha256":approval::hex(&Sha256::digest(raw.as_slice())),
                          "responder_key":approval::hex(&offered.key),"challenge":challenge}));
    Ok(())
}
fn main() -> Result<(), &'static str> { run() }
