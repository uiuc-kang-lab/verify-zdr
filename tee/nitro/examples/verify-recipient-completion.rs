//! Verify an archived recipient completion quote at the capture's trusted UTC time.
#![forbid(unsafe_code)]

#[cfg(feature = "client")]
use confined_nitro::config;
#[cfg(feature = "client")]
#[allow(dead_code)]
#[path = "../src/verify.rs"]
mod selected_verifier;

#[cfg(feature = "client")]
fn check() -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    use confined_boundary::{attestation_acceptance, attestation_document, attestation_parser};
    use serde_cbor::Value;
    use sha2::{Digest, Sha256};
    use std::io::Read;

    let args: Vec<_> = std::env::args().skip(1).collect();
    if !matches!(args.len(), 6 | 8) {
        return Err("expected PCR0 PCR1 PCR2 challenge selector verification-time [service-challenge service-offer-file] and a quote on stdin".into());
    }
    let pcrs = [config::hex(&args[0])?, config::hex(&args[1])?, config::hex(&args[2])?];
    if pcrs.iter().any(|p: &[u8; 48]| p.iter().all(|&b| b == 0)) {
        return Err("debug measurements".into());
    }
    let challenge = config::hex::<32>(&args[3])?;
    let selector = match args[4].as_str() { "0" => 0, "1" => 1, _ => return Err("unknown public fixture".into()) };
    let now = args[5].parse::<u64>()?;
    let mut quote = Vec::new();
    std::io::stdin().lock().take(attestation_parser::MAX_DOCUMENT as u64 + 1).read_to_end(&mut quote)?;
    let accepted = attestation_acceptance::verify(&selected_verifier::NativeVerifier,
        include_bytes!("../aws-root.der"), &quote, now).map_err(|_| "unverified Nitro quote")?;
    let mut transaction = Sha256::new();
    transaction.update(b"fv-zdr/recipient-slots/public-fixture/v1\0");
    transaction.update([selector]);
    let mut completion = Sha256::new();
    let mut service_digest = None;
    if args.len() == 8 {
        let service_challenge = config::hex::<32>(&args[6])?;
        let mut offer = Vec::new();
        const MAX_OFFER: usize = 12_438;
        std::fs::File::open(&args[7])?.take(MAX_OFFER as u64 + 1).read_to_end(&mut offer)?;
        if !(177..=MAX_OFFER).contains(&offer.len()) { return Err("invalid signed service offer width".into()); }
        let mut digest = Sha256::new();
        digest.update(b"fv-zdr/recipient-slots/service-offer/v1\0");
        digest.update(service_challenge);
        digest.update((offer.len() as u32).to_be_bytes());
        digest.update(offer);
        service_digest = Some(digest.finalize());
        completion.update(b"fv-zdr/recipient-slots/accepted/v2\0");
    } else {
        completion.update(b"fv-zdr/recipient-slots/accepted/v1\0");
    }
    completion.update(challenge);
    completion.update(transaction.finalize());
    if let Some(digest) = service_digest { completion.update(digest); }
    let binding: [u8;32] = completion.finalize().into();
    let envelope = attestation_parser::decode(&quote).ok_or("invalid signed envelope")?;
    let parsed = attestation_document::parse(envelope.payload).ok_or("invalid signed claims")?;
    if parsed.pcrs != pcrs || parsed.report_data != binding || accepted.evidence().binding != &binding {
        return Err("completion differs from recipient measurements, fixture or challenge".into());
    }
    // The retained payload is precisely the byte sequence authenticated above.
    let Value::Map(map) = serde_cbor::from_slice(envelope.payload)? else {return Err("invalid document map".into())};
    let Some(Value::Text(module)) = map.get(&Value::Text("module_id".into())) else {return Err("missing signed module".into())};
    if !matches!(map.get(&Value::Text("nonce".into())), None | Some(Value::Null)) ||
       !matches!(map.get(&Value::Text("public_key".into())), None | Some(Value::Null)) {
        return Err("unexpected completion report fields".into());
    }
    Ok(serde_json::json!({"signed_module_id":module, "signed_timestamp_ms":parsed.timestamp,
        "selector":selector,"challenge":args[3],"verification_time":now}))
}

fn main() -> std::process::ExitCode {
    #[cfg(feature = "client")]
    match check() {
        Ok(record) => { println!("{record}"); return std::process::ExitCode::SUCCESS; }
        Err(reason) => eprintln!("recipient completion verification failed: {reason}"),
    }
    std::process::ExitCode::FAILURE
}
