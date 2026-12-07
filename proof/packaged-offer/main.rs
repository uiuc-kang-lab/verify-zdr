//! Host verifier for the exact client-policy encoding emitted by package.py.
#![forbid(unsafe_code)]

include!(concat!(env!("CARGO_MANIFEST_DIR"), "/original_modules.rs"));

mod entry {
    use super::{config, selected_verifier::NativeVerifier};
    use confined_boundary::{offer, offer_qualification::AtTime, packaged_offer};
    use confined_tee::channel::noise_initiator;
    use serde::Serialize;
    use std::{ffi::OsString, fs::File, io::Read, path::Path};
    use zeroize::Zeroizing;

    // The existing host helper's bounded stdin/file handling, argument parser,
    // hexadecimal encoder and JSON receipt struct, copied by the build script.
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/cli_io.rs"));

    fn verify(
        raw_policy: &[u8], challenge: [u8; 32], instant: u64, raw_offer: &[u8],
    ) -> Result<Receipt, &'static str> {
        let authority = AtTime { primitives: NativeVerifier, instant };
        let initiator = noise_initiator(Box::new(snow::resolvers::DefaultResolver));
        let mut local_first = Zeroizing::new([0u8; 48]);
        let checked = packaged_offer::verify_raw(
            authority, initiator, raw_policy, challenge, raw_offer, &mut local_first,
        ).ok_or("Nitro evidence or packaged client policy rejected the offer")?;
        let r = checked.receipt;
        Ok(Receipt {
            version: r.version,
            challenge: hex(&r.challenge),
            verification_time: r.verification_time,
            offer_sha256: hex(&r.offer_sha256),
            policy_sha256: hex(&r.policy_sha256),
            responder_key: hex(&r.responder_key),
            max_request_bytes: r.max_request_bytes,
            max_response_bytes: r.max_response_bytes,
        })
    }
}

fn main() -> std::process::ExitCode {
    match entry::run(std::env::args_os().skip(1), std::io::stdin().lock()) {
        Ok(receipt) => {
            println!("{}", serde_json::to_string(&receipt).expect("scalar JSON receipt"));
            std::process::ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("verify-packaged-offer: {reason}");
            std::process::ExitCode::FAILURE
        }
    }
}
