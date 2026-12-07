//! Offline qualification of a public offer at a trusted observer's Unix time.
#![forbid(unsafe_code)]

#[cfg(feature = "client")]
use confined_nitro::config;

// Compile the selected client's native crypto adapter unchanged. Its visibility
// remains crate-local in the production client. Neither pinned executable links
// the historical clock or the fixture authority below.
#[cfg(feature = "client")]
#[allow(dead_code)]
#[path = "../../src/verify.rs"]
mod selected_verifier;

#[cfg(feature = "client")]
mod approval;
#[cfg(all(test, feature = "client"))]
mod tests;

#[cfg(feature = "client")]
fn main() -> std::process::ExitCode {
    match approval::run(std::env::args_os().skip(1), std::io::stdin().lock()) {
        Ok(receipt) => {
            println!("{}", serde_json::to_string(&receipt).expect("scalar JSON receipt"));
            std::process::ExitCode::SUCCESS
        }
        Err(reason) => {
            eprintln!("verify-public-offer: {reason}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(not(feature = "client"))]
fn main() -> std::process::ExitCode {
    eprintln!("verify-public-offer requires the confined-nitro client feature");
    std::process::ExitCode::FAILURE
}
