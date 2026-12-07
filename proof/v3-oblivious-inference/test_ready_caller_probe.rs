//! Test only the public marker on an inherited socket using the release module.
#[path = "private-ingress-client/caller_input_ready.rs"]
mod caller_input_ready;

fn main() {
    std::process::exit(if caller_input_ready::confirm().is_ok() { 0 } else { 1 });
}
