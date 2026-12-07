#![forbid(unsafe_code)]
pub mod config;
#[cfg(feature = "service")]
pub mod inference;
#[cfg(target_os = "linux")]
pub mod nsm;
pub mod protocol;
pub mod recipient;
#[cfg(feature = "client")]
pub mod verify;
