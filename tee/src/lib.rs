//! Portable confidential-service building blocks. No hardware TEE backend is supplied.
#![forbid(unsafe_code)]
pub mod artifacts;
pub mod channel;
pub mod noise;
pub mod memory;
pub mod policy;
pub mod wire;
