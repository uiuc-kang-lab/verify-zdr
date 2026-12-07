//! The caller authenticates the origin before sending a single fixed-size record.
use confined_nitro::{config, protocol};
use confined_tee::{
    channel::{EvidenceProvider, ServiceError},
    policy::{DeploymentIdentity, Policy},
};
use sha2::{Digest, Sha256};
use snow::resolvers::BoxedCryptoResolver;
use std::io::{self, Read, Write};

pub const PORT: u32 = 5123;
pub const WIDTH: usize = 65;

pub fn identity(executable: [u8; 32]) -> DeploymentIdentity {
    DeploymentIdentity {
        executable,
        model: Sha256::digest(b"fv-zdr/private-ingress/service-bound-origin/v1").into(),
        tokenizer: Sha256::digest(b"fv-zdr/private-ingress/client-record-65/v1").into(),
        configuration: config::CHANNEL.digest(),
    }
}

pub fn policy(executable: [u8; 32], pcrs: [[u8; 48]; 3]) -> io::Result<Policy> {
    if pcrs.contains(&[0; 48]) {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    Ok(Policy {
        platform: config::PLATFORM.into(),
        measurement: config::measurement(&pcrs),
        deployment: identity(executable),
    })
}

pub fn serve(
    stream: &mut (impl Read + Write),
    executable: [u8; 32],
    issuer: &mut impl EvidenceProvider,
    resolver: BoxedCryptoResolver,
    acquire_and_deliver: impl FnOnce(&[u8; WIDTH]) -> io::Result<()>,
) -> io::Result<()> {
    protocol::serve(stream, identity(executable), issuer, resolver, |body, response| {
        let record = body.try_into().map_err(|_| ServiceError::Rejected)?;
        response[0] = u8::from(acquire_and_deliver(record).is_ok());
        Ok(1)
    })
}
