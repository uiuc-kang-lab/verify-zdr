use confined_tee::{
    channel::ServiceConfig,
    policy::{DeploymentIdentity, Policy},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const PLATFORM: &str = "aws-nitro-enclaves-v1";
pub const PORT: u32 = 5000;
pub const MAX_INPUT: usize = 16 * 1024;
pub const MAX_OUTPUT: usize = 60 * 1024;
pub const MAX_NEW_TOKENS: usize = 256;
pub const CONTEXT: usize = 2048;
// The client-only build avoids the inference crate; service builds statically
// enforce that the public configuration is exactly the checked producer policy.
#[cfg(feature="service")]
const _:()={
    assert!(MAX_INPUT==confined_producer::MAX_INPUT);
    assert!(MAX_OUTPUT==confined_producer::MAX_OUTPUT);
    assert!(MAX_NEW_TOKENS==confined_producer::MAX_NEW_TOKENS);
    assert!(CONTEXT==confined_producer::CONTEXT);
};
pub const CHANNEL: ServiceConfig = ServiceConfig {
    max_request_bytes: (MAX_INPUT + 8) as u32,
    max_response_bytes: MAX_OUTPUT as u32,
};

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub version: u32,
    pub executable_sha256: String,
    pub model_sha256: String,
    pub tokenizer_sha256: String,
    pub model_bytes: usize,
}
impl Manifest {
    pub fn identity(&self) -> Result<DeploymentIdentity, &'static str> {
        if self.version != 1 || self.model_bytes != 1_192_099_840 {
            return Err("unsupported manifest");
        }
        Ok(DeploymentIdentity {
            executable: hex(&self.executable_sha256)?,
            model: hex(&self.model_sha256)?,
            tokenizer: hex(&self.tokenizer_sha256)?,
            configuration: CHANNEL.digest(),
        })
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClientPolicy {
    pub manifest: Manifest,
    pub pcr0: String,
    pub pcr1: String,
    pub pcr2: String,
}
impl ClientPolicy {
    pub fn policy(&self) -> Result<Policy, &'static str> {
        let pcrs = [
            hex::<48>(&self.pcr0)?,
            hex::<48>(&self.pcr1)?,
            hex::<48>(&self.pcr2)?,
        ];
        if pcrs.iter().any(|p| *p == [0; 48]) {
            return Err("debug/empty measurement");
        }
        Ok(Policy {
            platform: PLATFORM.into(),
            measurement: measurement(&pcrs),
            deployment: self.manifest.identity()?,
        })
    }
}
pub fn measurement(pcrs: &[[u8; 48]; 3]) -> Vec<u8> {
    Sha256::digest(confined_boundary::attestation_acceptance::measurement_preimage(pcrs)).to_vec()
}

pub fn hex<const N: usize>(s: &str) -> Result<[u8; N], &'static str> {
    if s.len() != N * 2 || !s.is_ascii() {
        return Err("invalid digest");
    }
    let mut out = [0; N];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| "invalid digest")?;
    }
    Ok(out)
}
