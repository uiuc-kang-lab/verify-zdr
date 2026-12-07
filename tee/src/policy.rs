//! Deployment allowlisting for evidence already authenticated by a TEE verifier.
//!
//! This module is not a hardware attestation verifier. A platform adapter must
//! verify evidence signatures, certificate chains, collateral validity and
//! revocation, and faithfully translate the authenticated claims into
//! [`VerifiedEvidence`]. Host-provided metadata must never be treated as verified
//! evidence. The encrypted-channel layer supplies a fresh, locally computed
//! report-data binding to the session endpoint and deployment identity.
//!
//! A matching deployment digest alone does not establish which artifacts were
//! loaded. The accepted measurement must identify a trusted loader that checks
//! the executable, model, tokenizer, and security configuration before it makes
//! the corresponding report-data claim or accepts sensitive requests. Platform
//! support requires a separately reviewed implementation of that chain.

use confined_boundary::policy as checked;
use sha2::{Digest as _, Sha256};
use std::fmt;

/// A SHA-256 digest, or a 32-byte report-data binding.
pub type Digest = [u8; 32];

/// Digests of the exact artifacts accepted by the client.
///
/// Configuration bytes need a versioned canonical format defined by the trusted
/// loader. All settings relevant to privacy, including debug, logging, and
/// lifecycle policy, must be enforced by measured code or authenticated platform
/// claims; simply hashing an unenforced configuration file is insufficient.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeploymentIdentity {
    pub executable: Digest,
    pub model: Digest,
    pub tokenizer: Digest,
    pub configuration: Digest,
}

impl DeploymentIdentity {
    /// Hash the canonical deployment identity.
    ///
    /// Version 1 is the ASCII domain `zdr-tee/deployment-identity/v1`, one NUL
    /// byte, then the executable, model, tokenizer, and configuration digests in
    /// that order. Each digest is exactly 32 bytes, so there are no variable-size
    /// fields or ambiguous boundaries. Changing this encoding requires a new
    /// domain/version and a corresponding client policy update.
    pub fn digest(&self) -> Digest {
        Sha256::digest(confined_boundary::preimage::deployment(&[
            self.executable,
            self.model,
            self.tokenizer,
            self.configuration,
        ]))
        .into()
    }
}

/// Status derived from current, authenticated vendor collateral.
///
/// The platform verifier must not collapse warnings or unrecognized states into
/// `UpToDate`. The explicit Nitro profile instead requires `AwsManaged`,
/// acknowledging its different vendor-managed attestation trust model.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TcbStatus {
    UpToDate,
    /// Nitro has no SGX-style TCB status field; AWS manages the attestation TCB.
    AwsManaged,
    OutOfDate,
    Revoked,
    Unknown,
}

/// Authenticated platform claims in the platform adapter's canonical encoding.
///
/// `application_enclave` means the profile excludes the host OS and host process
/// from its trusted boundary. It is not a claim that an arbitrary TEE has that
/// property. Platform adapters must define their trusted components explicitly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SecurityProfile {
    pub platform: String,
    pub measurement: Vec<u8>,
    pub debug: bool,
    pub application_enclave: bool,
    pub tcb_status: TcbStatus,
}

/// Output of a trusted platform evidence verifier, not a serialized wire format.
///
/// These fields are public so external platform adapters can construct results.
/// That API does not enforce provenance: the caller must obtain this value only
/// through its configured cryptographic evidence verifier. Constructing it from
/// a peer's unauthenticated claims bypasses the privacy boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedEvidence {
    pub profile: SecurityProfile,
    pub report_data: Digest,
}

/// A single exact platform, enclave measurement, and deployment allowlist entry.
///
/// Policy comes from trusted client configuration, never from the peer being
/// authenticated. Multiple acceptable deployments require explicit entries;
/// there are no wildcard measurements or fallback TCB states.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Policy {
    pub platform: String,
    pub measurement: Vec<u8>,
    pub deployment: DeploymentIdentity,
}

impl Policy {
    /// Check authenticated evidence against this client's exact policy.
    ///
    /// `expected_report_data` must be computed locally by the channel protocol
    /// from its fresh challenge, expected deployment, and session endpoint key.
    /// It must not be copied from the received evidence. The measured service
    /// must verify loaded artifacts before attesting their identity.
    pub fn verify(
        &self,
        evidence: &VerifiedEvidence,
        deployment: &DeploymentIdentity,
        expected_report_data: &Digest,
    ) -> Result<(), PolicyError> {
        let expected = [
            self.deployment.executable,
            self.deployment.model,
            self.deployment.tokenizer,
            self.deployment.configuration,
        ];
        let offered = [
            deployment.executable,
            deployment.model,
            deployment.tokenizer,
            deployment.configuration,
        ];
        let tcb = match evidence.profile.tcb_status {
            TcbStatus::UpToDate => checked::Tcb::UpToDate,
            TcbStatus::AwsManaged => checked::Tcb::AwsManaged,
            TcbStatus::OutOfDate => checked::Tcb::OutOfDate,
            TcbStatus::Revoked => checked::Tcb::Revoked,
            TcbStatus::Unknown => checked::Tcb::Unknown,
        };
        checked::check(
            checked::Policy {
                platform: self.platform.as_bytes(),
                measurement: &self.measurement,
                deployment: &expected,
            },
            &offered,
            checked::Evidence {
                platform: evidence.profile.platform.as_bytes(),
                measurement: &evidence.profile.measurement,
                debug: evidence.profile.debug,
                application_enclave: evidence.profile.application_enclave,
                tcb,
                binding: &evidence.report_data,
            },
            expected_report_data,
        )
        .map_err(|error| match error {
            checked::Rejection::EmptyPolicyPlatform => PolicyError::EmptyPolicyPlatform,
            checked::Rejection::EmptyPolicyMeasurement => PolicyError::EmptyPolicyMeasurement,
            checked::Rejection::EmptyEvidencePlatform => PolicyError::EmptyEvidencePlatform,
            checked::Rejection::EmptyEvidenceMeasurement => PolicyError::EmptyEvidenceMeasurement,
            checked::Rejection::Platform => PolicyError::PlatformMismatch,
            checked::Rejection::Measurement => PolicyError::MeasurementMismatch,
            checked::Rejection::Debug => PolicyError::DebugEnabled,
            checked::Rejection::Boundary => PolicyError::NotApplicationEnclave,
            checked::Rejection::Tcb => {
                PolicyError::UnacceptableTcbStatus(evidence.profile.tcb_status)
            }
            checked::Rejection::Deployment => PolicyError::DeploymentMismatch,
            checked::Rejection::Binding => PolicyError::ReportDataMismatch,
        })
    }
}

/// A failed allowlist or privacy-profile check.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PolicyError {
    EmptyPolicyPlatform,
    EmptyPolicyMeasurement,
    EmptyEvidencePlatform,
    EmptyEvidenceMeasurement,
    PlatformMismatch,
    MeasurementMismatch,
    DebugEnabled,
    NotApplicationEnclave,
    UnacceptableTcbStatus(TcbStatus),
    DeploymentMismatch,
    ReportDataMismatch,
}

impl fmt::Display for PolicyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let message = match self {
            Self::EmptyPolicyPlatform => "policy platform identity is empty",
            Self::EmptyPolicyMeasurement => "policy enclave measurement is empty",
            Self::EmptyEvidencePlatform => "evidence platform identity is empty",
            Self::EmptyEvidenceMeasurement => "evidence enclave measurement is empty",
            Self::PlatformMismatch => "platform is not allowed by client policy",
            Self::MeasurementMismatch => "enclave measurement is not allowed by client policy",
            Self::DebugEnabled => "debug enclaves are not allowed",
            Self::NotApplicationEnclave => "application-enclave protection is required",
            Self::UnacceptableTcbStatus(_) => "platform TCB status is not up to date",
            Self::DeploymentMismatch => "deployment identity is not allowed by client policy",
            Self::ReportDataMismatch => "attestation does not bind the expected session",
        };
        f.write_str(message)
    }
}

impl std::error::Error for PolicyError {}

#[cfg(test)]
mod tests {
    use super::*;

    fn deployment() -> DeploymentIdentity {
        DeploymentIdentity {
            executable: [1; 32],
            model: [2; 32],
            tokenizer: [3; 32],
            configuration: [4; 32],
        }
    }

    fn fixture() -> (Policy, VerifiedEvidence, DeploymentIdentity, Digest) {
        let deployment = deployment();
        let policy = Policy {
            platform: "test-application-enclave-v1".into(),
            measurement: vec![9; 32],
            deployment: deployment.clone(),
        };
        let report_data = [5; 32];
        let evidence = VerifiedEvidence {
            profile: SecurityProfile {
                platform: policy.platform.clone(),
                measurement: policy.measurement.clone(),
                debug: false,
                application_enclave: true,
                tcb_status: TcbStatus::UpToDate,
            },
            report_data,
        };
        (policy, evidence, deployment, report_data)
    }

    #[test]
    fn canonical_deployment_digest_matches_fixed_vector() {
        assert_eq!(
            deployment().digest(),
            [
                0x16, 0xcc, 0x0f, 0x86, 0x38, 0x3c, 0x3d, 0xc0, 0xa1, 0x6c, 0xee, 0x53, 0x48, 0x99,
                0x61, 0xca, 0xef, 0x86, 0x9b, 0xf4, 0xfc, 0x25, 0x9c, 0xe5, 0x9b, 0x30, 0x10, 0x41,
                0x46, 0x27, 0x02, 0xb4,
            ]
        );
    }

    #[test]
    fn every_deployment_field_is_bound_and_checked() {
        let mutations: [fn(&mut DeploymentIdentity); 4] = [
            |d| d.executable[0] ^= 1,
            |d| d.model[0] ^= 1,
            |d| d.tokenizer[0] ^= 1,
            |d| d.configuration[0] ^= 1,
        ];
        for mutate in mutations {
            let (policy, evidence, mut candidate, report_data) = fixture();
            mutate(&mut candidate);
            assert_ne!(candidate.digest(), policy.deployment.digest());
            assert_eq!(
                policy.verify(&evidence, &candidate, &report_data),
                Err(PolicyError::DeploymentMismatch)
            );
        }
    }

    #[test]
    fn deployment_digest_preserves_field_order() {
        let original = deployment();
        let mut swapped = original.clone();
        std::mem::swap(&mut swapped.executable, &mut swapped.model);
        assert_ne!(original.digest(), swapped.digest());
    }

    #[test]
    fn accepts_exact_approved_profile_and_binding() {
        let (policy, evidence, deployment, report_data) = fixture();
        assert_eq!(policy.verify(&evidence, &deployment, &report_data), Ok(()));
    }

    #[test]
    fn rejects_platform_substitution() {
        let (policy, mut evidence, deployment, report_data) = fixture();
        evidence.profile.platform.push_str("-other");
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::PlatformMismatch)
        );
    }

    #[test]
    fn rejects_measurement_mutation_or_truncation() {
        let (policy, evidence, deployment, report_data) = fixture();
        for measurement in [vec![8; 32], vec![9; 31], vec![9; 33]] {
            let mut changed = evidence.clone();
            changed.profile.measurement = measurement;
            assert_eq!(
                policy.verify(&changed, &deployment, &report_data),
                Err(PolicyError::MeasurementMismatch)
            );
        }
    }

    #[test]
    fn rejects_debug_enclave() {
        let (policy, mut evidence, deployment, report_data) = fixture();
        evidence.profile.debug = true;
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::DebugEnabled)
        );
    }

    #[test]
    fn rejects_larger_trusted_boundary() {
        let (policy, mut evidence, deployment, report_data) = fixture();
        evidence.profile.application_enclave = false;
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::NotApplicationEnclave)
        );
    }

    #[test]
    fn rejects_every_non_current_tcb_status() {
        for status in [TcbStatus::OutOfDate, TcbStatus::Revoked, TcbStatus::Unknown] {
            let (policy, mut evidence, deployment, report_data) = fixture();
            evidence.profile.tcb_status = status;
            assert_eq!(
                policy.verify(&evidence, &deployment, &report_data),
                Err(PolicyError::UnacceptableTcbStatus(status))
            );
        }
    }

    #[test]
    fn rejects_substituted_session_binding() {
        let (policy, mut evidence, deployment, report_data) = fixture();
        evidence.report_data[31] ^= 1;
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::ReportDataMismatch)
        );
    }

    #[test]
    fn rejects_empty_policy_identities_even_when_evidence_matches() {
        let (mut policy, mut evidence, deployment, report_data) = fixture();
        policy.platform.clear();
        evidence.profile.platform.clear();
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::EmptyPolicyPlatform)
        );

        let (mut policy, mut evidence, deployment, report_data) = fixture();
        policy.measurement.clear();
        evidence.profile.measurement.clear();
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::EmptyPolicyMeasurement)
        );
    }

    #[test]
    fn rejects_empty_evidence_identities() {
        let (policy, mut evidence, deployment, report_data) = fixture();
        evidence.profile.platform.clear();
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::EmptyEvidencePlatform)
        );

        let (policy, mut evidence, deployment, report_data) = fixture();
        evidence.profile.measurement.clear();
        assert_eq!(
            policy.verify(&evidence, &deployment, &report_data),
            Err(PolicyError::EmptyEvidenceMeasurement)
        );
    }
}
