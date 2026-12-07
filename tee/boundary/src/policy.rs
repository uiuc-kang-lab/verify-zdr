//! Verified allowlisting of claims returned by the cryptographic verifier.
//! Signature/PKI authentication is a separate primitive premise; these functions
//! implement the complete actual allowlist decision, not an authentication flag.
use vstd::prelude::*;
use crate::same_digest;

verus! {
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tcb { UpToDate, AwsManaged, OutOfDate, Revoked, Unknown }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejection {
    EmptyPolicyPlatform, EmptyPolicyMeasurement, EmptyEvidencePlatform,
    EmptyEvidenceMeasurement, Platform, Measurement, Debug, Boundary, Tcb,
    Deployment, Binding,
}

pub struct Policy<'a> {
    pub platform: &'a [u8],
    pub measurement: &'a [u8],
    pub deployment: &'a [[u8; 32]; 4],
}

pub struct Evidence<'a> {
    pub platform: &'a [u8],
    pub measurement: &'a [u8],
    pub debug: bool,
    pub application_enclave: bool,
    pub tcb: Tcb,
    pub binding: &'a [u8; 32],
}

pub fn same_bytes(left: &[u8], right: &[u8]) -> (equal: bool)
    ensures equal <==> left@ == right@,
{
    if left.len() != right.len() { return false; }
    let mut i = 0usize;
    while i < left.len()
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> left@[j] == right@[j],
        decreases left.len() - i,
    {
        if left[i] != right[i] { return false; }
        i += 1;
    }
    proof { assert(left@ =~= right@); }
    true
}

pub open spec fn approved(policy: Policy, offered: &[[u8; 32]; 4], evidence: Evidence,
    binding: &[u8; 32]) -> bool {
    &&& policy.platform@.len() > 0
    &&& policy.measurement@.len() > 0
    &&& evidence.platform@.len() > 0
    &&& evidence.measurement@.len() > 0
    &&& policy.platform@ == evidence.platform@
    &&& policy.measurement@ == evidence.measurement@
    &&& !evidence.debug
    &&& if policy.platform@ == b"aws-nitro-enclaves-v1"@ {
        evidence.tcb is AwsManaged
    } else { evidence.application_enclave && evidence.tcb is UpToDate }
    &&& (forall|i: int| 0 <= i < 4 ==> #[trigger] offered@[i] == policy.deployment@[i])
    &&& evidence.binding@ == binding@
}

/// A total, exact policy predicate with the same diagnostic precedence as v1.
pub fn check(policy: Policy, offered: &[[u8; 32]; 4], evidence: Evidence,
    binding: &[u8; 32]) -> (result: Result<(), Rejection>)
    ensures (result is Ok) <==> approved(policy, offered, evidence, binding),
{
    if policy.platform.len() == 0 { return Err(Rejection::EmptyPolicyPlatform); }
    if policy.measurement.len() == 0 { return Err(Rejection::EmptyPolicyMeasurement); }
    if evidence.platform.len() == 0 { return Err(Rejection::EmptyEvidencePlatform); }
    if evidence.measurement.len() == 0 { return Err(Rejection::EmptyEvidenceMeasurement); }
    if !same_bytes(policy.platform, evidence.platform) { return Err(Rejection::Platform); }
    if !same_bytes(policy.measurement, evidence.measurement) { return Err(Rejection::Measurement); }
    if evidence.debug { return Err(Rejection::Debug); }
    let nitro = same_bytes(policy.platform, b"aws-nitro-enclaves-v1");
    if !evidence.application_enclave && !nitro { return Err(Rejection::Boundary); }
    let accepted_tcb = if nitro { matches!(evidence.tcb, Tcb::AwsManaged) }
        else { matches!(evidence.tcb, Tcb::UpToDate) };
    if !accepted_tcb { return Err(Rejection::Tcb); }
    let mut i = 0usize;
    while i < 4
        invariant i <= 4,
            forall|j: int| 0 <= j < i ==> #[trigger] offered@[j] == policy.deployment@[j],
        decreases 4 - i,
    {
        if !same_digest(&offered[i], &policy.deployment[i]) { return Err(Rejection::Deployment); }
        i += 1;
    }
    if !same_digest(evidence.binding, binding) { return Err(Rejection::Binding); }
    Ok(())
}
}
