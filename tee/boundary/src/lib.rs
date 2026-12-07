#![no_std]
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]

//! Executable checked attestation/session/application protocol composition.
//!
//! The runtime uses these same functions for policy, canonical encoding,
//! handshake sequencing, authenticated-record processing, producer invocation,
//! and exact release selection. Cryptography remains an explicit narrow
//! primitive premise; producer semantics require its concrete verified Handler.
//! See ../PROOF.md for the composition theorem and trusted implementation list.

use vstd::prelude::*;
extern crate alloc;
pub mod records;
pub mod policy;
pub mod offer;
pub mod composition;
pub mod preimage;
pub mod client;
pub mod handshake;
pub mod server;
pub mod agreement;
pub mod lifecycle;
pub mod freshness;
pub mod confidentiality;
pub mod effects;
#[cfg(verus_keep_ghost)]
pub mod transcript;
#[cfg(verus_keep_ghost)]
pub mod packet_game;
#[cfg(verus_keep_ghost)]
pub mod receipt_gate;
#[cfg(verus_keep_ghost)]
pub mod receipt_demand;
#[cfg(verus_keep_ghost)]
pub mod receipt_attempts;
#[cfg(verus_keep_ghost)]
pub mod receipt_schedule;
#[cfg(verus_keep_ghost)]
pub mod receipt_experiment;
#[cfg(verus_keep_ghost)]
pub mod receipt_public_law;
#[cfg(verus_keep_ghost)]
pub mod receipt_channel_hybrid;
#[cfg(verus_keep_ghost)]
pub mod receipt_channel_trace;
#[cfg(verus_keep_ghost)]
pub mod signed_fields;
#[cfg(verus_keep_ghost)]
pub mod signed_origin;
#[cfg(verus_keep_ghost)]
pub mod binding_monitor;
#[cfg(verus_keep_ghost)]
pub mod binding_experiment;
#[cfg(verus_keep_ghost)]
pub mod binding_game;
#[cfg(verus_keep_ghost)]
pub mod finite_oracle;
#[cfg(verus_keep_ghost)]
pub mod online_oracle;
#[cfg(verus_keep_ghost)]
pub mod online_extract;
#[cfg(verus_keep_ghost)]
pub mod online_entropy;
#[cfg(verus_keep_ghost)]
pub mod online_policy;
#[cfg(verus_keep_ghost)]
pub mod online_distribution;
#[cfg(verus_keep_ghost)]
pub mod online_loss;
#[cfg(verus_keep_ghost)]
pub mod challenge_sampling;
pub mod attestation_parser;
pub mod attestation_document;
pub mod stream;
pub mod artifact_loader;
pub mod entropy;
pub mod noise_nk;
pub mod noise_encoding;
pub mod attestation_der;
pub mod attestation_path;
pub mod attestation_acceptance;
pub mod nitro_client;
pub mod crypto_bridge;

verus! {

/// A local Gate input, NOT cryptographic evidence. Production `serve` constructs
/// this only after its actual decrypt and record-validation calls succeed.
#[derive(Debug, PartialEq, Eq)]
pub enum RequestDisposition { Reject, DecryptedAndWellFormed }

#[derive(Debug, PartialEq, Eq)]
pub enum Completion { Complete(usize), Rejected, Cancelled, Failed }

/// A non-cloneable permission for exactly one selected response. Fields are private.
pub struct Release { status: u8, body_len: usize }

impl Release {
    pub closed spec fn code(&self) -> u8 { self.status }
    pub closed spec fn length(&self) -> usize { self.body_len }
    pub closed spec fn valid(&self) -> bool {
        self.status <= 3 && (self.status != 0 ==> self.body_len == 0)
    }

    pub fn into_parts(self) -> (parts: (u8, usize))
        ensures parts.0 == self.code(), parts.1 == self.length(),
    { (self.status, self.body_len) }

    /// Consume the permission and select the exact initialized prefix. This
    /// borrows the actual bytes; it does not attest which producer wrote them.
    pub fn select<'a>(self, initialized: &'a [u8]) -> (selected: Option<(u8, &'a [u8])>)
        requires self.valid(),
        ensures (selected is Some) <==> self.length() <= initialized@.len(),
            match selected {
                Some((code, body)) => code == self.code()
                    && body@ == initialized@.subrange(0, self.length() as int)
                    && body@.len() == self.length()
                    && (code != 0 ==> body@.len() == 0),
                None => true,
            },
    {
        if self.body_len > initialized.len() { return None; }
        Some((self.status, &initialized[..self.body_len]))
    }
}

/// One gate per service lifetime. There is deliberately no reset or Clone.
/// Phase 0: fresh, 1: admitted, 2: handler entered, 3: terminal.
pub struct Gate {
    phase: u8,
    admitted: u8,
    entered: u8,
    released: u8,
}

impl Gate {
    pub closed spec fn valid(&self) -> bool {
        &&& self.phase <= 3
        &&& self.released <= self.entered <= self.admitted <= 1
        &&& (self.phase == 0 ==> self.admitted == 0 && self.entered == 0 && self.released == 0)
        &&& (self.phase == 1 ==> self.admitted == 1 && self.entered == 0 && self.released == 0)
        &&& (self.phase == 2 ==> self.admitted == 1 && self.entered == 1 && self.released == 0)
        &&& (self.released == 1 ==> self.phase == 3)
    }
    pub closed spec fn fresh(&self) -> bool { self.phase == 0 }
    pub closed spec fn awaiting_handler(&self) -> bool { self.phase == 1 }
    pub closed spec fn running(&self) -> bool { self.phase == 2 }
    pub closed spec fn terminal(&self) -> bool { self.phase == 3 }
    pub closed spec fn admissions(&self) -> int { self.admitted as int }
    pub closed spec fn entries(&self) -> int { self.entered as int }
    pub closed spec fn releases(&self) -> int { self.released as int }

    /// The inductive invariant exposed as a compositional bound on any history
    /// of calls to this gate. A newly constructed gate is a distinct lifetime.
    pub proof fn at_most_once(&self)
        requires self.valid(),
        ensures 0 <= self.releases() <= self.entries() <= self.admissions() <= 1,
    {}

    pub fn new() -> (gate: Self)
        ensures gate.valid(), gate.fresh(), gate.admissions() == 0,
            gate.entries() == 0, gate.releases() == 0,
    { Self { phase: 0, admitted: 0, entered: 0, released: 0 } }

    pub fn is_fresh(&self) -> (fresh: bool)
        ensures fresh == self.fresh(),
    { self.phase == 0 }

    /// Must only receive DecryptedAndWellFormed after actual AEAD/framing checks.
    /// Rejection or any repeated admission permanently closes this gate.
    pub fn admit(&mut self, disposition: RequestDisposition) -> (allowed: bool)
        requires old(self).valid(),
        ensures final(self).valid(),
            allowed <==> (old(self).fresh() && disposition is DecryptedAndWellFormed),
            final(self).admissions() == old(self).admissions() + if allowed { 1int } else { 0int },
            final(self).entries() == old(self).entries(),
            final(self).releases() == old(self).releases(),
            allowed ==> final(self).awaiting_handler(),
            !allowed ==> final(self).terminal(),
            old(self).terminal() ==> final(self).terminal() && !allowed,
    {
        if self.phase != 0 {
            self.phase = 3;
            return false;
        }
        match disposition {
            RequestDisposition::Reject => { self.phase = 3; false },
            RequestDisposition::DecryptedAndWellFormed => {
                self.admitted = 1;
                self.phase = 1;
                true
            },
        }
    }

    /// Call the handler only if this returns true. Repeated attempts are terminal.
    pub fn enter_handler(&mut self) -> (allowed: bool)
        requires old(self).valid(),
        ensures final(self).valid(),
            allowed <==> old(self).awaiting_handler(),
            final(self).admissions() == old(self).admissions(),
            final(self).entries() == old(self).entries() + if allowed { 1int } else { 0int },
            final(self).releases() == old(self).releases(),
            allowed ==> final(self).running(),
            !allowed ==> final(self).terminal(),
            old(self).terminal() ==> final(self).terminal() && !allowed,
    {
        if self.phase != 1 {
            self.phase = 3;
            return false;
        }
        self.entered = 1;
        self.phase = 2;
        true
    }

    /// Select the only permitted response. Success can expose only the declared
    /// initialized prefix within capacity. All errors have an empty body.
    /// The adapter must accurately report the initialized length and capacity.
    pub fn finish(&mut self, completion: Completion, initialized_len: usize, capacity: usize)
        -> (release: Option<Release>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).terminal(),
            (release is Some) <==> old(self).running(),
            final(self).admissions() == old(self).admissions(),
            final(self).entries() == old(self).entries(),
            final(self).releases() == old(self).releases() + if release is Some { 1int } else { 0int },
            old(self).terminal() ==> release is None,
            match release {
                Some(r) => r.valid() && r.length() <= initialized_len && r.length() <= capacity
                    && match completion {
                        Completion::Complete(n) => {
                            if initialized_len <= capacity && n <= initialized_len {
                                r.code() == 0 && r.length() == n
                            } else { r.code() == 3 && r.length() == 0 }
                        },
                        Completion::Rejected => r.code() == 1 && r.length() == 0,
                        Completion::Cancelled => r.code() == 2 && r.length() == 0,
                        Completion::Failed => r.code() == 3 && r.length() == 0,
                    },
                None => true,
            },
    {
        if self.phase != 2 {
            self.phase = 3;
            return None;
        }
        self.phase = 3;
        self.released = 1;
        let (status, body_len) = match completion {
            Completion::Complete(n) => {
                if initialized_len <= capacity && n <= initialized_len { (0u8, n) }
                else { (3u8, 0usize) }
            },
            Completion::Rejected => (1u8, 0usize),
            Completion::Cancelled => (2u8, 0usize),
            Completion::Failed => (3u8, 0usize),
        };
        Some(Release { status, body_len })
    }

    /// Absorbing failure: no later operation can authorize entry or release.
    pub fn fail(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).terminal(),
            final(self).admissions() == old(self).admissions(),
            final(self).entries() == old(self).entries(),
            final(self).releases() == old(self).releases(),
    { self.phase = 3; }
}

/// Exact fixed-width suffix of the attestation hash input. The existing fixed
/// domain and Noise protocol prefix are supplied separately by the adapter.
pub fn binding_payload(nonce: &[u8; 32], key: &[u8; 32], deployment: &[u8; 32])
    -> (payload: [u8; 96])
    ensures forall|i: int| 0 <= i < 32 ==> #[trigger] payload@[i] == nonce@[i],
        forall|i: int| 0 <= i < 32 ==> #[trigger] payload@[32 + i] == key@[i],
        forall|i: int| 0 <= i < 32 ==> #[trigger] payload@[64 + i] == deployment@[i],
{
    let mut payload = [0u8; 96];
    let mut i = 0usize;
    while i < 32
        invariant i <= 32,
            forall|j: int| 0 <= j < i ==> #[trigger] payload@[j] == nonce@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] payload@[32 + j] == key@[j],
            forall|j: int| 0 <= j < i ==> #[trigger] payload@[64 + j] == deployment@[j],
        decreases 32 - i,
    {
        payload[i] = nonce[i];
        payload[32 + i] = key[i];
        payload[64 + i] = deployment[i];
        i += 1;
    }
    payload
}

/// Equality of public attestation digests; early return is intentional. This is
/// not a constant-time secret comparison and does not prove hash collision resistance.
pub fn same_digest(left: &[u8; 32], right: &[u8; 32]) -> (equal: bool)
    ensures equal <==> left@ == right@,
{
    let mut i = 0usize;
    while i < 32
        invariant i <= 32,
            forall|j: int| 0 <= j < i ==> left@[j] == right@[j],
        decreases 32 - i,
    {
        if left[i] != right[i] { return false; }
        i += 1;
    }
    proof { assert(left@ =~= right@); }
    true
}

/// Changing bytes outside the selected current-request prefix cannot change
/// the bytes selected by Release::select. This is only release noninterference:
/// proving that the producer's prefix is independent of prior requests is a
/// separate inference obligation, not an assumption discharged by this lemma.
pub proof fn equal_current_prefixes_release_equally(left: Seq<u8>, right: Seq<u8>, length: usize)
    requires length <= left.len(), length <= right.len(),
        forall|i: int| 0 <= i < length ==> #[trigger] left[i] == right[i],
    ensures left.subrange(0, length as int) == right.subrange(0, length as int),
{
    assert(left.subrange(0, length as int) =~= right.subrange(0, length as int));
}

}

#[cfg(any(feature = "client-io", verus_keep_ghost))]
pub mod prompt;

#[cfg(any(feature = "client-io", verus_keep_ghost))]
pub mod stdout;

pub mod p384_signature;

#[cfg(verus_keep_ghost)]
pub mod entropy_sampling;
#[cfg(verus_keep_ghost)]
pub mod entropy_clamping;

#[cfg(verus_keep_ghost)]
pub mod public_key_sampling;

#[cfg(verus_keep_ghost)]
pub mod responder_reuse;
