//! One attested handshake and one encrypted request/response per session.
//!
//! These types must execute inside the trusted boundary on the server side.
//! They do not create that boundary. Backend evidence verification and trusted
//! entropy are mandatory injected dependencies; there is no permissive fallback.
use crate::{
    memory::SecretBuffer,
    policy::{DeploymentIdentity, Digest, Policy, PolicyError, VerifiedEvidence},
};
use confined_boundary::records::{REQUEST_HEADER, RESPONSE_HEADER};
use confined_boundary::{
    client as checked_client, composition, offer as checked_offer,
    policy as checked_policy, preimage, server as checked_server, Completion, Gate,
};
use sha2::{Digest as _, Sha256};
use snow::resolvers::BoxedCryptoResolver;
use confined_boundary::noise_nk;
use crate::noise::{Primitives as NoisePrimitives, Secret as NoiseSecret};

pub const NOISE_PROTOCOL: &str = "Noise_NK_25519_ChaChaPoly_SHA256";
pub const MAX_EVIDENCE_BYTES: usize = 16 * 1024;
pub const MAX_APPLICATION_BYTES: usize = 60 * 1024;
pub const MAX_OFFER_BYTES: usize = 176 + MAX_EVIDENCE_BYTES;
pub const MAX_RECORD_BYTES: usize = MAX_APPLICATION_BYTES + 10 + 16;
const HANDSHAKE_BYTES: usize = 48;
const TAG_BYTES: usize = 16;

/// Fixed protocol v1 byte limits. The concrete inference producer separately
/// enforces the 2,048 total-token operating envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ServiceConfig {
    pub max_request_bytes: u32,
    pub max_response_bytes: u32,
}
impl ServiceConfig {
    pub fn validate(&self) -> Result<(), Error> {
        if !checked_offer::valid_limits(self.max_request_bytes, self.max_response_bytes) {
            return Err(Error::Length);
        }
        Ok(())
    }
    /// Binds byte limits and the fixed v1 service behavior to deployment policy.
    /// Additional backend/loader configuration belongs in executable identity or
    /// a future versioned configuration format, not an unbound host setting.
    pub fn digest(&self) -> Digest {
        Sha256::digest(preimage::configuration(
            self.max_request_bytes,
            self.max_response_bytes,
        ))
        .into()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Length,
    Protocol,
    Configuration,
    Evidence,
    Policy(PolicyError),
    Crypto,
}
impl From<snow::Error> for Error {
    fn from(_: snow::Error) -> Self {
        Self::Crypto
    }
}

/// Trusted platform implementation. Authenticate artifacts before issuing this
/// evidence. Only the measured service may choose report_data; never expose an
/// arbitrary host-controlled quote/signing oracle for this service identity.
pub trait EvidenceProvider {
    fn evidence(&mut self, report_data: Digest) -> Result<Vec<u8>, Error>;
}

/// Trusted client implementation. Validate vendor signatures, trust roots,
/// collateral validity/revocation using trusted time, and extract authenticated
/// claims. Policy checks below are additional checks, not signature verification.
/// No implementation of this trait is shipped by this crate.
pub trait EvidenceVerifier {
    fn verify(&mut self, evidence: &[u8]) -> Result<VerifiedEvidence, Error>;
}

pub fn report_binding(
    nonce: &Digest,
    server_key: &Digest,
    deployment: &DeploymentIdentity,
) -> Digest {
    Sha256::digest(preimage::binding(nonce, server_key, &deployment.digest())).into()
}

/// Client nonce and cryptographic state are single-use and not Clone/serializable.
pub struct ClientStart {
    nonce: Digest,
    resolver: BoxedCryptoResolver,
}
impl ClientStart {
    pub fn new(resolver: BoxedCryptoResolver) -> Result<Self, Error> {
        let mut nonce = [0; 32];
        resolver
            .resolve_rng()
            .ok_or(Error::Crypto)?
            .try_fill_bytes(&mut nonce)?;
        Ok(Self { nonce, resolver })
    }
    pub fn challenge(&self) -> Digest {
        self.nonce
    }
    #[doc(hidden)]
    pub fn into_effect_parts(self)->([u8;32],BoxedCryptoResolver) { (self.nonce,self.resolver) }
    /// Verify evidence and policy before starting key exchange. No plaintext
    /// application input is accepted until the entire handshake completes.
    pub fn accept(
        self,
        encoded_offer: &[u8],
        policy: &Policy,
        verifier: &mut impl EvidenceVerifier,
    ) -> Result<(ClientHandshake, Vec<u8>), Error> {
        let expected_deployment = [
            policy.deployment.executable,
            policy.deployment.model,
            policy.deployment.tokenizer,
            policy.deployment.configuration,
        ];
        let expected = checked_policy::Policy {
            platform: policy.platform.as_bytes(),
            measurement: &policy.measurement,
            deployment: &expected_deployment,
        };
        let mut first = [0u8; HANDSHAKE_BYTES];
        let accepted = checked_client::approve(
            &mut client_primitives(verifier,self.resolver),
            expected,
            &self.nonce,
            encoded_offer,
            &mut first,
        )
        .ok_or(Error::Evidence)?;
        Ok((ClientHandshake { accepted }, first.to_vec()))
    }
}

// PKI/claim extraction and the native cryptographic primitives remain separate
// obligations. The selected NK schedule and transport execute in checked source.
#[doc(hidden)]
pub struct NoiseInitiator(Option<BoxedCryptoResolver>);

pub fn noise_initiator(resolver:BoxedCryptoResolver)->NoiseInitiator { NoiseInitiator(Some(resolver)) }

impl confined_boundary::nitro_client::Initiator for NoiseInitiator {
    type Handshake = NoiseHandshake;
    fn sha256(input:&[u8])->[u8;32] { Sha256::digest(input).into() }
    fn build_initiator(&mut self,key:&[u8;32],binding:&[u8;32])->Option<NoiseHandshake> {
        let primitives=NoisePrimitives::new(self.0.take()?)?;
        Some(noise_nk::Handshake::initiator(primitives,key,binding))
    }
}

pub struct ClientPrimitives<'a, V> {
    verifier: &'a mut V,
    noise: NoiseInitiator,
}
#[doc(hidden)]
pub fn client_primitives<V>(verifier:&mut V,resolver:BoxedCryptoResolver)->ClientPrimitives<'_,V> {
    ClientPrimitives { verifier,noise:noise_initiator(resolver) }
}
impl<V: EvidenceVerifier> checked_client::Primitives for ClientPrimitives<'_, V> {
    type Handshake = NoiseHandshake;
    fn verify_evidence(&mut self, bytes: &[u8]) -> Option<checked_client::Claims> {
        let evidence = self.verifier.verify(bytes).ok()?;
        let tcb = match evidence.profile.tcb_status {
            crate::policy::TcbStatus::UpToDate => checked_policy::Tcb::UpToDate,
            crate::policy::TcbStatus::AwsManaged => checked_policy::Tcb::AwsManaged,
            crate::policy::TcbStatus::OutOfDate => checked_policy::Tcb::OutOfDate,
            crate::policy::TcbStatus::Revoked => checked_policy::Tcb::Revoked,
            crate::policy::TcbStatus::Unknown => checked_policy::Tcb::Unknown,
        };
        Some(checked_client::Claims {
            platform: evidence.profile.platform.into_bytes(),
            measurement: evidence.profile.measurement,
            debug: evidence.profile.debug,
            application_enclave: evidence.profile.application_enclave,
            tcb,
            binding: evidence.report_data,
        })
    }
    fn sha256(input: &[u8]) -> [u8; 32] {
        <NoiseInitiator as confined_boundary::nitro_client::Initiator>::sha256(input)
    }
    fn build_initiator(&mut self, key: &[u8; 32], binding: &[u8; 32]) -> Option<NoiseHandshake> {
        confined_boundary::nitro_client::Initiator::build_initiator(&mut self.noise,key,binding)
    }
}

pub struct ServerHandshake {
    started: checked_server::Started<NoiseHandshake>,
}
impl ServerHandshake {
    /// Call inside the enclave after authenticating all deployment artifacts.
    /// The resolver must use entropy protected from the host.
    pub fn begin(
        challenge: Digest,
        deployment: DeploymentIdentity,
        config: ServiceConfig,
        provider: &mut impl EvidenceProvider,
        resolver: BoxedCryptoResolver,
    ) -> Result<(Self, Vec<u8>), Error> {
        // Preserve public diagnostic distinctions before the checked core repeats
        // these mandatory configuration checks.
        config.validate()?;
        if deployment.configuration != config.digest() {
            return Err(Error::Configuration);
        }
        let deployment = [
            deployment.executable,
            deployment.model,
            deployment.tokenizer,
            deployment.configuration,
        ];
        let started = checked_server::start(
            &mut ServerPrimitives {
                provider,
                primitives: Some(NoisePrimitives::new(resolver).ok_or(Error::Crypto)?),
            },
            &challenge,
            &deployment,
            config.max_request_bytes,
            config.max_response_bytes,
        )
        .ok_or(Error::Crypto)?;
        let mut offer = vec![0; started.offer_length()];
        if !started.encode(&mut offer) {
            return Err(Error::Protocol);
        }
        Ok((Self { started }, offer))
    }
    pub fn finish(self, first: &[u8]) -> Result<(ServerSession, Vec<u8>), Error> {
        let mut second = [0u8; HANDSHAKE_BYTES];
        let (state, max_request_bytes, max_response_bytes) = self
            .started
            .finish(first, &mut second)
            .ok_or(Error::Crypto)?;
        Ok((
            ServerSession {
                state,
                config: ServiceConfig {
                    max_request_bytes,
                    max_response_bytes,
                },
                gate: Gate::new(),
            },
            second.to_vec(),
        ))
    }
}

#[doc(hidden)]
pub struct ServerPrimitives<'a, P> {
    provider: &'a mut P,
    primitives: Option<NoisePrimitives>,
}
#[doc(hidden)]
pub fn server_primitives<P>(provider:&mut P,resolver:BoxedCryptoResolver)->Result<ServerPrimitives<'_,P>,Error> {
    Ok(ServerPrimitives { provider,primitives:Some(NoisePrimitives::new(resolver).ok_or(Error::Crypto)?) })
}
impl<P: EvidenceProvider> checked_server::Primitives for ServerPrimitives<'_, P> {
    type Private = NoiseSecret;
    type Handshake = NoiseHandshake;
    fn generate(&mut self) -> Option<(Self::Private, [u8; 32])> {
        self.primitives.as_mut()?.keypair()
    }
    fn sha256(input: &[u8]) -> [u8; 32] {
        Sha256::digest(input).into()
    }
    fn build_responder(
        &mut self,
        private: Self::Private,
        _key: &[u8; 32],
        binding: &[u8; 32],
    ) -> Option<NoiseHandshake> {
        Some(noise_nk::Handshake::responder(self.primitives.take()?, private, binding))
    }
    fn evidence(&mut self, binding: &[u8; 32]) -> Option<Vec<u8>> {
        self.provider.evidence(*binding).ok()
    }
}

pub struct ClientHandshake {
    accepted: checked_client::Accepted<NoiseHandshake>,
}
impl ClientHandshake {
    pub fn finish(self, second: &[u8]) -> Result<ClientSession, Error> {
        Ok(ClientSession::from_established(self.accepted.finish(second).ok_or(Error::Crypto)?))
    }
}

/// Compatibility name for the verified fixed-profile NK handshake. The
/// implementation of the shared handshake contract lives in checked source.
#[doc(hidden)]
pub type NoiseHandshake = noise_nk::Handshake<NoisePrimitives>;
pub struct ClientSession {
    established:checked_client::Established<SnowTransport>,
}
pub struct ClientAwaitResponse {
    awaiting:checked_client::Awaiting<SnowTransport>,
}
pub struct ServerSession {
    state: SnowTransport,
    config: ServiceConfig,
    // The verified gate is instantiated once for this consumed session. The
    // Nitro supervisor separately enforces one worker/session per enclave.
    gate: Gate,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ServiceError {
    Rejected,
    Cancelled,
    Failed,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResponseStatus {
    Complete,
    Rejected,
    Cancelled,
    Failed,
}
/// Plaintext on the client only. Debug is intentionally not implemented.
pub struct Response {
    storage: SecretBuffer,
    status: ResponseStatus,
}
impl Response {
    #[doc(hidden)]
    /// Trusted native adapter helper, not evidence of authentication. The
    /// caller must use the successful checked receive result for these bytes.
    /// This checks representation bounds only; it performs no crypto operation.
    pub fn from_adapter_parts(storage:SecretBuffer,code:u8)->Result<Self,Error> {
        let status=match code {
            0=>ResponseStatus::Complete,1=>ResponseStatus::Rejected,
            2=>ResponseStatus::Cancelled,3=>ResponseStatus::Failed,_=>return Err(Error::Protocol),
        };
        if storage.len()<RESPONSE_HEADER || (code!=0 && storage.len()!=RESPONSE_HEADER) {
            return Err(Error::Protocol);
        }
        Ok(Self {storage,status})
    }
    pub fn status(&self) -> ResponseStatus {
        self.status
    }
    pub fn body(&self) -> &[u8] {
        &self.storage.as_slice()[RESPONSE_HEADER..]
    }
}
impl ClientSession {
    #[doc(hidden)]
    pub fn from_established(established:checked_client::Established<SnowTransport>)->Self {
        Self {established}
    }
    #[doc(hidden)]
    pub fn into_established(self)->checked_client::Established<SnowTransport> { self.established }
    /// Consumes the session, even on error. The caller still owns and must clear
    /// its original immutable plaintext input after this function returns.
    pub fn request(
        self,
        request_id: u64,
        plaintext: &[u8],
    ) -> Result<(ClientAwaitResponse, Vec<u8>), Error> {
        let (maximum,_) = self.established.limits();
        if plaintext.len() > maximum as usize {
            return Err(Error::Length);
        }
        let mut record = SecretBuffer::new(REQUEST_HEADER + plaintext.len());
        let mut ciphertext = vec![0; REQUEST_HEADER + plaintext.len() + TAG_BYTES];
        let (awaiting,n) = self.established.request(
            &request_id.to_be_bytes(),
            plaintext,
            record.as_mut_slice(),
            &mut ciphertext,
        )
        .map_err(boundary_error)?;
        ciphertext.truncate(n);
        Ok((
            ClientAwaitResponse { awaiting },
            ciphertext,
        ))
    }
}
impl ClientAwaitResponse {
    /// Consumes the session on any success or failure, including malformed input.
    pub fn finish(self, ciphertext: &[u8]) -> Result<Response, Error> {
        let (_,maximum) = self.awaiting.limits();
        if ciphertext.len() < RESPONSE_HEADER + TAG_BYTES
            || ciphertext.len()
                > RESPONSE_HEADER + maximum as usize + TAG_BYTES
        {
            return Err(Error::Length);
        }
        let mut storage = SecretBuffer::new(ciphertext.len() - TAG_BYTES);
        let code = self.awaiting.finish(ciphertext,storage.as_mut_slice())
        .map_err(boundary_error)?;
        Response::from_adapter_parts(storage,code)
    }
}
/// Compatibility name for the checked fixed-profile transport. The underlying
/// channel implements the byte-precise transport contract in verified source.
#[doc(hidden)]
pub type RawSnowTransport = noise_nk::Channel<NoisePrimitives>;
#[doc(hidden)]
pub type SnowTransport = RawSnowTransport;

// Compatibility adapter for callers supplying arbitrary code. The closure's
// producer relation is unverified; use handle_producer for a concrete Handler
// whose implementation has been checked against its declared output relation.
struct Callback<F>(Option<F>);
impl<F> composition::Handler for Callback<F>
where
    F: FnOnce(&[u8], &mut [u8]) -> Result<usize, ServiceError>,
{
    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> Completion {
        let Some(handler) = self.0.take() else {
            return Completion::Failed;
        };
        match handler(request, output) {
            Ok(n) => Completion::Complete(n),
            Err(ServiceError::Rejected) => Completion::Rejected,
            Err(ServiceError::Cancelled) => Completion::Cancelled,
            Err(ServiceError::Failed) => Completion::Failed,
        }
    }
}
impl ServerSession {
    /// Compatibility entry for arbitrary handlers. Protocol composition is
    /// verified, but an arbitrary callback's inference/output semantics are not.
    pub fn handle(
        self,
        ciphertext: &[u8],
        handler: impl FnOnce(&[u8], &mut [u8]) -> Result<usize, ServiceError>,
    ) -> Result<Vec<u8>, Error> {
        self.handle_producer(ciphertext, &mut Callback(Some(handler)))
    }

    /// Execute the verified protocol orchestrator with a concrete producer.
    /// A complete application theorem additionally requires a checked Verus
    /// implementation of Handler::allowed/invoke, not just a Rust trait impl.
    pub fn handle_producer(
        mut self,
        ciphertext: &[u8],
        producer: &mut impl composition::Handler,
    ) -> Result<Vec<u8>, Error> {
        // Reject unbounded allocations before entering the core. These limits
        // are also checked by the verified core before any primitive invocation.
        let request_capacity = self.config.max_request_bytes as usize;
        let response_capacity = self.config.max_response_bytes as usize;
        if request_capacity > MAX_APPLICATION_BYTES
            || response_capacity > MAX_APPLICATION_BYTES
            || ciphertext.len() < REQUEST_HEADER + TAG_BYTES
            || ciphertext.len() > REQUEST_HEADER + request_capacity + TAG_BYTES
        {
            self.gate.fail();
            return Err(Error::Length);
        }
        let mut request = SecretBuffer::new(ciphertext.len() - TAG_BYTES);
        let mut response = SecretBuffer::new(RESPONSE_HEADER + response_capacity);
        let mut ciphertext_out = vec![0; RESPONSE_HEADER + response_capacity + TAG_BYTES];
        let n = composition::serve(
            &mut self.gate,
            &mut self.state,
            producer,
            ciphertext,
            request.as_mut_slice(),
            response.as_mut_slice(),
            &mut ciphertext_out,
            request_capacity,
            response_capacity,
        )
        .map_err(|error| match error {
            composition::Failure::Length => Error::Length,
            composition::Failure::Crypto => Error::Crypto,
            composition::Failure::Protocol => Error::Protocol,
        })?;
        ciphertext_out.truncate(n);
        Ok(ciphertext_out)
    }
}

fn boundary_error(error: composition::Failure) -> Error {
    match error {
        composition::Failure::Length => Error::Length,
        composition::Failure::Crypto => Error::Crypto,
        composition::Failure::Protocol => Error::Protocol,
    }
}
