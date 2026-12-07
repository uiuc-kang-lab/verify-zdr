//! Software-only fixtures. Registry lookups simulate authenticated evidence;
//! they are deliberately confined to tests and are not vendor attestation.
use confined_tee::{channel::*, policy::*};
use snow::resolvers::{BoxedCryptoResolver, CryptoResolver, DefaultResolver};
use std::{
    cell::Cell,
    collections::HashMap,
    sync::{Arc, Mutex},
};

#[derive(Clone, Default)]
struct TestAuthority(Arc<Mutex<HashMap<Vec<u8>, VerifiedEvidence>>>);
fn resolver() -> BoxedCryptoResolver {
    Box::new(DefaultResolver)
}
impl EvidenceProvider for TestAuthority {
    fn evidence(&mut self, report_data: Digest) -> Result<Vec<u8>, Error> {
        let mut token = vec![0; 32];
        DefaultResolver
            .resolve_rng()
            .unwrap()
            .try_fill_bytes(&mut token)
            .unwrap();
        self.0.lock().unwrap().insert(
            token.clone(),
            VerifiedEvidence {
                profile: SecurityProfile {
                    platform: "test-only".into(),
                    measurement: vec![7; 32],
                    debug: false,
                    application_enclave: true,
                    tcb_status: TcbStatus::UpToDate,
                },
                report_data,
            },
        );
        Ok(token)
    }
}
impl EvidenceVerifier for TestAuthority {
    fn verify(&mut self, evidence: &[u8]) -> Result<VerifiedEvidence, Error> {
        self.0
            .lock()
            .unwrap()
            .get(evidence)
            .cloned()
            .ok_or(Error::Evidence)
    }
}
fn config() -> ServiceConfig {
    ServiceConfig {
        max_request_bytes: 4096,
        max_response_bytes: 4096,
    }
}
fn deployment() -> DeploymentIdentity {
    DeploymentIdentity {
        executable: [1; 32],
        model: [2; 32],
        tokenizer: [3; 32],
        configuration: config().digest(),
    }
}
fn policy() -> Policy {
    Policy {
        platform: "test-only".into(),
        measurement: vec![7; 32],
        deployment: deployment(),
    }
}
fn offered() -> (ClientStart, ServerHandshake, Vec<u8>, TestAuthority) {
    let mut authority = TestAuthority::default();
    let client = ClientStart::new(resolver()).unwrap();
    let (server, offer) = ServerHandshake::begin(
        client.challenge(),
        deployment(),
        config(),
        &mut authority,
        resolver(),
    )
    .unwrap();
    (client, server, offer, authority)
}
fn sessions() -> (ClientSession, ServerSession) {
    let (client, server, offer, mut authority) = offered();
    let (client, first) = client.accept(&offer, &policy(), &mut authority).unwrap();
    let (server, second) = server.finish(&first).unwrap();
    (client.finish(&second).unwrap(), server)
}
#[test]
fn ciphertext_round_trip_and_initialized_output_prefix_only() {
    let (client, server) = sessions();
    let canary = b"private prompt\0UTF8: \xe2\x98\x83";
    let (client, request) = client.request(42, canary).unwrap();
    assert!(!request.windows(canary.len()).any(|w| w == canary));
    let response = server
        .handle(&request, |input, out| {
            assert_eq!(input, canary);
            out.fill(0xA5); // unused tail must never be serialized
            out[..canary.len()].copy_from_slice(canary);
            Ok(canary.len())
        })
        .unwrap();
    assert!(!response.windows(canary.len()).any(|w| w == canary));
    assert_eq!(response.len(), canary.len() + 10 + 16);
    let response = client.finish(&response).unwrap();
    assert_eq!(response.status(), ResponseStatus::Complete);
    assert_eq!(response.body(), canary);
}
#[test]
fn errors_and_cancellation_discard_partial_output() {
    for (error, status) in [
        (ServiceError::Rejected, ResponseStatus::Rejected),
        (ServiceError::Cancelled, ResponseStatus::Cancelled),
        (ServiceError::Failed, ResponseStatus::Failed),
    ] {
        let (client, server) = sessions();
        let (client, request) = client.request(1, b"prompt").unwrap();
        let ciphertext = server
            .handle(&request, |_, out| {
                out.fill(0xA5);
                Err(error)
            })
            .unwrap();
        assert_eq!(ciphertext.len(), 26);
        let response = client.finish(&ciphertext).unwrap();
        assert_eq!(response.status(), status);
        assert!(response.body().is_empty());
    }
}
#[test]
fn invalid_handler_output_length_fails_without_leaking() {
    let (client, server) = sessions();
    let (client, request) = client.request(1, b"prompt").unwrap();
    let ciphertext = server
        .handle(&request, |_, out| {
            out.fill(0xA5);
            Ok(usize::MAX)
        })
        .unwrap();
    let response = client.finish(&ciphertext).unwrap();
    assert_eq!(response.status(), ResponseStatus::Failed);
    assert!(response.body().is_empty());
}
#[test]
fn request_tamper_truncation_and_extra_bytes_never_invoke_handler() {
    for mode in 0..4 {
        let (client, server) = sessions();
        let (_, mut request) = client.request(1, b"secret").unwrap();
        match mode {
            0 => request[0] ^= 1,
            1 => {
                request.pop();
            }
            2 => request.push(0),
            _ => request.clear(),
        }
        let called = Cell::new(false);
        assert!(server
            .handle(&request, |_, _| {
                called.set(true);
                Ok(0)
            })
            .is_err());
        assert!(!called.get());
    }
}
#[test]
fn response_tamper_truncation_and_extra_bytes_rejected() {
    for mode in 0..4 {
        let (client, server) = sessions();
        let (client, request) = client.request(1, b"secret").unwrap();
        let mut response = server
            .handle(&request, |_, out| {
                out[..2].copy_from_slice(b"ok");
                Ok(2)
            })
            .unwrap();
        match mode {
            0 => response[0] ^= 1,
            1 => {
                response.pop();
            }
            2 => response.push(0),
            _ => response.clear(),
        }
        assert!(client.finish(&response).is_err());
    }
}
#[test]
fn replay_and_cross_session_substitution_rejected() {
    let (client1, server1) = sessions();
    let (client1, request1) = client1.request(1, b"one").unwrap();
    let response1 = server1.handle(&request1, |_, _| Ok(0)).unwrap();
    let (client2, server2) = sessions();
    let (client2, request2) = client2.request(1, b"two").unwrap();
    assert!(server2
        .handle(&request1, |_, _| panic!("must not run"))
        .is_err());
    assert!(client2.finish(&response1).is_err());
    assert!(client1.finish(&request2).is_err());
    // Reuse in the original session is structurally unavailable: all endpoints
    // were moved/consumed and none implements Clone or serialization.
}
#[test]
fn fresh_challenge_keys_and_transport_ciphertexts_per_session() {
    let (client1, _, offer1, _) = offered();
    let (client2, _, offer2, _) = offered();
    assert_ne!(client1.challenge(), client2.challenge());
    assert_ne!(&offer1[4..36], &offer2[4..36]);
    let (client1, _) = sessions();
    let (client2, _) = sessions();
    assert_ne!(
        client1.request(1, b"same").unwrap().1,
        client2.request(1, b"same").unwrap().1
    );
}
#[test]
fn every_offer_field_and_trailing_bytes_are_authenticated_or_rejected() {
    // magic, key, executable, model, tokenizer, config digest, limits, evidence
    for index in [0, 4, 36, 68, 100, 132, 164, 168, 172, 176] {
        let (client, _, mut offer, mut authority) = offered();
        offer[index] ^= 1;
        assert!(
            client.accept(&offer, &policy(), &mut authority).is_err(),
            "index {index}"
        );
    }
    for len in [0, 3, 175, 176, MAX_OFFER_BYTES + 1] {
        let (client, _, mut offer, mut authority) = offered();
        offer.resize(len, 0);
        assert!(client.accept(&offer, &policy(), &mut authority).is_err());
    }
    let (client, _, mut offer, mut authority) = offered();
    offer.push(0);
    assert!(client.accept(&offer, &policy(), &mut authority).is_err());
}
#[test]
fn stale_offer_and_untrusted_evidence_are_rejected() {
    let (_, _, offer, mut authority) = offered();
    let fresh = ClientStart::new(resolver()).unwrap();
    assert!(fresh.accept(&offer, &policy(), &mut authority).is_err());
    let (client, _, offer, _) = offered();
    assert!(client
        .accept(&offer, &policy(), &mut TestAuthority::default())
        .is_err());
}
#[test]
fn profile_downgrades_rejected_through_channel_api() {
    for mode in 0..6 {
        let (client, _, offer, mut authority) = offered();
        let key = &offer[176..];
        let mut map = authority.0.lock().unwrap();
        let evidence = map.get_mut(key).unwrap();
        match mode {
            0 => evidence.profile.debug = true,
            1 => evidence.profile.application_enclave = false,
            2 => evidence.profile.tcb_status = TcbStatus::OutOfDate,
            3 => evidence.profile.tcb_status = TcbStatus::Revoked,
            4 => evidence.profile.measurement[0] ^= 1,
            _ => evidence.profile.platform = "different".into(),
        }
        drop(map);
        assert!(client.accept(&offer, &policy(), &mut authority).is_err());
    }
}
#[test]
fn handshake_tamper_and_early_payload_rejected() {
    for mode in 0..4 {
        let (client, server, offer, mut authority) = offered();
        let (_, mut first) = client.accept(&offer, &policy(), &mut authority).unwrap();
        match mode {
            0 => first[0] ^= 1,
            1 => {
                first.pop();
            }
            2 => first.push(0),
            _ => first.clear(),
        }
        assert!(server.finish(&first).is_err());
    }
    for mode in 0..4 {
        let (client, server, offer, mut authority) = offered();
        let (client, first) = client.accept(&offer, &policy(), &mut authority).unwrap();
        let (_, mut second) = server.finish(&first).unwrap();
        match mode {
            0 => second[0] ^= 1,
            1 => {
                second.pop();
            }
            2 => second.push(0),
            _ => second.clear(),
        }
        assert!(client.finish(&second).is_err());
    }
}
#[test]
fn authenticated_nonempty_handshake_payload_is_rejected() {
    let (client, server, offer, _) = offered();
    let binding = report_binding(
        &client.challenge(),
        offer[4..36].try_into().unwrap(),
        &deployment(),
    );
    let mut raw = snow::Builder::with_resolver(NOISE_PROTOCOL.parse().unwrap(), resolver())
        .remote_public_key(&offer[4..36])
        .unwrap()
        .prologue(&binding)
        .unwrap()
        .build_initiator()
        .unwrap();
    let mut first = vec![0; 49];
    raw.write_message(b"x", &mut first).unwrap();
    assert!(server.finish(&first).is_err());
}
#[test]
fn byte_limits_and_config_binding() {
    let (client, _) = sessions();
    assert!(client.request(1, &vec![0; 4097]).is_err());
    for config in [
        ServiceConfig {
            max_request_bytes: 0,
            max_response_bytes: 1,
        },
        ServiceConfig {
            max_request_bytes: 1,
            max_response_bytes: u32::MAX,
        },
    ] {
        assert!(config.validate().is_err());
    }
    let mut bad = deployment();
    bad.configuration[0] ^= 1;
    assert!(ServerHandshake::begin(
        [1; 32],
        bad,
        config(),
        &mut TestAuthority::default(),
        resolver()
    )
    .is_err());
}
#[test]
fn empty_application_messages_are_valid_and_bounded() {
    let (client, server) = sessions();
    let (client, request) = client.request(u64::MAX, b"").unwrap();
    let response = server
        .handle(&request, |input, _| {
            assert!(input.is_empty());
            Ok(0)
        })
        .unwrap();
    assert!(client.finish(&response).unwrap().body().is_empty());
}

#[test]
fn exact_maximum_application_record_round_trips() {
    let config = ServiceConfig {
        max_request_bytes: MAX_APPLICATION_BYTES as u32,
        max_response_bytes: MAX_APPLICATION_BYTES as u32,
    };
    let mut deployment = deployment();
    deployment.configuration = config.digest();
    let policy = Policy {
        deployment: deployment.clone(),
        ..policy()
    };
    let mut authority = TestAuthority::default();
    let client = ClientStart::new(resolver()).unwrap();
    let (server, offer) = ServerHandshake::begin(
        client.challenge(),
        deployment,
        config,
        &mut authority,
        resolver(),
    )
    .unwrap();
    let (client, first) = client.accept(&offer, &policy, &mut authority).unwrap();
    let (server, second) = server.finish(&first).unwrap();
    let client = client.finish(&second).unwrap();
    let (client, request) = client
        .request(1, &vec![0xA5; MAX_APPLICATION_BYTES])
        .unwrap();
    let response = server
        .handle(&request, |input, out| {
            out.copy_from_slice(input);
            Ok(input.len())
        })
        .unwrap();
    assert_eq!(response.len(), MAX_RECORD_BYTES);
    assert_eq!(
        client.finish(&response).unwrap().body(),
        &vec![0xA5; MAX_APPLICATION_BYTES]
    );
}

fn raw_peer() -> (snow::TransportState, ServerSession) {
    let (client, server, offer, _) = offered();
    let binding = report_binding(
        &client.challenge(),
        offer[4..36].try_into().unwrap(),
        &deployment(),
    );
    let mut raw = snow::Builder::with_resolver(NOISE_PROTOCOL.parse().unwrap(), resolver())
        .remote_public_key(&offer[4..36])
        .unwrap()
        .prologue(&binding)
        .unwrap()
        .build_initiator()
        .unwrap();
    let mut first = vec![0; 48];
    raw.write_message(&[], &mut first).unwrap();
    let (server, second) = server.finish(&first).unwrap();
    raw.read_message(&second, &mut []).unwrap();
    (raw.into_transport_mode().unwrap(), server)
}
#[test]
fn validly_encrypted_wrong_request_role_and_oversize_rejected() {
    for mode in 0..2 {
        let (mut raw, server) = raw_peer();
        let mut plaintext = vec![0; if mode == 0 { 9 } else { 9 + 4097 }];
        plaintext[0] = if mode == 0 { 2 } else { 1 };
        let mut ciphertext = vec![0; plaintext.len() + 16];
        raw.write_message(&plaintext, &mut ciphertext).unwrap();
        assert!(server
            .handle(&ciphertext, |_, _| panic!("must not run"))
            .is_err());
    }
}

fn raw_server() -> (ClientSession, snow::TransportState) {
    let mut authority = TestAuthority::default();
    let client = ClientStart::new(resolver()).unwrap();
    let builder = snow::Builder::with_resolver(NOISE_PROTOCOL.parse().unwrap(), resolver());
    let pair = builder.generate_keypair().unwrap();
    let key: Digest = pair.public.as_slice().try_into().unwrap();
    let identity = deployment();
    let binding = report_binding(&client.challenge(), &key, &identity);
    let evidence = authority.evidence(binding).unwrap();
    let mut offer = b"ZTO1".to_vec();
    offer.extend_from_slice(&key);
    for d in [
        identity.executable,
        identity.model,
        identity.tokenizer,
        identity.configuration,
    ] {
        offer.extend_from_slice(&d);
    }
    offer.extend_from_slice(&config().max_request_bytes.to_be_bytes());
    offer.extend_from_slice(&config().max_response_bytes.to_be_bytes());
    offer.extend_from_slice(&(evidence.len() as u32).to_be_bytes());
    offer.extend_from_slice(&evidence);
    let mut raw = builder
        .local_private_key(&pair.private)
        .unwrap()
        .prologue(&binding)
        .unwrap()
        .build_responder()
        .unwrap();
    let (client, first) = client.accept(&offer, &policy(), &mut authority).unwrap();
    raw.read_message(&first, &mut []).unwrap();
    let mut second = vec![0; 48];
    raw.write_message(&[], &mut second).unwrap();
    (
        client.finish(&second).unwrap(),
        raw.into_transport_mode().unwrap(),
    )
}
#[test]
fn validly_encrypted_wrong_response_role_id_status_and_error_body_rejected() {
    for mode in 0..5 {
        let (client, mut raw) = raw_server();
        let (client, request) = client.request(42, b"hello").unwrap();
        let mut temporary = vec![0; request.len()];
        raw.read_message(&request, &mut temporary).unwrap();
        let mut plaintext = vec![0; if mode == 4 { 11 } else { 10 }];
        plaintext[0] = 2;
        plaintext[1..9].copy_from_slice(&42u64.to_be_bytes());
        match mode {
            0 => plaintext[0] = 1,
            1 => plaintext[8] ^= 1,
            2 => plaintext[9] = 255,
            3 => {
                plaintext.pop();
            }
            _ => plaintext[9] = 3,
        }
        let mut ciphertext = vec![0; plaintext.len() + 16];
        raw.write_message(&plaintext, &mut ciphertext).unwrap();
        assert!(client.finish(&ciphertext).is_err());
    }
}

struct FailedRandom;
impl snow::types::Random for FailedRandom {
    fn try_fill_bytes(&mut self, _: &mut [u8]) -> Result<(), snow::Error> {
        Err(snow::Error::Rng)
    }
}
struct FailedResolver;
impl CryptoResolver for FailedResolver {
    fn resolve_rng(&self) -> Option<Box<dyn snow::types::Random>> {
        Some(Box::new(FailedRandom))
    }
    fn resolve_dh(&self, c: &snow::params::DHChoice) -> Option<Box<dyn snow::types::Dh>> {
        DefaultResolver.resolve_dh(c)
    }
    fn resolve_hash(&self, c: &snow::params::HashChoice) -> Option<Box<dyn snow::types::Hash>> {
        DefaultResolver.resolve_hash(c)
    }
    fn resolve_cipher(
        &self,
        c: &snow::params::CipherChoice,
    ) -> Option<Box<dyn snow::types::Cipher>> {
        DefaultResolver.resolve_cipher(c)
    }
}
#[test]
fn entropy_failure_is_fatal_before_evidence_or_plaintext() {
    assert!(matches!(
        ClientStart::new(Box::new(FailedResolver)),
        Err(Error::Crypto)
    ));
    let mut authority = TestAuthority::default();
    assert!(matches!(
        ServerHandshake::begin(
            [1; 32],
            deployment(),
            config(),
            &mut authority,
            Box::new(FailedResolver)
        ),
        Err(Error::Crypto)
    ));
    assert!(authority.0.lock().unwrap().is_empty());
}
