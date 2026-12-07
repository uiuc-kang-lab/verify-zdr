//! Deterministic host fixture for the addressed packet game.
use crate::ports::{In, Out, TrafficOracle};
use crate::ports::first_read_pool::flight_stream::flight_history::{
    FirstFlight, HandshakeOracle, Key, PublicProjection,
};
use crate::ports::first_read_pool::flight_stream::flight_history::query_driver::{Call, Input};
use curve25519_dalek::montgomery::MontgomeryPoint;
use length_dummy::{from_length, Role};
use sha2::{Digest, Sha256};
use snow::{Builder, HandshakeState, StatelessTransportState};
use std::{cell::RefCell, collections::BTreeMap, rc::Rc};

pub const SUITE: &str = "Noise_NK_25519_ChaChaPoly_SHA256";
pub fn digest(bytes: &[u8]) -> [u8; 32] { Sha256::digest(bytes).into() }

pub struct Cofactor;
impl PublicProjection for Cofactor {
    fn project(key: Key) -> Key {
        MontgomeryPoint(key).mul_bits_be([true, false, false, false].into_iter()).to_bytes()
    }
}

// Private observations are available only to the fixture's assertions.
#[derive(Clone, Default)]
pub struct Observations(Rc<RefCell<Vec<(Call, Option<Vec<u8>>)>>>);
impl Observations {
    fn record(&self, call: Call, bytes: Option<Vec<u8>>) {
        self.0.borrow_mut().push((call, bytes));
    }
    pub fn last(&self, call: Call) -> Option<Vec<u8>> {
        let rows = self.0.borrow();
        let (actual, bytes) = rows.last().unwrap();
        assert_eq!(*actual, call);
        bytes.clone()
    }
}

struct Channel {
    transport: StatelessTransportState,
    sent: bool,
    received: bool,
}

impl Channel {
    fn new(handshake: HandshakeState) -> Self {
        Self { transport: handshake.into_stateless_transport_mode().unwrap(), sent: false, received: false }
    }

    fn seal(&mut self, plaintext: &[u8]) -> Option<Vec<u8>> {
        if std::mem::replace(&mut self.sent, true) { return None; }
        let mut ciphertext = vec![0; plaintext.len().checked_add(16)?];
        let count = self.transport.write_message(0, plaintext, &mut ciphertext).ok()?;
        assert_eq!(count, ciphertext.len());
        Some(ciphertext)
    }

    fn open(&mut self, ciphertext: &[u8]) -> Option<Vec<u8>> {
        if std::mem::replace(&mut self.received, true) { return None; }
        let mut plaintext = vec![0; ciphertext.len().checked_sub(16)?];
        let count = self.transport.read_message(0, ciphertext, &mut plaintext).ok()?;
        assert_eq!(count, plaintext.len());
        Some(plaintext)
    }
}

fn seed(role: &[u8], context: usize, attempt: usize) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(role);
    h.update(u64::try_from(context).unwrap().to_be_bytes());
    h.update(u64::try_from(attempt).unwrap().to_be_bytes());
    h.finalize().into()
}

pub fn first(bytes: &[u8]) -> FirstFlight {
    assert_eq!(bytes.len(), 48);
    FirstFlight { key: bytes[..32].try_into().unwrap(), tag: bytes[32..].try_into().unwrap() }
}
pub fn packet(flight: FirstFlight) -> [u8; 48] {
    let mut bytes = [0; 48];
    bytes[..32].copy_from_slice(&flight.key);
    bytes[32..].copy_from_slice(&flight.tag);
    bytes
}

pub struct SnowGame {
    real: bool,
    pending: BTreeMap<(usize, usize), HandshakeState>,
    initiators: BTreeMap<(usize, usize), Channel>,
    responders: BTreeMap<usize, Channel>,
    observations: Observations,
}

impl SnowGame {
    pub fn new(real: bool) -> (Self, Observations) {
        let observations = Observations::default();
        let game = Self { real, pending: BTreeMap::new(), initiators: BTreeMap::new(),
                          responders: BTreeMap::new(), observations: observations.clone() };
        (game, observations)
    }

    fn message(&self, bytes: Vec<u8>, original: bool, role: Role) -> Vec<u8> {
        if self.real || original { bytes } else { from_length(role, bytes.len()) }
    }
}

impl HandshakeOracle for SnowGame {
    type Reply = FirstFlight;

    fn first(&mut self, call: Call) -> Option<FirstFlight> {
        assert_eq!(call.channel, Input::InitiatorFirst);
        let private = seed(b"responder static", call.context, 0);
        let public = MontgomeryPoint::mul_base_clamped(private).to_bytes();
        let ephemeral = seed(b"initiator ephemeral", call.context, call.session);
        let prologue = u64::try_from(call.context).unwrap().to_be_bytes();
        let mut initiator = Builder::new(SUITE.parse().unwrap()).remote_public_key(&public).unwrap()
            .prologue(&prologue).unwrap().fixed_ephemeral_key_for_testing_only(&ephemeral).build_initiator().unwrap();
        let mut out = [0; 48];
        assert_eq!(initiator.write_message(&[], &mut out).unwrap(), out.len());
        assert!(self.pending.insert((call.context, call.session), initiator).is_none());
        Some(first(&out))
    }

    fn respond(&mut self, call: Call, peer: FirstFlight) -> Option<FirstFlight> {
        assert_eq!(call.channel, Input::ResponderFlight);
        let private = seed(b"responder static", call.context, 0);
        let ephemeral = seed(b"responder ephemeral", call.context, 0);
        let prologue = u64::try_from(call.context).unwrap().to_be_bytes();
        let mut responder = Builder::new(SUITE.parse().unwrap()).local_private_key(&private).unwrap()
            .prologue(&prologue).unwrap().fixed_ephemeral_key_for_testing_only(&ephemeral).build_responder().unwrap();
        assert_eq!(responder.read_message(&packet(peer), &mut []).ok()?, 0);
        let mut out = [0; 48];
        assert_eq!(responder.write_message(&[], &mut out).unwrap(), out.len());
        assert!(self.responders.insert(call.context, Channel::new(responder)).is_none());
        Some(first(&out))
    }
}

impl TrafficOracle for SnowGame {
    fn apply(&mut self, call: Call, input: In) -> Out {
        let initiator = (call.context, call.session);
        match input {
            In::Finish(peer) => {
                assert_eq!(call.channel, Input::InitiatorFinish);
                let Some(mut pending) = self.pending.remove(&initiator) else { return Out::Silent; };
                match pending.read_message(&packet(peer), &mut []) {
                    Ok(0) => {
                        assert!(self.initiators.insert(initiator, Channel::new(pending)).is_none());
                        Out::FinishOk
                    }
                    _ => Out::Silent,
                }
            }
            In::Request(plaintext, original) => {
                assert_eq!(call.channel, Input::InitiatorSend);
                let selected = self.message(plaintext, original, Role::Request);
                self.initiators.get_mut(&initiator).and_then(|c| c.seal(&selected))
                    .map_or(Out::Silent, Out::Ciphertext)
            }
            In::Response(plaintext, original) => {
                assert_eq!(call.channel, Input::ResponderSend);
                let selected = self.message(plaintext, original, Role::Response);
                self.responders.get_mut(&call.context).and_then(|c| c.seal(&selected))
                    .map_or(Out::Silent, Out::Ciphertext)
            }
            In::ReceiveRequest(ciphertext) => {
                assert_eq!(call.channel, Input::ResponderReceive);
                let opened = self.responders.get_mut(&call.context).and_then(|c| c.open(&ciphertext));
                self.observations.record(call, opened);
                Out::Silent
            }
            In::ReceiveResponse(ciphertext) => {
                assert_eq!(call.channel, Input::InitiatorReceive);
                let opened = self.initiators.get_mut(&initiator).and_then(|c| c.open(&ciphertext));
                let out = if opened.is_some() { Out::Receipt(digest(&ciphertext)) } else { Out::Silent };
                self.observations.record(call, opened);
                out
            }
        }
    }
}
