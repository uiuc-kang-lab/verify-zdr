//! A strictly verified recording oracle witnessing the five extended port contracts.
#[path = "flight_sessions.rs"]
pub mod scheduler;
use scheduler::{In, Out, TrafficOracle};
use scheduler::first_read_pool::flight_stream::flight_history::{FirstFlight, HandshakeOracle, PublicProjection};
use scheduler::first_read_pool::flight_stream::flight_history::query_driver::Call;
use vstd::prelude::*;

verus! {

pub struct Identity;
impl PublicProjection for Identity {
    open spec fn class(key: [u8; 32]) -> [u8; 32] { key }
    fn project(key: [u8; 32]) -> [u8; 32] { key }
}

pub struct Recorder {
    first_log: Ghost<Seq<(Call, FirstFlight)>>,
    responder_log: Ghost<Seq<(Call, FirstFlight, Option<u8>)>>,
    application_log: Ghost<Seq<(Call, In, Out)>>,
}

impl Recorder {
    pub fn new() -> (s: Self)
        ensures s.outputs().len() == 0, s.exchanges().len() == 0, s.applications().len() == 0,
    {
        Self {
            first_log: Ghost(Seq::empty()),
            responder_log: Ghost(Seq::empty()),
            application_log: Ghost(Seq::empty()),
        }
    }
}

impl HandshakeOracle for Recorder {
    type Reply = u8;
    closed spec fn applications(&self) -> Seq<(Call, In, Out)> { self.application_log@ }
    closed spec fn outputs(&self) -> Seq<(Call, FirstFlight)> { self.first_log@ }
    closed spec fn exchanges(&self) -> Seq<(Call, FirstFlight, Option<u8>)> { self.responder_log@ }

    fn first(&mut self, call: Call) -> Option<FirstFlight> {
        let packet = FirstFlight { key: [call.session as u8; 32], tag: [call.context as u8; 16] };
        proof { self.first_log@ = self.first_log@.push((call, packet)); }
        Some(packet)
    }

    fn respond(&mut self, call: Call, peer: FirstFlight) -> Option<u8> {
        let output = Some(peer.tag[0]);
        proof { self.responder_log@ = self.responder_log@.push((call, peer, output)); }
        output
    }
}

impl TrafficOracle for Recorder {
    fn apply(&mut self, call: Call, input: In) -> Out {
        let ghost original = input;
        let result = match input {
            In::Finish(peer) => if peer.tag[0] == 0xf1 { Out::FinishOk } else { Out::Silent },
            In::Request(mut bytes, keep) | In::Response(mut bytes, keep) => {
                bytes.push(keep as u8);
                bytes.push(call.context as u8);
                bytes.push(call.session as u8);
                Out::Ciphertext(bytes)
            },
            In::ReceiveRequest(_) => Out::Silent,
            In::ReceiveResponse(bytes) => if bytes.len() == 0 { Out::Silent } else { Out::Receipt([bytes[0]; 32]) },
        };
        proof { self.application_log@ = self.application_log@.push((call, original, result)); }
        result
    }
}
}
