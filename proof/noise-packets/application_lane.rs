//! The transport part of one measured client attempt or one responder epoch.
use crate::application_frame::{self as frame, FrameRead, FrameWrite, Phase, ReadStatus, Transfer, WriteStatus};
use crate::flight_sessions::{In, Out, Sessions, TrafficOracle};
use crate::flight_sessions::first_read_pool::flight_stream::flight_history::{FirstFlight, PublicProjection};
use crate::flight_sessions::first_read_pool::flight_stream::flight_history::query_driver::{self as query, Call, Input};
use vstd::prelude::*;

verus! {

pub trait Digest {
    spec fn hash(bytes: Seq<u8>) -> Seq<u8>;
    fn digest(bytes: &[u8]) -> (d: [u8; 32]) ensures d@ == Self::hash(bytes@);
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side { Client, Server }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stage {
    Reading(Phase), Writing(Phase), Flushing(Phase), RequestInput, ResponseInput,
    ReceiptDecision, Done, Closed,
}

enum State {
    Read(Phase, FrameRead), Write(Phase, FrameWrite), RequestInput, ResponseInput,
    ReceiptDecision([u8; 32]), Done, Closed,
}

pub struct Lane {
    side: Side,
    id: usize,
    protected: bool,
    state: State,
    // Retain the response, including its tag and excluding its length header.
    // The service hashes these bytes at the receipt check.
    response: Option<Vec<u8>>,
}

pub open spec fn lane_call(side: Side, id: usize, c: Call) -> bool {
    query::client(c.channel) == (side == Side::Client) && query::lane(c) == id
}

pub open spec fn addressed(before: Seq<(Call, In, Out)>, after: Seq<(Call, In, Out)>, side: Side, id: usize) -> bool {
    after == before || (after.len() > 0 && after == before.push(after.last()) && lane_call(side, id, after.last().0))
}

pub open spec fn same_handshake<G: TrafficOracle, P: PublicProjection>(
    before: &Sessions<G, P>, after: &Sessions<G, P>,
) -> bool {
    &&& after.valid() && after.outputs() == before.outputs() && after.exchanges() == before.exchanges()
    &&& after.sent() == before.sent() && after.registered() == before.registered()
    &&& after.read_bytes() == before.read_bytes() && after.writer_slots() == before.writer_slots()
    &&& after.limit() == before.limit() && after.epoch_limit() == before.epoch_limit()
    &&& forall|i: usize| #[trigger] after.cursor(i) == before.cursor(i)
    &&& forall|c: usize| #[trigger] after.slot(c) == before.slot(c)
}

pub open spec fn read_side(p: Phase) -> Side {
    match p { Phase::SecondFlight | Phase::Response => Side::Client, _ => Side::Server }
}

pub open spec fn send_length(request: bool, n: nat) -> bool {
    if request { 9 <= n <= frame::REQUEST_BODY + 9 } else { 10 <= n <= frame::RESPONSE_BODY + 10 }
}

fn viable_cipher(p: Phase, n: usize) -> (b: bool)
    ensures b == frame::record_length(p, n as int),
{
    match p {
        Phase::Request => n >= 25 && n <= frame::REQUEST_BODY + 25,
        Phase::Response => n >= 26 && n <= frame::RESPONSE_BODY + 26,
        Phase::SecondFlight => n == 48, Phase::Receipt => n == 32,
    }
}

fn second_bytes(flight: FirstFlight) -> (bytes: Vec<u8>)
    ensures bytes@ == flight.key@ + flight.tag@, bytes.len() == 48,
{
    let mut bytes = Vec::with_capacity(48);
    bytes.extend_from_slice(&flight.key);
    bytes.extend_from_slice(&flight.tag);
    bytes
}

fn decode_second(bytes: &[u8]) -> (flight: FirstFlight)
    requires bytes.len() == 48,
    ensures flight.key@ == bytes@.take(32), flight.tag@ == bytes@.skip(32),
{
    let mut key = [0u8; 32];
    let mut tag = [0u8; 16];
    key.copy_from_slice(&bytes[..32]);
    tag.copy_from_slice(&bytes[32..]);
    assert(key@ =~= bytes@.take(32));
    assert(tag@ =~= bytes@.skip(32));
    FirstFlight { key, tag }
}

fn equal_digest(bytes: &[u8], digest: &[u8; 32]) -> (yes: bool)
    requires bytes.len() == 32,
    ensures yes == (bytes@ == digest@),
{
    let mut i = 0;
    while i < 32
        invariant 0 <= i <= 32, bytes.len() == 32,
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] == digest@[j],
        decreases 32 - i,
    {
        if bytes[i] != digest[i] { return false; }
        i += 1;
    }
    assert(bytes@ =~= digest@);
    true
}

impl Lane {
    pub closed spec fn side(&self) -> Side { self.side }
    pub closed spec fn id(&self) -> usize { self.id }
    pub closed spec fn protected(&self) -> bool { self.protected }
    pub open spec fn same_owner(&self, old: &Self) -> bool {
        self.side() == old.side() && self.id() == old.id() && self.protected() == old.protected()
    }
    pub closed spec fn prefix(&self) -> Seq<u8> {
        match self.state {
            State::Read(_, r) => r.prefix(), State::Write(_, w) => w.prefix(), _ => Seq::empty(),
        }
    }
    pub closed spec fn writer_wire(&self) -> Seq<u8> {
        match self.state { State::Write(_, w) => w.wire(), _ => Seq::empty() }
    }
    pub closed spec fn read_cut(&self) -> Option<ReadStatus> {
        match self.state { State::Read(_, r) => Some(r.state()), _ => None }
    }
    pub closed spec fn held_response(&self) -> Option<Seq<u8>> {
        match self.response { Some(v) => Some(v@), None => None }
    }
    pub closed spec fn held_receipt(&self) -> Option<Seq<u8>> {
        match self.state { State::ReceiptDecision(d) => Some(d@), _ => None }
    }
    /// Packet bytes held between events, including the responder's copy of its ciphertext.
    pub closed spec fn stored_bytes(&self) -> nat {
        let cursor = match self.state {
            State::Read(_, r) => r.prefix().len(), State::Write(_, w) => w.wire().len(),
            State::ReceiptDecision(_) => 32nat, _ => 0nat,
        };
        cursor + match self.response { Some(v) => v.len() as nat, None => 0nat }
    }
    pub open spec fn write_window(&self) -> int {
        let cursor = self.prefix().len();
        (if cursor < 4 { 4int } else { self.writer_wire().len() as int }) - cursor
    }
    pub closed spec fn stage(&self) -> Stage {
        match self.state {
            State::Read(p, r) => match r.state() {
                ReadStatus::Need(_) | ReadStatus::Ready => Stage::Reading(p), _ => Stage::Closed,
            },
            State::Write(p, w) => match w.state() {
                WriteStatus::Pending => Stage::Writing(p), WriteStatus::Complete => Stage::Flushing(p),
                WriteStatus::Stopped => Stage::Closed,
            },
            State::RequestInput => Stage::RequestInput, State::ResponseInput => Stage::ResponseInput,
            State::ReceiptDecision(_) => Stage::ReceiptDecision, State::Done => Stage::Done, State::Closed => Stage::Closed,
        }
    }
    pub closed spec fn valid(&self) -> bool {
        &&& self.side == Side::Client ==> self.protected
        &&& (self.response matches Some(v) ==> self.side == Side::Server
            && frame::record_length(Phase::Response, v.len() as int))
        &&& match self.state {
            State::Read(p, r) => r.valid() && r.phase() == p && self.side == read_side(p)
                && self.protected && (p == Phase::Receipt ==> self.response.is_some()),
            State::Write(p, w) => w.valid() && w.phase() == p && self.side != read_side(p)
                && (p != Phase::SecondFlight ==> self.protected)
                && (p == Phase::Response ==> (self.response matches Some(v) && w.wire() == frame::frame(v@))),
            State::RequestInput | State::ReceiptDecision(_) => self.side == Side::Client && self.protected,
            State::ResponseInput => self.side == Side::Server && self.protected,
            State::Done | State::Closed => true,
        }
    }

    pub proof fn storage_bound(&self)
        requires self.valid(),
        ensures self.stored_bytes() <= if self.side() == Side::Client { 61470int } else { 122936int },
    {
        match self.state {
            State::Read(_, r) => r.bounds(), State::Write(_, w) => w.bounds(), _ => {},
        }
    }

    pub fn client(id: usize) -> (l: Self)
        ensures l.valid(), l.side() == Side::Client, l.id() == id, l.protected(),
            l.stage() == Stage::Reading(Phase::SecondFlight), l.prefix() == Seq::<u8>::empty(),
    {
        Self { id, side: Side::Client, protected: true, state: State::Read(Phase::SecondFlight,
            FrameRead::new(Phase::SecondFlight)), response: None }
    }

    pub fn server(id: usize, reply: FirstFlight, protected: bool) -> (l: Self)
        ensures l.valid(), l.side() == Side::Server, l.id() == id, l.protected() == protected,
            l.stage() == Stage::Writing(Phase::SecondFlight), l.prefix() == Seq::<u8>::empty(),
            l.writer_wire() == frame::frame(reply.key@ + reply.tag@),
    {
        let w = FrameWrite::new(Phase::SecondFlight, second_bytes(reply)).unwrap();
        Self { id, side: Side::Server, protected, state: State::Write(Phase::SecondFlight, w), response: None }
    }

    pub fn status(&self) -> (s: Stage)
        requires self.valid(), ensures s == self.stage(),
    {
        match &self.state {
            State::Read(p, r) => match r.status() {
                ReadStatus::Need(_) | ReadStatus::Ready => Stage::Reading(*p), _ => Stage::Closed,
            },
            State::Write(p,w) => match w.status() {
                WriteStatus::Pending => Stage::Writing(*p), WriteStatus::Complete => Stage::Flushing(*p),
                WriteStatus::Stopped => Stage::Closed,
            },
            State::RequestInput => Stage::RequestInput, State::ResponseInput => Stage::ResponseInput,
            State::ReceiptDecision(_) => Stage::ReceiptDecision, State::Done => Stage::Done, State::Closed => Stage::Closed,
        }
    }

    pub fn read_status(&self) -> (s: Option<ReadStatus>)
        requires self.valid(), ensures s == self.read_cut(),
    {
        match &self.state { State::Read(_,r) => Some(r.status()), _ => None }
    }

    pub fn remaining_write(&self) -> (n: Option<usize>)
        requires self.valid(),
        ensures n.is_some() == (self.stage() is Writing),
            n matches Some(k) ==> k == self.write_window() && 0 < k <= self.writer_wire().len() - self.prefix().len(),
    {
        match &self.state {
            State::Write(_, w) if matches!(w.status(), WriteStatus::Pending) => {
                proof { w.bounds(); }
                Some(w.pending().len())
            },
            _ => None,
        }
    }

    pub fn write(&mut self, event: Transfer<usize>) -> (bytes: Vec<u8>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_owner(old(self)),
            final(self).writer_wire() == old(self).writer_wire(), final(self).held_response() == old(self).held_response(),
            if let Stage::Writing(p) = old(self).stage() {
                &&& final(self).prefix() == old(self).prefix() + bytes@
                &&& bytes@ == old(self).writer_wire().subrange(old(self).prefix().len() as int, final(self).prefix().len() as int)
                &&& final(self).stage() == Stage::Writing(p) || final(self).stage() == Stage::Flushing(p) || final(self).stage() == Stage::Closed
                &&& (final(self).stage() is Flushing ==> final(self).prefix() == final(self).writer_wire())
                &&& (event is Stopped ==> bytes.len() == 0 && final(self).stage() == Stage::Closed)
                &&& (event is Interrupted ==> bytes.len() == 0 && *final(self) == *old(self))
                &&& if let Transfer::Progress(k) = event {
                    if 0 < k <= old(self).write_window() {
                        bytes.len() == k && final(self).stage() == if final(self).prefix().len() == final(self).writer_wire().len() {
                            Stage::Flushing(p) } else { Stage::Writing(p) }
                    } else { bytes.len() == 0 && final(self).stage() == Stage::Closed }
                } else { true }
            } else { bytes.len() == 0 && *final(self) == *old(self) },
    {
        let State::Write(_, w) = &mut self.state else { return Vec::new(); };
        if !matches!(w.status(), WriteStatus::Pending) { return Vec::new(); }
        proof { w.bounds(); }
        let part = w.advance(event);
        let mut bytes = Vec::new();
        bytes.extend_from_slice(part);
        proof { w.bounds(); }
        bytes
    }

    pub fn flush(&mut self, success: bool) -> (active: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_owner(old(self)),
            final(self).held_response() == old(self).held_response(),
            active == (old(self).stage() is Flushing),
            if let Stage::Flushing(p) = old(self).stage() {
                final(self).stage() == if !success { Stage::Closed } else { match p {
                    Phase::SecondFlight => if old(self).protected() { Stage::Reading(Phase::Request) } else { Stage::Closed },
                    Phase::Request => Stage::Reading(Phase::Response), Phase::Response => Stage::Reading(Phase::Receipt),
                    Phase::Receipt => Stage::Done,
                } }
            } else { *final(self) == *old(self) },
    {
        let Stage::Flushing(p) = self.status() else { return false; };
        self.state = if !success { State::Closed } else { match p {
            Phase::SecondFlight => if self.protected { State::Read(Phase::Request, FrameRead::new(Phase::Request)) } else { State::Closed },
            Phase::Request => State::Read(Phase::Response, FrameRead::new(Phase::Response)),
            Phase::Response => State::Read(Phase::Receipt, FrameRead::new(Phase::Receipt)),
            Phase::Receipt => State::Done,
        } };
        true
    }

    pub fn read(&mut self, event: Transfer<&[u8]>) -> (active: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_owner(old(self)),
            final(self).held_response() == old(self).held_response(),
            active == (old(self).read_cut() matches Some(ReadStatus::Need(_))),
            if let Some(ReadStatus::Need(n)) = old(self).read_cut() {
                match event {
                    Transfer::Stopped => final(self).stage() == Stage::Closed && final(self).prefix() == old(self).prefix(),
                    Transfer::Interrupted => *final(self) == *old(self),
                    Transfer::Progress(data) => if 0 < data.len() <= n {
                        final(self).prefix() == old(self).prefix() + data@
                            && final(self).read_cut() == Some(frame::cut(old(self).stage()->Reading_0, final(self).prefix()))
                    } else { final(self).stage() == Stage::Closed && final(self).prefix() == old(self).prefix() },
                }
            } else { *final(self) == *old(self) },
    {
        match &mut self.state { State::Read(_, r) => r.receive(event), _ => false }
    }

    pub fn receipt_decision(&mut self, attempted: bool) -> (active: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_owner(old(self)), active == (old(self).stage() is ReceiptDecision),
            if active {
                if attempted {
                    final(self).stage() == Stage::Writing(Phase::Receipt)
                        && final(self).writer_wire() == frame::frame(old(self).held_receipt().unwrap())
                } else { final(self).stage() == Stage::Closed }
            } else { *final(self) == *old(self) },
    {
        let State::ReceiptDecision(d) = &self.state else { return false; };
        if attempted {
            let mut body = Vec::new();
            body.extend_from_slice(d);
            self.state = State::Write(Phase::Receipt, FrameWrite::new(Phase::Receipt, body).unwrap());
        } else { self.state = State::Closed; }
        true
    }

    pub fn received<G: TrafficOracle, P: PublicProjection, H: Digest>(&mut self, sessions: &mut Sessions<G, P>) -> (active: bool)
        requires old(self).valid(), old(sessions).valid(),
        ensures final(self).valid(), final(self).same_owner(old(self)), same_handshake(old(sessions), final(sessions)),
            final(self).held_response() == old(self).held_response(),
            active == (old(self).read_cut() == Some(ReadStatus::Ready)),
            addressed(old(sessions).applications(), final(sessions).applications(), old(self).side(), old(self).id()),
            if !active {
                *final(self) == *old(self) && *final(sessions) == *old(sessions)
            } else {
                let body = old(self).prefix().skip(4);
                let ch = match old(self).stage() {
                    Stage::Reading(Phase::SecondFlight) => Input::InitiatorFinish,
                    Stage::Reading(Phase::Response) => Input::InitiatorReceive,
                    _ => Input::ResponderReceive,
                };
                if old(self).stage() == Stage::Reading(Phase::Receipt) {
                    &&& *final(sessions) == *old(sessions)
                    &&& final(self).stage() == if body == H::hash(old(self).held_response().unwrap()) { Stage::Done } else { Stage::Closed }
                } else if !old(sessions).ready_for(ch, old(self).id()) {
                    final(sessions).applications() == old(sessions).applications() && final(self).stage() == Stage::Closed
                } else {
                    let (call, input, output) = final(sessions).applications().last();
                    &&& final(sessions).applications() == old(sessions).applications().push((call, input, output))
                    &&& call == old(sessions).application_label(ch, old(self).id())
                    &&& match old(self).stage() {
                        Stage::Reading(Phase::SecondFlight) => {
                            &&& input matches In::Finish(f) && f.key@ == body.take(32) && f.tag@ == body.skip(32)
                            &&& final(self).stage() == if output is FinishOk { Stage::RequestInput } else { Stage::Closed }
                        },
                        Stage::Reading(Phase::Request) => input matches In::ReceiveRequest(v) && v@ == body
                            && output is Silent && final(self).stage() == Stage::ResponseInput,
                        Stage::Reading(Phase::Response) => {
                            &&& input matches In::ReceiveResponse(v) && v@ == body
                            &&& match output {
                                Out::Receipt(d) => final(self).held_receipt() == Some(d@) && final(self).stage() == Stage::ReceiptDecision,
                                _ => final(self).stage() == Stage::Closed,
                            }
                        },
                        _ => false,
                    }
                }
            },
    {
        let State::Read(phase, reader) = &mut self.state else { return false; };
        let Some(body) = reader.take() else { return false; };
        let p = *phase;
        self.state = State::Closed;
        let input = match p {
            Phase::SecondFlight => In::Finish(decode_second(&body)),
            Phase::Request => In::ReceiveRequest(body),
            Phase::Response => In::ReceiveResponse(body),
            Phase::Receipt => {
                let ciphertext = self.response.as_ref().unwrap();
                let d = H::digest(ciphertext);
                if equal_digest(&body, &d) { self.state = State::Done; }
                return true;
            },
        };
        if let Some(r) = sessions.application(self.id, input) {
            self.state = match (p, r.output) {
                (Phase::SecondFlight, Out::FinishOk) => State::RequestInput,
                // The game supplies no responder-receive acknowledgement. A subsequent
                // send must be supplied separately by the protected completion source.
                (Phase::Request, Out::Silent) => State::ResponseInput,
                (Phase::Response, Out::Receipt(d)) => State::ReceiptDecision(d),
                _ => State::Closed,
            };
        }
        true
    }

    pub fn seal<G: TrafficOracle, P: PublicProjection>(
        &mut self, sessions: &mut Sessions<G,P>, plaintext: Vec<u8>, use_original: bool,
    ) -> (active: bool)
        requires old(self).valid(), old(sessions).valid(),
        ensures final(self).valid(), final(self).same_owner(old(self)), same_handshake(old(sessions), final(sessions)),
            active == (old(self).stage() is RequestInput || old(self).stage() is ResponseInput),
            addressed(old(sessions).applications(), final(sessions).applications(), old(self).side(), old(self).id()),
            if !active {
                *final(self) == *old(self) && *final(sessions) == *old(sessions)
            } else {
                let request = old(self).stage() is RequestInput;
                let ch = if request { Input::InitiatorSend } else { Input::ResponderSend };
                let phase = if request { Phase::Request } else { Phase::Response };
                if !send_length(request, plaintext.len() as nat) || !old(sessions).ready_for(ch, old(self).id()) {
                    final(sessions).applications() == old(sessions).applications() && final(self).stage() == Stage::Closed
                } else {
                    let (call,input,output) = final(sessions).applications().last();
                    &&& final(sessions).applications() == old(sessions).applications().push((call,input,output))
                    &&& call == old(sessions).application_label(ch, old(self).id())
                    &&& input == if request { In::Request(plaintext, use_original) } else { In::Response(plaintext, use_original) }
                    &&& match output {
                        Out::Ciphertext(bytes) if frame::record_length(phase, bytes.len() as int) => {
                            &&& final(self).stage() == Stage::Writing(phase)
                            &&& final(self).writer_wire() == frame::frame(bytes@) && final(self).prefix().len() == 0
                            &&& (!request ==> final(self).held_response() == Some(bytes@))
                        }
                        _ => final(self).stage() == Stage::Closed,
                    }
                }
            },
    {
        let n = plaintext.len();
        let (phase, input) = match self.state {
            State::RequestInput => (Phase::Request, In::Request(plaintext,use_original)),
            State::ResponseInput => (Phase::Response, In::Response(plaintext,use_original)),
            _ => return false,
        };
        self.state = State::Closed;
        let good_input = match phase {
            Phase::Request => n >= 9 && n <= frame::REQUEST_BODY + 9,
            _ => n >= 10 && n <= frame::RESPONSE_BODY + 10,
        };
        if !good_input { return true; }
        if let Some(result) = sessions.application(self.id, input) {
            if let Out::Ciphertext(bytes) = result.output {
                if !viable_cipher(phase, bytes.len()) { return true; }
                if matches!(phase, Phase::Response) {
                    let mut retained = Vec::new();
                    retained.extend_from_slice(&bytes);
                    self.response = Some(retained);
                }
                if let Some(w) = FrameWrite::new(phase,bytes) {
                    assert(self.side != read_side(phase));
                    assert(self.protected);
                    assert(phase == Phase::Response ==> (self.response matches Some(v) && w.wire() == frame::frame(v@)));
                    self.state = State::Write(phase,w);
                    assert(self.valid());
                }
            }
        }
        true
    }
}
}
