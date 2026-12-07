//! Bounded stream-to-oracle adapter for the responder's first Noise message.
#[path = "flight_history.rs"]
pub mod flight_history;
use flight_history::{FirstFlight, FirstResult, FlightHistory, HandshakeOracle, PublicProjection, Routed};
use flight_history::query_driver as schedule;
use vstd::prelude::*;

verus! {

pub open spec fn encoded(flight: FirstFlight) -> Seq<u8> {
    seq![0u8, 0u8, 0u8, 48u8] + flight.key@ + flight.tag@
}

// Positive transfer, retryable interruption, or terminal zero/error.
pub enum Transfer<T> { Progress(T), Interrupted, Stopped }

// Only a successful initiator output can create an outgoing cursor.
pub enum StartWrite { Refused, Silent(schedule::Call), Published(schedule::Call, FirstWrite) }

pub struct FirstWrite {
    frame: [u8; 52],
    sent: usize,
}

impl FirstWrite {
    pub closed spec fn wire(&self) -> Seq<u8> { self.frame@ }
    pub closed spec fn cursor(&self) -> nat { self.sent as nat }
    pub open spec fn limit(&self) -> int { if self.cursor() < 4 { 4 } else { 52 } }

    pub fn publish<G: HandshakeOracle, P: PublicProjection>(
        history: &mut FlightHistory<G, P>, attempt: usize,
    ) -> (result: StartWrite)
        requires old(history).valid(),
        ensures final(history).valid(), final(history).exchanges() == old(history).exchanges(),
            (result is Refused) == !old(history).permitted(schedule::Input::InitiatorFirst, attempt),
            match result {
                StartWrite::Published(call, writer) => {
                    let output = final(history).outputs().last();
                    &&& final(history).outputs() == old(history).outputs().push(output)
                    &&& call == output.0 && call.channel == schedule::Input::InitiatorFirst && call.session == attempt
                    &&& writer.cursor() == 0 && writer.wire() == encoded(output.1)
                }
                StartWrite::Silent(call) => final(history).outputs() == old(history).outputs()
                    && call.channel == schedule::Input::InitiatorFirst && call.session == attempt,
                StartWrite::Refused => final(history).outputs() == old(history).outputs(),
            },
    {
        let (call, packet) = match history.first(attempt) {
            FirstResult::Refused => return StartWrite::Refused,
            FirstResult::Silent(call) => return StartWrite::Silent(call),
            FirstResult::Published(call, packet) => (call, packet),
        };
        let mut frame = [0; 52];
        frame[3] = 48;
        frame[4..36].copy_from_slice(&packet.key);
        frame[36..52].copy_from_slice(&packet.tag);
        assert(frame@ =~= encoded(packet));
        StartWrite::Published(call, FirstWrite { frame, sent: 0 })
    }

    pub fn pending(&self) -> (suffix: &[u8])
        requires self.cursor() <= 52,
        ensures suffix@ == self.wire().subrange(self.cursor() as int, self.limit()),
    {
        let end = if self.sent < 4 { 4 } else { 52 };
        &self.frame[self.sent..end]
    }

    pub fn written(mut self, result: Transfer<usize>) -> (next: Option<Self>)
        requires self.cursor() < 52,
            result matches Transfer::Progress(k) ==> 0 < k <= self.limit() - self.cursor(),
        ensures match result {
            Transfer::Stopped => next.is_none(),
            Transfer::Interrupted => next == Some(self),
            Transfer::Progress(k) => {
                let w = next.unwrap();
                &&& next.is_some() && w.wire() == self.wire()
                &&& w.cursor() == self.cursor() + k <= 52
                &&& w.wire().take(w.cursor() as int) == self.wire().take(self.cursor() as int)
                    + self.wire().subrange(self.cursor() as int, self.cursor() + k)
            }
        },
    {
        match result {
            Transfer::Stopped => None,
            Transfer::Interrupted => Some(self),
            Transfer::Progress(count) => {
                let ghost start = self.cursor() as int;
                self.sent += count;
                assert(self.wire().take(self.cursor() as int) =~= self.wire().take(start)
                    + self.wire().subrange(start, self.cursor() as int));
                Some(self)
            }
        }
    }
}

pub open spec fn declared(w: Seq<u8>) -> int
    recommends w.len() >= 4,
{
    w[0] as int * 16777216 + w[1] as int * 65536 + w[2] as int * 256 + w[3] as int
}

// A completed frame can still be too short for Started::finish.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ReadCut { Need(usize), InvalidHeader, Complete }

pub open spec fn cut(w: Seq<u8>) -> ReadCut {
    if w.len() < 4 {
        ReadCut::Need((4 - w.len()) as usize)
    } else if declared(w) < 1 || declared(w) > 48 {
        ReadCut::InvalidHeader
    } else if w.len() < 4 + declared(w) {
        ReadCut::Need((4 + declared(w) - w.len()) as usize)
    } else {
        ReadCut::Complete
    }
}

pub struct FirstRead {
    context: usize,
    bytes: Vec<u8>,
}

impl FirstRead {
    pub closed spec fn context(&self) -> usize { self.context }
    pub closed spec fn wire(&self) -> Seq<u8> { self.bytes@ }

    pub open spec fn valid(&self) -> bool {
        ||| self.wire().len() <= 4
        ||| 1 <= declared(self.wire()) <= 48 && self.wire().len() <= 4 + declared(self.wire())
    }

    pub fn new(context: usize) -> (s: Self)
        ensures s.valid(), s.context() == context, s.wire() == Seq::<u8>::empty(),
    {
        Self { context, bytes: Vec::new() }
    }

    pub fn status(&self) -> (c: ReadCut)
        requires self.valid(),
        ensures c == cut(self.wire()),
    {
        let n = self.bytes.len();
        if n < 4 { return ReadCut::Need(4 - n); }
        let size = self.bytes[3] as usize;
        if self.bytes[0] != 0 || self.bytes[1] != 0 || self.bytes[2] != 0
            || size == 0 || size > 48 {
            return ReadCut::InvalidHeader;
        }
        if n < 4 + size { ReadCut::Need(4 + size - n) } else { ReadCut::Complete }
    }

    pub fn received(mut self, result: Transfer<&[u8]>) -> (next: Option<Self>)
        requires self.valid(), cut(self.wire()) is Need,
            result matches Transfer::Progress(chunk) ==>
                chunk.len() > 0 && (cut(self.wire()) matches ReadCut::Need(n) && chunk.len() <= n),
        ensures match result {
            Transfer::Stopped => next.is_none(),
            Transfer::Interrupted => next == Some(self),
            Transfer::Progress(chunk) => {
                let r = next.unwrap();
                &&& next.is_some() && r.valid() && r.context() == self.context()
                &&& r.wire() == self.wire() + chunk@
            }
        },
    {
        match result {
            Transfer::Stopped => None,
            Transfer::Interrupted => Some(self),
            Transfer::Progress(chunk) => { self.append(chunk); Some(self) }
        }
    }

    // One positive socket transfer, bounded by the current native read request.
    fn append(&mut self, chunk: &[u8])
        requires old(self).valid(), chunk.len() > 0,
            cut(old(self).wire()) matches ReadCut::Need(n) && chunk.len() <= n,
        ensures final(self).valid(), final(self).context() == old(self).context(),
            final(self).wire() == old(self).wire() + chunk@,
    {
        let mut i = 0;
        while i < chunk.len()
            invariant i <= chunk.len(), self.context == old(self).context,
                self.bytes@ == old(self).wire() + chunk@.take(i as int),
            decreases chunk.len() - i,
        {
            self.bytes.push(chunk[i]);
            proof {
                assert(self.bytes@ =~= old(self).wire() + chunk@.take(i as int + 1));
            }
            i += 1;
        }
        assert(self.bytes@ =~= old(self).wire() + chunk@);
        proof {
            if old(self).wire().len() >= 4 {
                assert(self.bytes@[0] == old(self).wire()[0]);
                assert(self.bytes@[1] == old(self).wire()[1]);
                assert(self.bytes@[2] == old(self).wire()[2]);
                assert(self.bytes@[3] == old(self).wire()[3]);
            }
        }
    }

    // Borrow history only at dispatch. Other sessions can publish between transfers
    // and after the final transfer, before this worker enters the handshake.
    pub fn dispatch<G: HandshakeOracle, P: PublicProjection>(
        self, history: &mut FlightHistory<G, P>,
    ) -> (decision: Option<Routed<G::Reply>>)
        requires self.valid(), old(history).valid(),
        ensures final(history).valid(), final(history).outputs() == old(history).outputs(),
            (self.wire().len() != 52 ==> *final(history) == *old(history)),
            decision.is_some() == (self.wire().len() == 52
                && old(history).permitted(schedule::Input::ResponderFlight, self.context())),
            match decision {
                None => final(history).exchanges() == old(history).exchanges(),
                Some(r) => {
                    let e = final(history).exchanges().last();
                    &&& final(history).exchanges() == old(history).exchanges().push(e)
                    &&& e.0 == r.call && e.2 == r.reply
                    &&& r.call.context == self.context() && r.call.channel == schedule::Input::ResponderFlight
                    &&& declared(self.wire()) == 48
                    &&& e.1.key@ == self.wire().subrange(4, 36)
                    &&& e.1.tag@ == self.wire().subrange(36, 52)
                    &&& r.matched == flight_history::member::<P>(old(history).outputs(), self.context(), e.1.key)
                }
            },
    {
        if self.bytes.len() != 52 { return None; }
        let peer = FirstFlight { key: self.field::<32>(4), tag: self.field::<16>(36) };
        history.responder(self.context, peer)
    }

    fn field<const N: usize>(&self, start: usize) -> (field: [u8; N])
        requires start as int + N <= self.bytes.len(),
        ensures field@ == self.wire().subrange(start as int, start as int + N),
    {
        let mut field = [0; N];
        let mut i = 0;
        while i < N
            invariant i <= N, start as int + N <= self.bytes.len(),
                forall|j: int| 0 <= j < i ==> field@[j] == self.bytes@[start + j],
            decreases N - i,
        {
            field[i] = self.bytes[start + i];
            i += 1;
        }
        assert(field@ =~= self.wire().subrange(start as int, start as int + N));
        field
    }
}
}
