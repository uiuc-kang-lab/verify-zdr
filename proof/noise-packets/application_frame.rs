//! Application-phase frame cursors for the selected, measured Noise configuration.
#[path = "../../tee/boundary/src/offer.rs"]
mod offer;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Phase { SecondFlight, Request, Response, Receipt }

pub enum Transfer<T> { Progress(T), Interrupted, Stopped }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadStatus { Need(usize), FrameError, RecordLength, Ready, Taken, Stopped }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WriteStatus { Pending, Complete, Stopped }

pub const REQUEST_BODY: usize = 16 * 1024 + 8;
pub const RESPONSE_BODY: usize = 60 * 1024;

pub open spec fn frame_cap(p: Phase) -> nat {
    match p { Phase::SecondFlight => 48, Phase::Receipt => 32, _ => offer::MAX_APPLICATION as nat + 26 }
}

pub open spec fn record_length(p: Phase, n: int) -> bool {
    match p {
        Phase::SecondFlight => n == 48,
        Phase::Request => 25 <= n <= REQUEST_BODY + 25,
        Phase::Response => 26 <= n <= RESPONSE_BODY + 26,
        Phase::Receipt => n == 32,
    }
}

fn cap(p: Phase) -> (n: usize)
    ensures n == frame_cap(p),
{
    match p { Phase::SecondFlight => 48, Phase::Receipt => 32, _ => offer::MAX_APPLICATION as usize + 26 }
}

fn eligible(p: Phase, n: usize) -> (b: bool)
    ensures b == record_length(p, n as int),
{
    match p {
        Phase::SecondFlight => n == 48,
        Phase::Request => n >= 25 && n <= REQUEST_BODY + 25,
        Phase::Response => n >= 26 && n <= RESPONSE_BODY + 26,
        Phase::Receipt => n == 32,
    }
}

pub open spec fn frame(body: Seq<u8>) -> Seq<u8> {
    offer::word_bytes(body.len() as u32) + body
}

pub open spec fn cut(p: Phase, wire: Seq<u8>) -> ReadStatus {
    if wire.len() < 4 { ReadStatus::Need((4 - wire.len()) as usize) } else {
        let n = offer::word(wire, 0);
        if n < 1 || n > frame_cap(p) { ReadStatus::FrameError }
        else if wire.len() < 4 + n { ReadStatus::Need((4 + n - wire.len()) as usize) }
        else if wire.len() != 4 + n || !record_length(p, n) { ReadStatus::RecordLength }
        else { ReadStatus::Ready }
    }
}

pub struct FrameRead {
    phase: Phase,
    bytes: Vec<u8>,
    stopped: bool,
    taken: bool,
    past: Ghost<Seq<u8>>,
}

impl FrameRead {
    pub closed spec fn phase(&self) -> Phase { self.phase }
    pub closed spec fn prefix(&self) -> Seq<u8> { if self.taken { self.past@ } else { self.bytes@ } }
    pub closed spec fn valid(&self) -> bool {
        self.prefix().len() <= 4 + frame_cap(self.phase)
            && (self.taken ==> self.bytes.len() == 0 && cut(self.phase, self.past@) == ReadStatus::Ready)
    }
    pub closed spec fn state(&self) -> ReadStatus {
        if self.taken { ReadStatus::Taken } else if self.stopped { ReadStatus::Stopped }
        else { cut(self.phase, self.prefix()) }
    }

    pub proof fn bounds(&self)
        requires self.valid(),
        ensures self.prefix().len() <= 4 + frame_cap(self.phase()),
            self.state() is Ready || self.state() is Taken ==> {
                &&& self.prefix().len() == 4 + offer::word(self.prefix(), 0)
                &&& record_length(self.phase(), self.prefix().len() - 4)
            },
    {}

    pub fn new(phase: Phase) -> (r: Self)
        ensures r.valid(), r.phase() == phase, r.prefix() == Seq::<u8>::empty(), r.state() == ReadStatus::Need(4),
    {
        Self { phase, bytes: Vec::new(), stopped: false, taken: false, past: Ghost(Seq::empty()) }
    }

    pub fn status(&self) -> (state: ReadStatus)
        requires self.valid(),
        ensures state == self.state(),
    {
        if self.taken { return ReadStatus::Taken; }
        if self.stopped { return ReadStatus::Stopped; }
        let n = self.bytes.len();
        if n < 4 { return ReadStatus::Need(4 - n); }
        let declared = offer::read_word(&self.bytes, 0) as usize;
        if declared == 0 || declared > cap(self.phase) { return ReadStatus::FrameError; }
        if n < 4 + declared { return ReadStatus::Need(4 + declared - n); }
        if n != 4 + declared || !eligible(self.phase, declared) { return ReadStatus::RecordLength; }
        ReadStatus::Ready
    }

    pub fn receive(&mut self, delivery: Transfer<&[u8]>) -> (active: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).phase() == old(self).phase(),
            active == (old(self).state() is Need),
            if old(self).state() is Need {
                let n = old(self).state()->Need_0;
                match delivery {
                    Transfer::Stopped => final(self).prefix() == old(self).prefix() && final(self).state() == ReadStatus::Stopped,
                    Transfer::Interrupted => *final(self) == *old(self),
                    Transfer::Progress(data) => if 0 < data.len() <= n {
                        &&& final(self).prefix() == old(self).prefix() + data@
                        &&& final(self).state() == cut(old(self).phase(), old(self).prefix() + data@)
                    } else { final(self).prefix() == old(self).prefix() && final(self).state() == ReadStatus::Stopped },
                }
            } else { *final(self) == *old(self) },
    {
        let ReadStatus::Need(n) = self.status() else { return false; };
        match delivery {
            Transfer::Interrupted => {},
            Transfer::Stopped => self.stopped = true,
            Transfer::Progress(data) => {
                if data.is_empty() || data.len() > n { self.stopped = true; }
                else { self.bytes.extend_from_slice(data); }
            }
        }
        true
    }

    pub fn take(&mut self) -> (out: Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).phase() == old(self).phase(), final(self).prefix() == old(self).prefix(),
            out.is_some() == (old(self).state() is Ready),
            match out {
                Some(body) => final(self).state() == ReadStatus::Taken && body@ == old(self).prefix().skip(4)
                    && record_length(old(self).phase(), body.len() as int) && old(self).prefix() == frame(body@),
                None => *final(self) == *old(self),
            },
    {
        if !matches!(self.status(), ReadStatus::Ready) { return None; }
        let ghost wire = self.bytes@;
        let ghost body = wire.skip(4);
        let n = offer::read_word(&self.bytes, 0);
        assert(n as int == body.len());
        proof { offer::canonical_word(wire.take(4), n); }
        assert(wire.take(4) + body =~= wire);
        self.past = Ghost(wire);
        let body = self.bytes.split_off(4);
        self.bytes = Vec::new();
        self.taken = true;
        Some(body)
    }
}

pub struct FrameWrite { phase: Phase, bytes: Vec<u8>, sent: usize, stopped: bool }

impl FrameWrite {
    pub closed spec fn phase(&self) -> Phase { self.phase }
    pub closed spec fn wire(&self) -> Seq<u8> { self.bytes@ }
    pub closed spec fn cursor(&self) -> nat { self.sent as nat }
    pub open spec fn prefix(&self) -> Seq<u8> { self.wire().take(self.cursor() as int) }
    pub open spec fn limit(&self) -> int { if self.cursor() < 4 { 4 } else { self.wire().len() as int } }
    pub closed spec fn state(&self) -> WriteStatus {
        if self.stopped { WriteStatus::Stopped } else if self.cursor() == self.wire().len() { WriteStatus::Complete }
        else { WriteStatus::Pending }
    }
    pub closed spec fn valid(&self) -> bool {
        let body = self.wire().skip(4);
        &&& self.wire().len() >= 4
        &&& self.wire() == frame(body) && record_length(self.phase(), body.len() as int)
        &&& self.cursor() <= self.wire().len() <= 4 + frame_cap(self.phase())
    }

    pub proof fn bounds(&self)
        requires self.valid(),
        ensures self.prefix().len() == self.cursor(), self.cursor() <= self.wire().len() <= 4 + frame_cap(self.phase()),
            self.state() is Pending ==> self.cursor() < self.limit() <= self.wire().len(),
            self.state() is Complete ==> self.prefix() == self.wire(),
    {
        if self.state() is Complete { assert(self.prefix() =~= self.wire()); }
    }

    pub fn new(phase: Phase, payload: Vec<u8>) -> (out: Option<Self>)
        ensures out.is_some() == record_length(phase, payload.len() as int),
            out matches Some(w) ==> w.valid() && w.phase() == phase && w.wire() == frame(payload@)
                && w.cursor() == 0 && w.prefix().len() == 0 && w.state() == WriteStatus::Pending,
    {
        if !eligible(phase, payload.len()) { return None; }
        let mut header = [0u8; 4];
        offer::write_word(&mut header, 0, payload.len() as u32);
        assert(header@.subrange(0, 4) =~= header@);
        let mut bytes = Vec::with_capacity(4 + payload.len());
        bytes.extend_from_slice(&header);
        assert(bytes@ =~= header@);
        let ghost content = payload@;
        let mut body = payload;
        bytes.append(&mut body);
        assert(bytes@ == frame(content));
        assert(bytes@.skip(4) =~= content);
        Some(Self { phase, bytes, sent: 0, stopped: false })
    }

    pub fn status(&self) -> (s: WriteStatus)
        requires self.valid(),
        ensures s == self.state(),
    {
        if self.stopped { WriteStatus::Stopped } else if self.sent == self.bytes.len() { WriteStatus::Complete }
        else { WriteStatus::Pending }
    }

    pub fn pending(&self) -> (pending: &[u8])
        requires self.valid(),
        ensures pending@ == if self.state() is Pending { self.wire().subrange(self.cursor() as int, self.limit()) }
                            else { Seq::empty() },
    {
        if !matches!(self.status(), WriteStatus::Pending) { return &[]; }
        let limit = if self.sent < 4 { 4 } else { self.bytes.len() };
        &self.bytes[self.sent..limit]
    }

    pub fn advance(&mut self, result: Transfer<usize>) -> (accepted: &[u8])
        requires old(self).valid(),
        ensures final(self).valid(), final(self).phase() == old(self).phase(), final(self).wire() == old(self).wire(),
            final(self).prefix() == old(self).prefix() + accepted@,
            accepted@ == old(self).wire().subrange(old(self).cursor() as int, final(self).cursor() as int),
            if old(self).state() is Pending {
                match result {
                    Transfer::Interrupted => *final(self) == *old(self),
                    Transfer::Stopped => final(self).state() == WriteStatus::Stopped && accepted.len() == 0,
                    Transfer::Progress(k) => if 0 < k <= old(self).limit() - old(self).cursor() {
                        &&& accepted.len() == k && final(self).cursor() == old(self).cursor() + k
                        &&& final(self).state() == if final(self).cursor() == old(self).wire().len() {
                            WriteStatus::Complete } else { WriteStatus::Pending }
                    } else { final(self).state() == WriteStatus::Stopped && accepted.len() == 0 },
                }
            } else { *final(self) == *old(self) },
    {
        let start = self.sent;
        if matches!(self.status(), WriteStatus::Pending) {
            match result {
                Transfer::Interrupted => {},
                Transfer::Stopped => self.stopped = true,
                Transfer::Progress(k) => {
                    let limit = if start < 4 { 4 } else { self.bytes.len() };
                    if k == 0 || k > limit - start { self.stopped = true; } else { self.sent += k; }
                }
            }
        }
        assert(self.prefix() =~= old(self).prefix() + self.wire().subrange(start as int, self.sent as int));
        &self.bytes[start..self.sent]
    }
}
}
