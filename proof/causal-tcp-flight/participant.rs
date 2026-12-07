pub mod causal_participant {
use vstd::prelude::*;
use crate::{generated_flight::{self, Flight}, noise_nk::Primitives, observer::Route};

verus! {
pub struct Stream { flight: Flight, stopped: bool }
#[derive(Debug, PartialEq, Eq)]
pub enum Chunk { Data(Vec<u8>), Done, Stopped, Invalid }

pub open spec fn valid_frame(first: Seq<u8>) -> bool {
    first.len() == 52 && crate::offer::word(first, 0) == 48
}

pub fn accept<P: Primitives>(p: &mut P, s: &[u8;32], e: &[u8;32], b: &[u8;32],
                             first: &[u8], owner: Route) -> (result: Option<Stream>)
    ensures
        result.is_some() == (valid_frame(first@) &&
            generated_flight::make::<P>(s@,e@,b@,first@.subrange(4,52)).is_some()),
        result.is_some() ==> {
            let stream = result.unwrap();
            &&& stream.wire() == generated_flight::framed(
                generated_flight::make::<P>(s@,e@,b@,first@.subrange(4,52)).unwrap())
            &&& stream.owner() == owner
            &&& stream.at() == 0 && !stream.halted()
        },
{
    if first.len() != 52 || crate::offer::read_word(first, 0) != 48 { return None; }
    let body = &first[4..];
    match generated_flight::generate(p,s,e,b,body,owner) {
        None => None, Some(flight) => Some(Stream { flight, stopped: false }),
    }
}

impl Stream {
    pub closed spec fn owner(&self) -> Route { self.flight.owner() }
    pub closed spec fn wire(&self) -> Seq<u8> { self.flight.bytes() }
    pub closed spec fn at(&self) -> nat { self.flight.sent() }
    pub closed spec fn halted(&self) -> bool { self.stopped }

    pub fn stop(&mut self)
        ensures final(self).halted(), final(self).wire() == old(self).wire(),
                final(self).owner() == old(self).owner(), final(self).at() == old(self).at(),
    { self.stopped = true; }

    pub fn take(&mut self, demand: usize) -> (out: Chunk)
        requires old(self).at() <= 52,
        ensures
            final(self).at() <= 52, final(self).wire() == old(self).wire(),
            final(self).owner() == old(self).owner(), final(self).halted() == old(self).halted(),
            match out {
                Chunk::Stopped => old(self).halted() && final(self).at() == old(self).at(),
                Chunk::Invalid => !old(self).halted() && demand == 0 && final(self).at() == old(self).at(),
                Chunk::Done => !old(self).halted() && demand > 0 && old(self).at() == 52 && final(self).at() == 52,
                Chunk::Data(bytes) => {
                    &&& !old(self).halted() && demand > 0 && old(self).at() < 52
                    &&& final(self).at() == if old(self).at() + demand < 52 { old(self).at() + demand } else { 52 }
                    &&& bytes@ == old(self).wire().subrange(old(self).at() as int, final(self).at() as int)
                    &&& bytes.len() == final(self).at() - old(self).at()
                },
            },
    {
        if self.stopped { return Chunk::Stopped; }
        if demand == 0 { return Chunk::Invalid; }
        let at = self.flight.position();
        if at == 52 { return Chunk::Done; }
        let count = if demand < 52-at { demand } else { 52-at };
        proof { self.flight.frame_width(); }
        let bytes = self.flight.fragment(count);
        self.flight.consume(count);
        Chunk::Data(bytes)
    }
}
}
}
