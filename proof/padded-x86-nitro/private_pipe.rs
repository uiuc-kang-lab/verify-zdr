// A protected collector buffers pipe reads until EOF and successful client exit.
use vstd::prelude::*;

verus! {

pub struct Channel {
    pub body: Seq<u8>,
    pub sent: nat,
    pub pending: Seq<u8>,
    pub buffered: Seq<u8>,
    pub closed: bool,
    pub eof: bool,
    pub exit: Option<bool>,
    pub delivered: bool,
}

pub open spec fn coherent(c: Channel) -> bool {
    &&& c.sent <= c.body.len()
    &&& c.buffered + c.pending == c.body.take(c.sent as int)
    &&& c.eof ==> c.closed && c.pending.len() == 0
    &&& c.exit == Some(true) ==> c.closed && c.sent == c.body.len()
    &&& c.delivered ==> c.eof && c.exit == Some(true)
}

pub enum Event {
    Write(Seq<u8>, nat), Read(nat), Close, Eof, Exit(bool), Poll,
}

pub open spec fn allowed(c: Channel, e: Event) -> bool {
    match e {
        Event::Write(offered, count) => !c.closed && offered.len() > 0
            && offered == c.body.skip(c.sent as int) && count <= offered.len(),
        Event::Read(n) => !c.eof && 0 < n <= c.pending.len(),
        Event::Close => !c.closed,
        Event::Eof => !c.eof && c.closed && c.pending.len() == 0,
        Event::Exit(ok) => c.exit.is_none() && c.closed && (ok ==> c.sent == c.body.len()),
        Event::Poll => true,
    }
}

pub open spec fn ready(c: Channel) -> bool {
    c.eof && c.exit == Some(true) && !c.delivered
}

pub open spec fn step(c: Channel, e: Event) -> Channel {
    match e {
        Event::Write(bytes, n) => Channel { sent: c.sent+n, pending: c.pending+bytes.take(n as int), ..c },
        Event::Read(n) => Channel { buffered: c.buffered+c.pending.take(n as int),
                                   pending: c.pending.skip(n as int), ..c },
        Event::Close => Channel { closed: true, ..c },
        Event::Eof => Channel { eof: true, ..c },
        Event::Exit(ok) => Channel { exit: Some(ok), ..c },
        Event::Poll => Channel { delivered: c.delivered || ready(c), ..c },
    }
}

pub open spec fn answer(c: Channel, e: Event) -> Option<Seq<u8>> {
    if e == Event::Poll && ready(c) { Some(c.buffered) } else { None }
}

pub proof fn local_return(c: Channel, e: Event)
    requires coherent(c), allowed(c,e),
    ensures coherent(step(c,e)), step(c,e).body == c.body,
        answer(c,e) == (if e == Event::Poll && ready(c) { Some(c.body) } else { None }),
        step(c,e).delivered == (c.delivered || answer(c,e).is_some()),
{
    match e {
        Event::Write(bytes,n) => {
            assert(c.body.take(c.sent as int) + bytes.take(n as int) =~=
                   c.body.take((c.sent+n) as int));
            assert(step(c,e).buffered + step(c,e).pending =~=
                   (c.buffered+c.pending) + bytes.take(n as int));
        },
        Event::Read(n) => {
            assert(step(c,e).buffered + step(c,e).pending =~= c.buffered+c.pending);
        },
        Event::Poll if ready(c) => {
            assert(c.body.take(c.sent as int) =~= c.body);
            assert(c.buffered+c.pending =~= c.buffered);
        },
        _ => {},
    }
}

// Reads and writes arrive with physical pipe identities. Polls name private seats.
// A single immutable registration maps each enrolled pipe to a distinct seat.
pub enum Route { Pipe(nat), Seat(nat) }
pub struct Input { pub source: Route, pub event: Event }
pub type World = Map<nat,Channel>;

pub open spec fn enrolled(reg: Map<nat,nat>, w: World) -> bool {
    &&& forall|p:nat| reg.contains_key(p) ==> w.contains_key(#[trigger] reg[p])
    &&& forall|p:nat,q:nat| reg.contains_key(p) && reg.contains_key(q) && reg[p]==reg[q] ==> p==q
    &&& forall|s:nat| w.contains_key(s) ==> coherent(#[trigger] w[s])
}

pub open spec fn route(reg: Map<nat,nat>, i: Input) -> Option<nat> {
    match i.source {
        Route::Pipe(p) => if reg.contains_key(p) && i.event != Event::Poll { Some(reg[p]) } else { None },
        Route::Seat(s) => if i.event == Event::Poll { Some(s) } else { None },
    }
}

pub proof fn addressed_return(reg: Map<nat,nat>, w: World, i: Input, seat: nat)
    requires enrolled(reg,w), route(reg,i)==Some(seat), w.contains_key(seat), allowed(w[seat],i.event),
    ensures ({
        let next = w.insert(seat,step(w[seat],i.event));
        &&& enrolled(reg,next)
        &&& forall|other:nat| other != seat && w.contains_key(other) ==> next[other]==w[other]
        &&& match answer(w[seat],i.event) {
            Some(bytes) => i.source==Route::Seat(seat) && bytes==w[seat].body
                && !w[seat].delivered && next[seat].delivered,
            None => next[seat].delivered==w[seat].delivered,
        }
    }),
{
    local_return(w[seat],i.event);
    match i.source { Route::Pipe(_) => {}, Route::Seat(_) => {} }
}


pub struct Collector {
    seat: u64,
    buffer: Vec<u8>,
    eof: bool,
    exit: Option<bool>,
    delivered: bool,
}

impl Collector {
    pub closed spec fn matches(&self, seat: u64, c: Channel) -> bool {
        &&& self.seat == seat
        &&& self.buffer@ == (if c.delivered { Seq::empty() } else { c.buffered })
        &&& self.eof == c.eof
        &&& self.exit == c.exit
        &&& self.delivered == c.delivered
    }

    pub fn open(seat: u64) -> (out: Self)
        ensures forall|body: Seq<u8>| out.matches(seat, #[trigger] fresh(body)),
    {
        Collector {seat, buffer: Vec::new(), eof: false, exit: None, delivered: false}
    }

    pub fn read(&mut self, chunk: &[u8], Ghost(seat): Ghost<u64>, Ghost(c): Ghost<Channel>)
        requires coherent(c), old(self).matches(seat,c),
            allowed(c,Event::Read(chunk@.len())), chunk@ == c.pending.take(chunk@.len() as int),
            c.buffered.len()+chunk@.len() <= usize::MAX,
        ensures final(self).matches(seat,step(c,Event::Read(chunk@.len()))),
    {
        let mut i = 0usize;
        while i < chunk.len()
            invariant i <= chunk.len(), self.buffer@ == c.buffered + chunk@.take(i as int),
            decreases chunk.len()-i,
        {
            proof { assert(chunk@.take(i as int).push(chunk[i as int]) =~= chunk@.take(i+1)); }
            self.buffer.push(chunk[i]);
            i += 1;
        }
        proof { assert(chunk@.take(i as int) =~= chunk@); }
    }

    pub fn end_of_file(&mut self, Ghost(seat): Ghost<u64>, Ghost(c): Ghost<Channel>)
        requires old(self).matches(seat,c), allowed(c,Event::Eof),
        ensures final(self).matches(seat,step(c,Event::Eof)),
    { self.eof = true; }

    fn exited(&mut self, ok: bool, Ghost(seat): Ghost<u64>, Ghost(c): Ghost<Channel>)
        requires old(self).matches(seat,c), allowed(c,Event::Exit(ok)),
        ensures final(self).matches(seat,step(c,Event::Exit(ok))),
    { self.exit = Some(ok); }

    // The monitor associates this flag with the enrolled process and observes
    // the caller of stream close. A missing observation fails closed.
    pub fn observed_exit(&mut self, status: i32, completed_stream_close: bool,
                         Ghost(seat): Ghost<u64>, Ghost(c): Ghost<Channel>)
        requires old(self).matches(seat,c), c.exit.is_none(), c.closed,
            completed_stream_close ==> c.sent == c.body.len(),
        ensures ({
            let qualified = status == 0 && completed_stream_close;
            &&& final(self).matches(seat,step(c,Event::Exit(qualified)))
            &&& allowed(c,Event::Exit(qualified))
        }),
    {
        self.exited(status == 0 && completed_stream_close, Ghost(seat), Ghost(c));
    }

    pub fn poll(&mut self, requested: u64, Ghost(seat): Ghost<u64>, Ghost(c): Ghost<Channel>)
        -> (out: Option<Vec<u8>>)
        requires coherent(c), old(self).matches(seat,c),
        ensures final(self).matches(seat,if requested==seat {step(c,Event::Poll)} else {c}),
            match out {
                Some(bytes) => requested==seat && ready(c) && bytes@==c.body,
                None => requested!=seat || !ready(c),
            },
    {
        if self.seat==requested && self.eof && self.exit==Some(true) && !self.delivered {
            proof { local_return(c,Event::Poll); }
            self.delivered = true;
            let mut bytes = Vec::new();
            core::mem::swap(&mut self.buffer, &mut bytes);
            Some(bytes)
        } else { None }
    }
}

pub open spec fn fresh(body: Seq<u8>) -> Channel {
    Channel { body, sent:0, pending:Seq::empty(), buffered:Seq::empty(), closed:false,
              eof:false, exit:None, delivered:false }
}

pub proof fn start(body: Seq<u8>)
    ensures coherent(fresh(body)),
{ assert(body.take(0) =~= Seq::<u8>::empty()); }


// Kernel exit status alone does not establish the successful-exit premise of
// allowed. A normal empty return and a zero exit before a nonempty write
// have identical collector observations whenever both executions are admitted.
pub struct Terminal { pub bytes: Seq<u8>, pub eof: bool, pub status: i32 }

pub struct Termination {
    pub intended: Seq<u8>,
    pub accepted: nat,
    pub normal: bool,
    pub status: i32,
}

pub open spec fn observed(t: Termination) -> Terminal {
    Terminal { bytes:t.intended.take(t.accepted as int), eof:true, status:t.status }
}

pub open spec fn required(t: Termination) -> Option<Seq<u8>> {
    if t.normal && t.status == 0 && t.accepted == t.intended.len() { Some(t.intended) } else { None }
}

pub proof fn premature_zero_exit(
    prefix: Seq<u8>, suffix: Seq<u8>, decide: spec_fn(Terminal) -> Option<Seq<u8>>,
)
    requires suffix.len() > 0,
    ensures ({
        let complete = Termination { intended:prefix, accepted:prefix.len(), normal:true, status:0 };
        let stopped = Termination { intended:prefix+suffix, normal:false, ..complete };
        &&& observed(complete) == observed(stopped)
        &&& decide(observed(complete)) != required(complete)
             || decide(observed(stopped)) != required(stopped)
    }),
{
    assert(prefix.take(prefix.len() as int) =~= prefix);
    assert((prefix+suffix).take(prefix.len() as int) =~= prefix);
}

pub proof fn writer_preserves_collector(out: &Collector, seat: u64, c: Channel, e: Event)
    requires out.matches(seat,c), allowed(c,e), e == Event::Close || e is Write,
    ensures out.matches(seat,step(c,e)),
{}

}
