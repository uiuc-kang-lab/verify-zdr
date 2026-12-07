//! Interleave native stream events while keeping all application ports inside the handshake owner.
pub mod flight_sessions;
pub mod application_frame;
mod public_record;
pub mod application_lane;

use application_frame::{ReadStatus, Transfer};
use application_lane::{Digest, Lane, Side, Stage};
use flight_sessions::first_read_pool::flight_stream as first;
use first::flight_history::{FirstFlight, PublicProjection, Routed};
use first::flight_history::query_driver::{Action, Call, Command, Feedback, Input};
use flight_sessions::{In, Out, Publication, SendResult, Sessions, TrafficOracle};
use vstd::prelude::*;

verus! {

// The full backend reply, including any auxiliary key release, is returned to
// the reduction. Only its packet representation is sent by the service writer.
pub trait SecondReply: Copy {
    spec fn packet(&self) -> FirstFlight;
    fn flight(&self) -> (p: FirstFlight) ensures p == self.packet();
}

impl SecondReply for FirstFlight {
    open spec fn packet(&self) -> FirstFlight { *self }
    fn flight(&self) -> (p: FirstFlight) { *self }
}

enum Seat { Fresh, FirstRead, FirstWrite(usize), FirstFlush, Application(Lane), Closed }

#[derive(Debug, PartialEq, Eq, Copy, Clone)]
pub enum Position { Absent, Fresh, FirstRead, FirstWrite(usize), FirstFlush, Application(Stage), Closed }

impl Seat {
    spec fn fits(&self, side: Side, id: usize) -> bool {
        match self {
            Seat::Application(l) => l.valid() && l.side() == side && l.id() == id,
            Seat::FirstWrite(_) | Seat::FirstFlush => side == Side::Client,
            Seat::FirstRead => side == Side::Server,
            _ => true,
        }
    }
    spec fn view(&self) -> Position {
        match self {
            Seat::Fresh => Position::Fresh, Seat::FirstRead => Position::FirstRead,
            Seat::FirstWrite(row) => Position::FirstWrite(*row), Seat::FirstFlush => Position::FirstFlush,
            Seat::Application(l) => Position::Application(l.stage()), Seat::Closed => Position::Closed,
        }
    }
}

spec fn stored_through(seats: Seq<Seat>, end: nat) -> nat
    decreases end,
{
    if end == 0 { 0 } else {
        stored_through(seats, (end - 1) as nat) + match seats[end - 1] {
            Seat::Application(l) => l.stored_bytes(),
            _ => 0nat,
        }
    }
}

struct Book { side: Side, limit: usize, seats: Vec<Seat> }
impl Book {
    spec fn valid(&self) -> bool {
        self.seats.len() <= self.limit && forall|i: int| 0 <= i < self.seats.len()
            ==> (#[trigger] self.seats@[i]).fits(self.side, i as usize)
    }
    proof fn storage_bound(&self, end: nat)
        requires self.valid(), end <= self.seats.len(),
        ensures stored_through(self.seats@, end) <= end * (if self.side == Side::Client { 61470int } else { 122936int }),
        decreases end,
    {
        if end > 0 {
            self.storage_bound((end - 1) as nat);
            if let Seat::Application(l) = self.seats@[end - 1] { l.storage_bound(); }
        }
    }
    spec fn view(&self, id: usize) -> Position {
        if id < self.seats.len() { self.seats@[id as int].view() } else { Position::Absent }
    }
    spec fn lane(&self, id: usize) -> Option<Lane> {
        if id < self.seats.len() && self.seats@[id as int] is Application {
            Some(self.seats@[id as int]->Application_0)
        } else { None }
    }
    spec fn prefix(&self, id:usize) -> Seq<u8> {
        if id < self.seats.len() && self.seats@[id as int] is Application {
            self.seats@[id as int]->Application_0.prefix()
        } else { Seq::empty() }
    }
    spec fn wire(&self, id:usize) -> Seq<u8> {
        if id < self.seats.len() && self.seats@[id as int] is Application {
            self.seats@[id as int]->Application_0.writer_wire()
        } else { Seq::empty() }
    }
    fn new(side: Side, limit: usize) -> (b: Self)
        ensures b.valid(), b.side == side, b.limit == limit, b.seats.len() == 0,
    { Self { side, limit, seats: Vec::new() } }
    fn enroll(&mut self)
        requires old(self).valid(), old(self).seats.len() < old(self).limit,
        ensures final(self).valid(), final(self).side == old(self).side, final(self).limit == old(self).limit,
            final(self).seats@ == old(self).seats@.push(Seat::Fresh),
    { self.seats.push(Seat::Fresh); }
    fn replace(&mut self, id: usize, next: Seat) -> (prev: Seat)
        requires old(self).valid(), id < old(self).seats.len(), next.fits(old(self).side, id),
        ensures final(self).valid(), final(self).side == old(self).side, final(self).limit == old(self).limit,
            final(self).seats@ == old(self).seats@.update(id as int, next), prev == old(self).seats@[id as int],
    {
        let mut previous = next;
        self.seats.set_and_swap(id, &mut previous);
        previous
    }
}

pub enum Event<'a> {
    Read(Transfer<&'a [u8]>), Write(Transfer<usize>), Flush(bool), Dispatch,
    // The caller supplies an authorized send configuration; opaque receive
    // submissions do not themselves establish such authorization.
    SendRecord(Vec<u8>, bool), SendLength(usize), ReceiptDecision(bool),
}

pub enum Outcome { Unavailable, Applied(bool), Bytes(Vec<u8>) }

// Every newly recorded oracle input is determined by this lane's complete
// frame, its explicit send configuration, or its authorized public length.
pub open spec fn submitted(event: Event, pos: Position, prefix: Seq<u8>, input: In) -> bool {
    match (event,pos) {
        (Event::Dispatch, Position::Application(Stage::Reading(p))) => {
            let body = prefix.skip(4);
            match (p,input) {
                (application_frame::Phase::SecondFlight,In::Finish(f)) =>
                    f.key@ == body.take(32) && f.tag@ == body.skip(32),
                (application_frame::Phase::Request,In::ReceiveRequest(v)) |
                (application_frame::Phase::Response,In::ReceiveResponse(v)) => v@ == body,
                _ => false,
            }
        },
        (Event::SendRecord(v,b),Position::Application(Stage::RequestInput)) => input == In::Request(v,b),
        (Event::SendRecord(v,b),Position::Application(Stage::ResponseInput)) => input == In::Response(v,b),
        (Event::SendLength(n),Position::Application(Stage::RequestInput)) =>
            17 <= n <= application_frame::REQUEST_BODY + 9
                && (input matches In::Request(v,false) && v@ == public_record::dummy(public_record::Role::Request,n as nat)),
        (Event::SendLength(n),Position::Application(Stage::ResponseInput)) =>
            10 <= n <= application_frame::RESPONSE_BODY + 10
                && (input matches In::Response(v,false) && v@ == public_record::dummy(public_record::Role::Response,n as nat)),
        _ => false,
    }
}

/// Effects that the reduction may rely on after a single application event.
/// An oracle return and the private decision to attempt a receipt are distinct cuts.
pub open spec fn effects<H: Digest>(
    previous: Lane, current: Lane, event: Event,
    before: Seq<(Call, In, Out)>, after: Seq<(Call, In, Out)>,
) -> bool {
    use application_frame::Phase;
    &&& current.same_owner(&previous)
    &&& (after != before ==> {
        let (_, input, output) = after.last();
        match input {
            In::Request(_, _) | In::Response(_, _) => {
                let phase = if input is Request { Phase::Request } else { Phase::Response };
                match output {
                    Out::Ciphertext(v) if application_frame::record_length(phase, v.len() as int) =>
                        current.stage() == Stage::Writing(phase)
                        && current.writer_wire() == application_frame::frame(v@)
                        && current.prefix().len() == 0
                        && (phase == Phase::Response ==> current.held_response() == Some(v@)),
                    _ => current.stage() == Stage::Closed,
                }
            },
            In::Finish(_) => current.stage() == if output is FinishOk { Stage::RequestInput } else { Stage::Closed },
            In::ReceiveRequest(_) => output is Silent && current.stage() == Stage::ResponseInput,
            In::ReceiveResponse(_) => match output {
                Out::Receipt(d) => current.stage() == Stage::ReceiptDecision && current.held_receipt() == Some(d@),
                _ => current.stage() == Stage::Closed,
            },
        }
    })
    &&& match event {
        Event::ReceiptDecision(yes) => if previous.stage() == Stage::ReceiptDecision {
            if yes {
                current.stage() == Stage::Writing(Phase::Receipt)
                    && current.writer_wire() == application_frame::frame(previous.held_receipt().unwrap())
            } else { current.stage() == Stage::Closed }
        } else { current == previous },
        Event::Dispatch if previous.stage() == Stage::Reading(Phase::Receipt)
            && previous.read_cut() == Some(ReadStatus::Ready) =>
                before == after && current.stage() == if previous.prefix().skip(4) == H::hash(previous.held_response().unwrap()) {
                    Stage::Done
                } else { Stage::Closed },
        Event::Flush(ok) => match previous.stage() {
            Stage::Flushing(p) => current.stage() == if !ok { Stage::Closed } else {
                match p {
                    Phase::SecondFlight => if previous.protected() { Stage::Reading(Phase::Request) } else { Stage::Closed },
                    Phase::Request => Stage::Reading(Phase::Response),
                    Phase::Response => Stage::Reading(Phase::Receipt),
                    Phase::Receipt => Stage::Done,
                }
            },
            _ => current == previous,
        },
        _ => true,
    }
}

pub struct Scheduler<G: TrafficOracle, P: PublicProjection, H: Digest> {
    sessions: Sessions<G,P>,
    clients: Book,
    services: Book,
    hash: std::marker::PhantomData<H>,
}

impl<G: TrafficOracle, P: PublicProjection, H: Digest> Scheduler<G,P,H> where G::Reply: SecondReply {
    pub closed spec fn valid(&self) -> bool {
        self.sessions.valid() && self.clients.valid() && self.services.valid()
            && self.clients.side == Side::Client && self.services.side == Side::Server
    }
    pub closed spec fn retains_handshake(&self, old: &Self) -> bool {
        application_lane::same_handshake(&old.sessions, &self.sessions)
    }
    pub closed spec fn capacity(&self, side: Side) -> nat {
        if side == Side::Client { self.clients.limit as nat } else { self.services.limit as nat }
    }
    pub open spec fn same_capacity(&self, prev: &Self) -> bool {
        self.capacity(Side::Client) == prev.capacity(Side::Client)
            && self.capacity(Side::Server) == prev.capacity(Side::Server)
    }
    pub closed spec fn application_storage(&self) -> nat {
        stored_through(self.clients.seats@, self.clients.seats.len() as nat)
            + stored_through(self.services.seats@, self.services.seats.len() as nat)
    }
    pub proof fn application_storage_bound(&self)
        requires self.valid(),
        ensures self.application_storage() <= 61470 * self.capacity(Side::Client) + 122936 * self.capacity(Side::Server),
    {
        self.clients.storage_bound(self.clients.seats.len() as nat);
        self.services.storage_bound(self.services.seats.len() as nat);
    }
    pub closed spec fn applications(&self) -> Seq<(Call,In,Out)> { self.sessions.applications() }
    pub closed spec fn position(&self, side: Side, id: usize) -> Position {
        if side == Side::Client { self.clients.view(id) } else { self.services.view(id) }
    }
    pub closed spec fn prefix(&self, side: Side, id: usize) -> Seq<u8> {
        if side == Side::Client { self.clients.prefix(id) } else { self.services.prefix(id) }
    }
    pub closed spec fn owned_lane(&self, side: Side, id: usize) -> Option<Lane> {
        if side == Side::Client { self.clients.lane(id) } else { self.services.lane(id) }
    }
    pub closed spec fn writer_wire(&self, side: Side, id: usize) -> Seq<u8> {
        if side == Side::Client { self.clients.wire(id) } else { self.services.wire(id) }
    }
    // Object equality here includes every other connection's buffered bytes.
    pub closed spec fn preserves_peers(&self, old: &Self, side: Side, id: usize) -> bool {
        let current = if side == Side::Client { self.clients } else { self.services };
        let previous = if side == Side::Client { old.clients } else { old.services };
        &&& (if side == Side::Client { self.services == old.services } else { self.clients == old.clients })
        &&& current.seats.len() == previous.seats.len()
        &&& forall|i: int| 0 <= i < current.seats.len() && i != id ==> #[trigger] current.seats@[i] == previous.seats@[i]
    }
    pub fn new(game: G, epochs: usize, attempts: usize) -> (s: Self)
        requires game.outputs().len()==0, game.exchanges().len()==0, game.applications().len()==0,
        ensures s.valid(), s.applications().len() == 0, s.capacity(Side::Client) == attempts, s.capacity(Side::Server) == epochs,
            forall|side: Side,i:usize| #[trigger] s.position(side,i) == Position::Absent,
    {
        Self { sessions: Sessions::new(game,epochs,attempts), clients: Book::new(Side::Client,attempts),
            services: Book::new(Side::Server,epochs), hash: std::marker::PhantomData }
    }

    // Only public bootstrap operations are caller-controlled. Traffic asks and
    // traffic feedback are driven by the actual backend response.
    pub fn setup(&mut self, cmd: Command) -> (action: Action)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            (cmd matches Command::Ask(ch,_) && !(ch == Input::Start || ch == Input::Context || ch == Input::Prologue))
                ==> action == Action::Refused && *final(self) == *old(self),
            (cmd matches Command::Feedback(ch,_,_) && !(ch == Input::Start || ch == Input::Context || ch == Input::Prologue))
                ==> action == Action::Refused && *final(self) == *old(self),
    {
        match cmd {
            Command::Epoch => if self.services.seats.len() == self.services.limit { return Action::Refused; },
            Command::Attempt(ctx) => if ctx >= self.services.seats.len() || self.clients.seats.len() == self.clients.limit {
                return Action::Refused;
            },
            Command::Ask(Input::Start | Input::Context | Input::Prologue, _)
            | Command::Feedback(Input::Start | Input::Context | Input::Prologue, _,_) => {},
            _ => return Action::Refused,
        }
        let action = self.sessions.control(cmd);
        if let Action::Enrolled(id) = action {
            match cmd {
                Command::Epoch if id == self.services.seats.len() => self.services.enroll(),
                Command::Attempt(_) if id == self.clients.seats.len() => self.clients.enroll(),
                _ => return Action::Refused,
            }
        }
        action
    }

    pub fn initiate(&mut self, id: usize) -> (out: Publication)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            final(self).preserves_peers(old(self), Side::Client, id),
            match out {
                Publication::Started(call,row) => call.session == id && final(self).position(Side::Client,id)==Position::FirstWrite(row),
                Publication::Silent(_) => final(self).position(Side::Client,id)==Position::Closed,
                Publication::Refused => final(self).position(Side::Client,id)==old(self).position(Side::Client,id),
            },
    {
        if id >= self.clients.seats.len() || !matches!(self.clients.seats[id],Seat::Fresh) { return Publication::Refused; }
        let outcome = self.sessions.publish(id);
        match outcome {
            Publication::Started(_,row) => {
                self.sessions.control(Command::Feedback(Input::InitiatorFirst,id,Feedback::Output));
                self.clients.replace(id,Seat::FirstWrite(row));
            },
            Publication::Silent(_) => {
                self.sessions.control(Command::Feedback(Input::InitiatorFirst,id,Feedback::Abandon));
                self.clients.replace(id,Seat::Closed);
            },
            Publication::Refused => {},
        }
        outcome
    }

    pub fn write_first(&mut self, id: usize, transfer: first::Transfer<usize>) -> (out: SendResult)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            final(self).preserves_peers(old(self),Side::Client,id),
            !(old(self).position(Side::Client,id) is FirstWrite) ==> out == SendResult::Refused,
            out is Stopped ==> final(self).position(Side::Client,id) == Position::Closed,
            final(self).position(Side::Client,id) == Position::FirstFlush
                && old(self).position(Side::Client,id) != Position::FirstFlush ==> out is Bytes,
    {
        if id >= self.clients.seats.len() { return SendResult::Refused; }
        let Seat::FirstWrite(row) = self.clients.seats[id] else { return SendResult::Refused; };
        let result = self.sessions.send(row,transfer);
        match &result {
            SendResult::Stopped => { self.clients.replace(id,Seat::Closed); },
            SendResult::Bytes(_) if self.sessions.remaining_write(row).is_none() => { self.clients.replace(id,Seat::FirstFlush); },
            _ => {},
        }
        result
    }

    pub fn first_flush(&mut self,id:usize,ok:bool) -> (applied:bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            final(self).preserves_peers(old(self),Side::Client,id),
            applied == (old(self).position(Side::Client,id) == Position::FirstFlush),
            applied ==> final(self).position(Side::Client,id) == if ok {
                Position::Application(Stage::Reading(application_frame::Phase::SecondFlight))
            } else { Position::Closed },
    {
        if id >= self.clients.seats.len() || !matches!(self.clients.seats[id],Seat::FirstFlush) { return false; }
        let next = if ok { Seat::Application(Lane::client(id)) } else { Seat::Closed };
        self.clients.replace(id,next);
        true
    }

    pub fn open_responder(&mut self,id:usize) -> (ok:bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            final(self).preserves_peers(old(self),Side::Server,id),
            ok ==> final(self).position(Side::Server,id) == Position::FirstRead,
    {
        if id >= self.services.seats.len() || !matches!(self.services.seats[id],Seat::Fresh) {return false;}
        let ok = self.sessions.open(id);
        if ok { self.services.replace(id,Seat::FirstRead); }
        ok
    }

    pub fn read_first(&mut self,id:usize,event:first::Transfer<&[u8]>) -> (applied:bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            final(self).preserves_peers(old(self),Side::Server,id),
            applied ==> old(self).position(Side::Server,id) == Position::FirstRead,
    {
        if id >= self.services.seats.len() || !matches!(self.services.seats[id],Seat::FirstRead) { return false; }
        let applied = self.sessions.receive(id,event);
        if self.sessions.read_status(id).is_none() { self.services.replace(id,Seat::Closed); }
        applied
    }

    pub fn respond(&mut self,id:usize) -> (out:Option<Routed<G::Reply>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).applications() == old(self).applications(),
            final(self).preserves_peers(old(self),Side::Server,id),
            out matches Some(r) ==> r.call.context == id && r.call.channel == Input::ResponderFlight,
            out matches Some(r) ==> (r.reply.is_some() ==> {
                let f = r.reply.unwrap().packet();
                &&& final(self).position(Side::Server,id) == Position::Application(Stage::Writing(application_frame::Phase::SecondFlight))
                &&& final(self).writer_wire(Side::Server,id) == application_frame::frame(f.key@ + f.tag@)
                &&& final(self).owned_lane(Side::Server,id).unwrap().protected() == r.matched
            }),
    {
        if id >= self.services.seats.len() || !matches!(self.services.seats[id],Seat::FirstRead) { return None; }
        let routed = self.sessions.dispatch(id);
        if let Some(r) = &routed {
            if let Some(reply) = &r.reply {
                let f = if r.matched { Feedback::Output } else { Feedback::Leaked };
                self.sessions.control(Command::Feedback(Input::ResponderFlight,id,f));
                self.services.replace(id,Seat::Application(Lane::server(id,reply.flight(),r.matched)));
            } else {
                self.sessions.control(Command::Feedback(Input::ResponderFlight,id,Feedback::Abandon));
                self.services.replace(id,Seat::Closed);
            }
        } else if self.sessions.read_status(id).is_none() {
            self.services.replace(id,Seat::Closed);
        }
        routed
    }

    pub fn status(&self, side: Side, id: usize) -> (p: Position)
        requires self.valid(),
        ensures p == self.position(side,id),
    {
        let book = match side { Side::Client => &self.clients, Side::Server => &self.services };
        assert(book.valid());
        if id >= book.seats.len() { return Position::Absent; }
        assert(book.seats@[id as int].fits(book.side,id));
        match &book.seats[id] {
            Seat::Fresh => Position::Fresh, Seat::FirstRead => Position::FirstRead,
            Seat::FirstWrite(i) => Position::FirstWrite(*i), Seat::FirstFlush => Position::FirstFlush,
            Seat::Application(l) => Position::Application(l.status()), Seat::Closed => Position::Closed,
        }
    }

    pub fn next_read(&self, side: Side, id: usize) -> (size: Option<usize>)
        requires self.valid(),
    {
        let book = match side { Side::Client => &self.clients, Side::Server => &self.services };
        assert(book.valid());
        if id >= book.seats.len() { return None; }
        assert(book.seats@[id as int].fits(book.side,id));
        match &book.seats[id] {
            Seat::FirstRead => match self.sessions.read_status(id) {
                Some(first::ReadCut::Need(n)) => Some(n), _ => None,
            },
            Seat::Application(l) => match l.read_status() {
                Some(ReadStatus::Need(n)) => Some(n), _ => None,
            },
            _ => None,
        }
    }

    pub fn next_write(&self, side: Side, id: usize) -> (size: Option<usize>)
        requires self.valid(),
    {
        let book = match side { Side::Client => &self.clients, Side::Server => &self.services };
        assert(book.valid());
        if id >= book.seats.len() { return None; }
        assert(book.seats@[id as int].fits(book.side,id));
        match &book.seats[id] {
            Seat::FirstWrite(i) => self.sessions.remaining_write(*i),
            Seat::Application(l) => l.remaining_write(),
            _ => None,
        }
    }

    fn advance(book: &mut Book, sessions: &mut Sessions<G,P>, id: usize, event: Event) -> (out: Outcome)
        requires old(book).valid(), old(sessions).valid(),
        ensures final(book).valid(), final(sessions).valid(),
            final(book).side == old(book).side, final(book).limit == old(book).limit,
            final(book).seats.len() == old(book).seats.len(),
            forall|j:int| 0 <= j < old(book).seats.len() && j != id
                ==> #[trigger] final(book).seats@[j] == old(book).seats@[j],
            application_lane::same_handshake(old(sessions), final(sessions)),
            old(book).lane(id) matches Some(l) ==> (final(book).lane(id) matches Some(n)
                && effects::<H>(l,n,event,old(sessions).applications(),final(sessions).applications())),
            application_lane::addressed(old(sessions).applications(), final(sessions).applications(), old(book).side,id),
            final(sessions).applications() != old(sessions).applications() ==> submitted(
                event,old(book).view(id),old(book).prefix(id),final(sessions).applications().last().1),
            out matches Outcome::Bytes(b) ==> (b.len() > 0 ==> event is Write
                && final(book).prefix(id) == old(book).prefix(id) + b@
                && b@ == old(book).wire(id).subrange(old(book).prefix(id).len() as int,final(book).prefix(id).len() as int)),
            !(event is Dispatch || event is SendRecord || event is SendLength) ==> final(sessions).applications() == old(sessions).applications(),
            !(old(book).view(id) is Application) ==> out is Unavailable && *final(sessions) == *old(sessions)
                && *final(book) == *old(book),
    {
        if id >= book.seats.len() || !matches!(book.seats[id],Seat::Application(_)) { return Outcome::Unavailable; }
        assert(book.seats@[id as int].fits(book.side,id));
        let Seat::Application(mut lane) = book.replace(id,Seat::Closed) else { return Outcome::Unavailable; };
        let outcome = match event {
            Event::Write(t) => Outcome::Bytes(lane.write(t)),
            Event::Read(t) => Outcome::Applied(lane.read(t)),
            Event::Flush(ok) => Outcome::Applied(lane.flush(ok)),
            Event::ReceiptDecision(attempted) => Outcome::Applied(lane.receipt_decision(attempted)),
            Event::Dispatch => Outcome::Applied(lane.received::<G,P,H>(sessions)),
            Event::SendRecord(plain, flag) => Outcome::Applied(lane.seal(sessions, plain, flag)),
            Event::SendLength(n) => {
                let role = match lane.status() {
                    Stage::RequestInput if n >= 17 && n <= application_frame::REQUEST_BODY + 9 => Some(public_record::Role::Request),
                    Stage::ResponseInput if n >= 10 && n <= application_frame::RESPONSE_BODY + 10 => Some(public_record::Role::Response),
                    _ => None,
                };
                if let Some(role) = role {
                    Outcome::Applied(lane.seal(sessions, public_record::from_length(role,n), false))
                } else { Outcome::Applied(false) }
            }
        };
        book.replace(id,Seat::Application(lane));
        outcome
    }

    pub fn step(&mut self, side: Side, id: usize, event: Event) -> (out: Outcome)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)), final(self).preserves_peers(old(self),side,id),
            final(self).retains_handshake(old(self)),
            old(self).owned_lane(side,id) matches Some(l) ==> (final(self).owned_lane(side,id) matches Some(n)
                && effects::<H>(l,n,event,old(self).applications(),final(self).applications())),
            application_lane::addressed(old(self).applications(),final(self).applications(),side,id),
            final(self).applications() != old(self).applications() ==> submitted(
                event,old(self).position(side,id),old(self).prefix(side,id),final(self).applications().last().1),
            out matches Outcome::Bytes(b) ==> (b.len() > 0 ==> event is Write
                && final(self).prefix(side,id) == old(self).prefix(side,id) + b@
                && b@ == old(self).writer_wire(side,id).subrange(old(self).prefix(side,id).len() as int,
                    final(self).prefix(side,id).len() as int)),
            !(event is Dispatch || event is SendRecord || event is SendLength) ==> final(self).applications() == old(self).applications(),
            !(old(self).position(side,id) is Application) ==> out is Unavailable && *final(self) == *old(self),
    {
        if matches!(side,Side::Client) { Self::advance(&mut self.clients,&mut self.sessions,id,event) }
        else { Self::advance(&mut self.services,&mut self.sessions,id,event) }
    }
}
}
