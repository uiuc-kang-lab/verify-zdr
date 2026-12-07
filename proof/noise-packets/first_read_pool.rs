//! A bounded set of single-use receive cursors owned by one packet-game history.
#[path = "flight_stream.rs"]
pub mod flight_stream;
use flight_stream::{FirstRead, FirstWrite, ReadCut, StartWrite, Transfer};
use flight_stream::flight_history::{FirstFlight, FlightHistory, HandshakeOracle, PublicProjection, Routed};
use flight_stream::flight_history::query_driver::{Action, Call, Command, Input};
use vstd::prelude::*;

verus! {

pub enum SlotView { Unregistered, Available, Buffered(Seq<u8>), Spent }

enum Cell { Available, Reading(FirstRead, usize), Spent }

impl Cell {
    closed spec fn view(&self) -> SlotView {
        match self {
            Cell::Available => SlotView::Available,
            Cell::Reading(r, _) => SlotView::Buffered(r.wire()),
            Cell::Spent => SlotView::Spent,
        }
    }
    closed spec fn valid_at(&self, i: int) -> bool {
        match self {
            Cell::Reading(r, n) => r.valid() && r.context() == i && *n == r.wire().len()
                && *n <= 52 && (flight_stream::cut(r.wire()) is Need || (*n == 52 && flight_stream::cut(r.wire()) is Complete)),
            _ => true,
        }
    }
}

pub open spec fn waiting(v: SlotView) -> bool {
    v matches SlotView::Buffered(w) && flight_stream::cut(w) is Need
}

pub open spec fn ready(v: SlotView) -> bool {
    v matches SlotView::Buffered(w) && w.len() == 52 && flight_stream::cut(w) is Complete
}

pub open spec fn after_read(v: SlotView, event: Transfer<&[u8]>) -> SlotView {
    if !waiting(v) { v } else {
        let w = v->Buffered_0;
        match event {
            Transfer::Interrupted => v,
            Transfer::Stopped => SlotView::Spent,
            Transfer::Progress(data) => {
                let next = w + data@;
                if data.len() == 0 || data.len() > flight_stream::cut(w)->Need_0
                    || flight_stream::cut(next) is InvalidHeader || (flight_stream::cut(next) is Complete && next.len() != 52)
                { SlotView::Spent } else { SlotView::Buffered(next) }
            }
        }
    }
}

spec fn stored(slots: Seq<Cell>) -> nat
    decreases slots.len(),
{
    if slots.len() == 0 { 0 } else {
        stored(slots.drop_last()) + match slots.last() {
            Cell::Reading(r, _) => r.wire().len(), _ => 0nat,
        }
    }
}

proof fn storage(slots: Seq<Cell>)
    requires forall|i: int| 0 <= i < slots.len() ==> #[trigger] slots[i].valid_at(i),
    ensures stored(slots) <= 52 * slots.len(),
    decreases slots.len(),
{
    if slots.len() > 0 {
        assert forall|i: int| 0 <= i < slots.drop_last().len()
            implies #[trigger] slots.drop_last()[i].valid_at(i) by {
            assert(slots[i].valid_at(i));
        }
        storage(slots.drop_last());
        assert(slots[slots.len() - 1].valid_at(slots.len() - 1));
    }
}

pub struct ReadPool<G: HandshakeOracle, P: PublicProjection> {
    history: FlightHistory<G, P>,
    slots: Vec<Cell>,
    epochs: usize,
    attempts: usize,
    published: usize,
}

impl<G: HandshakeOracle, P: PublicProjection> ReadPool<G, P> {
    pub closed spec fn outputs(&self) -> Seq<(Call, FirstFlight)> { self.history.outputs() }
    pub closed spec fn exchanges(&self) -> Seq<(Call, FirstFlight, Option<G::Reply>)> { self.history.exchanges() }
    pub closed spec fn permitted(&self, input: Input, id: usize) -> bool {
        self.history.permitted(input, id) && (input != Input::InitiatorFirst || self.published < self.attempts)
    }
    pub closed spec fn epoch_limit(&self) -> nat { self.epochs as nat }
    pub closed spec fn attempt_limit(&self) -> nat { self.attempts as nat }
    pub closed spec fn registered(&self) -> nat { self.slots.len() as nat }
    pub closed spec fn slot(&self, context: usize) -> SlotView {
        if context < self.slots.len() { self.slots@[context as int].view() } else { SlotView::Unregistered }
    }
    pub closed spec fn valid(&self) -> bool {
        self.history.valid() && self.registered() <= self.epoch_limit()
            && self.published == self.outputs().len() && self.published <= self.attempts
            && forall|j: int| 0 <= j < self.slots.len() ==> #[trigger] self.slots@[j].valid_at(j)
    }
    pub closed spec fn stored_bytes(&self) -> nat { stored(self.slots@) }

    pub proof fn storage_bound(&self)
        requires self.valid(),
        ensures self.registered() <= self.epoch_limit(), self.outputs().len() <= self.attempt_limit(),
            self.stored_bytes() <= 52 * self.registered(),
    {
        storage(self.slots@);
    }

    pub open spec fn limits_unchanged(&self, prev: &Self) -> bool {
        self.epoch_limit() == prev.epoch_limit() && self.attempt_limit() == prev.attempt_limit()
    }
    pub open spec fn others_unchanged(&self, prev: &Self, context: usize) -> bool {
        forall|i: usize| i != context ==> #[trigger] self.slot(i) == prev.slot(i)
    }

    pub fn new(game: G, epochs: usize, attempts: usize) -> (pool: Self)
        requires game.outputs().len() == 0, game.exchanges().len() == 0,
        ensures pool.valid(), pool.registered() == 0, pool.epoch_limit() == epochs,
            pool.attempt_limit() == attempts, pool.outputs().len() == 0, pool.exchanges().len() == 0,
            forall|i: usize| #[trigger] pool.slot(i) == SlotView::Unregistered,
    {
        Self { history: FlightHistory::new(game, epochs, attempts), slots: Vec::new(), epochs, attempts, published: 0 }
    }

    pub fn control(&mut self, cmd: Command) -> (act: Action)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).limits_unchanged(old(self)),
            final(self).outputs() == old(self).outputs(), final(self).exchanges() == old(self).exchanges(),
            if cmd is Epoch && act is Enrolled {
                let i = act->Enrolled_0;
                &&& i == old(self).registered() && final(self).registered() == old(self).registered() + 1
                &&& old(self).slot(i) == SlotView::Unregistered && final(self).slot(i) == SlotView::Available
                &&& final(self).others_unchanged(old(self), i)
            } else {
                &&& final(self).registered() == old(self).registered()
                &&& forall|i: usize| #[trigger] final(self).slot(i) == old(self).slot(i)
            },
    {
        if matches!(cmd, Command::Epoch) && self.slots.len() == self.epochs { return Action::Refused; }
        let act = self.history.control(cmd);
        if let (Command::Epoch, Action::Enrolled(i)) = (cmd, act) {
            if i != self.slots.len() { return Action::Refused; }
            self.slots.push(Cell::Available);
        }
        act
    }

    pub fn publish(&mut self, attempt: usize) -> (result: StartWrite)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).limits_unchanged(old(self)),
            final(self).registered() == old(self).registered(),
            forall|i: usize| #[trigger] final(self).slot(i) == old(self).slot(i),
            final(self).exchanges() == old(self).exchanges(),
            (result is Refused) == !old(self).permitted(Input::InitiatorFirst, attempt),
            match result {
                StartWrite::Published(call, writer) => {
                    let output = final(self).outputs().last();
                    &&& final(self).outputs() == old(self).outputs().push(output)
                    &&& call == output.0 && call.channel == Input::InitiatorFirst && call.session == attempt
                    &&& writer.cursor() == 0 && writer.wire() == flight_stream::encoded(output.1)
                },
                StartWrite::Silent(call) => final(self).outputs() == old(self).outputs()
                    && call.channel == Input::InitiatorFirst && call.session == attempt,
                StartWrite::Refused => final(self).outputs() == old(self).outputs(),
            },
    {
        if self.published == self.attempts { return StartWrite::Refused; }
        let result = FirstWrite::publish(&mut self.history, attempt);
        if matches!(result, StartWrite::Published(_, _)) { self.published += 1; }
        result
    }

    pub fn open(&mut self, context: usize) -> (ok: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).limits_unchanged(old(self)),
            final(self).registered() == old(self).registered(), final(self).others_unchanged(old(self), context),
            final(self).outputs() == old(self).outputs(), final(self).exchanges() == old(self).exchanges(),
            ok == (old(self).slot(context) is Available),
            final(self).slot(context) == if ok { SlotView::Buffered(Seq::empty()) } else { old(self).slot(context) },
    {
        if context >= self.slots.len() || !matches!(self.slots[context], Cell::Available) { return false; }
        self.slots.set(context, Cell::Reading(FirstRead::new(context), 0));
        true
    }

    pub fn status(&self, context: usize) -> (status: Option<ReadCut>)
        requires self.valid(),
        ensures status == match self.slot(context) {
            SlotView::Buffered(w) => Some(flight_stream::cut(w)),
            _ => None,
        },
    {
        if context >= self.slots.len() { return None; }
        assert(self.slots@[context as int].valid_at(context as int));
        match &self.slots[context] {
            Cell::Reading(r, _) => Some(r.status()),
            _ => None,
        }
    }

    pub fn receive(&mut self, context: usize, event: Transfer<&[u8]>) -> (accepted: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).limits_unchanged(old(self)),
            final(self).registered() == old(self).registered(), final(self).others_unchanged(old(self), context),
            final(self).outputs() == old(self).outputs(), final(self).exchanges() == old(self).exchanges(),
            accepted == waiting(old(self).slot(context)),
            final(self).slot(context) == after_read(old(self).slot(context), event),
    {
        if context >= self.slots.len() { return false; }
        assert(self.slots@[context as int].valid_at(context as int));
        let Cell::Reading(r, _) = &self.slots[context] else { return false; };
        let ReadCut::Need(limit) = r.status() else { return false; };
        // Taking the reader installs a permanent tombstone unless a valid live
        // or complete 48-byte cursor is written back into this same slot.
        let mut previous = Cell::Spent;
        self.slots.set_and_swap(context, &mut previous);
        let Cell::Reading(reader, length) = previous else { return false; };
        let n = match event {
            Transfer::Progress(bytes) => {
                if bytes.is_empty() || bytes.len() > limit { return true; }
                length + bytes.len()
            },
            _ => length,
        };
        if let Some(next) = reader.received(event) {
            match next.status() {
                ReadCut::InvalidHeader => {},
                ReadCut::Complete if n != 52 => {},
                _ => self.slots.set(context, Cell::Reading(next, n)),
            }
        }
        true
    }

    pub fn dispatch(&mut self, context: usize) -> (decision: Option<Routed<G::Reply>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).limits_unchanged(old(self)),
            final(self).registered() == old(self).registered(), final(self).others_unchanged(old(self), context),
            final(self).outputs() == old(self).outputs(),
            final(self).slot(context) == if ready(old(self).slot(context)) { SlotView::Spent } else { old(self).slot(context) },
            decision.is_some() == (ready(old(self).slot(context)) && old(self).permitted(Input::ResponderFlight, context)),
            match decision {
                None => final(self).exchanges() == old(self).exchanges(),
                Some(r) => {
                    let e = final(self).exchanges().last();
                    let w = old(self).slot(context)->Buffered_0;
                    &&& final(self).exchanges() == old(self).exchanges().push(e)
                    &&& r.call == e.0 && r.call.context == context && r.call.channel == Input::ResponderFlight
                    &&& r.reply == e.2 && e.1.key@ == w.subrange(4, 36) && e.1.tag@ == w.subrange(36, 52)
                    &&& r.matched == flight_stream::flight_history::member::<P>(old(self).outputs(), context, e.1.key)
                }
            },
    {
        if context >= self.slots.len() { return None; }
        assert(self.slots@[context as int].valid_at(context as int));
        let Cell::Reading(_, length) = &self.slots[context] else { return None; };
        if *length != 52 { return None; }
        let mut previous = Cell::Spent;
        self.slots.set_and_swap(context, &mut previous);
        let Cell::Reading(reader, _) = previous else { return None; };
        reader.dispatch(&mut self.history)
    }
}
}
