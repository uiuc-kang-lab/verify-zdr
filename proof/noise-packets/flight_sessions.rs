//! A single first-flight scheduler for the client writes and responder reads.
#[path = "first_read_pool.rs"]
pub mod first_read_pool;
use first_read_pool::{ReadPool, flight_stream};
use flight_stream::{FirstWrite, ReadCut, StartWrite, Transfer};
use flight_stream::flight_history::{FirstFlight, HandshakeOracle, PublicProjection, Routed};
use flight_stream::flight_history::query_driver::{Action, Call, Command};
use vstd::prelude::*;

verus! {

pub enum Publication {
    Refused,
    Silent(Call),
    // Public schedule handle; the packet stays in its write slot.
    Started(Call, usize),
}

#[derive(Debug, Eq, PartialEq)]
pub enum SendResult { Refused, Interrupted, Stopped, Bytes(Vec<u8>) }

spec fn sum_counts(xs: Seq<nat>) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 { 0 } else { sum_counts(xs.drop_last()) + xs.last() }
}

proof fn sum_bound(xs: Seq<nat>)
    requires forall|j: int| 0 <= j < xs.len() ==> #[trigger] xs[j] <= 52,
    ensures sum_counts(xs) <= 52 * xs.len(),
    decreases xs.len(),
{
    if xs.len() > 0 { sum_bound(xs.drop_last()); }
}

proof fn count_update(xs: Seq<nat>, i: int, add: nat)
    requires 0 <= i < xs.len(),
    ensures sum_counts(xs.update(i, xs[i] + add)) == sum_counts(xs) + add,
    decreases xs.len(),
{
    if i == xs.len() - 1 {
        assert(xs.update(i, xs[i] + add).drop_last() =~= xs.drop_last());
    } else {
        count_update(xs.drop_last(), i, add);
        assert(xs.update(i, xs[i] + add).drop_last() =~= xs.drop_last().update(i, xs[i] + add));
    }
}

pub struct Sessions<G: HandshakeOracle, P: PublicProjection> {
    readers: ReadPool<G, P>,
    writes: Vec<Option<FirstWrite>>,
    accepted: Ghost<Seq<nat>>,
}

impl<G: HandshakeOracle, P: PublicProjection> Sessions<G, P> {
    pub closed spec fn outputs(&self) -> Seq<(Call, FirstFlight)> { self.readers.outputs() }
    pub closed spec fn exchanges(&self) -> Seq<(Call, FirstFlight, Option<G::Reply>)> { self.readers.exchanges() }
    pub closed spec fn slot(&self, context: usize) -> first_read_pool::SlotView { self.readers.slot(context) }
    pub closed spec fn registered(&self) -> nat { self.readers.registered() }
    pub closed spec fn ready_for(&self, input: flight_stream::flight_history::query_driver::Input, id: usize) -> bool {
        self.readers.permitted(input, id)
    }
    pub closed spec fn limit(&self) -> nat { self.readers.attempt_limit() }

    pub closed spec fn cursor(&self, row: usize) -> Option<nat> {
        if row >= self.writes.len() { None } else {
            match self.writes@[row as int] { Some(w) => Some(w.cursor()), None => None }
        }
    }

    pub closed spec fn sent(&self) -> nat { sum_counts(self.accepted@) }

    pub closed spec fn valid(&self) -> bool {
        &&& self.readers.valid()
        &&& self.writes.len() == self.outputs().len()
        &&& self.writes.len() <= self.limit()
        &&& self.accepted@.len() == self.writes.len()
        &&& forall|j: int| 0 <= j < self.accepted@.len() ==> #[trigger] self.accepted@[j] <= 52
        &&& forall|j: int| 0 <= j < self.writes.len() ==> match #[trigger] self.writes@[j] {
            Some(w) => w.wire() == flight_stream::encoded(self.outputs()[j].1) && w.cursor() < 52 && self.accepted@[j] == w.cursor(),
            None => true,
        }
    }

    pub closed spec fn epoch_limit(&self) -> nat { self.readers.epoch_limit() }
    pub closed spec fn read_bytes(&self) -> nat { self.readers.stored_bytes() }
    pub closed spec fn writer_slots(&self) -> nat { self.writes.len() as nat }

    // Up to one fixed-size frame per writer slot. Count logical packet bytes;
    // allocator metadata and the bytes retained by the game have separate costs.
    pub proof fn packet_storage_bound(&self)
        requires self.valid(),
        ensures self.writer_slots() == self.outputs().len() <= self.limit(),
            self.registered() <= self.epoch_limit(),
            self.read_bytes() + 52 * self.writer_slots() <= 52 * (self.epoch_limit() + self.limit()),
            self.sent() <= 52 * self.writer_slots() <= 52 * self.limit(),
    {
        self.readers.storage_bound();
        sum_bound(self.accepted@);
    }

    pub fn new(game: G, epochs: usize, attempts: usize) -> (s: Self)
        requires game.outputs().len() == 0, game.exchanges().len() == 0,
        ensures s.valid(), s.outputs().len() == 0, s.exchanges().len() == 0, s.limit() == attempts, s.sent() == 0,
    {
        Self { readers: ReadPool::new(game, epochs, attempts), writes: Vec::new(), accepted: Ghost(Seq::empty()) }
    }

    pub fn control(&mut self, cmd: Command) -> (a: Action)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).sent() == old(self).sent(), final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(), final(self).limit() == old(self).limit(),
            forall|i: usize| #[trigger] final(self).cursor(i) == old(self).cursor(i),
            if cmd is Epoch && a is Enrolled {
                let i = a->Enrolled_0;
                &&& i == old(self).registered() && final(self).registered() == old(self).registered() + 1
                &&& final(self).slot(i) == first_read_pool::SlotView::Available
                &&& forall|c: usize| c != i ==> #[trigger] final(self).slot(c) == old(self).slot(c)
            } else {
                &&& final(self).registered() == old(self).registered()
                &&& forall|c: usize| #[trigger] final(self).slot(c) == old(self).slot(c)
            },
    {
        self.readers.control(cmd)
    }

    pub fn publish(&mut self, attempt: usize) -> (p: Publication)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).sent() == old(self).sent(), final(self).limit() == old(self).limit(),
            final(self).exchanges() == old(self).exchanges(),
            forall|c: usize| #[trigger] final(self).slot(c) == old(self).slot(c),
            forall|i: usize| i < old(self).outputs().len() ==> #[trigger] final(self).cursor(i) == old(self).cursor(i),
            (p is Refused) == !old(self).ready_for(flight_stream::flight_history::query_driver::Input::InitiatorFirst, attempt),
            match p {
                Publication::Started(call, i) => {
                    let o = final(self).outputs().last();
                    &&& final(self).outputs() == old(self).outputs().push(o)
                    &&& i == old(self).outputs().len() && o.0 == call && call.session == attempt
                    &&& final(self).cursor(i) == Some(0nat)
                }
                _ => final(self).outputs() == old(self).outputs(),
            },
    {
        match self.readers.publish(attempt) {
            StartWrite::Refused => Publication::Refused,
            StartWrite::Silent(call) => Publication::Silent(call),
            StartWrite::Published(call, writer) => {
                proof { self.readers.storage_bound(); }
                let row = self.writes.len();
                self.writes.push(Some(writer));
                proof {
                    self.accepted@ = self.accepted@.push(0nat);
                    assert(self.accepted@.drop_last() =~= old(self).accepted@);
                }
                assert forall|j: int| 0 <= j < row implies self.outputs()[j] == old(self).outputs()[j]
                    by { assert(self.outputs() == old(self).outputs().push(self.outputs().last())); }
                Publication::Started(call, row)
            }
        }
    }

    pub open spec fn room(pos: nat) -> nat { if pos < 4 { (4 - pos) as nat } else { (52 - pos) as nat } }

    pub fn remaining_write(&self, row: usize) -> (remaining: Option<usize>)
        requires self.valid(),
        ensures remaining == match self.cursor(row) {
            None => None, Some(pos) => Some(Self::room(pos) as usize),
        },
    {
        if row >= self.writes.len() { return None; }
        match &self.writes[row] { Some(w) => Some(w.pending().len()), None => None }
    }

    pub fn read_status(&self, context: usize) -> (s: Option<ReadCut>)
        requires self.valid(),
        ensures s == match self.slot(context) {
            first_read_pool::SlotView::Buffered(w) => Some(flight_stream::cut(w)), _ => None,
        },
    {
        self.readers.status(context)
    }

    pub fn send(&mut self, row: usize, result: Transfer<usize>) -> (event: SendResult)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).sent() == old(self).sent() + match event {
                SendResult::Bytes(b) => b.len() as nat, _ => 0nat,
            }, final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(), final(self).limit() == old(self).limit(),
            forall|c: usize| #[trigger] final(self).slot(c) == old(self).slot(c),
            forall|i: usize| i != row ==> #[trigger] final(self).cursor(i) == old(self).cursor(i),
            match old(self).cursor(row) {
                None => event == SendResult::Refused && final(self).cursor(row).is_none(),
                Some(pos) => match result {
                    Transfer::Interrupted => event == SendResult::Interrupted && final(self).cursor(row) == Some(pos),
                    Transfer::Stopped => event == SendResult::Stopped && final(self).cursor(row).is_none(),
                    Transfer::Progress(k) => if k == 0 || k > Self::room(pos) {
                        event == SendResult::Refused && final(self).cursor(row) == Some(pos)
                    } else {
                        let end = pos + k as nat;
                        &&& final(self).cursor(row) == (if end == 52 { None } else { Some(end) })
                        &&& event matches SendResult::Bytes(b) && b@ == flight_stream::encoded(
                            old(self).outputs()[row as int].1).subrange(pos as int, end as int)
                    }
                }
            },
    {
        if row >= self.writes.len() { return SendResult::Refused; }
        let Some(writer) = self.writes[row].as_ref() else { return SendResult::Refused; };
        match result {
            Transfer::Interrupted => SendResult::Interrupted,
            Transfer::Stopped => { self.writes.set(row, None); SendResult::Stopped }
            Transfer::Progress(k) => {
                let pending = writer.pending();
                if k == 0 || k > pending.len() { return SendResult::Refused; }
                let mut fragment = Vec::new();
                let mut i = 0;
                while i < k
                    invariant i <= k <= pending.len(), fragment@ == pending@.take(i as int),
                    decreases k - i,
                {
                    fragment.push(pending[i]);
                    assert(fragment@ =~= pending@.take(i as int + 1));
                    i += 1;
                }
                let ghost before = writer.cursor() as int;
                assert(fragment@ =~= writer.wire().subrange(before, before + k));
                proof {
                    count_update(self.accepted@, row as int, k as nat);
                    self.accepted@ = self.accepted@.update(row as int, self.accepted@[row as int] + k as nat);
                }
                let mut slot = None;
                self.writes.set_and_swap(row, &mut slot);
                let writer = slot.unwrap();
                let next = writer.written(Transfer::Progress(k)).unwrap();
                if next.pending().len() > 0 {
                    self.writes.set(row, Some(next));
                }
                SendResult::Bytes(fragment)
            }
        }
    }

    pub fn open(&mut self, context: usize) -> (opened: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).sent() == old(self).sent(), final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(),
            forall|i: usize| #[trigger] final(self).cursor(i) == old(self).cursor(i),
            forall|c: usize| c != context ==> #[trigger] final(self).slot(c) == old(self).slot(c),
            opened == (old(self).slot(context) is Available),
            final(self).slot(context) == if opened { first_read_pool::SlotView::Buffered(Seq::empty()) }
                else { old(self).slot(context) },
    {
        self.readers.open(context)
    }

    pub fn receive(&mut self, context: usize, event: Transfer<&[u8]>) -> (accepted: bool)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).sent() == old(self).sent(), final(self).outputs() == old(self).outputs(),
            final(self).exchanges() == old(self).exchanges(),
            forall|i: usize| #[trigger] final(self).cursor(i) == old(self).cursor(i),
            forall|c: usize| c != context ==> #[trigger] final(self).slot(c) == old(self).slot(c),
            accepted == first_read_pool::waiting(old(self).slot(context)),
            final(self).slot(context) == first_read_pool::after_read(old(self).slot(context), event),
    {
        self.readers.receive(context, event)
    }

    pub fn dispatch(&mut self, context: usize) -> (d: Option<Routed<G::Reply>>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).sent() == old(self).sent(), final(self).outputs() == old(self).outputs(),
            forall|i: usize| #[trigger] final(self).cursor(i) == old(self).cursor(i),
            forall|c: usize| c != context ==> #[trigger] final(self).slot(c) == old(self).slot(c),
            d.is_some() == (first_read_pool::ready(old(self).slot(context))
                && old(self).ready_for(flight_stream::flight_history::query_driver::Input::ResponderFlight, context)),
            final(self).slot(context) == if first_read_pool::ready(old(self).slot(context)) {
                first_read_pool::SlotView::Spent
            } else { old(self).slot(context) },
            match d {
                None => final(self).exchanges() == old(self).exchanges(),
                Some(r) => {
                    let e = final(self).exchanges().last();
                    &&& final(self).exchanges() == old(self).exchanges().push(e)
                    &&& e.0 == r.call && r.call.context == context && e.2 == r.reply
                    &&& e.1.key@ == old(self).slot(context)->Buffered_0.subrange(4, 36)
                    &&& e.1.tag@ == old(self).slot(context)->Buffered_0.subrange(36, 52)
                    &&& r.matched == flight_stream::flight_history::member::<P>(
                        old(self).outputs(), context, e.1.key)
                }
            },
    {
        self.readers.dispatch(context)
    }
}
}
