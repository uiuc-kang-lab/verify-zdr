//! The receipt policy's inputs are its previous public rounds, the current
//! public signal and, for feedback, the offer actually made by its writer.
use mixed_receipt::{Host, HostCall, RawWrite, Return, mixed_observer::Public};
#[cfg(verus_keep_ghost)]
use mixed_receipt::mixed_observer::{Visible, WriteClass, visible};
use vstd::prelude::*;

verus! {
pub type History = joint_environment::HostHistory<Public>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class { Count(usize), Interrupted, Failed }

#[allow(inconsistent_fields)]
#[derive(Debug)]
pub enum Event {
    Write { address: usize, offered: usize, class: Class, bytes: Vec<u8> },
    Flush { address: usize, success: bool },
}

pub open spec fn projected(event: Option<Event>) -> Public {
    match event {
        None => None,
        Some(Event::Flush { address, success }) => Some(Visible::Flush(address, success)),
        Some(Event::Write { address, offered, class, bytes }) => Some(Visible::Write(
            address, offered, match class {
                Class::Count(n) => WriteClass::Count(n),
                Class::Interrupted => WriteClass::Interrupted,
                Class::Failed => WriteClass::Failed,
            }, bytes@)),
    }
}

pub fn normalize(raw: &Option<Return>) -> (out: Option<Event>)
    ensures projected(out) == visible(*raw),
{
    match raw {
        Some(Return::Write { address, offered, raw, bytes }) => {
            let class = match raw {
                RawWrite::Bytes(n) => Class::Count(*n),
                RawWrite::Error(4) => Class::Interrupted,
                RawWrite::Error(_) => Class::Failed,
            };
            let mut transferred = Vec::new();
            transferred.extend_from_slice(bytes.as_slice());
            assert(transferred@ =~= bytes@);
            Some(Event::Write { address: *address, offered: *offered, class, bytes: transferred })
        }
        Some(Return::Flush { address, raw }) => Some(Event::Flush { address: *address, success: raw.is_ok() }),
        None => None,
    }
}

pub struct Laws {
    pub choose: spec_fn(History, Seq<u8>) -> Option<usize>,
    pub write: spec_fn(History, Seq<u8>, usize, usize) -> RawWrite,
    pub flush: spec_fn(History, Seq<u8>, usize) -> Result<(), i32>,
}

pub open spec fn permitted(laws: Laws, prior: History, signal: Seq<u8>, call: HostCall) -> bool {
    match call {
        HostCall::Write(address, offered, raw) => raw == (laws.write)(prior, signal, address, offered),
        HostCall::Flush(address, raw) => raw == (laws.flush)(prior, signal, address),
    }
}

/// A compact implementation may retain any sufficient state for these same public laws.
pub trait Policy: Sized {
    spec fn valid(&self) -> bool;
    spec fn rounds(&self) -> History;
    spec fn laws(&self) -> Laws;

    fn select(&self, signal: &[u8]) -> (r: Option<usize>)
        requires self.valid(),
        ensures r == (self.laws().choose)(self.rounds(), signal@);
    fn on_write(&self, signal: &[u8], address: usize, offered: usize) -> (r: RawWrite)
        requires self.valid(), offered > 0,
        ensures r == (self.laws().write)(self.rounds(), signal@, address, offered),
            r matches RawWrite::Bytes(n) ==> n <= offered;
    fn on_flush(&self, signal: &[u8], address: usize) -> (r: Result<(), i32>)
        requires self.valid(),
        ensures r == (self.laws().flush)(self.rounds(), signal@, address);
    fn returned(&mut self, signal: &[u8], event: Option<Event>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).laws() == old(self).laws(),
            final(self).rounds() == old(self).rounds().push((signal@, projected(event)));
}

pub fn record<P: Policy>(policy: &mut P, signal: &[u8], raw: &Option<Return>)
    requires old(policy).valid(),
    ensures final(policy).valid(), final(policy).laws() == old(policy).laws(),
        final(policy).rounds() == old(policy).rounds().push((signal@, visible(*raw))),
{
    policy.returned(signal, normalize(raw))
}

pub struct FeedbackHost<'a, P: Policy> {
    policy: &'a P,
    signal: &'a [u8],
    calls: Ghost<Seq<HostCall>>,
}
impl<'a, P: Policy> FeedbackHost<'a, P> {
    #[verifier::type_invariant]
    spec fn wf(&self) -> bool { self.policy.valid() }

    pub fn new(policy: &'a P, signal: &'a [u8]) -> (h: Self)
        requires policy.valid(),
        ensures h.events().len() == 0,
            forall|c: HostCall| #[trigger] h.allows(c) == permitted(policy.laws(), policy.rounds(), signal@, c),
    {
        Self { policy, signal, calls: Ghost(Seq::empty()) }
    }
}
impl<'a, P: Policy> Host for FeedbackHost<'a, P> {
    closed spec fn events(&self) -> Seq<HostCall> { self.calls@ }
    closed spec fn allows(&self, c: HostCall) -> bool {
        permitted(self.policy.laws(), self.policy.rounds(), self.signal@, c)
    }
    fn write(&mut self, address: usize, offered: usize) -> (r: RawWrite) {
        proof { use_type_invariant(&*self); }
        let r = self.policy.on_write(self.signal, address, offered);
        proof { self.calls = Ghost(self.events().push(HostCall::Write(address, offered, r))); }
        r
    }
    fn flush(&mut self, address: usize) -> (r: Result<(), i32>) {
        proof { use_type_invariant(&*self); }
        let r = self.policy.on_flush(self.signal, address);
        proof { self.calls = Ghost(self.events().push(HostCall::Flush(address, r))); }
        r
    }
}

#[derive(Debug)]
pub struct Entry { pub signal: Vec<u8>, pub event: Option<Event> }

pub open spec fn history(entries: Seq<Entry>) -> History {
    entries.map(|_i: int, entry: Entry| (entry.signal@, projected(entry.event)))
}

/// An executable rule may inspect the entire ordered public transcript, including actual
/// transferred bytes. Each rule instance fixes its configuration and random tape.
pub trait Rule {
    spec fn laws(&self) -> Laws;
    fn select(&self, entries: &[Entry], signal: &[u8]) -> (r: Option<usize>)
        ensures r == (self.laws().choose)(history(entries@), signal@);
    fn write(&self, entries: &[Entry], signal: &[u8], address: usize, offered: usize) -> (r: RawWrite)
        requires offered > 0,
        ensures r == (self.laws().write)(history(entries@), signal@, address, offered),
            r matches RawWrite::Bytes(n) ==> n <= offered;
    fn flush(&self, entries: &[Entry], signal: &[u8], address: usize) -> (r: Result<(), i32>)
        ensures r == (self.laws().flush)(history(entries@), signal@, address);
}

pub struct Journal<R: Rule> { rule: R, entries: Vec<Entry> }
impl<R: Rule> Journal<R> {
    pub fn new(rule: R) -> (p: Self)
        ensures p.valid(), p.laws() == rule.laws(), p.rounds().len() == 0,
    {
        Self { rule, entries: Vec::new() }
    }
    pub fn entries(&self) -> (r: &[Entry]) ensures history(r@) == self.rounds() {
        self.entries.as_slice()
    }
}

impl<R: Rule> Policy for Journal<R> {
    open spec fn valid(&self) -> bool { true }
    closed spec fn laws(&self) -> Laws { self.rule.laws() }
    closed spec fn rounds(&self) -> History { history(self.entries@) }
    fn select(&self, signal: &[u8]) -> (r: Option<usize>) {
        self.rule.select(self.entries.as_slice(), signal)
    }
    fn on_write(&self, signal: &[u8], address: usize, offered: usize) -> (r: RawWrite) {
        self.rule.write(self.entries.as_slice(), signal, address, offered)
    }
    fn on_flush(&self, signal: &[u8], address: usize) -> (r: Result<(), i32>) {
        self.rule.flush(self.entries.as_slice(), signal, address)
    }
    fn returned(&mut self, signal: &[u8], event: Option<Event>) {
        let mut saved = Vec::new();
        saved.extend_from_slice(signal);
        assert(saved@ =~= signal@);
        self.entries.push(Entry { signal: saved, event });
        assert forall|i: int| 0 <= i < self.rounds().len() implies
            #[trigger] self.rounds()[i] == old(self).rounds().push((signal@, projected(event)))[i] by {
            if i < old(self).entries.len() {
                assert(self.entries@[i] == old(self).entries@[i]);
            } else {
                assert(self.entries@[i].event == event);
            }
        }
        assert(self.rounds() =~= old(self).rounds().push((signal@, projected(event))));
    }
}
}
