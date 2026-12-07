//! One protected datagram and its stopped public admission view.
use vstd::prelude::*;

verus! {

// Published is the kernel's atomic send, which may precede the issuer's
// observed return. A failed send has no Published event. Actual times, errors,
// wake observations and any other public facts belong in Observation.
pub enum Event<H> { Published(Seq<u8>), Receive, Retire, Observation(H) }
pub enum Public<H> { Published, Retire, Observation(H) }

pub struct State {
    pub offered: Option<Seq<u8>>,
    pub taken: bool,
    pub retired: bool,
}

pub open spec fn initial() -> State {
    State { offered: None, taken: false, retired: false }
}

pub open spec fn step<H>(s: State, e: Event<H>) -> State {
    match e {
        Event::Published(body) if !s.retired && s.offered.is_none() =>
            State { offered: Some(body), ..s },
        Event::Receive if !s.retired && s.offered.is_some() =>
            State { taken: true, ..s },
        Event::Retire => State { retired: true, ..s },
        _ => s,
    }
}

pub open spec fn scheduled(s: State) -> bool {
    !s.retired && s.offered.is_some() && s.offered.unwrap().len() == 1052
}

// The receiver's first successful read consumes a whole packet. This
// models one evaluation entry, even if the issuer sends another packet.
pub open spec fn enters<H>(s: State, e: Event<H>) -> bool {
    scheduled(s) && !s.taken && e == Event::<H>::Receive
}

pub open spec fn history<H>(t: Seq<Event<H>>) -> State decreases t.len() {
    if t.len() == 0 { initial() }
    else { step(history(t.drop_last()), t.last()) }
}

pub open spec fn entries<H>(t: Seq<Event<H>>) -> nat decreases t.len() {
    if t.len() == 0 { 0 }
    else {
        let prefix = t.drop_last();
        entries(prefix) + if enters(history(prefix), t.last()) { 1nat } else { 0nat }
    }
}

pub proof fn one_evaluation<H>(t: Seq<Event<H>>)
    ensures entries(t) == (if history(t).taken && history(t).offered.is_some()
                            && history(t).offered.unwrap().len() == 1052 { 1nat } else { 0nat }),
            history(t).taken ==> history(t).offered.is_some(),
    decreases t.len()
{
    if t.len() > 0 { one_evaluation(t.drop_last()); }
}

// The full value consumed by evaluation is the first datagram published
// before retirement. In particular a later datagram cannot extend a short
// first message, replace the first value, or start a second evaluation.
pub open spec fn first_offer<H>(t: Seq<Event<H>>) -> Option<Seq<u8>> decreases t.len() {
    if t.len() == 0 { None } else {
        match t[0] {
            Event::Published(body) => Some(body),
            Event::Retire => None,
            _ => first_offer(t.drop_first()),
        }
    }
}

pub open spec fn eval_inputs<H>(t: Seq<Event<H>>) -> Seq<Seq<u8>> decreases t.len() {
    if t.len() == 0 { Seq::empty() } else {
        let prefix = t.drop_last();
        let bodies = eval_inputs(prefix);
        if enters(history(prefix), t.last()) { bodies.push(history(prefix).offered.unwrap()) }
        else { bodies }
    }
}

// After actual worker exit, canceling any remaining encoder work cannot
// change the worker input or start another evaluation, for any later suffix.
pub proof fn retired_input_frozen<H>(prefix: Seq<Event<H>>, later: Seq<Event<H>>)
    requires history(prefix).retired,
    ensures history(prefix + later) == history(prefix),
            eval_inputs(prefix + later) == eval_inputs(prefix),
            entries(prefix + later) == entries(prefix),
    decreases later.len()
{
    if later.len() == 0 {
        assert(prefix + later == prefix);
    } else {
        let prior = prefix + later.drop_last();
        retired_input_frozen(prefix, later.drop_last());
        assert((prefix + later).drop_last() == prior);
        assert((prefix + later).last() == later.last());
    }
}

pub proof fn first_offer_step<H>(t: Seq<Event<H>>, e: Event<H>)
    ensures first_offer(t.push(e)) == match e {
        Event::Published(b) if first_offer(t).is_none() && !t.contains(Event::Retire) => Some(b),
        _ => first_offer(t),
    },
    decreases t.len()
{
    if t.len() > 0 {
        let tail = t.drop_first();
        assert(t.push(e).drop_first() == tail.push(e));
        assert(t == seq![t[0]] + tail);
        if t[0] != Event::Retire {
            assert(t.contains(Event::Retire) == tail.contains(Event::Retire)) by {
                if t.contains(Event::Retire) {
                    let i = choose|i:int| 0 <= i < t.len() && t[i] == Event::Retire;
                    assert(tail[i-1] == t[i]);
                }
                if tail.contains(Event::Retire) {
                    let i = choose|i:int| 0 <= i < tail.len() && tail[i] == Event::Retire;
                    assert(t[i+1] == tail[i]);
                }
            }
        }
        first_offer_step(tail, e);
        assert(t.push(e)[0] == t[0]);
        match t[0] {
            Event::Retire => { assert(t.contains(Event::Retire)); }
            Event::Published(_) => {}
            _ => { assert(first_offer(t.push(e)) == first_offer(tail.push(e))); }
        }
    } else {
        assert(t.push(e)[0] == e);
        assert(t.push(e).drop_first().len() == 0);
        reveal_with_fuel(first_offer, 2);
    }
}

pub proof fn exact_mailbox_input<H>(t: Seq<Event<H>>)
    ensures history(t).offered == first_offer(t),
            history(t).retired == t.contains(Event::Retire),
            eval_inputs(t) == if entries(t) == 1 { seq![first_offer(t).unwrap()] } else { Seq::empty() },
    decreases t.len()
{
    if t.len() > 0 {
        let prefix = t.drop_last();
        let e = t.last();
        assert(prefix.push(e) == t);
        exact_mailbox_input(prefix);
        first_offer_step(prefix, e);
        one_evaluation(prefix);
        assert(t.contains(Event::Retire) == (prefix.contains(Event::Retire) || e == Event::Retire)) by {
            if t.contains(Event::Retire) {
                let i = choose|i:int| 0 <= i < t.len() && t[i] == Event::Retire;
                if i < prefix.len() { assert(prefix[i] == t[i]); }
            }
            if prefix.contains(Event::Retire) {
                let i = choose|i:int| 0 <= i < prefix.len() && prefix[i] == Event::Retire;
                assert(t[i] == prefix[i]);
            }
        }
    }
}

pub open spec fn project<H>(t: Seq<Event<H>>) -> Seq<Public<H>> decreases t.len() {
    if t.len() == 0 { Seq::empty() }
    else {
        let prefix = project(t.drop_last());
        match t.last() {
            Event::Published(_) => prefix.push(Public::Published),
            Event::Retire => prefix.push(Public::Retire),
            Event::Observation(h) => prefix.push(Public::Observation(h)),
            Event::Receive => prefix,
        }
    }
}

// All packets a conforming protected sender publishes have the fixed width.
// The public replay depends only on publication and retirement. Arbitrary
// private receive delays or a receiver that never runs are permitted.
pub open spec fn fixed<H>(t: Seq<Event<H>>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> match #[trigger] t[i] {
        Event::Published(b) => b.len() == 1052, _ => true,
    }
}

pub open spec fn replay<H>(p: Seq<Public<H>>) -> (bool,bool) decreases p.len() {
    if p.len() == 0 { (false, false) } else {
        let (offered, retired) = replay(p.drop_last());
        match p.last() {
            Public::Published => (offered || !retired, retired),
            Public::Retire => (offered, true),
            Public::Observation(_) => (offered, retired),
        }
    }
}

pub proof fn stopped_replay<H>(t: Seq<Event<H>>)
    requires fixed(t),
    ensures replay(project(t)) == (history(t).offered.is_some(), history(t).retired),
            history(t).offered.is_some() ==> history(t).offered.unwrap().len() == 1052,
            scheduled(history(t)) == (replay(project(t)).0 && !replay(project(t)).1),
    decreases t.len()
{
    if t.len() > 0 {
        let prefix = t.drop_last();
        assert forall|i: int| 0 <= i < prefix.len() implies #[trigger] prefix[i] == t[i] by {};
        assert(prefix.push(t.last()) == t);
        stopped_replay(prefix);
        let p = project(prefix);
        match t.last() {
            Event::Published(_) => {
                assert(t[t.len()-1] == t.last());
                assert(project(t) == p.push(Public::Published));
                assert(project(t).drop_last() == p);
                assert(project(t).last() == Public::Published);
            }
            Event::Retire => {
                assert(project(t) == p.push(Public::Retire));
                assert(project(t).drop_last() == p);
                assert(project(t).last() == Public::Retire);
            }
            Event::Observation(h) => {
                assert(project(t) == p.push(Public::Observation(h)));
                assert(project(t).drop_last() == p);
                assert(project(t).last() == Public::Observation(h));
            }
            Event::Receive => { assert(project(t) == p); }
        }
        assert(replay(project(t)) == (history(t).offered.is_some(), history(t).retired));
    } else {
        assert(project(t).len() == 0);
    }
}

// A stopped observer supplied with publication already knows authorization.
// This applies to any test and any two traces, including different private
// packet contents and different receive schedules.
pub proof fn admission_test<H>(a: Seq<Event<H>>, b: Seq<Event<H>>,
    test: spec_fn(Seq<Public<H>>, bool) -> bool)
    requires fixed(a), fixed(b), project(a) == project(b),
    ensures test(project(a), scheduled(history(a))) == test(project(b), scheduled(history(b))),
{
    stopped_replay(a);
    stopped_replay(b);
}

// If the host has seen only the send command, the kernel may already have
// queued and consumed the packet before the issuing thread records a return.
pub open spec fn observed_only<H>(t: Seq<Event<H>>) -> Seq<H> decreases t.len() {
    if t.len() == 0 { Seq::empty() } else {
        let p = observed_only(t.drop_last());
        match t.last() { Event::Observation(h) => p.push(h), _ => p }
    }
}

pub proof fn pending_return_cut<H>(command: H, body: Seq<u8>)
    requires body.len() == 1052,
    ensures ({
        let before = seq![Event::Observation(command)];
        let after = before.push(Event::Published(body)).push(Event::Receive);
        &&& observed_only(before) == observed_only(after)
        &&& !scheduled(history(before))
        &&& scheduled(history(after))
        &&& entries(before) == 0
        &&& entries(after) == 1
    })
{
    let before = seq![Event::Observation(command)];
    let sent = before.push(Event::Published(body));
    let after = sent.push(Event::Receive);
    assert(before.drop_last() == Seq::empty());
    assert(sent.drop_last() == before);
    assert(after.drop_last() == sent);
    reveal_with_fuel(observed_only, 4);
    reveal_with_fuel(history, 4);
    reveal_with_fuel(entries, 4);
}
}
