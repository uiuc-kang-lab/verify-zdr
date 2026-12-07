//! The public projection of trusted prompt completion and request selection.
use vstd::prelude::*;

verus! {

pub enum Completion<Request, Failure> {
    Formed(Request),
    Rejected(Failure),
}

pub open spec fn accepted<Request, Failure>(completion: Completion<Request, Failure>) -> bool {
    completion is Formed
}

pub enum Private<Request, Failure> {
    Processing,
    Finished(Completion<Request, Failure>),
    Decided(Completion<Request, Failure>),
}

#[derive(Clone, Copy)]
pub enum Gate {
    Processing,
    Ready(bool),
    Decided,
}

#[derive(Clone, Copy)]
pub struct Notice {
    pub session: usize,
    pub accepted: bool,
}

#[derive(Clone, Copy)]
pub enum Stimulus {
    Other,
    Completed(Notice),
    Select(usize),
}

#[derive(Clone, Copy)]
pub enum Decision {
    Wait,
    Request(usize, bool),
}

pub open spec fn view<Request, Failure>(slot: Private<Request, Failure>) -> Gate {
    match slot {
        Private::Processing => Gate::Processing,
        Private::Finished(result) => Gate::Ready(accepted(result)),
        Private::Decided(_) => Gate::Decided,
    }
}

pub open spec fn public_slots<Request, Failure>(slots: Seq<Private<Request, Failure>>) -> Seq<Gate> {
    Seq::new(slots.len(), |i: int| view(slots[i]))
}

pub open spec fn act(slots: Seq<Gate>, event: Stimulus) -> (Seq<Gate>, Decision) {
    match event {
        Stimulus::Completed(notice)
            if notice.session < slots.len() && slots[notice.session as int] is Processing =>
            (slots.update(notice.session as int, Gate::Ready(notice.accepted)), Decision::Wait),
        Stimulus::Select(session) if session < slots.len() => match slots[session as int] {
            Gate::Ready(bit) =>
                (slots.update(session as int, Gate::Decided), Decision::Request(session, bit)),
            _ => (slots, Decision::Wait),
        },
        _ => (slots, Decision::Wait),
    }
}

// This is the simulator's request controller. It reads one public slot at
// each selected cut. The allocator/registry supplies the session ordinal.
pub fn advance(slots: &mut Vec<Gate>, event: Stimulus) -> (decision: Decision)
    ensures {
        let result = act(old(slots)@, event);
        final(slots)@ == result.0 && decision == result.1
    },
{
    match event {
        Stimulus::Completed(notice) => {
            if notice.session < slots.len() {
                if let Gate::Processing = slots[notice.session] {
                    slots.set(notice.session, Gate::Ready(notice.accepted));
                }
            }
        },
        Stimulus::Select(session) => {
            if session < slots.len() {
                if let Gate::Ready(bit) = slots[session] {
                    slots.set(session, Gate::Decided);
                    return Decision::Request(session, bit);
                }
            }
        },
        Stimulus::Other => {},
    }
    Decision::Wait
}

// Run on the trusted client side at the ordinary completion cut. This reads
// only the result variant and keeps the private result with its owner.
pub fn publish<Request, Failure>(slots: &mut Vec<Gate>, session: usize,
    completion: &Completion<Request, Failure>) -> (out: Option<Notice>)
    ensures ({
        if session < old(slots)@.len() && old(slots)@[session as int] is Processing {
            let notice = Notice { session, accepted: accepted(*completion) };
            out == Some(notice)
                && final(slots)@ == act(old(slots)@, Stimulus::Completed(notice)).0
        } else {
            out.is_none() && final(slots)@ == old(slots)@
        }
    }),
{
    if session >= slots.len() {
        return None;
    }
    if let Gate::Processing = slots[session] {
        let accepted = match completion {
            Completion::Formed(_) => true,
            Completion::Rejected(_) => false,
        };
        let notice = Notice { session, accepted };
        advance(slots, Stimulus::Completed(notice));
        Some(notice)
    } else {
        None
    }
}

pub enum Event<Request, Failure> {
    Other,
    Finish(usize, Completion<Request, Failure>),
    Select(usize),
}

pub struct Cut<Request, Failure> {
    pub slots: Seq<Private<Request, Failure>>,
    pub stimulus: Stimulus,
    pub decision: Decision,
}

// Only the trusted completion callback constructs Finish. The environment
// can select an action and schedule a cut, but cannot supply its completion.
pub open spec fn source<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    event: Event<Request, Failure>) -> Cut<Request, Failure> {
    match event {
        Event::Finish(session, completion)
            if session < slots.len() && slots[session as int] is Processing => Cut {
            slots: slots.update(session as int, Private::Finished(completion)),
            stimulus: Stimulus::Completed(Notice { session, accepted: accepted(completion) }),
            decision: Decision::Wait,
        },
        Event::Select(session) if session < slots.len() => match slots[session as int] {
            Private::Finished(completion) => Cut {
                slots: slots.update(session as int, Private::Decided(completion)),
                stimulus: Stimulus::Select(session),
                decision: Decision::Request(session, accepted(completion)),
            },
            _ => Cut { slots, stimulus: Stimulus::Select(session), decision: Decision::Wait },
        },
        Event::Select(session) =>
            Cut { slots, stimulus: Stimulus::Select(session), decision: Decision::Wait },
        _ => Cut { slots, stimulus: Stimulus::Other, decision: Decision::Wait },
    }
}

proof fn update_view<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    i: int, slot: Private<Request, Failure>)
    requires 0 <= i < slots.len(),
    ensures public_slots(slots.update(i, slot))
        == public_slots(slots).update(i, view(slot)),
{
    assert(public_slots(slots.update(i, slot))
        =~= public_slots(slots).update(i, view(slot)));
}

pub proof fn one_cut<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    event: Event<Request, Failure>)
    ensures ({
        let cut = source(slots, event);
        act(public_slots(slots), cut.stimulus) == (public_slots(cut.slots), cut.decision)
    }),
{
    let cut = source(slots, event);
    match event {
        Event::Finish(session, completion)
            if session < slots.len() && slots[session as int] is Processing => {
            assert(public_slots(slots)[session as int] == Gate::Processing);
            update_view(slots, session as int, Private::Finished(completion));
        },
        Event::Select(session) if session < slots.len() => {
            assert(public_slots(slots)[session as int] == view(slots[session as int]));
            if let Private::Finished(completion) = slots[session as int] {
                update_view(slots, session as int, Private::Decided(completion));
            }
        },
        _ => {},
    }
}

pub proof fn complete_once<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    session: usize, completion: Completion<Request, Failure>, next: Completion<Request, Failure>)
    requires session < slots.len(), slots[session as int] is Processing,
    ensures ({
        let first = source(slots, Event::Finish(session, completion));
        let repeat = source(first.slots, Event::Finish(session, next));
        let selected = source(first.slots, Event::Select(session));
        let selected_again = source(selected.slots, Event::Select(session));
        &&& first.stimulus == Stimulus::Completed(Notice { session, accepted: accepted(completion) })
        &&& repeat.slots == first.slots && repeat.stimulus is Other
        &&& selected.decision == Decision::Request(session, accepted(completion))
        &&& selected_again.decision is Wait
        &&& source(selected.slots, Event::Finish(session, next)).stimulus is Other
        &&& forall|i: int| 0 <= i < slots.len() && i != session as int
            ==> (#[trigger] selected.slots[i]) == slots[i]
    }),
{}

pub proof fn pending<Request, Failure>(slots: Seq<Private<Request, Failure>>, session: usize)
    requires session < slots.len(), slots[session as int] is Processing,
    ensures ({
        let cut = source(slots, Event::Select(session));
        cut.slots == slots && cut.decision is Wait
    }),
{}

pub proof fn erase_private_result<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    session: usize, a: Completion<Request, Failure>, b: Completion<Request, Failure>)
    requires accepted(a) == accepted(b),
    ensures ({
        let left = source(slots, Event::Finish(session, a));
        let right = source(slots, Event::Finish(session, b));
        left.stimulus == right.stimulus && public_slots(left.slots) == public_slots(right.slots)
    }),
{
    if session < slots.len() && slots[session as int] is Processing {
        update_view(slots, session as int, Private::Finished(a));
        update_view(slots, session as int, Private::Finished(b));
    }
}

pub struct Capture<Request, Failure> {
    pub slots: Seq<Private<Request, Failure>>,
    pub public: Seq<Stimulus>,
    pub decisions: Seq<Decision>,
}

pub open spec fn capture<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    events: Seq<Event<Request, Failure>>) -> Capture<Request, Failure>
    decreases events.len(),
{
    if events.len() == 0 {
        Capture { slots, public: seq![], decisions: seq![] }
    } else {
        let prior = capture(slots, events.drop_last());
        let cut = source(prior.slots, events.last());
        Capture {
            slots: cut.slots,
            public: prior.public.push(cut.stimulus),
            decisions: prior.decisions.push(cut.decision),
        }
    }
}

pub open spec fn replay(slots: Seq<Gate>, events: Seq<Stimulus>) -> (Seq<Gate>, Seq<Decision>)
    decreases events.len(),
{
    if events.len() == 0 {
        (slots, seq![])
    } else {
        let prior = replay(slots, events.drop_last());
        let (next, decision) = act(prior.0, events.last());
        (next, prior.1.push(decision))
    }
}

// Supply the actual reached prefix, including one ending during processing.
// This one simulator controller never consults the retained private outcome.
pub proof fn every_prefix<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    events: Seq<Event<Request, Failure>>)
    ensures ({
        let actual = capture(slots, events);
        replay(public_slots(slots), actual.public) == (public_slots(actual.slots), actual.decisions)
    }),
    decreases events.len(),
{
    if events.len() > 0 {
        let prior = capture(slots, events.drop_last());
        let cut = source(prior.slots, events.last());
        every_prefix(slots, events.drop_last());
        one_cut(prior.slots, events.last());
        assert(prior.public.push(cut.stimulus).drop_last() =~= prior.public);
    }
}

// Holds between independently chosen private environments with the same
// permitted addressed stimuli, even when their payload types differ.
pub proof fn shared<R, F, S, E>(left: Seq<Private<R, F>>, a: Seq<Event<R, F>>,
    right: Seq<Private<S, E>>, b: Seq<Event<S, E>>)
    requires public_slots(left) == public_slots(right),
        capture(left, a).public == capture(right, b).public,
    ensures capture(left, a).decisions == capture(right, b).decisions,
{
    every_prefix(left, a);
    every_prefix(right, b);
}

pub open spec fn notices(events: Seq<Stimulus>, session: usize) -> nat
    decreases events.len(),
{
    if events.len() == 0 { 0 } else {
        notices(events.drop_last(), session) + if events.last() matches Stimulus::Completed(n)
            && n.session == session { 1nat } else { 0nat }
    }
}

pub open spec fn decisions(events: Seq<Decision>, session: usize) -> nat
    decreases events.len(),
{
    if events.len() == 0 { 0 } else {
        decisions(events.drop_last(), session) + if events.last() matches Decision::Request(s, _)
            && s == session { 1nat } else { 0nat }
    }
}

pub proof fn at_most_one<Request, Failure>(slots: Seq<Private<Request, Failure>>,
    events: Seq<Event<Request, Failure>>, session: usize)
    requires session < slots.len(),
    ensures ({
        let run = capture(slots, events);
        &&& run.slots.len() == slots.len()
        &&& notices(run.public, session) + if slots[session as int] is Processing { 0nat } else { 1nat }
            == if run.slots[session as int] is Processing { 0nat } else { 1nat }
        &&& decisions(run.decisions, session) + if slots[session as int] is Decided { 1nat } else { 0nat }
            == if run.slots[session as int] is Decided { 1nat } else { 0nat }
    }),
    decreases events.len(),
{
    if events.len() > 0 {
        at_most_one(slots, events.drop_last(), session);
        let prior = capture(slots, events.drop_last());
        let event = events.last();
        let cut = source(prior.slots, event);
        assert(prior.public.push(cut.stimulus).drop_last() =~= prior.public);
        assert(prior.decisions.push(cut.decision).drop_last() =~= prior.decisions);
        match event {
            Event::Finish(j, _) => { if j == session {} },
            Event::Select(j) => { if j == session {} },
            Event::Other => {},
        }
    }
}

}
