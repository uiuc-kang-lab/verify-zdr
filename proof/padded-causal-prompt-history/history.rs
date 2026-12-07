//! Derive the request gate from a trusted, ordered transcript extension.
use crate::gate;
use vstd::prelude::*;

verus! {

pub enum Public<R> {
    Original(R),
    Prompt(gate::Notice),
}

// Select is this controller's existing action, available in its own journal.
// It is not a new disclosure to a receiver of the public transcript.
pub enum Row<R> {
    Seen(Public<R>),
    OwnSelect(usize),
}

pub open spec fn public<R>(h: Seq<Row<R>>) -> Seq<Public<R>>
    decreases h.len(),
{
    if h.len() == 0 { seq![] } else {
        let prior = public(h.drop_last());
        match h.last() {
            Row::Seen(e) => prior.push(e),
            Row::OwnSelect(_) => prior,
        }
    }
}

pub open spec fn raw<R>(h: Seq<Public<R>>) -> Seq<R>
    decreases h.len(),
{
    if h.len() == 0 { seq![] } else {
        let prior = raw(h.drop_last());
        match h.last() {
            Public::Original(r) => prior.push(r),
            Public::Prompt(_) => prior,
        }
    }
}

pub open spec fn stimulus<R>(r: Row<R>) -> gate::Stimulus {
    match r {
        Row::Seen(Public::Original(_)) => gate::Stimulus::Other,
        Row::Seen(Public::Prompt(n)) => gate::Stimulus::Completed(n),
        Row::OwnSelect(j) => gate::Stimulus::Select(j),
    }
}

pub open spec fn stimuli<R>(h: Seq<Row<R>>) -> Seq<gate::Stimulus> {
    h.map_values(|row: Row<R>| stimulus(row))
}

pub open spec fn lookup<R>(count: nat, prior: Seq<Row<R>>) -> Seq<gate::Gate> {
    gate::replay(Seq::new(count, |_| gate::Gate::Processing), stimuli(prior)).0
}

pub open spec fn decision<R>(count: nat, prior: Seq<Row<R>>, session: usize) -> gate::Decision {
    gate::act(lookup(count, prior), gate::Stimulus::Select(session)).1
}

// The incremental implementation consumes exactly the next observed row.
pub fn apply<R>(slots: &mut Vec<gate::Gate>, observed: &Row<R>) -> (d: gate::Decision)
    ensures ({
        let result = gate::act(old(slots)@, stimulus(*observed));
        final(slots)@ == result.0 && d == result.1
    }),
{
    let event = match observed {
        Row::Seen(Public::Original(_)) => gate::Stimulus::Other,
        Row::Seen(Public::Prompt(notice)) => gate::Stimulus::Completed(*notice),
        Row::OwnSelect(session) => gate::Stimulus::Select(*session),
    };
    gate::advance(slots, event)
}

// Finish enters only through the trusted prompt-completion callback.
pub enum Input<R, Q, F> {
    Original(R),
    Finish(usize, gate::Completion<Q, F>),
    Select(usize),
}

pub open spec fn source_event<R, Q, F>(e: Input<R, Q, F>) -> gate::Event<Q, F> {
    match e {
        Input::Original(_) => gate::Event::Other,
        Input::Finish(j, value) => gate::Event::Finish(j, value),
        Input::Select(j) => gate::Event::Select(j),
    }
}

pub open spec fn recorded<R, Q, F>(
    e: Input<R, Q, F>, c: gate::Cut<Q, F>,
) -> Option<Row<R>> {
    match e {
        Input::Original(r) => Some(Row::Seen(Public::Original(r))),
        Input::Select(j) => Some(Row::OwnSelect(j)),
        Input::Finish(_, _) => match c.stimulus {
            gate::Stimulus::Completed(n) => Some(Row::Seen(Public::Prompt(n))),
            _ => None,
        },
    }
}

pub struct Capture<R, Q, F> {
    pub journal: Seq<Row<R>>,
    pub slots: Seq<gate::Private<Q, F>>,
}

pub open spec fn fresh<Q, F>(count: nat) -> Seq<gate::Private<Q, F>> {
    Seq::new(count, |_| gate::Private::Processing)
}

pub open spec fn capture<R, Q, F>(count: nat, events: Seq<Input<R, Q, F>>) -> Capture<R, Q, F>
    decreases events.len(),
{
    if events.len() == 0 {
        Capture { journal: seq![], slots: fresh(count) }
    } else {
        let prior = capture(count, events.drop_last());
        let e = events.last();
        let cut = gate::source(prior.slots, source_event(e));
        let journal = match recorded(e, cut) { Some(r) => prior.journal.push(r), None => prior.journal };
        Capture { journal, slots: cut.slots }
    }
}

pub open spec fn originals<R, Q, F>(events: Seq<Input<R, Q, F>>) -> Seq<R>
    decreases events.len(),
{
    if events.len() == 0 { seq![] } else {
        let prior = originals(events.drop_last());
        match events.last() { Input::Original(r) => prior.push(r), _ => prior }
    }
}

pub proof fn reconstruct<R, Q, F>(count: nat, events: Seq<Input<R, Q, F>>, session: usize)
    ensures ({
        let run = capture(count, events);
        let reference = gate::capture(fresh(count), events.map_values(|e| source_event(e)));
        let trace = stimuli(run.journal);
        let decoded = gate::replay(Seq::new(count, |_| gate::Gate::Processing), trace);
        &&& run.slots == reference.slots
        &&& decoded.0 == gate::public_slots(run.slots)
        &&& raw(public(run.journal)) == originals(events)
        &&& gate::notices(trace, session) == gate::notices(reference.public, session)
        &&& gate::decisions(decoded.1, session) == gate::decisions(reference.decisions, session)
    }),
    decreases events.len(),
{
    let base = Seq::new(count, |_| gate::Gate::Processing);
    if events.len() == 0 {
        assert(base =~= gate::public_slots(fresh::<Q, F>(count)));
    } else {
        let prefix = events.drop_last();
        reconstruct(count, prefix, session);
        let prior = capture(count, prefix);
        let e = events.last();
        let cut = gate::source(prior.slots, source_event(e));
        gate::one_cut(prior.slots, source_event(e));
        let mapped = events.map_values(|p| source_event(p));
        let reference = gate::capture(fresh(count), prefix.map_values(|p| source_event(p)));
        assert(mapped.drop_last() =~= prefix.map_values(|p| source_event(p)));
        assert(mapped.last() == source_event(e));
        assert(reference.public.push(cut.stimulus).drop_last() =~= reference.public);
        assert(reference.decisions.push(cut.decision).drop_last() =~= reference.decisions);
        let old = stimuli(prior.journal);
        if let Some(r) = recorded(e, cut) {
            let extended = prior.journal.push(r);
            assert(extended.drop_last() =~= prior.journal);
            assert(stimulus(r) == cut.stimulus);
            assert(stimuli(extended) =~= old.push(cut.stimulus));
            assert(stimuli(extended).drop_last() =~= old);
            let published = public(prior.journal);
            if let Row::Seen(row) = r {
                assert(public(extended) == published.push(row));
                assert(published.push(row).drop_last() =~= published);
            }
            let last = gate::act(gate::replay(base, old).0, cut.stimulus).1;
            let done = gate::replay(base, old).1;
            assert(done.push(last).drop_last() =~= done);
        } else {
            assert(cut.stimulus is Other && cut.decision is Wait);
        }
    }
}

// The current choice uses only the prefix. A later trusted Finish can affect
// later choices, including a retry of a previous pending selection.
pub proof fn next_is_causal<R, Q, F>(count: nat, events: Seq<Input<R, Q, F>>, session: usize)
    ensures ({
        let prefix = capture(count, events);
        let cut = gate::source(prefix.slots, gate::Event::<Q, F>::Select(session));
        &&& lookup(count, prefix.journal) == gate::public_slots(prefix.slots)
        &&& decision(count, prefix.journal, session) == cut.decision
        &&& session < count && prefix.slots[session as int] is Processing ==> cut.decision is Wait
    }),
{
    reconstruct(count, events, session);
    let p = capture(count, events);
    gate::one_cut(p.slots, gate::Event::<Q, F>::Select(session));
}

pub proof fn one_shot<R, Q, F>(count: nat, events: Seq<Input<R, Q, F>>, session: usize)
    requires session < count,
    ensures ({
        let h = stimuli(capture(count, events).journal);
        &&& gate::notices(h, session) <= 1
        &&& gate::decisions(gate::replay(Seq::new(count, |_| gate::Gate::Processing), h).1, session) <= 1
    }),
{
    reconstruct(count, events, session);
    gate::at_most_one(fresh(count), events.map_values(|p| source_event(p)), session);
}

pub proof fn trusted_publication<R, Q, F>(count: nat, events: Seq<Input<R, Q, F>>,
    session: usize, result: gate::Completion<Q, F>)
    ensures ({
        let before = capture(count, events);
        let after = capture(count, events.push(Input::Finish(session, result)));
        let accepted = gate::accepted(result);
        let visible = public(before.journal);
        &&& public(after.journal) == if session < before.slots.len()
            && before.slots[session as int] is Processing {
            visible.push(Public::Prompt(gate::Notice { session, accepted }))
        } else { visible }
        &&& raw(public(after.journal)) == raw(visible)
    }),
{
    let next = Input::Finish(session, result);
    let extended = events.push(next);
    assert(extended.drop_last() =~= events);
    let prefix = capture(count, events);
    let c = gate::source(prefix.slots, source_event(next));
    if let Some(row) = recorded(next, c) {
        let journal = prefix.journal.push(row);
        assert(journal.drop_last() =~= prefix.journal);
        let visible = public(journal);
        assert(visible.drop_last() =~= public(prefix.journal));
    }
}

pub proof fn private_reason_erased<R, Q, F>(count: nat, events: Seq<Input<R, Q, F>>,
    session: usize, a: gate::Completion<Q, F>, b: gate::Completion<Q, F>)
    requires gate::accepted(a) == gate::accepted(b),
    ensures ({
        let x = capture(count, events.push(Input::Finish(session, a)));
        let y = capture(count, events.push(Input::Finish(session, b)));
        &&& x.journal == y.journal
        &&& gate::public_slots(x.slots) == gate::public_slots(y.slots)
    }),
{
    assert(events.push(Input::Finish(session, a)).drop_last() =~= events);
    assert(events.push(Input::Finish(session, b)).drop_last() =~= events);
    let prior = capture(count, events);
    gate::erase_private_result(prior.slots, session, a, b);
}

pub proof fn same_authorized_choice<R, Q, F, X, Y>(count: nat,
    left: Seq<Input<R, Q, F>>, right: Seq<Input<R, X, Y>>, session: usize)
    requires capture(count, left).journal == capture(count, right).journal,
    ensures gate::source(capture(count, left).slots, gate::Event::<Q, F>::Select(session)).decision
        == gate::source(capture(count, right).slots, gate::Event::<X, Y>::Select(session)).decision,
{
    next_is_causal(count, left, session);
    next_is_causal(count, right, session);
}

} // verus!
