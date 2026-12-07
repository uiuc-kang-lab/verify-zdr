//! Instantiate the stock request controller on the reached prompt journal.
use crate::{
    common, dynamic, dynamic_emission as send, emission, joint, machine, ordinary,
    prompt_application as prompt, prompt_gate as gate, prompt_history as history,
    raw_driver as raw, raw_history, schedule, timed,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Original = (joint::Bytes, raw::Visible);
pub type Journal = Seq<history::Row<Original>>;
pub type Inputs<Failure> = Seq<history::Input<Original, joint::Bytes, Failure>>;
pub type Route = spec_fn(raw::Public, joint::Bytes, emission::Action) -> Option<usize>;

pub open spec fn projected(prior: Journal) -> raw::Public {
    history::raw(history::public(prior))
}

// The implicit callback of the old controller is pinned to the typed prior
// view. Each evaluation takes the view as an explicit controller input.
pub open spec fn slots_at(seats: nat, prior: Journal, h: raw::Public) -> Seq<gate::Gate> {
    if h == projected(prior) { history::lookup(seats, prior) } else { seq![] }
}

proof fn mismatched_prefix_has_no_slots(seats: nat, prior: Journal, h: raw::Public)
    requires h != projected(prior),
    ensures slots_at(seats, prior, h).len() == 0,
{}

pub open spec fn at<Seed, G>(
    program: common::Program<Seed, G>, seats: nat, prior: Journal, route: Route,
) -> common::Program<Seed, G> {
    prompt::with_prompt(program, |h: raw::Public| slots_at(seats, prior, h), route)
}

pub open spec fn decision<Seed, G>(
    program: common::Program<Seed, G>, seed: Seed, seats: nat, prior: Journal, route: Route,
    signal: joint::Bytes, act: emission::Action, own: Seq<send::Move>,
) -> send::Move {
    common::ask(at(program, seats, prior, route), seed, projected(prior), signal, act, own)
}

pub proof fn waiting_has_no_send<Seed, G>(
    program: common::Program<Seed, G>, seed: Seed, seats: nat, prior: Journal, route: Route,
    signal: joint::Bytes, act: emission::Action, own: Seq<send::Move>, session: usize,
)
    requires
        !(act matches timed::Action::Ordinary(schedule::Action::NextLaunch)),
        route(projected(prior), signal, act) == Some(session),
        history::decision(seats, prior, session) is Wait,
    ensures decision(program, seed, seats, prior, route, signal, act, own) is Public,
{}

pub open spec fn reached<G, Failure>(
    seats: nat, source_events: Inputs<Failure>, prior: Journal, s: common::State<G>, q: ordinary::Turn,
) -> bool {
    &&& history::capture(seats, source_events).journal == prior
    &&& projected(prior) == common::record(s, q.signal).history
}

pub proof fn at_predecessor<G, Failure>(
    seats: nat, source_events: Inputs<Failure>, prior: Journal, s: common::State<G>,
    q: ordinary::Turn, session: usize,
)
    requires reached(seats, source_events, prior, s, q),
    ensures slots_at(seats, prior, common::record(s, q.signal).history)
        == gate::public_slots(history::capture(seats, source_events).slots),
{
    history::next_is_causal(seats, source_events, session);
}

pub proof fn same_request_move<Seed, P: Primitives, G, Failure>(
    program: common::Program<Seed, G>, seed: Seed, route: Route,
    p: common::Source<P, G>, s: common::State<G>, q: ordinary::Turn,
    seats: nat, source_events: Inputs<Failure>, prior: Journal,
    session: usize, completion: gate::Completion<joint::Bytes, Failure>,
)
    requires
        reached(seats, source_events, prior, s, q),
        ({ let state = history::capture(seats, source_events);
            session < state.slots.len() && state.slots[session as int] == gate::Private::Finished(completion) }),
        prompt::original_prompt(completion, q.input),
        prompt::admitted_cut(p, s, q, session as nat),
        prompt::honest_registration(s.own, session as nat),
        route(projected(prior), q.signal, q.act) == Some(session),
    ensures ({
        let expected = send::Move::Send(emission::request(session as nat), gate::accepted(completion));
        &&& decision(program, seed, seats, prior, route, q.signal, q.act, s.own) == expected
        &&& send::expected(s.app.src, dynamic::task(p.src, s.app.src, q.input, q.signal, q.act)) == expected
    }),
{
    at_predecessor(seats, source_events, prior, s, q, session);
    let view = |h: raw::Public| slots_at(seats, prior, h);
    prompt::same_request_move(
        program, seed, view, route, p, s, q, history::capture(seats, source_events).slots,
        session, completion,
    );
}

proof fn record_selection<Failure>(
    seats: nat, source_events: Inputs<Failure>, session: usize,
    completion: gate::Completion<joint::Bytes, Failure>,
)
    requires ({
        let s = history::capture(seats, source_events);
        session < s.slots.len() && s.slots[session as int] == gate::Private::Finished(completion)
    }),
    ensures ({
        let prior = history::capture(seats, source_events).journal;
        let later = history::capture(seats, source_events.push(history::Input::Select(session))).journal;
        &&& later == prior.push(history::Row::OwnSelect(session))
        &&& projected(later) == projected(prior)
        &&& history::decision(seats, later, session) is Wait
    }),
{
    let prior = history::capture(seats, source_events);
    let e = history::Input::Select(session);
    let events = source_events.push(e);
    let later = history::capture(seats, events);
    assert(events.drop_last() =~= source_events);
    assert(later.journal.drop_last() =~= prior.journal);
    history::next_is_causal(seats, events, session);
}

pub proof fn request_cut<Seed, D: Hash, P: Primitives, G, Failure>(
    program: common::Program<Seed, G>, seed: Seed, route: Route,
    p: common::Source<P, G>, st: machine::State<common::App<G>>,
    s: common::State<G>, q: ordinary::Turn, channels: Seq<machine::Channel>,
    seats: nat, source_events: Inputs<Failure>, prior: Journal,
    session: usize, completion: gate::Completion<joint::Bytes, Failure>,
)
    requires
        reached(seats, source_events, prior, s, q),
        ({ let state = history::capture(seats, source_events);
            session < state.slots.len() && state.slots[session as int] == gate::Private::Finished(completion) }),
        prompt::original_prompt(completion, q.input),
        prompt::admitted_cut(p, s, q, session as nat),
        prompt::honest_registration(s.own, session as nat),
        route(projected(prior), q.signal, q.act) == Some(session),
        st.local == s.app,
        ordinary::choice(p, s.app) == Some((q.input, q.signal, raw_history::Choice::Original(q.act))),
        ordinary::admissible(p, s.app, q),
        dynamic::aligned(channels, machine::State { local: s.app.src, phases: st.phases }),
        send::keyed(channels, st.phases),
        channels.len() == p.src.base.idx.len(), channels.len() == p.src.coins.len(),
        forall|j: int| 0 <= j < channels.len() ==> !(#[trigger] channels[j]).bit,
    ensures ({
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let after = machine::step(channels, driver, st, (driver.choose)(st.local).unwrap());
        let next = common::step::<_, D, _, _>(at(program, seats, prior, route), seed,
            crate::ideal_sender::retained_epochs(channels), p, s);
        let typed = history::capture(seats, source_events.push(history::Input::Select(session))).journal;
        let expected = send::Move::Send(emission::request(session as nat), gate::accepted(completion));
        &&& next.app == after.local
        &&& next.own == s.own.push(expected)
        &&& typed == prior.push(history::Row::OwnSelect(session))
        &&& projected(typed) == common::record(next, q.signal).history
        &&& history::decision(seats, typed, session) is Wait
    }),
{
    at_predecessor(seats, source_events, prior, s, q, session);
    let view = |h: raw::Public| slots_at(seats, prior, h);
    prompt::request_cut::<_, D, _, _, _>(
        program, seed, view, route, p, st, s, q, channels,
        history::capture(seats, source_events).slots, session, completion,
    );
    same_request_move(program, seed, route, p, s, q, seats, source_events, prior,
        session, completion);
    record_selection(seats, source_events, session, completion);
}

} // verus!
