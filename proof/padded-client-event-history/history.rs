//! Join the prompt decision and private receipt completion under one enrollment.
use vstd::prelude::*;
use crate::{gate, receipt};

verus! {

pub enum Action {
    Prompt(gate::Stimulus),
    Private(receipt::Scheduled),
}

pub struct Result {
    pub request: gate::Decision,
    pub private: receipt::PrivateEffects,
}

pub struct State {
    prompts: Vec<gate::Gate>,
    requests: Vec<bool>,
    responses: Vec<receipt::State>,
}

pub struct Model {
    pub prompts: Seq<gate::Gate>,
    pub requests: Seq<bool>,
    pub responses: Seq<receipt::State>,
}

impl State {
    pub closed spec fn model(&self) -> Model {
        Model {
            prompts: self.prompts@,
            requests: self.requests@,
            responses: self.responses@,
        }
    }

    pub fn new(sessions: usize) -> (out: Self)
        ensures out.model() == initial(sessions as nat),
    {
        let mut out = Self { prompts: Vec::new(), requests: Vec::new(), responses: Vec::new() };
        let mut index = 0;
        assert(out.prompts@ =~= initial(0).prompts);
        assert(out.requests@ =~= initial(0).requests);
        assert(out.responses@ =~= initial(0).responses);
        while index < sessions
            invariant
                index <= sessions,
                out.model() == initial(index as nat),
            decreases sessions - index,
        {
            out.prompts.push(gate::Gate::Processing);
            out.requests.push(false);
            out.responses.push(receipt::State::new());
            index += 1;
            assert(out.prompts@ =~= initial(index as nat).prompts);
            assert(out.requests@ =~= initial(index as nat).requests);
            assert(out.responses@ =~= initial(index as nat).responses);
        }
        out
    }
}

pub open spec fn initial(sessions: nat) -> Model {
    Model {
        prompts: Seq::new(sessions, |_| gate::Gate::Processing),
        requests: Seq::new(sessions, |_| false),
        responses: Seq::new(sessions, |_| receipt::State::initial()),
    }
}

pub open spec fn attempted(requests: Seq<bool>, decision: gate::Decision) -> Seq<bool> {
    match decision {
        gate::Decision::Request(j, true) if j < requests.len() => requests.update(j as int, true),
        _ => requests,
    }
}

pub open spec fn selected(state: Model, session: usize) -> bool {
    session < state.requests.len() && state.requests[session as int]
}

pub open spec fn step(state: Model, action: Action) -> (Model, Result) {
    match action {
        Action::Prompt(input) => {
            let (prompts, request) = gate::act(state.prompts, input);
            (Model { prompts, requests: attempted(state.requests, request), ..state },
             Result { request, private: receipt::silent() })
        },
        Action::Private(event) => {
            let (responses, private) = if selected(state, event.session) {
                receipt::at(state.responses, event)
            } else { (state.responses, receipt::silent()) };
            (Model { responses, ..state }, Result { request: gate::Decision::Wait, private })
        },
    }
}

pub fn apply(state: &mut State, action: Action) -> (out: Result)
    ensures (final(state).model(), out) == step(old(state).model(), action),
{
    match action {
        Action::Prompt(input) => {
            let request = gate::advance(&mut state.prompts, input);
            if let gate::Decision::Request(session, true) = request {
                if session < state.requests.len() {
                    state.requests.set(session, true);
                }
            }
            Result { request, private: receipt::PrivateEffects { completion: None, delivery: false } }
        },
        Action::Private(event) => {
            let mut private = receipt::PrivateEffects { completion: None, delivery: false };
            if event.session < state.requests.len() && state.requests[event.session] {
                private = receipt::apply(&mut state.responses, event.session, event.action);
            }
            Result { request: gate::Decision::Wait, private }
        },
    }
}

pub open spec fn eligible(state: Model, action: Action) -> Option<receipt::Scheduled> {
    match action {
        Action::Private(event) if selected(state, event.session) => Some(event),
        _ => None,
    }
}

// The original trace supplies the stop cut. The private log retains qualified
// response transitions. The public projection omits private actions entirely.
pub open spec fn run(state: Model, trace: Seq<Action>) -> (Model, Seq<receipt::PrivateEffects>)
    decreases trace.len(),
{
    if trace.len() == 0 {
        (state, seq![])
    } else {
        let (before, log) = run(state, trace.drop_last());
        let (after, out) = step(before, trace.last());
        let next_log = if eligible(before, trace.last()).is_some() { log.push(out.private) } else { log };
        (after, next_log)
    }
}

pub open spec fn private_inputs(state: Model, trace: Seq<Action>) -> Seq<receipt::Scheduled>
    decreases trace.len(),
{
    if trace.len() == 0 { seq![] } else {
        let prefix = trace.drop_last();
        let events = private_inputs(state, prefix);
        match eligible(run(state, prefix).0, trace.last()) {
            Some(event) => events.push(event),
            None => events,
        }
    }
}

pub proof fn private_replay(state: Model, trace: Seq<Action>)
    ensures ({
        let (after, effects) = run(state, trace);
        receipt::run(state.responses, private_inputs(state, trace)) == (after.responses, effects)
    }),
    decreases trace.len(),
{
    if trace.len() > 0 {
        let prefix = trace.drop_last();
        private_replay(state, prefix);
        if let Some(event) = eligible(run(state, prefix).0, trace.last()) {
            let events = private_inputs(state, prefix);
            assert(events.push(event).drop_last() =~= events);
        }
    }
}

pub proof fn one_completion(sessions: usize, trace: Seq<Action>, session: usize)
    requires session < sessions,
    ensures receipt::count(run(initial(sessions as nat), trace).1, session) <= 1,
{
    let start = initial(sessions as nat);
    private_replay(start, trace);
    receipt::one_per_prefix(start.responses, private_inputs(start, trace), session);
}

pub open spec fn public_inputs(trace: Seq<Action>) -> Seq<gate::Stimulus>
    decreases trace.len(),
{
    if trace.len() == 0 { seq![] } else {
        let prior = public_inputs(trace.drop_last());
        match trace.last() {
            Action::Prompt(input) => prior.push(input),
            _ => prior,
        }
    }
}

pub proof fn public_replay(state: Model, trace: Seq<Action>)
    ensures run(state, trace).0.prompts == gate::replay(state.prompts, public_inputs(trace)).0,
    decreases trace.len(),
{
    if trace.len() > 0 {
        public_replay(state, trace.drop_last());
        if let Action::Prompt(input) = trace.last() {
            let prior = public_inputs(trace.drop_last());
            assert(prior.push(input).drop_last() =~= prior);
        }
    }
}

pub proof fn pending_or_rejected(state: Model, event: receipt::Scheduled)
    requires !selected(state, event.session),
    ensures
        step(state, Action::Private(event)).0 == state,
        step(state, Action::Private(event)).1.private == receipt::silent(),
{}

pub proof fn separate_response(state: Model, event: receipt::Scheduled, other: usize)
    requires other < state.responses.len(), other != event.session,
    ensures ({
        let (next, out) = step(state, Action::Private(event));
        &&& next.responses[other as int] == state.responses[other as int]
        &&& out.completion_address() != Some(other)
    }),
{
    if selected(state, event.session) {
        receipt::separate_sessions(state.responses, event, other);
    }
}

pub open spec fn has_selection(trace: Seq<Action>, session: usize, prompts: Seq<gate::Gate>) -> bool {
    gate::replay(prompts, public_inputs(trace)).1.contains(gate::Decision::Request(session, true))
}

pub proof fn selection_origin(state: Model, trace: Seq<Action>, session: usize)
    requires session < state.requests.len(),
    ensures
        run(state, trace).0.requests.len() == state.requests.len(),
        selected(run(state, trace).0, session)
            == (selected(state, session) || has_selection(trace, session, state.prompts)),
    decreases trace.len(),
{
    if trace.len() > 0 {
        let prior = trace.drop_last();
        selection_origin(state, prior, session);
        public_replay(state, prior);
        if let Action::Prompt(input) = trace.last() {
            let inputs = public_inputs(prior);
            assert(inputs.push(input).drop_last() =~= inputs);
            let decisions = gate::replay(state.prompts, inputs).1;
            let next = gate::act(run(state, prior).0.prompts, input).1;
            let positive = gate::Decision::Request(session, true);
            assert(decisions.push(next)[decisions.len() as int] == next);
            if decisions.push(next).contains(positive) {
                let i = choose|i: int| 0 <= i < decisions.push(next).len() && decisions.push(next)[i] == positive;
                if i < decisions.len() {
                    assert(decisions.push(next)[i] == decisions[i]);
                    assert(decisions.contains(positive));
                } else {
                    assert(i == decisions.len());
                }
            } else {
                assert forall|i: int| 0 <= i < decisions.len() implies decisions[i] != positive by {
                    assert(decisions.push(next)[i] == decisions[i]);
                }
            }
            assert(decisions.push(next).contains(positive) == (decisions.contains(positive) || next == positive));
            assert(gate::replay(state.prompts, public_inputs(trace)).1 == decisions.push(next));
            assert(selected(run(state, trace).0, session)
                == (selected(run(state, prior).0, session) || next == positive));
        }
    }
}

pub proof fn effect_origin(sessions: usize, prior: Seq<Action>, action: Action)
    ensures ({
        let start = initial(sessions as nat);
        let before = run(start, prior).0;
        let out = step(before, action).1;
        &&& out.completion_address().is_some() || out.private.delivery ==> (
            action matches Action::Private(event) && event.session < sessions
            && has_selection(prior, event.session, start.prompts)
            && (out.completion_address().is_some()
                ==> out.completion_address().unwrap() == event.session)
        )
    }),
{
    let start = initial(sessions as nat);
    let before = run(start, prior).0;
    // Preserve the registry size even if it is empty.
    length(start, prior);
    if let Action::Private(event) = action {
        if selected(before, event.session) {
            selection_origin(start, prior, event.session);
            if event.session < before.responses.len() {
                receipt::authority(before.responses[event.session as int], event.session, event.action);
            }
        }
    }
}

impl Result {
    pub open spec fn completion_address(&self) -> Option<usize> {
        match self.private.completion {
            Some(marker) => Some(marker.session()),
            None => None,
        }
    }
}

proof fn length(state: Model, trace: Seq<Action>)
    ensures run(state, trace).0.requests.len() == state.requests.len(),
    decreases trace.len(),
{
    if trace.len() > 0 {
        length(state, trace.drop_last());
    }
}

}
