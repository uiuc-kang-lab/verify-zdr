//! Custody for a stopped physical receive, independent of the ordinary turn hold.
use crate::{
    causal, envelope as host, feed, joint, machine as m, mixed, ordinary,
    packet_chunks as chunks, raw_driver as raw, raw_history, rows, successor, wire_port::Read,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Round = host::Round<rows::Request, rows::Observation, Seq<joint::PrivateReply>>;
pub type Journal = Seq<Round>;

pub open spec fn observation_round(request: rows::Request, observation: rows::Observation) -> Round {
    host::Round { action: request, reply: host::Reply { host: observation, environment: seq![] } }
}

pub struct Invocation {
    pub input: joint::Bytes,
    pub action: causal::Action,
    pub lane: raw::Lane,
    pub frame: Seq<u8>,
    pub seen: Seq<u8>,
    pub observation: rows::Observation,
}

pub struct State<S> {
    pub raw: S,
    pub outstanding: Option<Invocation>,
    pub journal: Journal,
}

pub open spec fn admitted<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: ordinary::State<B, C, G>,
    action: causal::Action, seen: Seq<u8>, stop: rows::Stopped,
    request: rows::Request, licensed: bool,
) -> Option<Invocation> {
    match (ordinary::choice(fed, s), rows::project::<joint::PrivateReply>(stop, request, licensed)) {
        (Some((input, signal, raw_history::Choice::Receive(k))), Some(reply)) => {
            let cfg = ordinary::unit::<D, _, _, _, _>(fed, s, s.src, m::Command::Local);
            let state = ordinary::raw(fed, s, s.src);
            let lane = state.lanes[k.socket as int];
            let frame = raw::frame(state, k);
            if s.held.is_none() && s.problem.is_none() && reply.host.returned.is_none()
                && action == (causal::Action { signal, choice: raw_history::Choice::Receive(k) })
                && raw::raw_ready(cfg, state, k) && successor::agreed(frame, lane, seen, reply.host) {
                Some(Invocation { input, action, lane, frame, seen, observation: reply.host })
            } else {
                None
            }
        },
        _ => None,
    }
}

pub open spec fn pending_driver<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, action: causal::Action, seen: Seq<u8>,
    stop: rows::Stopped, request: rows::Request, licensed: bool, test: spec_fn(Journal) -> bool,
) -> m::Driver<State<ordinary::State<B, C, G>>> {
    m::Driver {
        choose: |s: State<ordinary::State<B, C, G>>|
            if s.outstanding.is_none() && admitted::<D, _, _, _, _>(fed, s.raw, action,
                seen, stop, request, licensed).is_some() {
                Some(m::Command::Local)
            } else { None },
        receive: |s: State<ordinary::State<B, C, G>>, event| {
            if event is Local && s.outstanding.is_none() {
                match admitted::<D, _, _, _, _>(fed, s.raw, action, seen, stop, request, licensed) {
                    Some(call) => State {
                        outstanding: Some(call),
                        journal: s.journal.push(observation_round(request, call.observation)),
                        ..s
                    },
                    None => s,
                }
            } else { s }
        },
        vote: |s: State<ordinary::State<B, C, G>>| test(s.journal),
    }
}

pub proof fn reached_pending<D: Hash, P: Primitives, B, C, G>(
    p: ordinary::Setup<P, B, C, G>, at: chunks::Cursor<State<ordinary::State<B, C, G>>>,
    frame_channels: Seq<m::Channel>, input: joint::Bytes, signal: joint::Bytes, k: Read, work: mixed::Trace,
    seen: Seq<u8>, stop: rows::Stopped, observation: rows::Observation, licensed: bool,
    test: spec_fn(Journal) -> bool,
)
    requires ({
        let s = at.state.local.raw;
        let action = causal::Action { signal, choice: raw_history::Choice::Receive(k) };
        let fed = feed::install(p, feed::key(s.history), action, work);
        let cfg = ordinary::unit::<D, _, _, _, _>(fed, s, s.src, m::Command::Local);
        let raw = ordinary::raw(fed, s, s.src);
        &&& licensed && at.remaining > 0 && at.state.local.outstanding.is_none()
        &&& feed::eligible(p, s, action)
        &&& (p.observer.env)(raw::full(s.history)).0 == Some((input, signal))
        &&& raw::raw_ready(cfg, raw, k)
        &&& stop.response == Some(observation) && rows::reached(stop, observation)
        &&& observation.returned.is_none()
        &&& successor::agreed(raw::frame(raw, k), raw.lanes[k.socket as int], seen, observation)
    }),
    ensures ({
        let s = at.state.local.raw;
        let action = causal::Action { signal, choice: raw_history::Choice::Receive(k) };
        let fed = feed::install(p, feed::key(s.history), action, work);
        let z = pending_driver::<D, _, _, _, _>(fed, action, seen, stop, observation.request, licensed, test);
        let next = chunks::advance(frame_channels, z, at, 1);
        let call = next.state.local.outstanding.unwrap();
        &&& (z.choose)(at.state.local) == Some(m::Command::Local)
        &&& next.remaining + 1 == at.remaining
        &&& next.state.local.raw == s
        &&& next.state.phases == at.state.phases
        &&& next.state.local.raw.held.is_none()
        &&& next.state.local.outstanding.is_some()
        &&& call.action == action && call.input == input && call.observation == observation
        &&& next.state.local.journal == at.state.local.journal.push(observation_round(observation.request, observation))
        &&& (z.vote)(next.state.local) == test(next.state.local.journal)
        &&& (z.choose)(next.state.local).is_none()
    }),
{
    let s = at.state.local.raw;
    let action = causal::Action { signal, choice: raw_history::Choice::Receive(k) };
    feed::input_and_choice(p, s, action, work);
    rows::exact::<joint::PrivateReply>(stop, observation, observation.request);
    reveal_with_fuel(chunks::advance, 2);
}

pub proof fn no_record_from_unlicensed_stop<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: State<ordinary::State<B, C, G>>,
    action: causal::Action, seen: Seq<u8>, stop: rows::Stopped,
    request: rows::Request, test: spec_fn(Journal) -> bool,
)
    ensures (pending_driver::<D, _, _, _, _>(fed, action, seen, stop, request, false, test).choose)(s).is_none(),
{}

pub proof fn wrong_signal_cannot_attach<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: ordinary::State<B, C, G>,
    action: causal::Action, seen: Seq<u8>, stop: rows::Stopped, request: rows::Request,
    observed_input: joint::Bytes, observed_signal: joint::Bytes, k: Read,
)
    requires ordinary::choice(fed, s) == Some((observed_input, observed_signal, raw_history::Choice::Receive(k))),
        action.signal != observed_signal,
    ensures admitted::<D, _, _, _, _>(fed, s, action, seen, stop, request, true).is_none(),
{}

pub open spec fn matching_return(call: Invocation, o: rows::Observation) -> bool {
    &&& o.request == call.observation.request
    &&& o.entry == call.observation.entry
    &&& o.returned matches Some(ret) && call.observation.sample <= ret.after <= o.sample
}

pub open spec fn releasable<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: ordinary::State<B, C, G>,
    call: Invocation, stop: rows::Stopped, o: rows::Observation, return_licensed: bool,
) -> bool {
    let k = call.lane.ticket;
    let cfg = ordinary::unit::<D, _, _, _, _>(fed, s, s.src, m::Command::Local);
    let state = ordinary::raw(fed, s, s.src);
    &&& admitted::<D, _, _, _, _>(fed, s, call.action, call.seen,
        rows::Stopped { address: k.socket as nat, sample: call.observation.sample,
            response: Some(call.observation) }, call.observation.request, true) == Some(call)
    &&& call.action.choice == raw_history::Choice::Receive(k)
    &&& return_licensed && stop.response == Some(o) && rows::reached(stop, o) && matching_return(call, o)
    &&& successor::agreed(call.frame, call.lane, call.seen, o)
    &&& o.returned.unwrap().bytes.len() > 0 ==> raw::vector(o.returned.unwrap().bytes).is_some()
    &&& (cfg.geometry)(raw::public(joint::host_history(state.history)), k,
        successor::position(call.lane), o.request.demand as usize, state.tape[0].geometry)
        == successor::geometry(o).unwrap()
}

pub open spec fn release<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: State<ordinary::State<B, C, G>>,
    stop: rows::Stopped, o: rows::Observation, licensed: bool,
) -> Option<State<ordinary::State<B, C, G>>> {
    match s.outstanding {
        Some(call) if releasable::<D, _, _, _, _>(fed, s.raw, call, stop, o, licensed) =>
            Some(State {
                raw: ordinary::take::<D, _, _, _, _>(fed, s.raw, m::Event::Local),
                outstanding: None,
                journal: s.journal.push(observation_round(o.request, o)),
            }),
        _ => None,
    }
}

pub proof fn original_return<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: ordinary::State<B, C, G>,
    call: Invocation, stop: rows::Stopped, o: rows::Observation, return_licensed: bool,
)
    requires releasable::<D, _, _, _, _>(fed, s, call, stop, o, return_licensed),
    ensures ({
        let k = call.lane.ticket;
        let n = ordinary::take::<D, _, _, _, _>(fed, s, m::Event::Local);
        &&& ordinary::command(fed, s) == Some(m::Command::Local)
        &&& n.lanes == s.lanes.update(k.socket as int, successor::lane_after(call.lane, o))
        &&& n.history == s.history.push(raw_history::row(call.action.signal,
            successor::physical(call.frame, call.lane, o).unwrap()))
        &&& n.tape == s.tape.skip(1) && n.bank == s.bank && n.problem == s.problem
        &&& n.held.is_none() && n.history.last().private == seq![]
    }),
{
    let cfg = ordinary::unit::<D, _, _, _, _>(fed, s, s.src, m::Command::Local);
    let state = ordinary::raw(fed, s, s.src);
    let k = call.lane.ticket;
    assert(!raw::stop(cfg, state));
    assert(raw_history::turn(raw::lift(cfg.observer), state.history).0
        == Some((call.input, call.action.signal, raw_history::Choice::Receive(k))));
    successor::original_receive(cfg, state, call.input, call.action.signal, call.frame,
        call.lane, call.seen, o);
}

pub proof fn releases_once<D: Hash, P: Primitives, B, C, G>(
    fed: ordinary::Setup<P, B, C, G>, s: State<ordinary::State<B, C, G>>,
    stop: rows::Stopped, o: rows::Observation, licensed: bool,
)
    requires s.outstanding matches Some(call) && releasable::<D, _, _, _, _>(fed, s.raw, call, stop, o, licensed),
    ensures ({
        let n = release::<D, _, _, _, _>(fed, s, stop, o, licensed);
        &&& n matches Some(next) && next.outstanding.is_none()
            && next.raw == ordinary::take::<D, _, _, _, _>(fed, s.raw, m::Event::Local)
            && next.journal == s.journal.push(observation_round(o.request, o))
            && release::<D, _, _, _, _>(fed, next, stop, o, licensed).is_none()
    }),
{}

} // verus!
