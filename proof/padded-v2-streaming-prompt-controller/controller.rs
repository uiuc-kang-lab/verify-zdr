//! One installed public prompt controller on ordered original input.
use crate::{causal_request as original, common, dynamic, dynamic_emission as send, emission,
    ideal_sender, joint, machine, ordinary, prompt_application as prompt, prompt_gate as gate,
    prompt_history as history, raw_driver as raw, raw_history, schedule, timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub open spec fn fresh() -> Seq<gate::Gate> {
    seq![gate::Gate::Processing]
}

pub struct Controller {
    cells: Vec<gate::Gate>,
}

impl Controller {
    pub closed spec fn slots(&self) -> Seq<gate::Gate> {
        self.cells@
    }

    pub fn start() -> (s: Self)
        ensures s.slots() == fresh(),
    {
        let mut cells = Vec::new();
        cells.push(gate::Gate::Processing);
        Controller { cells }
    }

    // The caller supplies only the next authenticated public row or own move.
    pub fn feed<R>(&mut self, row: &history::Row<R>) -> (d: gate::Decision)
        ensures ({
            let r = gate::act(old(self).slots(),history::stimulus(*row));
            final(self).slots() == r.0 && d == r.1
                && final(self).slots().len() == old(self).slots().len()
        }),
    {
        history::apply(&mut self.cells,row)
    }

    pub fn observe(&self) -> (slot: gate::Gate)
        requires self.slots().len() == 1,
        ensures slot == self.slots()[0],
    {
        self.cells[0]
    }

    pub fn preview(&self, session: usize) -> (d: gate::Decision)
        ensures d == gate::act(self.slots(),gate::Stimulus::Select(session)).1,
    {
        if session < self.cells.len() {
            if let gate::Gate::Ready(bit) = self.cells[session] {
                return gate::Decision::Request(session,bit);
            }
        }
        gate::Decision::Wait
    }
}

// Installation is fixed for the chosen session and independent of source inputs.
#[verifier::reject_recursive_types(Seed)]
#[verifier::reject_recursive_types(G)]
pub struct Installed<Seed,G> {
    pub program: common::Program<Seed,G>,
    pub seed: Seed,
    pub route: original::Route,
}

pub open spec fn slot_move(s: Seq<gate::Gate>, session: usize) -> send::Move {
    prompt::from_notice(s,session)
}

// Use the original guard and controller inputs without changing the program at
// a prefix. Prompt slots alone are the incremental module's retained state.
pub open spec fn selected_move<Seed,G>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, raw_prior: raw::Public,
    signal: joint::Bytes, action: emission::Action, own: Seq<send::Move>,
) -> send::Move {
    let program = fixed.program;
    let seed = fixed.seed;
    let route = fixed.route;
    let policy = send::Policy {
        host: |_,_,_| action,
        emit: |_,_,t,a,moves| match route(raw_prior,t,a) {
            Some(session) => slot_move(slots,session),
            None => (program.emit)(seed,raw_prior,t,a,moves),
        },
    };
    send::decide(policy,|_,_,t,j| (program.designate)(seed,raw_prior,t,j),seq![],seq![],signal,action,own)
}

pub open spec fn at_choice<Seed,G>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, raw_prior: raw::Public,
    selected: Option<(joint::Bytes,joint::Bytes,raw_history::Choice)>, own: Seq<send::Move>,
) -> Option<send::Move> {
    match selected {
        Some((_,signal,raw_history::Choice::Original(action))) =>
            Some(selected_move(fixed,slots,raw_prior,signal,action,own)),
        _ => None,
    }
}

pub proof fn stopped_has_no_send<Seed,G,P:Primitives>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, p: common::Source<P,G>,
    s: common::State<G>, raw_prior: raw::Public, signal: joint::Bytes,
)
    ensures
        ordinary::choice(p,s.app).is_none() ==>
            at_choice(fixed,slots,raw_prior,ordinary::choice(p,s.app),s.own).is_none(),
        selected_move(fixed,slots,raw_prior,signal,timed::Action::Halt,s.own) is Public,
{}

pub proof fn pending_and_consumed_have_no_send<Seed,G>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, raw_prior: raw::Public, signal: joint::Bytes,
    action: emission::Action, own: Seq<send::Move>, session: usize,
)
    requires !(action matches timed::Action::Ordinary(schedule::Action::NextLaunch)),
        (fixed.route)(raw_prior,signal,action) == Some(session),
        gate::act(slots,gate::Stimulus::Select(session)).1 is Wait,
    ensures selected_move(fixed,slots,raw_prior,signal,action,own) is Public,
{}

pub proof fn completed_refusal_is_only_the_false_move<Seed,G>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, raw_prior: raw::Public, signal: joint::Bytes,
    action: emission::Action, own: Seq<send::Move>,
)
    requires !(action is Halt), !(action matches timed::Action::Ordinary(schedule::Action::NextLaunch)),
        slots == seq![gate::Gate::Ready(false)],
        (fixed.route)(raw_prior,signal,action) == Some(0usize),
        prompt::honest_registration(own,0),
    ensures ({
        let d = selected_move(fixed,slots,raw_prior,signal,action,own);
        &&& d == send::Move::Send(emission::request(0),false)
        &&& send::arm(d).is_none()
    }),
{}

pub open spec fn stream_step<R>(slots: Seq<gate::Gate>, row: history::Row<R>) -> Seq<gate::Gate> {
    gate::act(slots,history::stimulus(row)).0
}

pub open spec fn follows<R>(journal: Seq<history::Row<R>>, states: Seq<Seq<gate::Gate>>) -> bool {
    &&& states.len() == journal.len()+1
    &&& states[0] == fresh()
    &&& (forall|i: int| 0 <= i < journal.len() ==> #[trigger] states[i+1] == stream_step(states[i],journal[i]))
}

pub proof fn append_one<R>(prior: Seq<history::Row<R>>, slots: Seq<gate::Gate>, row: history::Row<R>)
    requires slots == history::lookup(1,prior),
    ensures stream_step(slots,row) == history::lookup(1,prior.push(row)),
{
    let previous = history::stimuli(prior);
    let observed = history::stimuli(prior.push(row));
    assert(observed =~= previous.push(history::stimulus(row)));
    assert(observed.drop_last() =~= previous);
    assert(observed.last() == history::stimulus(row));
    assert(fresh() =~= Seq::new(1,|_| gate::Gate::Processing));
}

pub proof fn state_at_prefix<R>(j: Seq<history::Row<R>>, states: Seq<Seq<gate::Gate>>, k: nat)
    requires follows(j,states), k <= j.len(),
    ensures states[k as int] == history::lookup(1,j.take(k as int)),
    decreases k,
{
    if k > 0 {
        let i = (k-1) as nat;
        let prior = j.take(i as int);
        state_at_prefix(j,states,i);
        assert(j.take(k as int) =~= prior.push(j[i as int]));
        assert(states[k as int] == stream_step(states[i as int],j[i as int]));
        append_one(prior,states[i as int],j[i as int]);
    } else {
        assert(fresh() =~= Seq::new(1,|_| gate::Gate::Processing));
    }
}

pub proof fn matches_original<Seed,G>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, prior: original::Journal,
    raw_prior: raw::Public, signal: joint::Bytes, action: emission::Action, own: Seq<send::Move>,
)
    requires raw_prior == original::projected(prior), slots == history::lookup(1,prior),
    ensures selected_move(fixed,slots,raw_prior,signal,action,own)
        == original::decision(fixed.program,fixed.seed,1,prior,fixed.route,signal,action,own),
{
    assert(original::slots_at(1,prior,raw_prior) == slots);
}

pub proof fn every_prefix<Seed,G>(
    fixed: Installed<Seed,G>, j: original::Journal, states: Seq<Seq<gate::Gate>>,
    k: nat, raw_prior: raw::Public, signal: joint::Bytes, action: emission::Action, own: Seq<send::Move>,
)
    requires follows(j,states), k <= j.len(), raw_prior == original::projected(j.take(k as int)),
    ensures selected_move(fixed,states[k as int],raw_prior,signal,action,own)
        == original::decision(fixed.program,fixed.seed,1,j.take(k as int),fixed.route,signal,action,own),
{
    state_at_prefix(j,states,k);
    matches_original(fixed,states[k as int],j.take(k as int),raw_prior,signal,action,own);
}

pub open spec fn streamed_emit<Seed,D:Hash,P:Primitives,G>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>, p: common::Source<P,G>,
    s: common::State<G>, q: ordinary::Turn, channels: Seq<machine::Channel>,
) -> common::State<G> {
    let h = common::record(s,q.signal).history;
    let mv = selected_move(fixed,slots,h,q.signal,q.act,s.own);
    common::emit::<D,_,_>(ideal_sender::retained_epochs(channels),p,s,q,mv)
}

pub proof fn original_request_cut<Seed,D:Hash,P:Primitives,G,Failure>(
    fixed: Installed<Seed,G>, slots: Seq<gate::Gate>,
    p: common::Source<P,G>, st: machine::State<common::App<G>>, s: common::State<G>, q: ordinary::Turn,
    channels: Seq<machine::Channel>, source_events: original::Inputs<Failure>, prior: original::Journal,
    completion: gate::Completion<joint::Bytes,Failure>,
)
    requires
        original::reached(1,source_events,prior,s,q), slots == history::lookup(1,prior),
        ({ let state = history::capture(1,source_events);
            state.slots.len() == 1 && state.slots[0] == gate::Private::Finished(completion) }),
        prompt::original_prompt(completion,q.input),
        prompt::admitted_cut(p,s,q,0), prompt::honest_registration(s.own,0),
        (fixed.route)(original::projected(prior),q.signal,q.act) == Some(0usize),
        st.local == s.app,
        ordinary::choice(p,s.app) == Some((q.input,q.signal,raw_history::Choice::Original(q.act))),
        ordinary::admissible(p,s.app,q),
        dynamic::aligned(channels,machine::State { local:s.app.src, phases:st.phases }),
        send::keyed(channels,st.phases),
        channels.len() == p.src.base.idx.len(), channels.len() == p.src.coins.len(),
        forall|j: int| 0 <= j < channels.len() ==> !(#[trigger] channels[j]).bit,
    ensures ({
        let driver = ordinary::driver::<D,_,_,_,_>(p);
        let after = machine::step(channels,driver,st,(driver.choose)(st.local).unwrap());
        let next = streamed_emit::<_,D,_,_>(fixed,slots,p,s,q,channels);
        let journal = history::capture(1,source_events.push(history::Input::Select(0usize))).journal;
        let expected = send::Move::Send(emission::request(0),gate::accepted(completion));
        let consumed = stream_step(slots,history::Row::<original::Original>::OwnSelect(0usize));
        &&& next.app == after.local
        &&& next.own == s.own.push(expected)
        &&& journal == prior.push(history::Row::OwnSelect(0usize))
        &&& original::projected(journal) == common::record(next,q.signal).history
        &&& consumed == history::lookup(1,journal)
        &&& consumed == seq![gate::Gate::Decided]
    }),
{
    let raw_prior = common::record(s,q.signal).history;
    matches_original(fixed,slots,prior,raw_prior,q.signal,q.act,s.own);
    original::request_cut::<_,D,_,_,_>(fixed.program,fixed.seed,fixed.route,p,st,s,q,channels,
        1,source_events,prior,0,completion);
    original::at_predecessor(1,source_events,prior,s,q,0);
    let old = common::step::<_,D,_,_>(original::at(fixed.program,1,prior,fixed.route),fixed.seed,
        ideal_sender::retained_epochs(channels),p,s);
    assert(streamed_emit::<_,D,_,_>(fixed,slots,p,s,q,channels) == old);
    append_one(prior,slots,history::Row::OwnSelect(0usize));
    assert(slots[0] == gate::Gate::Ready(gate::accepted(completion)));
    assert(slots.update(0,gate::Gate::Decided) =~= seq![gate::Gate::Decided]);
}

} // verus!
