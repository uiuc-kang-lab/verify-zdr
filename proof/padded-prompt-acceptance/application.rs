//! Use the typed prompt notice for the existing addressed stock request plan.
use vstd::prelude::*;
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use crate::{
    common, delayed, designation, dynamic, dynamic_emission as send, emission,
    interleaved, joint, machine, ordinary, prompt_gate as gate, raw_driver as raw,
    raw_history, schedule, timed,
};

verus! {

pub open spec fn from_notice(slots: Seq<gate::Gate>, session: usize) -> send::Move {
    match gate::act(slots, gate::Stimulus::Select(session)).1 {
        gate::Decision::Request(address, accepted) => send::Move::Send(emission::request(address as nat), accepted),
        gate::Decision::Wait => send::Move::Public,
    }
}

// The stock request route and the authenticated notice log are public. The
// original program still handles every action outside this request route.
pub open spec fn with_prompt<Seed, G>(
    program: common::Program<Seed, G>,
    notices: spec_fn(raw::Public)->Seq<gate::Gate>,
    route: spec_fn(raw::Public, joint::Bytes, emission::Action)->Option<usize>,
) -> common::Program<Seed, G> {
    common::Program {
        emit: |seed, history, signal, action, own| {
            match route(history, signal, action) {
                Some(session) => from_notice(notices(history), session),
                None => (program.emit)(seed, history, signal, action, own),
            }
        },
        ..program
    }
}

pub open spec fn original_prompt<Failure>(
    completion: gate::Completion<joint::Bytes, Failure>,
    input: joint::Bytes,
) -> bool {
    let operand = delayed::stock_operand(16392, input);
    match completion {
        gate::Completion::Formed(body) => body == input && operand.is_some(),
        gate::Completion::Rejected(_) => operand.is_none(),
    }
}

pub open spec fn honest_registration(own: Seq<send::Move>, j: nat) -> bool {
    &&& own.contains(send::Move::Honest(j))
    &&& !own.contains(send::Move::Send(emission::request(j), true))
    &&& !own.contains(send::Move::Send(emission::request(j), false))
}

pub open spec fn source_route<P: Primitives, G>(
    p: common::Source<P, G>, s: common::State<G>, q: ordinary::Turn,
) -> interleaved::Job {
    let local = s.app.src;
    let source = dynamic::setup(p.src, local);
    (source.route)(interleaved::phases(local.app), joint::host_history(local.app.history), q.act)
}

pub open spec fn admitted_cut<P: Primitives, G>(
    p: common::Source<P, G>, s: common::State<G>, q: ordinary::Turn, j: nat,
) -> bool {
    &&& !(q.act is Halt)
    &&& !(q.act matches timed::Action::Ordinary(schedule::Action::NextLaunch))
    &&& j < s.app.src.app.seats.len()
    &&& s.app.src.app.seats[j as int].phase is Request
    &&& dynamic::honest(s.app.src, j)
    &&& source_route(p, s, q) == interleaved::Job::Request(j)
}

pub proof fn same_request_move<Seed, P: Primitives, G, Failure>(
    program: common::Program<Seed, G>, seed: Seed,
    notices: spec_fn(raw::Public)->Seq<gate::Gate>,
    route: spec_fn(raw::Public, joint::Bytes, emission::Action)->Option<usize>,
    p: common::Source<P, G>, s: common::State<G>, q: ordinary::Turn,
    slots: Seq<gate::Private<joint::Bytes, Failure>>, session: usize,
    completion: gate::Completion<joint::Bytes, Failure>,
)
    requires
        session < slots.len(), slots[session as int] == gate::Private::Finished(completion),
        original_prompt(completion, q.input),
        admitted_cut(p, s, q, session as nat), honest_registration(s.own, session as nat),
        ({ let h = common::record(s, q.signal).history;
            route(h, q.signal, q.act) == Some(session) && notices(h) == gate::public_slots(slots) }),
    ensures ({
        let h = common::record(s, q.signal).history;
        let a = with_prompt(program, notices, route);
        let want = send::Move::Send(emission::request(session as nat), gate::accepted(completion));
        &&& common::ask(a, seed, h, q.signal, q.act, s.own) == want
        &&& send::expected(s.app.src, dynamic::task(p.src, s.app.src, q.input, q.signal, q.act)) == want
    }),
{
    let public = gate::public_slots(slots);
    assert(public[session as int] == gate::Gate::Ready(gate::accepted(completion)));
}

// The known one-shot notice removes the need to assume equality of public and
// protected send choices at this stock request cut. All remaining hypotheses
// are the addressed source refinement and the original alternate channel law.
pub proof fn request_cut<Seed, D: Hash, P: Primitives, G, Failure>(
    program: common::Program<Seed, G>, seed: Seed,
    notices: spec_fn(raw::Public)->Seq<gate::Gate>,
    route: spec_fn(raw::Public, joint::Bytes, emission::Action)->Option<usize>,
    p: common::Source<P, G>, st: machine::State<common::App<G>>,
    s: common::State<G>, q: ordinary::Turn, channels: Seq<machine::Channel>,
    slots: Seq<gate::Private<joint::Bytes, Failure>>, session: usize,
    completion: gate::Completion<joint::Bytes, Failure>,
)
    requires
        session < slots.len(), slots[session as int] == gate::Private::Finished(completion),
        original_prompt(completion, q.input),
        admitted_cut(p, s, q, session as nat), honest_registration(s.own, session as nat),
        ({ let h = common::record(s, q.signal).history;
            route(h, q.signal, q.act) == Some(session) && notices(h) == gate::public_slots(slots) }),
        st.local == s.app,
        ordinary::choice(p, s.app) == Some((q.input, q.signal, raw_history::Choice::Original(q.act))),
        ordinary::admissible(p, s.app, q),
        dynamic::aligned(channels, machine::State{ local: s.app.src, phases: st.phases }),
        send::keyed(channels, st.phases),
        channels.len() == p.src.base.idx.len(), channels.len() == p.src.coins.len(),
        forall|j: int| 0 <= j < channels.len() ==> !(#[trigger] channels[j]).bit,
    ensures ({
        let a = with_prompt(program, notices, route);
        let driver = ordinary::driver::<D, _, _, _, _>(p);
        let after = machine::step(channels, driver, st, (driver.choose)(st.local).unwrap());
        common::step::<_, D, _, _>(
            a, seed, crate::ideal_sender::retained_epochs(channels), p, s,
        ).app == after.local
    }),
{
    same_request_move(program, seed, notices, route, p, s, q, slots, session, completion);
    common::matched::<_, D, _, _>(with_prompt(program, notices, route), seed, channels, p, st, s, q);
}

}
