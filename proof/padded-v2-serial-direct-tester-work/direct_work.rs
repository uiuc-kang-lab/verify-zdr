//! Count original scheduler callbacks and outside work for the direct-return tester.
use crate::{
    auxiliary as aux, direct_application, direct_receive as direct, hybrid, machine as m, native_scored as native,
    scans, serial_timing as serial, singleton_cost as singleton, tester, tester_work as work,
    timing_session as timing, typed_application as typed, worker_setup,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{duplex::Frame, noise, stopped::History, workers as w};
use vstd::prelude::*;

verus! {

pub struct Callbacks {
    pub choose: nat,
    pub receive: nat,
    pub test: nat,
}

pub struct Work {
    pub selection: Callbacks,
    pub replay: Callbacks,
    pub closed: Callbacks,
}

pub open spec fn receives<S>(x: m::Outside, h: History, open: bool, z: m::Driver<S>,
    state: m::State<S>, fuel: nat) -> nat
    decreases fuel,
{
    if fuel == 0 {
        0
    } else {
        match (z.choose)(state.local) {
            Some(cmd) if !m::intercept(x, z, state, cmd) => 1 + receives(
                x, h, open, z, m::step(m::insert(x, m::public(h, open)), z, state, cmd), (fuel - 1) as nat),
            _ => 0,
        }
    }
}

pub open spec fn intercepted<S>(cut: m::Cut<S>) -> nat {
    if cut is Send { 1 } else { 0 }
}

pub proof fn scan_receive_budget<S>(x: m::Outside, h: History, open: bool, z: m::Driver<S>,
    state: m::State<S>, fuel: nat)
    ensures receives(x, h, open, z, state, fuel) + intercepted(m::seek(x, h, open, z, state, fuel))
        <= work::choices(x, h, open, z, state, fuel),
    decreases fuel,
{
    if fuel > 0 {
        if let Some(cmd) = (z.choose)(state.local) {
            if !m::intercept(x, z, state, cmd) {
                scan_receive_budget(x, h, open, z,
                    m::step(m::insert(x, m::public(h, open)), z, state, cmd), (fuel - 1) as nat);
            }
        }
    }
}

pub open spec fn resume_receives<S>(x: m::Outside, h: History, z: m::Driver<S>, cut: m::Cut<S>, frame: Frame)
    -> nat {
    match cut {
        m::Cut::End(_) => 0,
        m::Cut::Send(state, direction, _, remaining) =>
            1 + receives(x, h, true, z, m::publish(z, state, x.focus, direction, frame), remaining),
    }
}

pub proof fn intercepted_reply_counts<S>(x: m::Outside, h: History, z: m::Driver<S>,
    state: m::State<S>, direction: m::Direction, operand: Option<roster::selected::Send>,
    remaining: nat, frame: Frame)
    ensures resume_receives(x, h, z, m::Cut::Send(state, direction, operand, remaining), frame)
        == 1 + receives(x, h, true, z, m::publish(z, state, x.focus, direction, frame), remaining),
{}

pub proof fn resume_receive_budget<S>(x: m::Outside, h: History, z: m::Driver<S>, cut: m::Cut<S>, frame: Frame)
    ensures resume_receives(x, h, z, cut, frame) + intercepted(tester::after(x, z, h, true, cut, frame))
        <= intercepted(cut) + work::continuation(x, h, true, z, cut, frame),
{
    if let m::Cut::Send(state, direction, _, remaining) = cut {
        scan_receive_budget(x, h, true, z, m::publish(z, state, x.focus, direction, frame), remaining);
    }
}

pub open spec fn callbacks<S>(x: m::Outside, h: History, z: m::Driver<S>, initial: S,
    fuel: nat, request: Frame, response: Frame) -> Work {
    let start = m::initial(initial, x.other.len() + 1);
    let first = tester::before(x, z, initial, fuel, h, true);
    let second = tester::after(x, z, h, true, first, request);
    let last = tester::after(x, z, h, true, second, response);
    let u = work::choices(x, h, true, z, start, fuel);
    let v = work::continuation(x, h, true, z, first, request);
    let w = work::continuation(x, h, true, z, second, response);
    let a = receives(x, h, true, z, start, fuel);
    let b = resume_receives(x, h, z, first, request);
    let c = resume_receives(x, h, z, second, response);
    Work {
        selection: Callbacks { choose: u + v, receive: a + b, test: 0 },
        replay: Callbacks { choose: u + v + w, receive: a + b + c, test: if last is End { 1 } else { 0 } },
        closed: Callbacks {
            choose: work::choices(x, h, false, z, start, fuel),
            receive: receives(x, h, false, z, start, fuel),
            test: if tester::before(x, z, initial, fuel, h, false) is End { 1 } else { 0 },
        },
    }
}

pub open spec fn total(c: Callbacks) -> nat {
    c.choose + c.receive + c.test
}

pub proof fn callback_budget<S>(x: m::Outside, h: History, z: m::Driver<S>, initial: S,
    fuel: nat, request: Frame, response: Frame)
    ensures ({
        let measured = callbacks(x, h, z, initial, fuel, request, response);
        &&& measured.selection.receive <= measured.selection.choose <= fuel
        &&& measured.replay.receive <= measured.replay.choose <= fuel
        &&& measured.closed.receive <= measured.closed.choose <= fuel
        &&& measured.selection.test == 0 && measured.replay.test <= 1 && measured.closed.test <= 1
        &&& total(measured.selection) + total(measured.replay) <= 4 * fuel + 1
        &&& total(measured.closed) <= 2 * fuel + 1
    }),
{
    hide(receives);
    hide(m::seek);
    hide(work::choices);
    let start = m::initial(initial, x.other.len() + 1);
    let first = tester::before(x, z, initial, fuel, h, true);
    let second = tester::after(x, z, h, true, first, request);
    scan_receive_budget(x, h, true, z, start, fuel);
    scan_receive_budget(x, h, false, z, start, fuel);
    resume_receive_budget(x, h, z, first, request);
    resume_receive_budget(x, h, z, second, response);
    work::path(x, h, true, z, initial, fuel, request, response);
    work::budget(x, h, false, z, start, fuel);
}

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>,
    source: direct::Source<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<serial::Session<B, C, G, K, Q, V>, Z, timing::Action<Q>, timing::Public<V>, aux::Private> {
    direct_application::experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel)
}

pub proof fn frozen_experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>,
    source: direct::Source<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    epoch: nat, address: nat, fuel: nat,
)
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, roster, body, epoch, address, fuel);
        &&& game.driver == direct::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source)
        &&& game.fuel == fuel && game.roster == roster && game.test == p.test
        &&& game.initial.gate.epoch == epoch && game.initial.gate.address == address
    }),
{}

pub proof fn direct_tester<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: serial::Source<Q, V>,
    source: direct::Source<Q, V>, roster: hybrid::Roster, body: native::Body<B, C, G, K, Q, V>,
    epoch: nat, address: nat, fuel: nat, prior: w::Rows, h: History, request: Frame, response: Frame,
)
    requires roster.len() == 1,
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(
            p, boundary, source, roster, body, epoch, address, fuel);
        let x = singleton::selected_outside::<N>(game.roster, prior);
        let measured = callbacks(x, h, game.driver, game.initial, game.fuel, request, response);
        let start = m::initial(game.initial, x.other.len() + 1);
        &&& x.focus == 0 && x.other.len() == 0
        &&& forall|kind: worker_setup::Kind| (#[trigger] worker_setup::build::<N>(
            roster.drop_last(), prior, true, kind)) == (x.other, 0nat)
        &&& scans::costs(x, h, game.driver, game.initial, game.fuel, request, response, scans::unit())
            == (0nat, 0nat)
        &&& scans::scan(x, h, false, game.driver, start, game.fuel, scans::unit()) == 0
        &&& measured.selection.receive <= measured.selection.choose <= fuel
        &&& measured.replay.receive <= measured.replay.choose <= fuel
        &&& measured.closed.receive <= measured.closed.choose <= fuel
        &&& total(measured.selection) + total(measured.replay) <= 4 * fuel + 1
        &&& total(measured.closed) <= 2 * fuel + 1
    }),
{
    hide(direct::driver);
    hide(scans::costs);
    hide(scans::scan);
    hide(callbacks);
    let game = experiment::<D, _, _, _, _, _, _, _, _>(
        p, boundary, source, roster, body, epoch, address, fuel);
    let x = singleton::selected_outside::<N>(game.roster, prior);
    singleton::outside_from_roster::<N>(game.roster, prior);
    let z = game.driver;
    scans::aggregate(x, h, z, game.initial, game.fuel, request, response);
    callback_budget(x, h, z, game.initial, game.fuel, request, response);
    let costs = scans::costs(x, h, z, game.initial, game.fuel, request, response, scans::unit());
    assert(costs.0 == 0 && costs.1 == 0);
}

} // verus!
