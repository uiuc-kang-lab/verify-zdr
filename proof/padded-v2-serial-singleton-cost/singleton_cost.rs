//! Exact outside-channel work for the singleton serial experiment.
use crate::{
    hybrid, machine as m, native_scored as native, scans, serial_application, serial_timing as serial,
    tester, timing_session as timing, worker_setup,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{
    duplex::Frame, noise, product::rows as ranks, stopped::History, workers as w,
};
use vstd::prelude::*;

verus! {

pub open spec fn selected_outside<N: noise::Primitives>(roster: hybrid::Roster, prior: w::Rows) -> m::Outside {
    hybrid::outside(hybrid::channels::<N>(roster.drop_last(), prior, true), seq![])
}

pub proof fn outside_from_roster<N: noise::Primitives>(roster: hybrid::Roster, prior: w::Rows)
    requires roster.len() == 1,
    ensures ({
        let x = selected_outside::<N>(roster, prior);
        &&& x.focus == 0 && x.other.len() == 0
        &&& forall|kind: worker_setup::Kind| (#[trigger] worker_setup::build::<N>(
            roster.drop_last(), prior, true, kind)) == (x.other, 0nat)
    }),
{
    assert(roster.drop_last().len() == 0);
    reveal_with_fuel(hybrid::channels, 1);
}

pub proof fn serial_singleton<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: serial::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
    prior: w::Rows, history: History, request: Frame, response: Frame,
)
    requires roster.len() == 1,
    ensures ({
        let game = serial_application::experiment::<D, _, _, _, _, _, _, _, _>(
            p, source, roster, body, epoch, address, fuel);
        let x = selected_outside::<N>(game.roster, prior);
        let start = m::initial(game.initial, x.other.len() + 1);
        &&& scans::costs(x, history, game.driver, game.initial, fuel, request, response, scans::unit())
            == (0nat, 0nat)
        &&& scans::scan(x, history, false, game.driver, start, fuel, scans::unit()) == 0

    }),
{
    hide(scans::costs);
    hide(scans::scan);
    hide(serial::driver);
    hide(m::initial);
    let game = serial_application::experiment::<D, _, _, _, _, _, _, _, _>(
        p, source, roster, body, epoch, address, fuel);
    let x = selected_outside::<N>(game.roster, prior);
    outside_from_roster::<N>(game.roster, prior);
    scans::aggregate(x, history, game.driver, game.initial, fuel, request, response);
    let costs = scans::costs(x, history, game.driver, game.initial, fuel, request, response, scans::unit());
    assert(costs.0 == 0 && costs.1 == 0);
    let start = m::initial(game.initial, x.other.len() + 1);
    assert(scans::scan(x, history, false, game.driver, start, fuel, scans::unit()) == 0);
}

pub proof fn singleton_harness<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, source: serial::Source<Q, V>, worker: tester::Worker,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
    draw: nat, bit: bool,
)
    requires hybrid::active(worker.start.law, draw),
    ensures ({
        let roster = seq![worker];
        let x = selected_outside::<N>(roster, seq![]);
        let game = serial_application::experiment::<D, _, _, _, _, _, _, _, _>(
            p, source, roster, body, epoch, address, fuel);
        let cs = hybrid::channels::<N>(roster, seq![draw], bit);
        let policy = tester::policy(worker, x, game.driver, game.initial, game.fuel);
        &&& hybrid::supported(roster, seq![draw])
        &&& cs == m::insert(x, tester::channel::<N>(worker, draw, bit))
        &&& hybrid::vote(cs, game.driver, game.initial, game.fuel)
            == w::value(ranks::run::<N>(worker.start.law, worker.start.callers, policy, draw, bit))
    }),
{
    hide(serial::driver);
    hide(m::run);
    hide(tester::channel);
    hide(ranks::run);
    let roster = seq![worker];
    let x = selected_outside::<N>(roster, seq![]);
    let game = serial_application::experiment::<D, _, _, _, _, _, _, _, _>(
        p, source, roster, body, epoch, address, fuel);
    outside_from_roster::<N>(roster, seq![]);
    let chosen = tester::channel::<N>(worker, draw, bit);
    assert(x.other =~= Seq::<m::Channel>::empty());
    assert(m::insert(x, chosen) =~= seq![chosen]);
    let draws = seq![draw];
    assert(draws.drop_last() =~= Seq::<nat>::empty());
    assert(roster.drop_last() =~= Seq::<tester::Worker>::empty());
    assert(roster.last() == worker && draws.last() == draw);
    let cs = hybrid::channels::<N>(roster, draws, bit);
    assert(cs =~= seq![chosen]) by { reveal_with_fuel(hybrid::channels, 2); }
    assert(hybrid::supported(roster, draws)) by { reveal_with_fuel(hybrid::supported, 2); }
    tester::faithful::<N, _>(worker, x, game.driver, game.initial, game.fuel, draw, bit);

}

} // verus!
