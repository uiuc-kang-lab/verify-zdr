//! Apply the original callback meter to the exact terminal V2 application driver.
use crate::{
    auxiliary as aux, direct_receive as direct, direct_work as meter, hybrid, machine as m,
    native_scored as native, prepending_terminal as stop, scans, serial, serial_timing as gate,
    singleton_cost as singleton, terminal_application, timing_session as timing,
    typed_application as typed, worker_setup,
};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{duplex::Frame, noise, stopped::History, workers as w};
use vstd::prelude::*;

verus! {

pub open spec fn experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>,
    source: direct::Source<Q, V>, terminal: stop::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
) -> typed::Experiment<gate::Session<B, C, G, K, Q, V>, Z, timing::Action<Q>, timing::Public<V>, aux::Private> {
    terminal_application::experiment::<D, _, _, _, _, _, _, _, _>(
        p, boundary, source, terminal, roster, body, epoch, address, fuel)
}

pub proof fn frozen_experiment<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>,
    source: direct::Source<Q, V>, terminal: stop::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
)
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(
            p, boundary, source, terminal, roster, body, epoch, address, fuel);
        &&& game.driver == stop::driver::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal)
        &&& game.initial == gate::State { timed: timing::initial(body), gate: serial::initial(epoch, address) }
        &&& game.roster == roster && game.fuel == fuel
        &&& game.policy == p.policy && game.test == p.test
    }),
{}

pub proof fn terminal_tester<N: noise::Primitives, D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timing::Setup<P, B, C, G, K, Q, V, Z>, boundary: gate::Source<Q, V>,
    source: direct::Source<Q, V>, terminal: stop::Source<Q, V>, roster: hybrid::Roster,
    body: native::Body<B, C, G, K, Q, V>, epoch: nat, address: nat, fuel: nat,
    prior: w::Rows, h: History, request: Frame, response: Frame,
)
    requires roster.len() == 1,
    ensures ({
        let game = experiment::<D, _, _, _, _, _, _, _, _>(
            p, boundary, source, terminal, roster, body, epoch, address, fuel);
        let x = singleton::selected_outside::<N>(game.roster, prior);
        let counted = meter::callbacks(x, h, game.driver, game.initial, game.fuel, request, response);
        let start = m::initial(game.initial, x.other.len() + 1);
        &&& x.focus == 0 && x.other.len() == 0
        &&& forall|kind: worker_setup::Kind| (#[trigger] worker_setup::build::<N>(
            roster.drop_last(), prior, true, kind)) == (x.other, 0nat)
        &&& scans::costs(x, h, game.driver, game.initial, game.fuel, request, response, scans::unit())
            == (0nat, 0nat)
        &&& scans::scan(x, h, false, game.driver, start, game.fuel, scans::unit()) == 0
        &&& counted.selection.receive <= counted.selection.choose <= fuel
        &&& counted.replay.receive <= counted.replay.choose <= fuel
        &&& counted.closed.receive <= counted.closed.choose <= fuel
        &&& counted.selection.test == 0 && counted.replay.test <= 1 && counted.closed.test <= 1
        &&& meter::total(counted.selection) + meter::total(counted.replay) <= 4 * fuel + 1
        &&& meter::total(counted.closed) <= 2 * fuel + 1
    }),
{
    hide(direct::driver);
    hide(stop::driver);
    hide(scans::costs);
    hide(scans::scan);
    hide(meter::callbacks);
    frozen_experiment::<D, _, _, _, _, _, _, _, _>(p, boundary, source, terminal, roster, body, epoch, address, fuel);
    let game = experiment::<D, _, _, _, _, _, _, _, _>(
        p, boundary, source, terminal, roster, body, epoch, address, fuel);
    let x = singleton::selected_outside::<N>(game.roster, prior);
    singleton::outside_from_roster::<N>(game.roster, prior);
    scans::aggregate(x, h, game.driver, game.initial, game.fuel, request, response);
    meter::callback_budget(x, h, game.driver, game.initial, game.fuel, request, response);
    let costs = scans::costs(x, h, game.driver, game.initial, game.fuel, request, response, scans::unit());
    assert(costs.0 == 0 && costs.1 == 0);
}

} // verus!
