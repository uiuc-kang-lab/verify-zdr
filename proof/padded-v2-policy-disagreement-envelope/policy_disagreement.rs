//! Charge an original singleton row whenever its policy-independent envelope contains it.
use crate::{auxiliary, direct_receive as direct, envelope as host, host_composition as combined,
    hybrid as h, machine as m, native_scored as native, prepending_terminal as terminal,
    serial_timing as serial, synchronized as sync, tester, timing_session as timed,
    typed_application as typed, uniform_middle as uniform};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, product::rows, support, traffic, workers as w};
use vstd::prelude::*;

verus! {

pub type Charged = spec_fn(nat) -> bool;

pub open spec fn resolved(charged: Charged) -> uniform::Resolved {
    |j:nat| !charged(j)
}

pub open spec fn unit(charged: Charged, row: nat) -> nat {
    uniform::unresolved_unit(resolved(charged),row)
}

pub open spec fn mass(worker: tester::Worker, charged: Charged) -> nat {
    uniform::unresolved_mass(worker,resolved(charged))
}

pub open spec fn disagreement<N:noise::Primitives,S,C,A,H,E>(
    game: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, j: nat,
) -> nat {
    h::ballots::disagreement::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j)
}

pub open spec fn packet<N:noise::Primitives,S,C,A,H,E>(
    g: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, charged: Charged, precision: nat,
) -> combined::Packet {
    h::ballots::packet::<N,S>(g.roster,g.driver,g.initial,g.fuel,precision,
        uniform::singleton_masses(worker,resolved(charged)))
}

pub open spec fn covers<N:noise::Primitives,S,C,A,H,E>(
    games: uniform::Family<S,C,A,H,E>, worker: tester::Worker, tape: C,
    allowed: sync::Allowed<A,H>, charged: Charged,
) -> bool {
    forall|policy:host::Policy<C,A,H>, j:nat|
        host::lawful(policy,tape,allowed) && h::active(worker.start.law,j)
            && #[trigger] disagreement::<N,S,C,A,H,E>(games(policy),worker,j) > 0
        ==> charged(j)
}

pub open spec fn union_rows<N:noise::Primitives,S,C,A,H,E>(
    games: uniform::Family<S,C,A,H,E>, worker: tester::Worker, tape: C, allowed: sync::Allowed<A,H>,
) -> Charged {
    |j:nat| exists|policy:host::Policy<C,A,H>|
        host::lawful(policy,tape,allowed)
        && #[trigger] disagreement::<N,S,C,A,H,E>(games(policy),worker,j) > 0
}

pub proof fn union_covers<N:noise::Primitives,S,C,A,H,E>(
    games: uniform::Family<S,C,A,H,E>, worker: tester::Worker, tape: C, allowed: sync::Allowed<A,H>,
)
    ensures covers::<N,S,C,A,H,E>(
        games,worker,tape,allowed,union_rows::<N,S,C,A,H,E>(games,worker,tape,allowed)),
{
    assert forall|policy:host::Policy<C,A,H>, j:nat|
        host::lawful(policy,tape,allowed) && h::active(worker.start.law,j)
        && #[trigger] disagreement::<N,S,C,A,H,E>(games(policy),worker,j) > 0
        implies union_rows::<N,S,C,A,H,E>(games,worker,tape,allowed)(j) by {}
}

pub proof fn envelope_contains_union<N:noise::Primitives,S,C,A,H,E>(
    games: uniform::Family<S,C,A,H,E>, worker: tester::Worker, tape: C,
    allowed: sync::Allowed<A,H>, charged: Charged, j: nat,
)
    requires covers::<N,S,C,A,H,E>(games,worker,tape,allowed,charged),
        h::active(worker.start.law,j),
        union_rows::<N,S,C,A,H,E>(games,worker,tape,allowed)(j),
    ensures charged(j),
{
    let witness = choose|policy:host::Policy<C,A,H>| host::lawful(policy,tape,allowed)
        && #[trigger] disagreement::<N,S,C,A,H,E>(games(policy),worker,j) > 0;
}

proof fn row_unit<N:noise::Primitives,S,C,A,H,E>(
    game: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, charged: Charged, j: nat,
)
    requires disagreement::<N,S,C,A,H,E>(game,worker,j) > 0 ==> charged(j),
    ensures disagreement::<N,S,C,A,H,E>(game,worker,j) <= unit(charged,j),
{
    let a = h::point::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j,true,false);
    let b = h::point::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j,true,true);
    assert(a <= 1 && b <= 1);
}

pub proof fn original_packet<N:noise::Primitives,S,C,A,H,E>(
    game: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, charged: Charged, precision: nat,
)
    requires game.roster == seq![worker], precision > 0, support::worker_mass(worker.start.law) > 0,
        forall|j:nat| h::active(worker.start.law,j)
            && #[trigger] disagreement::<N,S,C,A,H,E>(game,worker,j) > 0 ==> charged(j),
    ensures ({
        let p = packet::<N,S,C,A,H,E>(game,worker,charged,precision);
        &&& combined::middle(p)
        &&& p.roster == support::worker_mass(worker.start.law)
        &&& p.fee == precision * mass(worker,charged)
    }),
{
    let law = worker.start.law;
    let s = seq![worker];
    let mask = resolved(charged);
    let cost = |j:nat| h::ballots::disagreement::<N,S>(
        seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j);
    let upper = |j:nat| uniform::unresolved_unit(mask,j);
    let masses = uniform::singleton_masses(worker,mask);
    assert forall|j:nat| h::active(law,j) implies traffic::dist(1*cost(j),1*0nat) <= #[trigger] upper(j) by {
        row_unit::<N,S,C,A,H,E>(game,worker,charged,j);
    }
    h::collect(law,cost,|_:nat| 0nat,upper,1);
    support::constant_row(law,0);
    assert(rows::sum(law,cost) <= uniform::unresolved_mass(worker,mask));
    assert(s.drop_last() =~= seq![]);
    assert(s.last() == worker && s.drop_last().len() == 0);
    assert forall|u:w::Rows| #[trigger] h::supported(s.drop_last(),u) implies
        h::ballots::disagreements::<N,S>(s.drop_last(),worker,seq![],game.driver,game.initial,game.fuel,u)
            <= masses(0,seq![],u) by { assert(u =~= seq![]); }
    assert forall|j:nat| #[trigger] h::active(law,j) implies h::ballots::qualified::<N,S>(
        s.drop_last(),seq![tester::channel::<N>(worker,j,false)] + seq![],game.driver,game.initial,game.fuel,masses) by {
        reveal_with_fuel(h::ballots::qualified,2);
    }
    reveal_with_fuel(h::ballots::qualified,2);
    assert(h::ballots::qualified::<N,S>(s,seq![],game.driver,game.initial,game.fuel,masses));
    uniform::exact_singleton_mass(worker,mask);
    h::ballots::packet_bound::<N,S>(s,game.driver,game.initial,game.fuel,precision,masses);
    let prior = h::ballots::charges::<N>(s.drop_last(),masses);
    let earlier = |j:nat| prior(seq![tester::channel::<N>(worker,j,false)] + seq![]);
    let zero = |_:nat| 0nat;
    assert(earlier =~= zero);
    assert(rows::sum(law,earlier) == 0);
    assert(w::integrate(h::laws(s.drop_last()),|u:w::Rows| masses(0,seq![],u)) == mass(worker,charged));
    assert(h::ballots::charges::<N>(s,masses)(seq![]) == mass(worker,charged));
}

pub proof fn per_policy<N:noise::Primitives,S,C,A,H,E>(
    games: uniform::Family<S,C,A,H,E>, worker: tester::Worker, tape: C,
    allowed: sync::Allowed<A,H>, charged: Charged, policy: host::Policy<C,A,H>,
    precision: nat, cap: nat,
)
    requires host::lawful(policy,tape,allowed),
        games(policy).roster == seq![worker], precision > 0, support::worker_mass(worker.start.law) > 0,
        covers::<N,S,C,A,H,E>(games,worker,tape,allowed,charged),
        precision * mass(worker,charged) <= support::worker_mass(worker.start.law) * cap,
    ensures ({
        let g = games(policy);
        let p = packet::<N,S,C,A,H,E>(g,worker,charged,precision);
        &&& combined::middle(p)
        &&& p.fee == precision * mass(worker,charged)
        &&& p.roster == support::worker_mass(worker.start.law)
        &&& uniform::bounded::<N,S,C,A,H,E>(g,precision,cap)
    }),
{
    let g = games(policy);
    original_packet::<N,S,C,A,H,E>(g,worker,charged,precision);
    let p = packet::<N,S,C,A,H,E>(g,worker,charged,precision);
    let scale = precision as int;
    let real_score = p.real as int;
    let ideal_score = p.ideal as int;
    assert(scale * (real_score-ideal_score) == (precision*p.real) as int - (precision*p.ideal) as int)
        by(nonlinear_arith) requires scale == precision, real_score == p.real, ideal_score == p.ideal;
    assert(-scale * (real_score-ideal_score) == (precision*p.ideal) as int - (precision*p.real) as int)
        by(nonlinear_arith) requires scale == precision, real_score == p.real, ideal_score == p.ideal;
}

pub proof fn terminal_across_policies<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    stop: terminal::Source<Q,V>, worker: tester::Worker, body: native::Body<B,C,G,K,Q,V>,
    epoch: nat, address: nat, fuel: nat, allowed: sync::Allowed<timed::Action<Q>,timed::Public<V>>,
    charged: Charged, precision: nat, cap: nat,
)
    requires precision > 0, support::worker_mass(worker.start.law) > 0,
        precision * mass(worker,charged) <= support::worker_mass(worker.start.law) * cap,
        covers::<N,_,Z,timed::Action<Q>,timed::Public<V>,auxiliary::Private>(
            uniform::terminal_games::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stop,worker,body,epoch,address,fuel),
            worker,p.native.tape,allowed,charged),
    ensures ({
        let games = uniform::terminal_games::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stop,worker,body,epoch,address,fuel);
        forall|policy:host::Policy<Z,timed::Action<Q>,timed::Public<V>>| host::lawful(policy,p.native.tape,allowed)
            ==> #[trigger] uniform::bounded::<N,_,_,_,_,_>(games(policy),precision,cap)
    }),
{
    let games = uniform::terminal_games::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stop,worker,body,epoch,address,fuel);
    assert forall|policy:host::Policy<Z,timed::Action<Q>,timed::Public<V>>|
        host::lawful(policy,p.native.tape,allowed) implies
        #[trigger] uniform::bounded::<N,_,_,_,_,_>(games(policy),precision,cap) by {
        per_policy::<N,_,_,_,_,_>(games,worker,p.native.tape,allowed,charged,policy,precision,cap);
    }
}

}
