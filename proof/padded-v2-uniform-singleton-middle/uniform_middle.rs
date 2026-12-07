//! Bound the original singleton packet middle uniformly over lawful policies.
use crate::{envelope as host, host_composition as combined, hybrid as h, machine as m,
    modeled, population as pop, synchronized as sync, tester, typed_application as typed};
use roster::{noise, probability::Population, product::rows, support, traffic, workers as w};
use crate::{auxiliary, direct_receive as direct, native_scored as native,
    prepending_terminal as terminal, serial_timing as serial, timing_session as timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Resolved = spec_fn(nat) -> bool;

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(J)]
pub struct Evidence<S,L,R,C,A,H,E,J> {
    pub cert: sync::Certificate<L,R,A,H,E,J>,
    pub evaluate: spec_fn(C,J) -> bool,
    pub ideal: modeled::Source<S,L,A,H,E>,
    pub real: modeled::Source<S,R,A,H,E>,
}

pub type Witnesses<S,L,R,C,A,H,E,J> =
    spec_fn(host::Policy<C,A,H>, nat) -> Evidence<S,L,R,C,A,H,E,J>;

pub type Family<S,C,A,H,E> = spec_fn(host::Policy<C,A,H>) -> typed::Experiment<S,C,A,H,E>;

pub open spec fn unresolved_unit(mask: Resolved, row: nat) -> nat {
    if mask(row) { 0 } else { 1 }
}

pub open spec fn unresolved_mass(worker: tester::Worker, mask: Resolved) -> nat {
    rows::sum(worker.start.law, |j: nat| unresolved_unit(mask,j))
}

pub open spec fn singleton_masses(worker: tester::Worker, mask: Resolved) -> h::ballots::Masses {
    |_: nat, _: Seq<m::Channel>, _: w::Rows| unresolved_mass(worker,mask)
}

proof fn ordered_branch(p: Population, k: nat)
    ensures pop::branch(p,seq![],1,k) == Seq::new(k, |j:int| (seq![j as nat],rows::weight(p,j as nat))),
    decreases k,
{
    if k > 0 {
        ordered_branch(p,(k-1) as nat);
    }
    assert(pop::branch(p,seq![],1,k) =~= Seq::new(k, |j:int| (seq![j as nat],rows::weight(p,j as nat))));
}

pub proof fn original_rows(worker: tester::Worker, mask: Resolved)
    ensures ({
        let p = worker.start.law;
        let ws = h::laws(seq![worker]);
        &&& pop::rows(ws) == Seq::new(rows::size(p), |j:int| (seq![j as nat],rows::weight(p,j as nat)))
        &&& pop::weighted(pop::rows(ws), |u:w::Rows| unresolved_unit(mask,u[0])) == unresolved_mass(worker,mask)
    }),
{
    let p = worker.start.law;
    let s = seq![worker];
    let ws = h::laws(s);
    let charge = |u:w::Rows| unresolved_unit(mask,u[0]);
    reveal_with_fuel(h::laws,2);
    assert(s.drop_last() =~= seq![]);
    assert(ws =~= seq![h::carrier(worker)] && ws.drop_last() =~= seq![]);
    reveal_with_fuel(pop::rows,2);
    reveal_with_fuel(pop::expand,2);
    ordered_branch(p,rows::size(p));
    assert(pop::rows(ws) =~= pop::branch(p,seq![],1,rows::size(p)));
    pop::integrate(ws,charge);
    w::unfold(ws,charge);
    let x = |j:nat| charge(seq![].push(j));
    let y = |j:nat| unresolved_unit(mask,j);
    assert(x =~= y);
    assert(w::fold(h::carrier(worker),charge)(seq![]) == rows::sum(p,x));
}

pub open spec fn row_qualified<N: noise::Primitives,S,L,R,C,A,H,E,J>(
    game: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, tape: C,
    allowed: sync::Allowed<A,H>, row: nat, ev: Evidence<S,L,R,C,A,H,E,J>,
) -> bool {
    let c = ev.cert;
    let l = ev.ideal;
    let r = ev.real;
    &&& c.allowed == allowed
    &&& sync::synchronized(c) &&& sync::scored_by(game.test,tape,c.input,ev.evaluate)
    &&& modeled::qualified(game,h::sensitive::channels::<N>(seq![],worker,seq![],seq![],row,false),tape,l)
    &&& modeled::qualified(game,h::sensitive::channels::<N>(seq![],worker,seq![],seq![],row,true),tape,r)
    &&& l.table == c.left && r.table == c.right && l.missing == c.left_missing && r.missing == c.right_missing
    &&& l.width == c.width && r.width == c.width && l.depth == r.depth
    &&& (c.related)(l.model,r.model,l.history,r.history,l.depth)
}

pub proof fn row_bound<N: noise::Primitives,S,L,R,C,A,H,E,J>(
    game: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, tape: C,
    allowed: sync::Allowed<A,H>, row: nat, mask: Resolved, ev: Evidence<S,L,R,C,A,H,E,J>,
)
    requires host::lawful(game.policy,tape,allowed),
        mask(row) ==> row_qualified::<N,S,L,R,C,A,H,E,J>(game,worker,tape,allowed,row,ev),
    ensures h::ballots::disagreement::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],row)
        <= unresolved_unit(mask,row),
        !mask(row) ==> unresolved_unit(mask,row) == 1,
{
    if mask(row) {
        sync::focused_agrees::<N,S,L,R,C,A,H,E,J>(ev.cert,game,tape,ev.evaluate,ev.ideal,ev.real,
            seq![],worker,seq![],seq![],row);
    } else {
        let a = h::point::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],row,true,false);
        let b = h::point::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],row,true,true);
        assert(a <= 1 && b <= 1);
    }
}

pub proof fn exact_singleton_mass(worker: tester::Worker, mask: Resolved)
    ensures support::mass(h::laws(seq![worker])) == support::worker_mass(worker.start.law),
        unresolved_mass(worker,mask) <= support::mass(h::laws(seq![worker])),
{
    let s = seq![worker];
    reveal_with_fuel(h::laws,2);
    reveal_with_fuel(support::mass,2);
    assert(s.drop_last() =~= seq![]);
    assert(h::laws(s) =~= seq![h::carrier(worker)]);
    assert(h::laws(s).drop_last() =~= seq![]);
    let p = worker.start.law;
    let a = |j:nat| unresolved_unit(mask,j);
    let b = |_:nat| 0nat;
    let c = |_:nat| 1nat;
    h::collect(p,a,b,c,1);
    support::constant_row(p,0);
    support::constant_row(p,1);
}

pub proof fn for_policy<N: noise::Primitives,S,L,R,C,A,H,E,J>(
    game: typed::Experiment<S,C,A,H,E>, worker: tester::Worker, tape: C,
    allowed: sync::Allowed<A,H>, mask: Resolved, witnesses: Witnesses<S,L,R,C,A,H,E,J>,
    precision: nat,
)
    requires game.roster == seq![worker], host::lawful(game.policy,tape,allowed),
        precision > 0, support::worker_mass(worker.start.law) > 0,
        forall|j:nat| h::active(worker.start.law,j) && #[trigger] mask(j) ==>
            row_qualified::<N,S,L,R,C,A,H,E,J>(game,worker,tape,allowed,j,witnesses(game.policy,j)),
    ensures ({
        let s = seq![worker];
        let p = h::ballots::packet::<N,S>(s,game.driver,game.initial,game.fuel,precision,singleton_masses(worker,mask));
        &&& combined::middle(p)
        &&& p.roster == support::worker_mass(worker.start.law)
        &&& p.fee == precision * unresolved_mass(worker,mask)
    }),
{
    let p = worker.start.law;
    let s = seq![worker];
    let masses = singleton_masses(worker,mask);
    let cost = |j:nat| h::ballots::disagreement::<N,S>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j);
    let upper = |j:nat| unresolved_unit(mask,j);
    assert forall|j:nat| h::active(p,j) implies traffic::dist(1*cost(j),1*0nat) <= #[trigger] upper(j) by {
        row_bound::<N,S,L,R,C,A,H,E,J>(game,worker,tape,allowed,j,mask,witnesses(game.policy,j));
    }
    h::collect(p,cost,|_:nat|0nat,upper,1);
    support::constant_row(p,0);
    assert(s.drop_last() =~= seq![]);
    assert(s.last() == worker && s.drop_last().len() == 0);
    assert forall|u:w::Rows| #[trigger] h::supported(s.drop_last(),u) implies
        h::ballots::disagreements::<N,S>(s.drop_last(),worker,seq![],game.driver,game.initial,game.fuel,u)
            <= masses(0,seq![],u) by { assert(u =~= seq![]); }
    assert forall|j:nat| #[trigger] h::active(p,j) implies h::ballots::qualified::<N,S>(
        s.drop_last(),seq![tester::channel::<N>(worker,j,false)] + seq![],game.driver,game.initial,game.fuel,masses) by {
        reveal_with_fuel(h::ballots::qualified,2);
    }
    reveal_with_fuel(h::ballots::qualified,2);
    assert(h::ballots::qualified::<N,S>(s,seq![],game.driver,game.initial,game.fuel,masses));
    exact_singleton_mass(worker,mask);
    h::ballots::packet_bound::<N,S>(s,game.driver,game.initial,game.fuel,precision,masses);
    let previous = h::ballots::charges::<N>(s.drop_last(),masses);
    let earlier = |j:nat| previous(seq![tester::channel::<N>(worker,j,false)] + seq![]);
    let zero = |_:nat| 0nat;
    assert(earlier =~= zero);
    assert(rows::sum(p, earlier) == 0);
    let orig = unresolved_mass(worker,mask);
    assert(w::integrate(h::laws(s.drop_last()), |u:w::Rows| masses(0,seq![],u)) == orig);
    assert(h::ballots::charges::<N>(s,masses)(seq![]) == orig);
}

pub open spec fn bounded<N: noise::Primitives,S,C,A,H,E>(
    game: typed::Experiment<S,C,A,H,E>, precision: nat, cap: nat,
) -> bool {
    let real_score = h::score::<N,S>(game.roster,seq![],game.driver,game.initial,game.fuel,true);
    let ideal_score = h::score::<N,S>(game.roster,seq![],game.driver,game.initial,game.fuel,false);
    let mass = support::mass(h::laws(game.roster));
    let diff = real_score as int - ideal_score as int;
    &&& (precision as int) * diff <= mass * cap
    &&& -(precision as int) * diff <= mass * cap
}

pub proof fn across_policies<N: noise::Primitives,S,L,R,C,A,H,E,J>(
    baseline: typed::Experiment<S,C,A,H,E>, games: Family<S,C,A,H,E>,
    worker: tester::Worker, tape: C, allowed: sync::Allowed<A,H>, mask: Resolved,
    witnesses: Witnesses<S,L,R,C,A,H,E,J>, precision: nat, cap: nat,
)
    requires baseline.roster == seq![worker], precision > 0, support::worker_mass(worker.start.law) > 0,
        precision * unresolved_mass(worker,mask) <= support::worker_mass(worker.start.law) * cap,
        forall|policy:host::Policy<C,A,H>| host::lawful(policy,tape,allowed) ==> ({
            let g = #[trigger] games(policy);
            &&& g.policy == policy &&& g.roster == baseline.roster
            &&& g.initial == baseline.initial &&& g.journal == baseline.journal
            &&& g.test == baseline.test &&& g.fuel == baseline.fuel
            &&& forall|j:nat| h::active(worker.start.law,j) && #[trigger] mask(j) ==>
                row_qualified::<N,S,L,R,C,A,H,E,J>(g,worker,tape,allowed,j,witnesses(policy,j))
        }),
    ensures forall|policy:host::Policy<C,A,H>| host::lawful(policy,tape,allowed) ==>
        #[trigger] bounded::<N,S,C,A,H,E>(games(policy),precision,cap),
{
    assert forall|policy:host::Policy<C,A,H>| host::lawful(policy,tape,allowed) implies
        #[trigger] bounded::<N,S,C,A,H,E>(games(policy),precision,cap) by {
        let game = games(policy);
        for_policy::<N,S,L,R,C,A,H,E,J>(game,worker,tape,allowed,mask,witnesses,precision);
        let p = h::ballots::packet::<N,S>(game.roster,game.driver,game.initial,game.fuel,
            precision,singleton_masses(worker,mask));
        let scale = precision as int;
        let real_score = p.real as int;
        let ideal_score = p.ideal as int;
        assert(scale * (real_score-ideal_score) == (precision*p.real) as int - (precision*p.ideal) as int)
            by(nonlinear_arith) requires scale == precision, real_score == p.real, ideal_score == p.ideal;
        assert(-scale * (real_score-ideal_score) == (precision*p.ideal) as int - (precision*p.real) as int)
            by(nonlinear_arith) requires scale == precision, real_score == p.real, ideal_score == p.ideal;
    }
}

pub open spec fn terminal_games<D: Hash, P: Primitives, B, C, G, K, Q, V, Z>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    stop: terminal::Source<Q,V>, worker: tester::Worker, body: native::Body<B,C,G,K,Q,V>,
    epoch: nat, address: nat, fuel: nat,
) -> Family<serial::Session<B,C,G,K,Q,V>,Z,timed::Action<Q>,timed::Public<V>,auxiliary::Private> {
    |policy:host::Policy<Z,timed::Action<Q>,timed::Public<V>>| terminal::experiment::<D,_,_,_,_,_,_,_,_>(
        timed::Setup { policy, ..p },boundary,returns,stop,seq![worker],body,epoch,address,fuel)
}

pub proof fn terminal_across_policies<N: noise::Primitives,D: Hash,P: Primitives,L,R,J,B,C,G,K,Q,V,Z>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    stop: terminal::Source<Q,V>, worker: tester::Worker, body: native::Body<B,C,G,K,Q,V>,
    epoch: nat, address: nat, fuel: nat, allowed: sync::Allowed<timed::Action<Q>,timed::Public<V>>,
    mask: Resolved,
    witnesses: Witnesses<serial::Session<B,C,G,K,Q,V>,L,R,Z,timed::Action<Q>,timed::Public<V>,auxiliary::Private,J>,
    precision: nat, cap: nat,
)
    requires precision > 0, support::worker_mass(worker.start.law) > 0,
        precision * unresolved_mass(worker,mask) <= support::worker_mass(worker.start.law) * cap,
        forall|policy:host::Policy<Z,timed::Action<Q>,timed::Public<V>>, j:nat|
            host::lawful(policy,p.native.tape,allowed) && h::active(worker.start.law,j) && #[trigger] mask(j) ==>
            row_qualified::<N,_,_,_,_,_,_,_,_>(
                terminal_games::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stop,worker,body,epoch,address,fuel)(policy),
                worker,p.native.tape,allowed,j,#[trigger] witnesses(policy,j)),
    ensures forall|policy:host::Policy<Z,timed::Action<Q>,timed::Public<V>>|
        host::lawful(policy,p.native.tape,allowed) ==>
        #[trigger] bounded::<N,_,_,_,_,_>(
            terminal_games::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stop,worker,body,epoch,address,fuel)(policy),
            precision,cap),
{
    let games = terminal_games::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stop,worker,body,epoch,address,fuel);
    let baseline = games(p.policy);
    assert forall|policy:host::Policy<Z,timed::Action<Q>,timed::Public<V>>|
        host::lawful(policy,p.native.tape,allowed) implies ({
            let g = #[trigger] games(policy);
            &&& g.policy == policy &&& g.roster == baseline.roster
            &&& g.initial == baseline.initial &&& g.journal == baseline.journal
            &&& g.test == baseline.test &&& g.fuel == baseline.fuel
            &&& forall|j:nat| h::active(worker.start.law,j) && #[trigger] mask(j) ==>
                row_qualified::<N,_,_,_,_,_,_,_,_>(g,worker,p.native.tape,allowed,j,witnesses(policy,j))
        }) by {};
    across_policies::<N,_,_,_,_,_,_,_,_>(baseline,games,worker,p.native.tape,allowed,mask,witnesses,precision,cap);
}

} // verus!
