//! Price every replacement test using the original singleton packet journals.
use crate::{auxiliary as aux, direct_receive as direct, envelope as host, host_composition as combined,
    hybrid as h, machine as m, native_scored as native, prepending_terminal as terminal,
    serial_timing as serial, substitution as sub, tester, timing_session as timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{noise, product::rows, support, traffic, workers as w};
use vstd::prelude::*;

verus! {

pub type Journal<Q,V> = host::History<timed::Action<Q>,timed::Public<V>,aux::Private>;

pub open spec fn focused_view<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p:sub::Setup<P,B,C,G,K,Q,V,Z>, boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>,
    stops:terminal::Source<Q,V>, worker:tester::Worker, body:native::Body<B,C,G,K,Q,V>,
    epoch:nat, address:nat, fuel:nat, row:nat, bit:bool,
) -> Journal<Q,V> {
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,
        seq![worker],body,epoch,address,fuel);
    let channels = h::sensitive::channels::<N>(seq![],worker,seq![],seq![],row,bit);
    (game.journal)(m::run(channels,game.driver,m::initial(game.initial,channels.len()),game.fuel))
}

pub open spec fn unit<Q,V>(a:Journal<Q,V>, b:Journal<Q,V>) -> nat {
    if a == b { 0 } else { 1 }
}

pub open spec fn mismatch<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p:sub::Setup<P,B,C,G,K,Q,V,Z>, boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>,
    stops:terminal::Source<Q,V>, worker:tester::Worker, body:native::Body<B,C,G,K,Q,V>,
    epoch:nat, address:nat, fuel:nat, row:nat,
) -> nat {
    unit(focused_view::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,row,false),
        focused_view::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,row,true))
}

pub proof fn original_ballot<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p:sub::Setup<P,B,C,G,K,Q,V,Z>, test:sub::Test<Z,Q,V>, boundary:serial::Source<Q,V>,
    returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>, worker:tester::Worker,
    body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat, row:nat, bit:bool,
)
    ensures ({
        let q = sub::retest(p,test);
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,
            seq![worker],body,epoch,address,fuel);
        &&& h::point::<N,_>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],row,true,bit)
            == w::value(test(p.native.tape,
                focused_view::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,row,bit)))
        &&& focused_view::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,row,bit)
            == focused_view::<N,D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,worker,body,epoch,address,fuel,row,bit)
    }),
{
    let channels = h::sensitive::channels::<N>(seq![],worker,seq![],seq![],row,bit);
    sub::original_experiment::<D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops,
        seq![worker],body,epoch,address,fuel,channels,0);
}

pub proof fn row<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p:sub::Setup<P,B,C,G,K,Q,V,Z>, test:sub::Test<Z,Q,V>, boundary:serial::Source<Q,V>,
    returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>, worker:tester::Worker,
    body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat, j:nat,
)
    ensures ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(p,test),boundary,returns,stops,
            seq![worker],body,epoch,address,fuel);
        h::ballots::disagreement::<N,_>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j)
            <= mismatch::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,j)
    }),
{
    original_ballot::<N,D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops,worker,body,epoch,address,fuel,j,false);
    original_ballot::<N,D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops,worker,body,epoch,address,fuel,j,true);
}

pub open spec fn charge<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p:sub::Setup<P,B,C,G,K,Q,V,Z>, boundary:serial::Source<Q,V>, returns:direct::Source<Q,V>,
    stops:terminal::Source<Q,V>, worker:tester::Worker, body:native::Body<B,C,G,K,Q,V>,
    epoch:nat, address:nat, fuel:nat,
) -> nat {
    rows::sum(worker.start.law,
        |j:nat| mismatch::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,j))
}

pub open spec fn masses(amount:nat) -> h::ballots::Masses {
    |_:nat, _:Seq<m::Channel>, _:w::Rows| amount
}

pub proof fn packet<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    p:sub::Setup<P,B,C,G,K,Q,V,Z>, test:sub::Test<Z,Q,V>, boundary:serial::Source<Q,V>,
    returns:direct::Source<Q,V>, stops:terminal::Source<Q,V>, worker:tester::Worker,
    body:native::Body<B,C,G,K,Q,V>, epoch:nat, address:nat, fuel:nat, precision:nat,
)
    requires support::worker_mass(worker.start.law) > 0, precision > 0,
    ensures ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(p,test),boundary,returns,stops,
            seq![worker],body,epoch,address,fuel);
        let n = charge::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel);
        let bound = h::ballots::packet::<N,_>(seq![worker],game.driver,game.initial,game.fuel,precision,masses(n));
        &&& combined::middle(bound)
        &&& bound.roster == support::worker_mass(worker.start.law)
        &&& bound.fee == precision * n
    }),
{
    let s = seq![worker];
    let law = worker.start.law;
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(p,test),boundary,returns,stops,
        s,body,epoch,address,fuel);
    let a = |j:nat| h::ballots::disagreement::<N,_>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j);
    let b = |j:nat| mismatch::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel,j);
    let n = charge::<N,D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,worker,body,epoch,address,fuel);
    let cap = masses(n);
    assert forall|j:nat| h::active(law,j) implies traffic::dist(1*a(j),1*0nat) <= #[trigger] b(j) by {
        row::<N,D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops,worker,body,epoch,address,fuel,j);
    }
    h::collect(law,a,|_:nat|0nat,b,1);
    support::constant_row(law,0);
    let pre = s.drop_last();
    assert(pre =~= seq![]);
    assert(s.last() == worker && pre.len() == 0);
    assert forall|u:w::Rows| #[trigger] h::supported(pre,u) implies
        h::ballots::disagreements::<N,_>(pre,worker,seq![],game.driver,game.initial,game.fuel,u)
            <= cap(0,seq![],u) by { assert(u =~= seq![]); }
    assert forall|j:nat| #[trigger] h::active(law,j) implies h::ballots::qualified::<N,_>(pre,
        seq![tester::channel::<N>(worker,j,false)] + seq![],game.driver,game.initial,game.fuel,cap) by {
        reveal_with_fuel(h::ballots::qualified,2);
    }
    reveal_with_fuel(h::ballots::qualified,2);
    assert(h::ballots::qualified::<N,_>(s,seq![],game.driver,game.initial,game.fuel,cap));
    reveal_with_fuel(h::laws,2);
    reveal_with_fuel(support::mass,2);
    assert(h::laws(s) =~= seq![h::carrier(worker)] && h::laws(s).drop_last() =~= seq![]);
    assert(support::mass(h::laws(s)) == support::worker_mass(law));
    h::ballots::packet_bound::<N,_>(s,game.driver,game.initial,game.fuel,precision,cap);
    let previous = h::ballots::charges::<N>(pre,cap);
    let earlier = |j:nat| previous(seq![tester::channel::<N>(worker,j,false)] + seq![]);
    assert(earlier =~= (|_:nat| 0nat));
    assert(rows::sum(law,earlier) == 0);
    assert(w::integrate(h::laws(pre),|u:w::Rows| cap(0,seq![],u)) == n);
    assert(h::ballots::charges::<N>(s,cap)(seq![]) == n);
}

} // verus!
