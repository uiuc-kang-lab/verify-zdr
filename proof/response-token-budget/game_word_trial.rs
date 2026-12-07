//! Instantiate the original trial sampler with the just-completed 16-bit draw.
use crate::{fair_word::{value,fair_horizon}, original_game::{self as game,trial_sampling as sampling}};
use crate::{causal_coin_tree as bits,tape_law as tape};
use confined_boundary::finite_oracle as measure;
use super::{causal_coin_tree as original,finite_oracle as local};
use vstd::prelude::*;

verus! {

pub open spec fn sampler<Z,S>(initial:spec_fn(Z)->S)->sampling::Sampling<Z,S,nat> {
    sampling::Sampling{initial,draw:|_z:Z,i:int,delivered:Seq<bool>| value(delivered.skip(16*i))}
}

pub open spec fn horizon(d:nat)->sampling::Horizon {sampling::Horizon{rounds:d,bits_per_round:16}}

proof fn index(raw:Seq<bool>,d:nat,i:int)
    requires raw.len()==16*d,0<=i<d,
    ensures fair_horizon::words(raw,d).len()==d,
        fair_horizon::words(raw,d)[i]==value(raw.subrange(16*i,16*(i+1))),
    decreases d,
{
    let k=(d-1) as nat;let rest=raw.skip(16);
    if i>0 {
        index(rest,k,i-1);
        assert(rest.subrange(16*(i-1),16*i) =~= raw.subrange(16*i,16*(i+1)));
    } else {
        assert(raw.take(16) =~= raw.subrange(0,16));
        if k>0 {index(rest,k,0);}
    }
}

pub proof fn sampled<Z,S,P,U,A>(initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,z:Z,raw:Seq<bool>,d:nat)
    requires raw.len()==16*d,
    ensures ({
        let trial=sampling::sample(sampler(initial),obs,horizon(d),z,raw);
        &&& trial.state==initial(z) && trial.env==obs(z).env && trial.host==obs(z).host && trial.test==obs(z).test
        &&& trial.tape==fair_horizon::words(raw,d)
    }),
{
    let trial=sampling::sample(sampler(initial),obs,horizon(d),z,raw);
    if d>0 {index(raw,d,0);}
    assert forall|i:int|0<=i<d implies #[trigger] trial.tape[i]==fair_horizon::words(raw,d)[i] by {
        index(raw,d,i);
        assert(raw.take(16*(i+1)).skip(16*i) =~= raw.subrange(16*i,16*(i+1)));
    }
    assert(trial.tape =~= fair_horizon::words(raw,d));
}

// The original trial game contains its own copy of the pinned finite measure.
// Relate its exact definitions to the application crate's imported definitions.
proof fn children(xs:measure::Law<Seq<bool>>)
    ensures bits::children(xs)==original::children(xs),
    decreases xs.len(),
{
    if xs.len()>0 {children(xs.drop_last());}
}

proof fn trees(n:nat)
    ensures bits::fair(n)==original::fair(n),
    decreases n,
{
    if n>0 {let k=(n-1) as nat;trees(k);children(bits::fair(k));}
}

proof fn sums<X>(xs:measure::Law<X>,f:spec_fn(X)->nat)
    ensures local::expectation(xs,f)==measure::expectation(xs,f),
    decreases xs.len(),
{if xs.len()>0 {sums(xs.drop_last(),f);}}

proof fn supported<X>(xs:measure::Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() ==> f((#[trigger] xs[i]).0)==g(xs[i].0),
    ensures local::expectation(xs,f)==local::expectation(xs,g),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();
        assert forall|i:int|0<=i<prev.len() implies f((#[trigger] prev[i]).0)==g(prev[i].0) by {assert(prev[i]==xs[i]);}
        supported(prev,f,g);
        assert(xs.last()==xs[xs.len()-1]);
    }
}

pub open spec fn trial_ballot<Z,S,P,U,A>(initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,z:Z,
    test:spec_fn(game::Trial<S,nat,P,U,A>)->bool)->tape::Ballot
{
    |t:tape::Tape|test(game::Trial{env:obs(z).env,host:obs(z).host,test:obs(z).test,state:initial(z),tape:t})
}

proof fn fixed_setup<Z,S,P,U,A>(initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,z:Z,
    test:spec_fn(game::Trial<S,nat,P,U,A>)->bool,d:nat)
    ensures local::expectation(original::fair(16*d),|t:Seq<bool>|
        if test(sampling::sample(sampler(initial),obs,horizon(d),z,t)){1nat}else{0nat})
        ==tape::tally(65536,d,trial_ballot(initial,obs,z,test)),
{
    let n=16*d;let dist=original::fair(n);
    let f=trial_ballot(initial,obs,z,test);
    let v=|raw:Seq<bool>|if test(sampling::sample(sampler(initial),obs,horizon(d),z,raw)){1nat}else{0nat};
    let p=Seq::<bool>::empty();let g=fair_horizon::score(p,d,f);
    original::fair_support(n);
    assert forall|i:int|0<=i<dist.len() implies v((#[trigger] dist[i]).0)==g(dist[i].0) by {
        let raw=dist[i].0;sampled(initial,obs,z,raw,d);
        assert(raw.skip(0) =~= raw);assert(raw.take(0) =~= p);
    }
    supported(dist,v,g);trees(n);sums(dist,g);fair_horizon::marginal(p,d,f);
}

/// Preserve each setup weight, initial state and observer. The arbitrary ballot
/// may inspect the whole Trial or evaluate the game's real stopped-world test.
pub proof fn weighted_trials<Z,S,P,U,A>(initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,setup:measure::Law<Z>,
    test:spec_fn(game::Trial<S,nat,P,U,A>)->bool,d:nat)
    ensures measure::expectation(sampling::trials(sampler(initial),obs,horizon(d),setup),
        |t:game::Trial<S,nat,P,U,A>|if test(t){1nat}else{0nat})
        ==measure::expectation(setup,|z:Z|tape::tally(65536,d,trial_ballot(initial,obs,z,test))),
{
    let n=16*d;let h=horizon(d);let draw=sampler(initial);
    let law=sampling::tickets(setup,n);
    let project=|v:(Z,Seq<bool>)|sampling::sample(draw,obs,h,v.0,v.1);
    let accept=|t:game::Trial<S,nat,P,U,A>|if test(t){1nat}else{0nat};
    let ballot=|v:(Z,Seq<bool>)|accept(project(v));
    let inner=|z:Z|local::expectation(original::fair(n),|raw:Seq<bool>|ballot((z,raw)));
    let outer=|z:Z|tape::tally(65536,d,trial_ballot(initial,obs,z,test));
    game::weighted_push(law,project,accept);
    sampling::ticket_sum(setup,n,ballot);
    assert forall|z:Z| #[trigger] inner(z)==outer(z) by {
        fixed_setup(initial,obs,z,test,d);
        assert((|raw:Seq<bool>|ballot((z,raw))) =~= (|raw:Seq<bool>|if test(sampling::sample(draw,obs,h,z,raw)){1nat}else{0nat}));
    }
    local::agree(setup,inner,outer);
    sums(sampling::trials(draw,obs,h,setup),accept);sums(setup,outer);
}
}
