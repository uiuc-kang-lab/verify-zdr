//! Lift each word-independent source decision to its exact original fair-bit population.
use super::{horizon,sampler,sampled_stock as stock,unit_source as unit};
use crate::{interval_policy as ip,mixed_sizing::{Move,View},
    original_game::{self as game,causal_coin_tree as fair,finite_oracle as law,trial_sampling as sampling}};
use committed_application::Checkpoint;
use confined_boundary::client::Primitives;
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub open spec fn setup_vote<Z,S,P,U,A>(t:unit::Table<S,P,U,A>,initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,z:Z,d:nat)->Option<nat>{
    match unit::walk(t,obs(z).env,obs(z).host,initial(z),Seq::empty(),d){
        Some(h)=>Some(if (obs(z).test)(h){1nat}else{0nat}),None=>None
    }
}

proof fn scale<Z>(setup:law::Law<Z>,f:spec_fn(Z)->nat,n:nat)
    ensures law::expectation(setup,|z:Z|n*f(z))==n*law::expectation(setup,f),
    decreases setup.len(),
{
    if setup.len()>0 {
        let p=setup.drop_last();let (z,m)=setup.last();
        scale(p,f,n);
        assert(n*(law::expectation(p,f)+m*f(z))==n*law::expectation(p,f)+m*(n*f(z))) by(nonlinear_arith);
    } else {assert(n*0nat==0) by(nonlinear_arith);}
}

pub proof fn mass<Z,S,P,U,A>(t:unit::Table<S,P,U,A>,initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,
    setup:law::Law<Z>,d:nat,score:spec_fn(Option<nat>)->nat)
    ensures ({
        let pop=sampling::trials(sampler(initial),obs,horizon(d),setup);
        law::expectation(pop,|v|score(unit::vote(t,v)))==law::weight(fair::fair(16*d))*
            law::expectation(setup,|z:Z|score(setup_vote(t,initial,obs,z,d)))
    }),
{
    let n=16*d;let h=horizon(d);let p=sampler(initial);
    let f=|x:(Z,Seq<bool>)|sampling::sample(p,obs,h,x.0,x.1);
    let read=|v:game::Trial<S,nat,P,U,A>|score(unit::vote(t,v));
    let b=|x:(Z,Seq<bool>)|read(f(x));
    let g=|z:Z|score(setup_vote(t,initial,obs,z,d));
    let inner=|z:Z|law::expectation(fair::fair(n),|bits:Seq<bool>|b((z,bits)));
    let mult=law::weight(fair::fair(n));
    assert forall|z:Z| #[trigger] inner(z)==mult*g(z) by {
        law::constant(fair::fair(n),|bits:Seq<bool>|b((z,bits)),g(z));
    }
    game::weighted_push(sampling::tickets(setup,n),f,read);sampling::ticket_sum(setup,n,b);
    law::agree(setup,inner,|z:Z|mult*g(z));scale(setup,g,mult);
}

/// A single registered transition suffices for this setup when the issued action and public return match.
pub proof fn single<Z,S,U,A>(t:unit::Table<S,View,U,Move<A>>,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,View,U,Move<A>>,z:Z)
    requires ({
        let h=Seq::empty();
        let cmd=(obs(z).env)(h);
        &&& cmd.is_some()
        &&& ({
            let (u,signal)=cmd.unwrap();
            let k=(initial(z),u,(obs(z).host)(game::host_history(h),signal),());
            t.dom().contains(k) && stock::returned(t[k].1)==Some(stock::header())
        })
    }),
    ensures setup_vote(t,initial,stock::observer(obs),z,1)==Some(1nat),
{
    reveal_with_fuel(unit::walk,2);
}

pub proof fn source_gap<C:Primitives,K:Checkpoint,Z,R,S,U,A>(
    source:app::World<R,u16,View,U,Move<A>>,t:unit::Table<R,View,U,Move<A>>,
    comparison:game::World<S,Option<u16>,View,U,Move<A>>,real_initial:spec_fn(Z)->R,initial:spec_fn(Z)->S,
    obs:sampling::Observer<Z,View,U,Move<A>>,setup:law::Law<Z>,receipt:spec_fn(Z,u16)->Option<ip::Chosen<K>>)
    requires unit::covers(source,t),forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 ==>
        stock::faithful::<C,K,Z,S,U,A>(comparison,initial,obs,setup[i].0,receipt),
    ensures ({
        let o=stock::observer(obs);
        let rp=sampling::trials(sampler(real_initial),o,horizon(1),setup);
        let cp=sampling::trials(sampler(initial),o,horizon(1),setup);
        let yes=law::expectation(setup,|z:Z|setup_vote(t,real_initial,o,z,1).unwrap_or(0));
        game::shared_bit::accepts(unit::observed(source),rp) as int-game::shared_bit::accepts(stock::world(comparison),cp) as int
            >=65536*yes as int-2*law::weight(setup) as int
    }),
{
    let o=stock::observer(obs);let rp=sampling::trials(sampler(real_initial),o,horizon(1),setup);
    let read=|v:Option<nat>|v.unwrap_or(0);
    mass(t,real_initial,o,setup,1,read);
    assert((|v:game::Trial<R,nat,View,U,Move<A>>|read(unit::vote(t,v))) =~=
        (|v:game::Trial<R,nat,View,U,Move<A>>|unit::vote(t,v).unwrap_or(0)));
    assert((|z:Z|read(setup_vote(t,real_initial,o,z,1))) =~= (|z:Z|setup_vote(t,real_initial,o,z,1).unwrap_or(0)));
    unit::weighted(source,t,rp);stock::sampled::<C,K,Z,S,U,A>(comparison,initial,obs,setup,receipt);
    fair::fair_support(16);assert(law::power(2,16)==65536) by(compute_only);
}

}
