//! A per-round original game world spends its fair word only on selected submissions.
use super::{horizon,index,sampler,sums,trial_ballot,weighted_trials,whole_trial};
use crate::{tape_law::{self as tape,compact_cursor as c},original_game::{self as game,trial_sampling as sampling}};
use confined_boundary::finite_oracle::{expectation,Law};
use vstd::prelude::*;

verus! {

pub type Use<S,U,A> = spec_fn(S,U,A)->bool;

pub open spec fn per_round<S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>)
    ->game::World<S,nat,P,U,A>
{
    |s:S,u:U,a:A,i:nat|world(s,u,a,if use_word(s,u,a){Some(i as u16)}else{None})
}

pub open spec fn selector<S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>,
    env:game::Env<P,U>,host:game::Host<P,A>)->c::Step<S,game::Round<P>>
{
    |s:S,h:game::History<P>|match env(h) {
        None=>c::Next::Stop,
        Some(cmd)=>{
            let action=host(game::host_history(h),cmd.1);
            if use_word(s,cmd.0,action) {
                c::Next::Draw(|i:nat|game::advance(world,host,s,h,cmd,Some(i as u16)))
            } else {
                let (next,row)=game::advance(world,host,s,h,cmd,None);
                c::Next::Wire(next,row)
            }
        },
    }
}

/// At least one word per remaining round is sufficient to rule out exhaustion.
pub proof fn game_history<S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>,
    env:game::Env<P,U>,host:game::Host<P,A>,s:S,h:game::History<P>,b:nat,t:tape::Tape)
    requires t.len()<=b,
    ensures ({
        let o=c::eager(selector(world,use_word,env,host),s,h,b,t);
        &&& o.2!=c::End::Exhausted
        &&& o.1==game::run(per_round(world,use_word),env,host,s,h,t)
    }),
    decreases t.len(),
{
    reveal(c::eager);reveal(game::run);
    if t.len()>0 {
        if let Some(cmd)=env(h) {
            let action=host(game::host_history(h),cmd.1);let draw=use_word(s,cmd.0,action);
            let (next,row)=game::advance(world,host,s,h,cmd,if draw{Some(t[0] as u16)}else{None});
            game_history(world,use_word,env,host,next,h.push(row),if draw{(b-1) as nat}else{b},t.skip(1));
        }
    }
}

pub open spec fn compact_vote<Z,S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,z:Z,d:nat)->tape::Ballot
{
    let o=obs(z);let next=selector(world,use_word,o.env,o.host);
    |t:tape::Tape|(o.test)(c::compact(next,initial(z),Seq::empty(),d,t).1)
}

/// The original observer evaluates the entire history with its own private
/// deliveries. Here both the upfront word count and round horizon equal d.
pub proof fn compact_accepts<Z,S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat)
    ensures game::shared_bit::accepts(per_round(world,use_word),sampling::trials(sampler(initial),obs,horizon(d),setup))
        ==expectation(setup,|z:Z|tape::tally(65536,d,compact_vote(world,use_word,initial,obs,z,d))),
{
    let w=per_round(world,use_word);let trials=sampling::trials(sampler(initial),obs,horizon(d),setup);
    let test=|x:game::Trial<S,nat,P,U,A>|(x.test)(game::run(w,x.env,x.host,x.state,Seq::empty(),x.tape));
    let bit=|x:game::Trial<S,nat,P,U,A>|if test(x){1nat}else{0nat};
    assert(bit =~= (|x:game::Trial<S,nat,P,U,A>|game::bit(w,x)));sums(trials,bit);
    weighted_trials(initial,obs,setup,test,d);
    let g=|z:Z|tape::tally(65536,d,trial_ballot(initial,obs,z,test));
    let f=|z:Z|tape::tally(65536,d,compact_vote(world,use_word,initial,obs,z,d));
    assert forall|z:Z| #[trigger] g(z)==f(z) by {
        let o=obs(z);let s=initial(z);let h=Seq::<game::Round<P>>::empty();
        let judge=|x:c::Outcome<S,game::Round<P>>|(o.test)(x.1);let next=selector(world,use_word,o.env,o.host);
        let a=trial_ballot(initial,obs,z,test);let b=c::right(next,s,h,d,judge);
        assert forall|t:tape::Tape|t.len()==d implies #[trigger] a(t)==b(t) by {game_history(world,use_word,o.env,o.host,s,h,d,t);}
        c::agreed(65536,d,a,b);c::aligned(next,s,h,65536,d,d,judge);
        let left=c::left(next,s,h,d,d,judge);let raw=compact_vote(world,use_word,initial,obs,z,d);
        assert forall|t:tape::Tape|t.len()==d implies #[trigger] left(t)==raw(t) by {assert(c::front(t,d) =~= t);}
        c::agreed(65536,d,left,raw);
    }
    confined_boundary::finite_oracle::agree(setup,g,f);
}

/// A shorter real cursor is allowed to stop before the unbounded word-sampled
/// game. Charge precisely the tapes which actually attempt one draw too many.
pub proof fn shortage<Z,S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,z:Z,d:nat,b:nat)
    requires b<=d,
    ensures ({
        let o=obs(z);let next=selector(world,use_word,o.env,o.host);
        let w=per_round(world,use_word);
        let test=|x:game::Trial<S,nat,P,U,A>|(x.test)(game::run(w,x.env,x.host,x.state,Seq::empty(),x.tape));
        let a=tape::tally(65536,d,trial_ballot(initial,obs,z,test));
        let scaled=crate::adaptive_law::volume(65536,(d-b) as nat)*tape::tally(65536,b,compact_vote(world,use_word,initial,obs,z,d));
        let unknown=tape::tally(65536,d,|t:tape::Tape|c::eager(next,initial(z),Seq::empty(),b,t).2==c::End::Exhausted);
        &&& a<=scaled+unknown && scaled<=a+unknown
    }),
{
    let o=obs(z);let next=selector(world,use_word,o.env,o.host);let h=Seq::<game::Round<P>>::empty();let s=initial(z);
    let w=per_round(world,use_word);
    let test=|x:game::Trial<S,nat,P,U,A>|(x.test)(game::run(w,x.env,x.host,x.state,Seq::empty(),x.tape));
    let f=trial_ballot(initial,obs,z,test);
    let judge=|x:c::Outcome<S,game::Round<P>>|(o.test)(x.1);
    let g=c::right(next,s,h,b,judge);let e=|t:tape::Tape|c::eager(next,s,h,b,t).2==c::End::Exhausted;
    let p=Seq::<bool>::empty();
    let a=crate::fair_word::fair_horizon::score(p,d,f);let q=crate::fair_word::fair_horizon::score(p,d,g);
    let ex=crate::fair_word::fair_horizon::score(p,d,e);let dist=crate::causal_coin_tree::fair(16*d);
    assert forall|i:int|0<=i<dist.len() && (#[trigger] dist[i]).1>0 implies
        a(dist[i].0)<=q(dist[i].0)+ex(dist[i].0) && q(dist[i].0)<=a(dist[i].0)+ex(dist[i].0) by {
        let raw=dist[i].0;
        if raw.len()==16*d {
            if d>0 {index(raw,d,0);}
            let t=crate::fair_word::fair_horizon::words(raw,d);
            assert(raw.skip(0) =~= raw);assert(raw.take(0) =~= p);
            c::until_exhausted(next,s,h,b,d,t);game_history(world,use_word,o.env,o.host,s,h,d,t);
            if !e(t) {assert(f(t)==g(t));}
        }
    }
    whole_trial::integrate(dist,a,q,ex);
    crate::fair_word::fair_horizon::marginal(p,d,f);
    crate::fair_word::fair_horizon::marginal(p,d,g);
    crate::fair_word::fair_horizon::marginal(p,d,e);
    let cf=compact_vote(world,use_word,initial,obs,z,d);
    let scaled=crate::adaptive_law::volume(65536,(d-b) as nat)*tape::tally(65536,b,cf);
    c::padding(65536,b,(d-b) as nat,cf);
    c::aligned(next,s,h,65536,d,b,judge);
    assert(c::left(next,s,h,d,b,judge) =~= (|t:tape::Tape|cf(c::front(t,b))));
    assert(tape::tally(65536,d,g)==scaled);
    assert(tape::tally(65536,d,f)<=tape::tally(65536,d,g)+tape::tally(65536,d,e));
    assert(tape::tally(65536,d,g)<=tape::tally(65536,d,f)+tape::tally(65536,d,e));
}

/// Carry the exhaustion cost with each setup's actual weight. Every vote from
/// a shorter initialized bank is scaled to the original d-round denominator.
pub proof fn short_accepts<Z,S,P,U,A>(world:game::World<S,Option<u16>,P,U,A>,use_word:Use<S,U,A>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat,b:nat)
    requires b<=d,
    ensures ({
        let pop=sampling::trials(sampler(initial),obs,horizon(d),setup);
        let a=game::shared_bit::accepts(per_round(world,use_word),pop);
        let q=expectation(setup,|z:Z|crate::adaptive_law::volume(65536,(d-b) as nat)*
            tape::tally(65536,b,compact_vote(world,use_word,initial,obs,z,d)));
        let exhausted=expectation(setup,|z:Z|{
            let next=selector(world,use_word,obs(z).env,obs(z).host);
            tape::tally(65536,d,|t:tape::Tape|c::eager(next,initial(z),Seq::empty(),b,t).2==c::End::Exhausted)
        });
        &&& a<=q+exhausted && q<=a+exhausted
    }),
{
    let w=per_round(world,use_word);let pop=sampling::trials(sampler(initial),obs,horizon(d),setup);
    let test=|x:game::Trial<S,nat,P,U,A>|(x.test)(game::run(w,x.env,x.host,x.state,Seq::empty(),x.tape));
    let bit=|x:game::Trial<S,nat,P,U,A>|if test(x){1nat}else{0nat};
    assert(bit =~= (|x:game::Trial<S,nat,P,U,A>|game::bit(w,x)));
    sums(pop,bit);weighted_trials(initial,obs,setup,test,d);
    let a=|z:Z|tape::tally(65536,d,trial_ballot(initial,obs,z,test));
    let q=|z:Z|crate::adaptive_law::volume(65536,(d-b) as nat)*tape::tally(65536,b,compact_vote(world,use_word,initial,obs,z,d));
    let e=|z:Z|{
        let o=obs(z);let next=selector(world,use_word,o.env,o.host);
        tape::tally(65536,d,|t:tape::Tape|c::eager(next,initial(z),Seq::empty(),b,t).2==c::End::Exhausted)
    };
    assert forall|i:int|0<=i<setup.len() && (#[trigger] setup[i]).1>0 implies
        a(setup[i].0)<=q(setup[i].0)+e(setup[i].0) && q(setup[i].0)<=a(setup[i].0)+e(setup[i].0) by {
        shortage(world,use_word,initial,obs,setup[i].0,d,b);
    }
    whole_trial::integrate(setup,a,q,e);
    assert(game::shared_bit::accepts(w,pop)==expectation(setup,a));
    assert(e =~= (|z:Z|{
        let next=selector(world,use_word,obs(z).env,obs(z).host);
        tape::tally(65536,d,|t:tape::Tape|c::eager(next,initial(z),Seq::empty(),b,t).2==c::End::Exhausted)
    }));
}
}
