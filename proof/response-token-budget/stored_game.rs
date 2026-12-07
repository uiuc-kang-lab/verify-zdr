//! Compare both original trial samplers at a common finite round horizon.
use super::{compact_game as online,horizon,sampler,supported,sums,trees};
use crate::{fair_word::{value,fair_horizon as words},original_game::{self as game,
    causal_coin_tree as bits,finite_oracle as measure,preloaded_trial as stored,trial_sampling as sampling},
    tape_law::{self as tape,compact_cursor as cursor}};
use stored::{Setup,State};
use vstd::prelude::*;

verus! {

/// The same application kernel receives only the selected word on a submission.
pub open spec fn from_storage<S,J,P,U,A>(w:game::World<Setup<S,J>,Option<u16>,P,U,A>,
    draw:online::Use<Setup<S,J>,U,A>)->game::World<State<S,J>,nat,P,U,A> {
    |x:State<S,J>,u:U,a:A,_:nat|{
        let z=(x.0,x.1);let reads=draw(z,u,a);
        let word=if reads {Some(value(x.2.skip(x.3 as int).take(16)) as u16)} else {None};
        let (next,p,r)=w(z,u,a,word);
        ((next.0,next.1,x.2,if reads{x.3+16}else{x.3}),p,r)
    }
}

proof fn history<S,J,P,U,A>(w:game::World<Setup<S,J>,Option<u16>,P,U,A>,
    draw:online::Use<Setup<S,J>,U,A>,env:game::Env<P,U>,host:game::Host<P,A>,
    x:State<S,J>,h:game::History<P>,rounds:Seq<nat>,blocks:nat)
    requires x.2.len()==x.3+16*blocks,rounds.len()<=blocks,
    ensures game::run(from_storage(w,draw),env,host,x,h,rounds)==cursor::compact(
        online::selector(w,draw,env,host),(x.0,x.1),h,rounds.len(),
        words::words(x.2.skip(x.3 as int),blocks)).1,
    decreases rounds.len(),
{
    reveal(game::run);reveal(cursor::compact);
    if rounds.len()>0 {
        if let Some(cmd)=env(h) {
            let a=host(game::host_history(h),cmd.1);let z=(x.0,x.1);let reads=draw(z,cmd.0,a);
            let rest=x.2.skip(x.3 as int);let code=value(rest.take(16));
            let (next,row)=game::advance(w,host,z,h,cmd,if reads{Some(code as u16)}else{None});
            let pos=if reads{x.3+16}else{x.3};
            if reads {
                let decoded=words::words(rest,blocks);
                assert(decoded[0]==code);
                assert(decoded.skip(1) =~= words::words(rest.skip(16),(blocks-1) as nat));
                assert(rest.skip(16) =~= x.2.skip(pos as int));
            }
            history(w,draw,env,host,(next.0,next.1,x.2,pos),h.push(row),rounds.skip(1),
                if reads{(blocks-1) as nat}else{blocks});
        }
    }
}

/// With one complete word available per possible round, the two independently
/// initialized trial laws have equal acceptance for the full observer.
pub proof fn same_acceptance<S,J,P,U,A>(w:game::World<Setup<S,J>,Option<u16>,P,U,A>,
    draw:online::Use<Setup<S,J>,U,A>,obs:sampling::Observer<Setup<S,J>,P,U,A>,
    setup:measure::Law<Setup<S,J>>,d:nat)
    ensures game::shared_bit::accepts(from_storage(w,draw),stored::trials(setup,obs,16*d,d))
        ==game::shared_bit::accepts(online::per_round(w,draw),
            sampling::trials(sampler(|z:Setup<S,J>|z),obs,horizon(d),setup)),
{
    let initial=|z:Setup<S,J>|z;
    let test=|t:game::Trial<State<S,J>,nat,P,U,A>|game::bit(from_storage(w,draw),t);
    stored::population(setup,obs,16*d,d,test);
    let dist=bits::fair(16*d);
    let inside=|z:Setup<S,J>|measure::expectation(dist,|raw:Seq<bool>|test(stored::trial(obs,z,raw,d)));
    let target=|z:Setup<S,J>|tape::tally(65536,d,online::compact_vote(w,draw,initial,obs,z,d));
    assert forall|z:Setup<S,J>| #[trigger] inside(z)==target(z) by {
        let v=|raw:Seq<bool>|test(stored::trial(obs,z,raw,d));
        let f=online::compact_vote(w,draw,initial,obs,z,d);
        let empty=Seq::<bool>::empty();let g=words::score(empty,d,f);
        bits::fair_support(16*d);
        assert forall|i:int|0<=i<dist.len() implies v((#[trigger] dist[i]).0)==g(dist[i].0) by {
            let raw=dist[i].0;let t=stored::trial(obs,z,raw,d);
            history(w,draw,t.env,t.host,t.state,Seq::empty(),t.tape,d);
            assert(raw.skip(0) =~= raw);assert(raw.take(0) =~= empty);
        }
        supported(dist,v,g);trees(16*d);sums(dist,g);words::marginal(empty,d,f);
    }
    measure::agree(setup,inside,target);sums(setup,target);
    online::compact_accepts(w,draw,initial,obs,setup,d);
}
}
