//! Transfer certified cursor-backed execution votes to the online sampler.
use super::{compact_game as online,horizon,sampler,stored_game};
use crate::{fair_word::value,original_game::{self as game,causal_coin_tree::{fair,Tape},
    finite_oracle::{expectation,Law},preloaded_trial as stored,recorded_trial as typed,trial_sampling as sampling},
    recorded_world as records};
use stored::{Setup,State};
use joint_environment as app;
use vstd::prelude::*;

verus! {

/// Concrete application-world convention used by a cursor-inclusive record bank.
pub open spec fn backed<S,J,P,U,A>(w:app::World<Setup<S,J>,Option<u16>,P,U,A>,
    draw:online::Use<Setup<S,J>,U,A>)->app::World<State<S,J>,(),P,U,A> {
    |x:State<S,J>,u:U,a:A,_:()|{
        let z=(x.0,x.1);let reads=draw(z,u,a);
        let (next,p,r)=w(z,u,a,if reads{Some(value(x.2.skip(x.3 as int).take(16)) as u16)}else{None});
        ((next.0,next.1,x.2,if reads{x.3+16}else{x.3}),p,r)
    }
}

/// A single table may leave arbitrarily many trial votes unresolved. Charge
/// their full original weight, including every positive-weight setup.
pub proof fn online_bounds<S,J,P,U,A>(w:app::World<Setup<S,J>,Option<u16>,P,U,A>,
    draw:online::Use<Setup<S,J>,U,A>,obs:sampling::Observer<Setup<S,J>,P,U,A>,setup:Law<Setup<S,J>>,
    d:nat,t:records::Table<State<S,J>,(),P,U,A>,e:typed::Evidence<State<S,J>,(),P,U,A>)
    requires typed::extends(backed(w,draw),t),
    ensures ({
        let read=|_:nat|();
        let yes=|v:game::Trial<State<S,J>,nat,P,U,A>|typed::vote(t,v,read,e).unwrap_or(0);
        let unknown=|v:game::Trial<State<S,J>,nat,P,U,A>|if typed::vote(t,v,read,e).is_none(){1nat}else{0nat};
        let lower=expectation(setup,|z:Setup<S,J>|expectation(fair(16*d),|b:Tape|yes(stored::trial(obs,z,b,d))));
        let missing=expectation(setup,|z:Setup<S,J>|expectation(fair(16*d),|b:Tape|unknown(stored::trial(obs,z,b,d))));
        let accepted=game::shared_bit::accepts(online::per_round(typed::lift(w),draw),
            sampling::trials(sampler(|z:Setup<S,J>|z),obs,horizon(d),setup));
        lower<=accepted<=lower+missing
    }),
{
    let read=|_:nat|();
    assert(typed::draw_world(typed::lift(backed(w,draw)),read) =~= stored_game::from_storage(typed::lift(w),draw));
    stored::registered(backed(w,draw),t,setup,obs,16*d,d,e);
    stored_game::same_acceptance(typed::lift(w),draw,obs,setup,d);
}
}
