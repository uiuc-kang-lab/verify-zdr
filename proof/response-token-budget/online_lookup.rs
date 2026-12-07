//! Follow the original observer through a normalized transition table.
use super::{compact_game as online,horizon,sampler};
use crate::{original_game::{self as game,finite_oracle::{expectation,Law},
    recorded_trial as typed,trial_sampling as sampling},recorded_world as records};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub type Table<S,P,U,A> = records::Table<S,Option<u16>,P,U,A>;

/// One tape entry accounts for each original game round. On a wire action
/// its value is irrelevant to the lookup. The host sees only its public history.
pub open spec fn walk<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,env:game::Env<P,U>,
    host:game::Host<P,A>,s:S,h:game::History<P>,tape:Seq<nat>)->Option<game::History<P>>
    decreases tape.len(),
{
    if tape.len()==0 {Some(h)} else {
        match env(h) {
            None=>Some(h),
            Some(cmd)=>{
                let action=host(game::host_history(h),cmd.1);
                let coin=if draw(s,cmd.0,action){Some(tape[0] as u16)}else{None};
                let k=(s,cmd.0,action,coin);
                if table.dom().contains(k) {
                    let (next,public,private)=table[k];
                    let row=game::Round{signal:cmd.1,public,private:typed::replies(private)};
                    walk(table,draw,env,host,next,h.push(row),tape.skip(1))
                } else {None}
            },
        }
    }
}

/// Varying only the unused word in a wire round preserves the entire vote path.
pub proof fn wire_word<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,env:game::Env<P,U>,
    host:game::Host<P,A>,s:S,h:game::History<P>,left:Seq<nat>,right:Seq<nat>)
    requires left.len()>0,right.len()>0,left.skip(1)==right.skip(1),env(h).is_some(),
        !draw(s,env(h).unwrap().0,host(game::host_history(h),env(h).unwrap().1)),
    ensures walk(table,draw,env,host,s,h,left)==walk(table,draw,env,host,s,h,right),
{
    reveal_with_fuel(walk,1);
}

pub open spec fn vote<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,
    v:game::Trial<S,nat,P,U,A>)->Option<nat>
{
    match walk(table,draw,v.env,v.host,v.state,Seq::empty(),v.tape){
        Some(h)=>Some(if (v.test)(h){1nat}else{0nat}),
        None=>None,
    }
}

/// A completed lookup reproduces the entire history for every continuation.
pub proof fn history<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,off:app::World<S,Option<u16>,P,U,A>,
    env:game::Env<P,U>,host:game::Host<P,A>,s:S,h:game::History<P>,tape:Seq<nat>)
    ensures walk(table,draw,env,host,s,h,tape) matches Some(past) ==>
        game::run(online::per_round(typed::lift(records::world(table,off)),draw),env,host,s,h,tape)==past,
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=env(h) {
            let action=host(game::host_history(h),cmd.1);
            let coin=if draw(s,cmd.0,action){Some(tape[0] as u16)}else{None};
            let k=(s,cmd.0,action,coin);
            if table.dom().contains(k){
                let (next,public,private)=table[k];
                let row=game::Round{signal:cmd.1,public,private:typed::replies(private)};
                let w=online::per_round(typed::lift(records::world(table,off)),draw);
                assert(game::advance(w,host,s,h,cmd,tape[0])==(next,row));
                history(table,draw,off,env,host,next,h.push(row),tape.skip(1));
            }
        }
    }
}

pub proof fn certified<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,off:app::World<S,Option<u16>,P,U,A>,
    v:game::Trial<S,nat,P,U,A>)
    ensures vote(table,draw,v) matches Some(n) ==>
        game::bit(online::per_round(typed::lift(records::world(table,off)),draw),v)==n,
{
    history(table,draw,off,v.env,v.host,v.state,Seq::empty(),v.tape);
}

pub open spec fn accepting<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,
    pop:Law<game::Trial<S,nat,P,U,A>>)->nat {
    expectation(pop,|v:game::Trial<S,nat,P,U,A>|vote(table,draw,v).unwrap_or(0))
}

pub open spec fn unresolved<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,
    pop:Law<game::Trial<S,nat,P,U,A>>)->nat {
    expectation(pop,|v:game::Trial<S,nat,P,U,A>|if vote(table,draw,v).is_none(){1nat}else{0nat})
}

pub proof fn weighted<S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,off:app::World<S,Option<u16>,P,U,A>,
    pop:Law<game::Trial<S,nat,P,U,A>>)
    ensures ({
        let w=online::per_round(typed::lift(records::world(table,off)),draw);
        accepting(table,draw,pop)<=game::shared_bit::accepts(w,pop)<=accepting(table,draw,pop)+unresolved(table,draw,pop)
    }),
    decreases pop.len(),
{
    if pop.len()>0 {
        let (v,m)=pop.last();
        weighted(table,draw,off,pop.drop_last());
        certified(table,draw,off,v);
        if vote(table,draw,v).is_none(){
            let bit=game::bit(online::per_round(typed::lift(records::world(table,off)),draw),v);
            assert(bit==0 || bit==1);
            assert(m*bit<=m) by(nonlinear_arith) requires bit<=1;
        }
    }
}

/// The same setup chooses the observer and the initial application state.
pub proof fn sampled<Z,S,P,U,A>(table:Table<S,P,U,A>,draw:online::Use<S,U,A>,off:app::World<S,Option<u16>,P,U,A>,
    initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,setup:Law<Z>,d:nat)
    ensures ({
        let pop=sampling::trials(sampler(initial),obs,horizon(d),setup);
        let w=online::per_round(typed::lift(records::world(table,off)),draw);
        accepting(table,draw,pop)<=game::shared_bit::accepts(w,pop)<=accepting(table,draw,pop)+unresolved(table,draw,pop)
    }),
{
    weighted(table,draw,off,sampling::trials(sampler(initial),obs,horizon(d),setup));
}

}
