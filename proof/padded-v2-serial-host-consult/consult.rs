//! Select a fresh public action exactly once and retain original held actions.
use crate::{common, emission, joint, machine, ordinary, public_history as history, raw_driver as raw, raw_history as journal};
use confined_boundary::{effects::Hash,noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub trait Action {
    spec fn choice(&self) -> journal::Choice;
}

pub trait FixedHost<'a,T:history::ApplicationRow,A:Action> {
    spec fn program(&self) -> spec_fn(raw::Public,joint::Bytes)->journal::Choice;
    spec fn calls(&self) -> nat;

    fn select(&mut self, rows:&[history::Row<'a,T>], signal:&[u8]) -> (action:A)
        ensures action.choice() == (old(self).program())(history::modeled(rows@),signal@),
            final(self).program() == old(self).program(), final(self).calls() == old(self).calls()+1;
}

pub enum Mode<'a,A> { Closed, Held(A), Fresh(&'a [u8]) }

pub open spec fn matches_cut<A:Action,P:Primitives,G>(
    mode:Mode<A>, p:common::Source<P,G>, s:common::State<G>,
) -> bool {
    let stop = s.app.problem.is_some() || s.app.tape.len()==0;
    match mode {
        Mode::Closed => stop || (s.app.held.is_none() && (p.observer.env)(raw::full(s.app.history)).0.is_none()),
        Mode::Held(a) => !stop && (s.app.held matches Some(q) && a.choice()==journal::Choice::Original(q.act)),
        Mode::Fresh(signal) => !stop && s.app.held.is_none() &&
            ((p.observer.env)(raw::full(s.app.history)).0 matches Some((_,sig)) && sig==signal@),
    }
}

pub fn select<'a,'s,T:history::ApplicationRow,A:Action,H:FixedHost<'a,T,A>,P:Primitives,G>(
    host:&mut H, rows:&[history::Row<'a,T>], mode:Mode<'s,A>,
    Ghost(p):Ghost<common::Source<P,G>>, Ghost(s):Ghost<common::State<G>>,
) -> (out:Option<A>)
    requires matches_cut(mode,p,s), history::modeled(rows@)==history::project(s.app.history),
        forall|h:raw::Public, sig:joint::Bytes| #[trigger] (old(host).program())(h,sig)==(p.observer.host)(h,sig).0,
    ensures out.is_some()==ordinary::choice(p,s.app).is_some(),
        out matches Some(a) ==> a.choice()==ordinary::choice(p,s.app).unwrap().2,
        final(host).program()==old(host).program(),
        final(host).calls()==old(host).calls()+if mode is Fresh {1nat} else {0nat},
        final(host).calls()==old(host).calls()+fresh(p,s),
{
    match mode {
        Mode::Closed => None,
        Mode::Held(action) => Some(action),
        Mode::Fresh(signal) => {
            let ghost input=(p.observer.env)(raw::full(s.app.history)).0.unwrap().0;
            proof { history::original_choice(p,s,history::modeled(rows@),input,signal@); }
            Some(host.select(rows,signal))
        },
    }
}

pub open spec fn available<G>(s:common::State<G>) -> nat {
    if s.app.problem.is_some() { 0 } else if s.app.held.is_some() {
        (s.app.tape.len()-1) as nat
    } else { s.app.tape.len() }
}

pub open spec fn fresh<P:Primitives,G>(p:common::Source<P,G>,s:common::State<G>) -> nat {
    if ordinary::choice(p,s.app).is_some() && s.app.held.is_none() { 1 } else { 0 }
}

proof fn raw_tick<T,K,B,C,G>(p:raw::Setup<T,K,B,C,G>,s:raw::State<T,B,K,C,G>,e:machine::Event)
    requires !raw::stop(p,s),
    ensures ({ let n=raw::accept(p,s,e); n.problem.is_some() || n.tape==s.tape.skip(1) }),
{
    match journal::turn(raw::lift(p.observer),s.history).0.unwrap().2 {
        journal::Choice::Original(_) => {},
        journal::Choice::Receive(_) => {},
        journal::Choice::Finish(_) => {},
    }
}

proof fn physical_tick<P:Primitives,D:Hash,G>(p:common::Source<P,G>,s:common::State<G>)
    requires ordinary::choice(p,s.app) matches Some((_,_,c)) && !(c is Original),
    ensures ({
        let next=ordinary::take::<D,_,_,_,_>(p,s.app,machine::Event::Local);
        next.problem.is_some() || (next.tape==s.app.tape.skip(1) && next.held.is_none())
    }),
{
    let w=ordinary::raw(p,s.app,s.app.src);
    let cfg=ordinary::unit::<D,_,_,_,_>(p,s.app,s.app.src,machine::Command::Local);
    raw_tick(cfg,w,machine::Event::Local);
}

pub proof fn one_step<S,P:Primitives,D:Hash,G>(
    a:common::Program<S,G>,seed:S,epochs:emission::Epochs,p:common::Source<P,G>,s:common::State<G>,
)
    ensures available(common::step::<_,D,_,_>(a,seed,epochs,p,s))+fresh(p,s)<=available(s),
{
    match ordinary::choice(p,s.app) {
        None=>{},
        Some((_,_,journal::Choice::Original(_)))=>{},
        Some(_)=>{ physical_tick::<_,D,_>(p,s); }
    }
}

pub open spec fn calls<S,P:Primitives,D:Hash,G>(
    a:common::Program<S,G>,seed:S,epochs:emission::Epochs,p:common::Source<P,G>,s:common::State<G>,fuel:nat,
) -> nat decreases fuel {
    if fuel==0 || ordinary::choice(p,s.app).is_none() { 0 } else {
        fresh(p,s)+calls::<_,_,D,_>(a,seed,epochs,p,common::step::<_,D,_,_>(a,seed,epochs,p,s),(fuel-1) as nat)
    }
}

pub proof fn original_run<S,P:Primitives,D:Hash,G>(
    a:common::Program<S,G>,seed:S,epochs:emission::Epochs,p:common::Source<P,G>,s:common::State<G>,fuel:nat,
)
    ensures ({
        let used=calls::<_,_,D,_>(a,seed,epochs,p,s,fuel);
        &&& used<=fuel
        &&& used+available(common::run::<_,D,_,_>(a,seed,epochs,p,s,fuel))<=available(s)
    }),
    decreases fuel,
{
    if fuel>0 && ordinary::choice(p,s.app).is_some() {
        one_step::<_,_,D,_>(a,seed,epochs,p,s);
        original_run::<_,_,D,_>(a,seed,epochs,p,common::step::<_,D,_,_>(a,seed,epochs,p,s),(fuel-1) as nat);
    }
}

} // verus!
