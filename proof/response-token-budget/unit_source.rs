//! Certify observed source transitions independently of the artificial sizing word.
//! The caller supplies the operational agreement over every word at each registered key.

use crate::{original_game::{self as game,finite_oracle as law,recorded_trial as typed},recorded_world as records};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub type Table<S,P,U,A> = records::Table<S,(),P,U,A>;
pub type Raw<S,P,U,A> = records::Step<S,u16,P,U,A>;

pub open spec fn erase<S,P,U,A>(e:Raw<S,P,U,A>)->records::Step<S,(),P,U,A>{
    records::Step{key:(e.key.0,e.key.1,e.key.2,()),result:e.result,signal:e.signal}
}

/// The legacy labelled record retains the unit invocation's complete transition.
pub proof fn concrete<S,U,A>(e:crate::mixed_sizing::Transition<S,(),U,A>,word:u16)
    requires e.key.3==(),
    ensures erase(crate::mixed_sizing::source_label(e,word))==e,
        erase(crate::mixed_sizing::source_label(e,word))==crate::mixed_sizing::source_unit(crate::mixed_sizing::source_label(e,word)),
{
    crate::mixed_sizing::source_label_roundtrip(e,word);
    let raw=crate::mixed_sizing::source_label(e,word);
    assert(erase(raw)==crate::mixed_sizing::source_unit(raw));
}

pub open spec fn build<S,P,U,A>(xs:Seq<Raw<S,P,U,A>>)->Option<Table<S,P,U,A>>
    decreases xs.len(),
{
    if xs.len()==0 {Some(Map::empty())} else {
        match build(xs.drop_last()) {
            None=>None, Some(t)=>records::register(t,erase(xs.last())),
        }
    }
}

pub proof fn registered<S,P,U,A>(xs:Seq<Raw<S,P,U,A>>,i:int)
    requires 0<=i<xs.len(),build(xs).is_some(),
    ensures records::included(build(xs).unwrap(),erase(xs[i])),erase(xs[i]).row()==xs[i].row(),
    decreases xs.len(),
{
    let prior=xs.drop_last();let t=build(prior).unwrap();let last=erase(xs.last());
    records::insertion(t,last);
    if i<prior.len(){registered(prior,i);assert(prior[i]==xs[i]);}
    else {assert(xs[i]==xs.last());}
}

pub proof fn conflicts<S,P,U,A>(xs:Seq<Raw<S,P,U,A>>,i:int,e:Raw<S,P,U,A>)
    requires 0<=i<xs.len(),erase(xs[i]).key==erase(e).key,xs[i].result!=e.result,
    ensures build(xs.push(e)).is_none(),
{
    assert(xs.push(e).drop_last() =~= xs);
    if build(xs).is_some(){registered(xs,i);}
}

/// The state must retain every private input needed to justify this premise.
/// Finite agreement among collected records alone cannot establish it.
pub open spec fn covers<S,P,U,A>(source:app::World<S,u16,P,U,A>,t:Table<S,P,U,A>)->bool {
    forall|s:S,u:U,a:A,c:u16|t.dom().contains((s,u,a,())) ==>
        #[trigger] source(s,u,a,c)==t[(s,u,a,())]
}

pub open spec fn from_kernel<S,P,U,A>(kernel:app::World<S,(),P,U,A>)->app::World<S,u16,P,U,A>{
    |s:S,u:U,a:A,_:u16|kernel(s,u,a,())
}

pub proof fn fixed_kernel<S,P,U,A>(kernel:app::World<S,(),P,U,A>,xs:Seq<Raw<S,P,U,A>>)
    requires forall|i:int|0<=i<xs.len() ==> records::represents(kernel,erase(#[trigger] xs[i])),
    ensures build(xs).is_some(),typed::extends(kernel,build(xs).unwrap()),covers(from_kernel(kernel),build(xs).unwrap()),
    decreases xs.len(),
{
    if xs.len()>0 {
        let prior=xs.drop_last();let last=erase(xs.last());
        assert forall|i:int|0<=i<prior.len() implies records::represents(kernel,erase(#[trigger] prior[i])) by {
            assert(prior[i]==xs[i]);
        }
        fixed_kernel(kernel,prior);
        assert(xs.last()==xs[xs.len()-1]);
        let t=build(prior).unwrap();
        if t.dom().contains(last.key){assert(t[last.key]==last.result);}
        let next=t.insert(last.key,last.result);
        assert forall|k:records::Key<S,(),U,A>|next.dom().contains(k) implies kernel(k.0,k.1,k.2,k.3)==#[trigger] next[k] by {
            if k!=last.key {assert(t.dom().contains(k));assert(next[k]==t[k]);}
        }
    }
}

pub open spec fn observed<S,P,U,A>(source:app::World<S,u16,P,U,A>)->game::World<S,nat,P,U,A> {
    typed::draw_world(typed::lift(source),|i:nat|i as u16)
}

/// Under the explicit fixed kernel the complete original game worlds agree.
pub proof fn same_game<S,P,U,A>(kernel:app::World<S,(),P,U,A>,pop:law::Law<game::Trial<S,nat,P,U,A>>)
    ensures observed(from_kernel(kernel))==typed::draw_world(typed::lift(kernel),|_:nat|()),
        game::shared_bit::accepts(observed(from_kernel(kernel)),pop)==
            game::shared_bit::accepts(typed::draw_world(typed::lift(kernel),|_:nat|()),pop),
{
    assert(observed(from_kernel(kernel)) =~= typed::draw_world(typed::lift(kernel),|_:nat|()));
}

/// The sizing word influences neither lookup nor the length of the remaining horizon.
pub open spec fn walk<S,P,U,A>(t:Table<S,P,U,A>,env:game::Env<P,U>,host:game::Host<P,A>,
    s:S,h:game::History<P>,d:nat)->Option<game::History<P>>
    decreases d,
{
    if d==0 {Some(h)} else {match env(h){
        None=>Some(h),
        Some(cmd)=>{
            let k=(s,cmd.0,host(game::host_history(h),cmd.1),());
            if t.dom().contains(k) {
                let (next,public,private)=t[k];
                walk(t,env,host,next,h.push(game::Round{signal:cmd.1,public,private:typed::replies(private)}),(d-1) as nat)
            } else {None}
        }
    }}
}

pub proof fn history<S,P,U,A>(source:app::World<S,u16,P,U,A>,t:Table<S,P,U,A>,env:game::Env<P,U>,
    host:game::Host<P,A>,s:S,h:game::History<P>,words:Seq<nat>)
    requires covers(source,t),
    ensures walk(t,env,host,s,h,words.len()) matches Some(past) ==> game::run(observed(source),env,host,s,h,words)==past,
    decreases words.len(),
{
    if words.len()>0 {
        if let Some(cmd)=env(h) {
            let a=host(game::host_history(h),cmd.1);let k=(s,cmd.0,a,());
            if t.dom().contains(k){
                let (next,public,private)=t[k];
                let row=game::Round{signal:cmd.1,public,private:typed::replies(private)};
                assert(source(s,cmd.0,a,words[0] as u16)==t[k]);
                assert(game::advance(observed(source),host,s,h,cmd,words[0])==(next,row));
                history(source,t,env,host,next,h.push(row),words.skip(1));
            }
        }
    }
}

pub open spec fn vote<S,P,U,A>(t:Table<S,P,U,A>,v:game::Trial<S,nat,P,U,A>)->Option<nat> {
    match walk(t,v.env,v.host,v.state,Seq::empty(),v.tape.len()){
        Some(h)=>Some(if (v.test)(h){1nat}else{0nat}),None=>None
    }
}

pub proof fn weighted<S,P,U,A>(source:app::World<S,u16,P,U,A>,t:Table<S,P,U,A>,pop:law::Law<game::Trial<S,nat,P,U,A>>)
    requires covers(source,t),
    ensures ({
        let yes=law::expectation(pop,|v|vote(t,v).unwrap_or(0));
        let unknown=law::expectation(pop,|v|if vote(t,v).is_none(){1nat}else{0nat});
        yes<=game::shared_bit::accepts(observed(source),pop)<=yes+unknown
    }),
    decreases pop.len(),
{
    if pop.len()>0 {
        let (v,m)=pop.last();
        weighted(source,t,pop.drop_last());history(source,t,v.env,v.host,v.state,Seq::empty(),v.tape);
        let bit=game::bit(observed(source),v);
        if vote(t,v).is_none() {
            assert(bit<=1);
            assert(m*bit<=m) by(nonlinear_arith) requires bit<=1;
        }
    }
}

}
