//! Route certified receipt probes using only public channel answers and independent application inputs.
use vstd::prelude::*;
use crate::{binding_game as game,binding_monitor::{self as mon,Observed,Query,Reason},composition::Transport,
    finite_oracle as dist,nitro_client::{Authority,Initiator},online_entropy::{self as entropy,Inputs},
    online_extract::{self as extract,Directory},online_oracle::{self as oracle,Algorithms,Answer,Bytes,Keys,Limits,Op,State},
    receipt_attempts::Attempt};
verus! {
pub open spec fn directory(h:Seq<Answer>)->Directory decreases h.len() {
    if h.len()==0 {Directory {checks:Seq::empty(),comparisons:0}} else {
        let t=directory(h.drop_last());match h.last() {
            Answer::Opened(i,k)=>if i==t.checks.len() {Directory {checks:t.checks.push((k,0)),comparisons:t.comparisons}}else{t},
            Answer::Checked(i,_)=>if i<t.checks.len() {Directory {
                checks:t.checks.update(i as int,(t.checks[i as int].0,t.checks[i as int].1+1)),comparisons:t.comparisons}}else{t},
            Answer::Compared(_)=>Directory {checks:t.checks,comparisons:t.comparisons+1},_=>t,
        }
    }
}
pub open spec fn visible(f:Algorithms,s:State)->bool {directory(s.view)==extract::handles(f,s)}
pub proof fn initial_visible(f:Algorithms)
    ensures visible(f,oracle::initial()),
{assert(directory(oracle::initial().view).checks =~= extract::handles(f,oracle::initial()).checks);}
pub proof fn public_step(f:Algorithms,k:Keys,b:Limits,s:State,op:Op,l:Bytes,r:Bytes)
    requires visible(f,s),
    ensures visible(f,dist::advance(oracle::action(f,k,b,s,op),l,r)),
{
    let t=dist::advance(oracle::action(f,k,b,s,op),l,r);
    if t.view.len()>s.view.len() {assert(t.view.drop_last() =~= s.view);}
    match op {
        Op::Open=>if s.slots.len()<b.leaves {assert(t.view.last()==Answer::Opened(s.slots.len(),(f.pk)(l)));},
        Op::Sign(i,raw,payload,epoch)=>if i<s.slots.len() && s.slots[i as int].issues<b.issues {assert(t.view.last() is Signed);},
        Op::Check(i,msg,sig)=>if i<s.slots.len() && s.slots[i as int].checks<b.verifies {
            assert(t.view.last() is Checked);assert(t.view.last()->Checked_0==i);
        },
        Op::Compare(x,y)=>if s.pairs<b.comparisons {assert(t.view.last() is Compared);},Op::Stop=>{},
    }
    assert(directory(t.view).checks =~= extract::handles(f,t).checks) by {
        assert forall|i:int| 0<=i<t.slots.len() implies directory(t.view).checks[i]==extract::handles(f,t).checks[i] by {
            if i<s.slots.len() {assert(directory(s.view).checks[i]==((f.pk)(s.slots[i].secret),s.slots[i].checks));}
        }
    }
}
pub enum Next<T:Transport> {Oracle(Op),Receipt(Observed<T>),Stop}
pub type Program<T> = spec_fn(Keys,Seq<Answer>)->Next<T>;
pub open spec fn selected<T:Transport,A:Authority,N:Initiator>(x:Observed<T>)->Option<Query> {
    match x.attempt {
        Attempt::Stopped=>None,
        Attempt::Established {report:_,context:c}=>{
            let e=x.attempt.events(|buf| N::digest(buf));
            if e.receipt && !e.owner && x.audit is Some {
                match mon::select::<A,N>(c,x.audit.unwrap()) {Reason::Game(q)=>Some(q),_=>None}
            }else{None}
        }
    }
}
pub open spec fn public_driver<T:Transport,A:Authority,N:Initiator>(b:Limits,p:Program<T>)->oracle::Adversary {
    |k:Keys,h:Seq<Answer>| match p(k,h) {
        Next::Stop=>Op::Stop,Next::Oracle(op)=>op,Next::Receipt(x)=>match selected::<T,A,N>(x) {
            None=>Op::Stop,Some(q)=>match extract::dispatch(b,directory(h),q) {Some(op)=>op,None=>Op::Stop}
        }
    }
}
pub proof fn source_submission<T:Transport,A:Authority,N:Initiator>(f:Algorithms,k:Keys,b:Limits,s:State,
    p:Program<T>,x:Observed<T>,q:Query,l:Bytes,r:Bytes)
    requires visible(f,s),oracle::legal(f,b,s),p(k,s.view)==Next::Receipt(x),
        mon::attested::<A,N,T>(x),selected::<T,A,N>(x)==Some(q),
        x.audit.unwrap().archive==oracle::archive(s),extract::request(f,b,s,q) is Some,
        extract::primitive_match::<A,N>(f,k,q),
    ensures ({let next=dist::advance(oracle::driver(f,k,b,public_driver::<T,A,N>(b,p))(s),l,r);
        &&& next.calls==s.calls.push(game::Call::Submit(q))
        &&& game::submitted::<A,N>(oracle::archive(s),next.calls,q,oracle::curve(f,k),oracle::hash(f,k))
        &&& game::lost(next.calls,oracle::curve(f,k),oracle::hash(f,k))
        &&& oracle::legal(f,b,next) && visible(f,next)
    }),
{
    let d=public_driver::<T,A,N>(b,p);let op=extract::request(f,b,s,q).unwrap();
    extract::submitted::<A,N>(f,k,b,s,q);
    if let Attempt::Established {report:_,context:c}=x.attempt {mon::classify::<A,N>(c,x.audit.unwrap());}
    assert(mon::wins::<A,N>(oracle::archive(s),q));
    assert(d(k,s.view)==op);public_step(f,k,b,s,op,l,r);
    match q {Query::Verify(_)=>{},Query::Compare(_,_)=>{}}
    assert(dist::advance(oracle::action(f,k,b,s,op),l,r)==extract::send(f,k,b,s,q));
}
pub proof fn instantiated<T:Transport,A:Authority,N:Initiator>(z:Inputs,f:Algorithms,b:Limits,
    application:spec_fn(Bytes)->Program<T>,rounds:nat,observe:spec_fn(Keys,Bytes,Seq<Answer>,bool)->bool)
    ensures ({
        let p=|aux:Bytes| public_driver::<T,A,N>(b,application(aux));
        entropy::experiment(true,z,f,b,p,rounds,observe)==entropy::experiment(false,z,f,b,p,rounds,observe)
    }),
{entropy::joint_marginal(z,f,b,|aux:Bytes| public_driver::<T,A,N>(b,application(aux)),rounds,observe);}
}
