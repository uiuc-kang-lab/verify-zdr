use vstd::prelude::*;
use confined_boundary::{composition::Handler,noise_nk::Primitives,nitro_client::Initiator};
use crate::{dispatch::{self as d,Action,Board,Event,Public},joint::{self as j,Address,Reply}};
verus! {
pub struct Move<P:Primitives,N:Initiator,H:Handler>{
    pub signal:Seq<u8>,pub action:Action,pub evidence:Event<P,N,H>,
}
pub type Tape<P,N,H>=Seq<Move<P,N,H>>;
pub open spec fn row<P:Primitives,N:Initiator,H:Handler>(s:Board,m:Move<P,N,H>)->j::Round<Public>{
    let out=d::step(s,m.action,m.evidence);
    j::Round{signal:m.signal,public:out.1,private:out.2}
}
pub open spec fn events<P:Primitives,N:Initiator,H:Handler>(t:Tape<P,N,H>)->Seq<Event<P,N,H>>{
    t.map(|_:int,m:Move<P,N,H>|m.evidence)
}
pub open spec fn final_state<P:Primitives,N:Initiator,H:Handler>(s:Board,t:Tape<P,N,H>)->Board
    decreases t.len(),
{
    if t.len()==0{s}else{let m=t.last();d::step(final_state(s,t.drop_last()),m.action,m.evidence).0}
}
pub open spec fn emitted<P:Primitives,N:Initiator,H:Handler>(s:Board,t:Tape<P,N,H>)->j::History<Public>
    decreases t.len(),
{
    if t.len()==0 {Seq::empty()} else {
        let prior=t.drop_last(); emitted(s,prior).push(row(final_state(s,prior),t.last()))
    }
}
// Enforce the two distinct causal views. Both decisions are taken before that
// activation's output. A fine scheduler can require data erased by this test.
pub open spec fn choices<P:Primitives,N:Initiator,H:Handler>(env:j::Env<Public,()>,host:j::Host<Public,Action>,
    s:Board,h:j::History<Public>,t:Tape<P,N,H>)->bool decreases t.len(),{
    t.len()==0 || {
        let m=t[0];let n=d::step(s,m.action,m.evidence).0;
        &&& env(h)==Some(((),m.signal)) && host(j::host_history(h),m.signal)==m.action
        &&& choices(env,host,n,h.push(row(s,m)),t.skip(1))
    }
}
pub proof fn head<P:Primitives,N:Initiator,H:Handler>(s:Board,t:Tape<P,N,H>)
    requires t.len()>0,
    ensures ({let m=t[0];let n=d::step(s,m.action,m.evidence).0;
        emitted(s,t)==seq![row(s,m)]+emitted(n,t.skip(1)) && final_state(s,t)==final_state(n,t.skip(1))}),
    decreases t.len(),
{
    reveal_with_fuel(emitted,2);reveal_with_fuel(final_state,2);
    let n=d::step(s,t[0].action,t[0].evidence).0;let rest=t.skip(1);
    if t.len()==1 {assert(rest.len()==0);assert(t.drop_last().len()==0);assert(t[0]==t.last());}
    else {
        head(s,t.drop_last()); assert(t.drop_last().skip(1) =~= rest.drop_last());
        assert(t.drop_last()[0]==t[0]); assert(t.last()==rest.last());
        let p=emitted(n,rest.drop_last());let x=row(final_state(n,rest.drop_last()),rest.last());
        assert((seq![row(s,t[0])]+p).push(x) =~= seq![row(s,t[0])]+p.push(x));
    }
}
pub proof fn replay<P:Primitives,N:Initiator,H:Handler>(env:j::Env<Public,()>,host:j::Host<Public,Action>,
    s:Board,h:j::History<Public>,t:Tape<P,N,H>,extra:Seq<Event<P,N,H>>)
    requires choices(env,host,s,h,t),extra.len()==0 || env(h+emitted(s,t)).is_none(),
    ensures j::run(d::world(),env,host,s,h,events(t)+extra)==h+emitted(s,t),
    decreases t.len(),
{
    if t.len()>0 {
        head(s,t);let m=t[0];let n=d::step(s,m.action,m.evidence).0;
        let r=row(s,m);let rest=t.skip(1);
        assert((events(t)+extra)[0]==m.evidence);
        assert((events(t)+extra).skip(1) =~= events(rest)+extra);
        assert(h+emitted(s,t) =~= h.push(r)+emitted(n,rest));
        replay(env,host,n,h.push(r),rest,extra);
    }else{assert(events(t)+extra =~= extra);assert(h+emitted(s,t) =~= h);}
}
pub open spec fn private_hit(p:j::PrivateReply,recipient:Address,status:u8)->bool {
    p.address==recipient && match p.reply{Reply::Record(v)=>v.len()>9 && v[9]==status,_=>false}
}
pub open spec fn row_hit(row:j::Round<Public>,recipient:Address,status:u8)->bool {
    exists|i:int| 0<=i<row.private.len() && private_hit(#[trigger] row.private[i],recipient,status)
}
pub open spec fn vote(h:j::History<Public>,recipient:Address,status:u8)->bool decreases h.len(),{
    h.len()>0 && (vote(h.drop_last(),recipient,status)||row_hit(h.last(),recipient,status))
}
}
