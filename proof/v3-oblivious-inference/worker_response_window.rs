//! Same-worker post-delivery retirement before the coordinator and dispatcher complete.
use crate::{retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,Registry,Task},
    retirement_calendar::raw,instruction_count_game as game};
use check::birth::{self,Trace,checked,selected};
use super::table;
#[path="worker_response_table.rs"]
pub mod sites;
use vstd::prelude::*;
verus! {
pub open spec fn length(m:bool)->nat {if m {6949} else {6935}}
pub open spec fn accepted(reg:Registry,x:Trace,t:Task,m:bool)->bool {
    reg(t) is Client && checked(reg,x,t,t)
        && check::visit_order(|pc|sites::sites(m,pc),length(m),selected(reg,x,t))
}
pub proof fn physical(reg:Registry,x:Trace,t:Task,m:bool)
    requires accepted(reg,x,t,m),
    ensures ({
        let pcs=selected(reg,x,t);
        &&& epoch::amount(reg,x.runs,None)==pcs.len()+auth::outside(reg,x.runs,t,None)
        &&& pcs.len()<=length(m)
        &&& pcs.len()>0 && pcs.last()==0xa73119 ==> pcs.len()==length(m)
    }),
{
    assert forall|i:int| 0<=i<x.runs.len() implies ({
        let row=#[trigger] x.runs[i];row.task==t && row.user_mode ==> x.pcs[i].len()==row.n
    }) by {}
    birth::startup::amounts(reg,x,t);
    check::visit_ledger(|pc|sites::sites(m,pc),length(m),selected(reg,x,t));
    sites::boundaries(m);
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),prior:Seq<epoch::Run>,p:Task,c:Task,n:Task,
    before:Trace,delivery:Trace,matched:bool,w:Trace,after:Trace,d:Trace,k:super::super::Kernel)
    requires p!=c,p!=n,c!=n,
        super::stage(reg,before,p,table::before::pcs()),super::stage(reg,w,c,table::worker::pcs()),
        super::stage(reg,after,p,table::after::pcs()),super::super::readout(reg,d,n,true,k),
        accepted(reg,delivery,c,matched),
        selected(reg,delivery,c).len()>0 ==> selected(reg,before,p)==table::before::pcs(),
        selected(reg,w,c).len()>0 ==> selected(reg,delivery,c).len()>0 && selected(reg,delivery,c).last()==0xa73119,
        selected(reg,after,p).len()>0 ==> selected(reg,w,c)==table::worker::pcs(),
        k.timer is Some ==> selected(reg,after,p)==table::after::pcs(),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==prior+before.runs+delivery.runs+w.runs+after.runs+d.runs
        }),
    ensures ({
        let v=selected(reg,delivery,c).len();let b=selected(reg,before,p).len();let j=selected(reg,w,c).len();
        let h=selected(reg,after,p).len();let t=selected(reg,d,n).len();
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& v<=length(matched) && b<=123 && j<=253 && h<=269 && t<=204
        &&& k.send is Some ==> v+b+j+h==length(matched)+645 && t>=113
        &&& t==204 ==> v+b+j+h+t==length(matched)+849 && k.send==Some(1)
        &&& y.1.0.0==s.0.core.machine.1+epoch::amount(reg,prior,None)+v+b+j+h+t+auth::outside(reg,delivery.runs,c,None)
            +auth::outside(reg,before.runs,p,None)+auth::outside(reg,w.runs,c,None)
            +auth::outside(reg,after.runs,p,None)+auth::outside(reg,d.runs,n,None)
    }),
{
    physical(reg,delivery,c,matched);
    table::before::length();table::worker::length();table::after::length();
    super::charge(reg,before,p,table::before::pcs());super::charge(reg,w,c,table::worker::pcs());
    super::charge(reg,after,p,table::after::pcs());super::super::tail_amount(reg,d,n,true,k);
    epoch::joined(reg,prior,before.runs,None);epoch::joined(reg,prior+before.runs,delivery.runs,None);
    epoch::joined(reg,prior+before.runs+delivery.runs,w.runs,None);
    epoch::joined(reg,prior+before.runs+delivery.runs+w.runs,after.runs,None);
    epoch::joined(reg,prior+before.runs+delivery.runs+w.runs+after.runs,d.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
