//! Retired-work prefixes for a qualified worker response and an uncontended cutoff.
use crate::{retired_epoch::{self as epoch,authenticated as auth,checkpoint::birth,Registry,Task},
    retirement_calendar::raw,instruction_count_game as game};
use birth::{Trace,checked,selected,prefix};
#[path="worker_publication_table.rs"]
pub mod table;
#[path="worker_response_window.rs"]
pub mod response;
#[path="stack_response_window.rs"]
pub mod inline_buffer;
use vstd::prelude::*;
verus! {
pub open spec fn stage(reg:Registry,x:Trace,t:Task,path:Seq<u64>)->bool {
    reg(t) is Client && checked(reg,x,t,t) && prefix(selected(reg,x,t),path)
}
pub proof fn charge(reg:Registry,x:Trace,t:Task,path:Seq<u64>)
    requires stage(reg,x,t,path),
    ensures epoch::amount(reg,x.runs,None)==selected(reg,x,t).len()+auth::outside(reg,x.runs,t,None),
{
    assert forall|i:int| 0<=i<x.runs.len() implies ({
        let row=#[trigger] x.runs[i];row.task==t && row.user_mode ==> x.pcs[i].len()==row.n
    }) by {}
    birth::startup::amounts(reg,x,t);
}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),prior:Seq<epoch::Run>,p:Task,c:Task,n:Task,
    before:Trace,w:Trace,after:Trace,d:Trace,k:super::Kernel)
    requires p!=c,p!=n,c!=n,
        stage(reg,before,p,table::before::pcs()),stage(reg,w,c,table::worker::pcs()),
        stage(reg,after,p,table::after::pcs()),super::readout(reg,d,n,true,k),
        selected(reg,w,c).len()>0 ==> selected(reg,before,p)==table::before::pcs(),
        selected(reg,after,p).len()>0 ==> selected(reg,w,c)==table::worker::pcs(),
        k.timer is Some ==> selected(reg,after,p)==table::after::pcs(),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==prior+before.runs+w.runs+after.runs+d.runs
        }),
    ensures ({
        let b=selected(reg,before,p).len();let j=selected(reg,w,c).len();
        let h=selected(reg,after,p).len();let t=selected(reg,d,n).len();
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& b<=123 && j<=253 && h<=269 && t<=204
        &&& k.send is Some ==> b+j+h==645 && t>=113
        &&& t==204 ==> b+j+h+t==849 && k.send==Some(1)
        &&& y.1.0.0==s.0.core.machine.1+epoch::amount(reg,prior,None)+b+j+h+t
            +auth::outside(reg,before.runs,p,None)+auth::outside(reg,w.runs,c,None)
            +auth::outside(reg,after.runs,p,None)+auth::outside(reg,d.runs,n,None)
    }),
{
    table::before::length();table::worker::length();table::after::length();
    charge(reg,before,p,table::before::pcs());charge(reg,w,c,table::worker::pcs());
    charge(reg,after,p,table::after::pcs());super::tail_amount(reg,d,n,true,k);
    epoch::joined(reg,prior,before.runs,None);epoch::joined(reg,prior+before.runs,w.runs,None);
    epoch::joined(reg,prior+before.runs+w.runs,after.runs,None);
    epoch::joined(reg,prior+before.runs+w.runs+after.runs,d.runs,None);
    raw::observed(z,reg,src,s,u,a,coin);
}
}
