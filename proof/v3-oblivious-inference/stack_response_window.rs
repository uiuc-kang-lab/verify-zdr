//! Retirement at the standard-width inline-buffer worker's actual caller PCs.
use crate::{instruction_count_game as game,retirement_calendar::raw,
    retired_epoch::{self as epoch,authenticated as auth,checkpoint as check,Registry,Task}};
use check::birth::{checked,selected,Trace};
#[path="stack_send_window.rs"]
pub mod send;
use vstd::prelude::*;
#[path="stack_response_table.rs"]
pub mod table;
verus! {
pub open spec fn caller(pc:u64)->bool {table::sites(pc).len()>0}
pub proof fn observed<M,R,A,T>(z:game::Model<M,R,A,T>,reg:Registry,src:raw::Source<M,R,A,T>,
    s:game::State<M,R>,u:game::Request,a:A,coin:(bool,T),prior:Seq<epoch::Run>,x:Trace,t:Task)
    requires reg(t) is Client,checked(reg,x,t,t),
        check::visit_order(|pc|table::sites(pc),6484,selected(reg,x,t).filter(|pc:u64|caller(pc))),
        ({
            let obs=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,coin.1).1.observation;
            src(s,u,a,coin,obs)==prior+x.runs
        }),
    ensures ({
        let pcs=selected(reg,x,t);let projected=pcs.filter(|pc:u64|caller(pc));let n=projected.len();
        let other=(pcs.len()-n) as nat;
        let y=raw::world(z,reg,src)(s,u,a,coin);
        &&& n<=6484
        &&& y.1.0.0==s.0.core.machine.1+epoch::amount(reg,prior,None)+n+other+auth::outside(reg,x.runs,t,None)
        &&& n>0 && projected.last()==0xa71633 ==> n==66
        &&& n>0 && projected.last()==0xa71899 ==> n==131
        &&& n>0 && projected.last()==0xa7189e ==> n==132
        &&& n>0 && projected.last()==0xa7ccb3 ==> n==6299
        &&& n>0 && projected.last()==0xa7cce4 ==> n==6413
        &&& n>0 && projected.last()==0xa7ccf1 ==> n==6484
    }),
{
    let pcs=selected(reg,x,t);let projected=pcs.filter(|pc:u64|caller(pc));
    table::boundaries();check::visit_ledger(|pc|table::sites(pc),6484,projected);
    pcs.lemma_filter_len(|pc:u64|caller(pc));
    assert forall|i:int| 0<=i<x.runs.len() implies ({
        let row=#[trigger] x.runs[i];row.task==t && row.user_mode ==> x.pcs[i].len()==row.n
    }) by {}
    check::birth::startup::amounts(reg,x,t);
    epoch::joined(reg,prior,x.runs,None);raw::observed(z,reg,src,s,u,a,coin);
}
}
