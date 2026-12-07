#![cfg(verus_keep_ghost)]
use crate::{composition::Transport,effects::{self,Hash},receipt_gate as gate,transcript::SourceReport};
use crate::online_receipt;
use crate::metered_receipt_bank::{Address,Lane,Input,Reply,step};
use crate::receipt_bank_history::{Request,Outcome,before,bound_step};
use alloc::vec::Vec;
use vstd::prelude::*;

verus! {
pub proof fn addressed_suffix<T:Transport,D:Hash>(r:SourceReport<T>,k:Address,pre:Seq<Lane>,post:Seq<Lane>,
    attempted:bool,target:usize,bytes:Vec<u8>)
    requires gate::request_report::<T,D>(r),gate::leakage(r).receipt,
        bound_step::<D>(pre,post,Request::Call(k,Input::Publish(attempted,target)),Outcome::Call(Reply::Sent(bytes))),
        before(pre,k).is_some(),before(pre,k).unwrap().body==r.received,
        target<=gate::receipt_count(gate::leakage(r),gate::sent(r)),
    ensures ({
        let begin=effects::frame(gate::sent(r)).len();
        bytes@==r.writes().subrange((begin+before(pre,k).unwrap().sent) as int,(begin+target) as int)
    }) {
    let i=choose|i:int|0<=i<pre.len() && (#[trigger] pre[i].state()).address==k;
    let s=pre[i].state();assert(before(pre,k)==Some(s));
    assert(step::<D>(s,post[i].state(),Input::Publish(attempted,target),Reply::Sent(bytes)));
    online_receipt::source_prefix::<T,D>(r,s.body,s.sent,target as nat);
}
}
