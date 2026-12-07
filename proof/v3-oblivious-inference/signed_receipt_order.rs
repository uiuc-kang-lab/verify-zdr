//! Causal cuts for one successful private completion action. All indices belong
//! to one linear extension of the event history. They are not clock samples.
use vstd::prelude::*;

verus! {
pub struct Events {
    pub offer_seen:nat, pub request_released:nat, pub request_open:nat,
    pub copy:nat, pub qualified:nat, pub sampled:nat, pub addressed_send:nat,
    pub child_ack:nat, pub origin_ack:nat, pub child_exit:nat, pub wait_success:nat,
    pub issued:nat, pub response_arrived:nat, pub outer_ack:nat, pub verified:nat,
    pub host_done:nat,
}
// Qualified events on the origin's successful application path. 'copy' is the
// kernel copy into recvmsg's iov, not the sender's syscall retirement.
pub open spec fn origin(e:Events)->bool {
    e.request_open < e.copy < e.qualified < e.sampled < e.addressed_send
        && e.origin_ack < e.wait_success < e.issued
}
pub open spec fn child(e:Events)->bool { e.child_ack < e.child_exit }
pub open spec fn caller(e:Events)->bool {
    e.request_released < e.response_arrived < e.outer_ack < e.verified
}
// Same-action data dependencies. A completed caller write syscall need not
// precede the receiving syscall; 'released' means the ciphertext became available.
pub open spec fn handoffs(e:Events)->bool {
    &&& e.offer_seen < e.request_released < e.request_open
    &&& e.addressed_send < e.child_ack < e.origin_ack
    &&& e.child_exit < e.wait_success
    &&& e.issued < e.response_arrived
    &&& e.verified < e.host_done
}
pub open spec fn accepted(e:Events)->bool {
    origin(e) && child(e) && caller(e) && handoffs(e)
}

pub proof fn at_cut(e:Events,k:nat)
    requires accepted(e),
    ensures
        e.offer_seen < e.request_released < e.copy < e.qualified < e.child_exit
            < e.wait_success < e.issued < e.response_arrived < e.verified < e.host_done,
        k<=e.request_open ==> k<e.copy,
        k>=e.issued ==> e.copy<k && e.qualified<k && e.child_exit<k,
        e.copy<=k && k<e.qualified ==> k<e.sampled && k<e.issued && k<e.verified,
        e.verified<=k ==> e.outer_ack<k && e.wait_success<k,
{}

// Conditional endpoints on any one monotone time coordinate. Neither the NSM
// clock nor the guest CLOCK_MONOTONIC is identified with the host recording clock.
pub open spec fn nondecreasing(f:spec_fn(nat)->nat)->bool {
    forall|a:nat,b:nat| a<=b ==> #[trigger] f(a)<=#[trigger] f(b)
}
pub proof fn clock_window(e:Events,f:spec_fn(nat)->nat,lo_seconds:nat,hi_seconds:nat)
    requires accepted(e),nondecreasing(f),1000*lo_seconds<=f(e.offer_seen),
             f(e.host_done)<1000*(hi_seconds+1),
    ensures 1000*lo_seconds<=f(e.copy)<=f(e.qualified)<1000*(hi_seconds+1),
            1000*lo_seconds<=f(e.child_exit)<=f(e.issued)<1000*(hi_seconds+1),
{ at_cut(e,e.copy); }

// The launcher samples before releasing the final authenticated request byte and
// after receiving the response's first length-prefix byte on this same stream.
pub proof fn byte_cuts(e:Events,f:spec_fn(nat)->nat,lower:nat,last_request:nat,header:nat,upper:nat)
    requires accepted(e),nondecreasing(f),lower<last_request<=e.request_open,
        e.issued<=header<upper,
    ensures lower<e.copy<e.qualified<upper,
        f(lower)<=f(e.copy)<=f(e.qualified)<=f(upper),
{ at_cut(e,e.copy); }

pub open spec fn example(flipped:bool)->Events {
    Events {offer_seen:0,request_released:1,request_open:2,copy:3,qualified:4,sampled:5,
        addressed_send:6,child_ack:7,origin_ack:if flipped {9} else {8},
        child_exit:if flipped {8} else {9},wait_success:10,issued:11,response_arrived:12,
        outer_ack:13,verified:14,host_done:15}
}
pub proof fn unordered_returns()
    ensures accepted(example(true)),accepted(example(false)),
        example(true).child_exit<example(true).origin_ack,
        example(false).origin_ack<example(false).child_exit,
{}

// An unresolved block of additional work can occur on either side of the copy.
// Even complete endpoint readings and an order witness do not locate that work.
pub open spec fn extra(k:nat,early:bool,n:nat)->nat {
    if k >= (if early {3nat} else {4nat}) {n} else {0nat}
}
pub proof fn copy_count_underdetermined(base:spec_fn(nat)->nat,n:nat)
    requires nondecreasing(base),n>0,
    ensures ({
        let e=example(false);
        let a=|k:nat|base(k)+extra(k,true,n);
        let b=|k:nat|base(k)+extra(k,false,n);
        &&& accepted(e) && nondecreasing(a) && nondecreasing(b)
        &&& a(e.offer_seen)==b(e.offer_seen) && a(e.request_open)==b(e.request_open)
        &&& a(e.sampled)==b(e.sampled) && a(e.issued)==b(e.issued)
        &&& a(e.response_arrived)==b(e.response_arrived) && a(e.host_done)==b(e.host_done)
        &&& a(e.copy)==b(e.copy)+n && a(e.copy)!=b(e.copy)
    }),
{
    assert forall|i:nat,j:nat| i<=j implies #[trigger] base(i)+extra(i,true,n)<=#[trigger] base(j)+extra(j,true,n) by {}
    assert forall|i:nat,j:nat| i<=j implies #[trigger] base(i)+extra(i,false,n)<=#[trigger] base(j)+extra(j,false,n) by {}
}
}
