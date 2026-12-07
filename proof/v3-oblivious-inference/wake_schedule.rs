//! Absolute sleep arguments for public-grid write and close release.
use vstd::prelude::*;

verus! {
pub open spec fn selected(ticket: nat) -> nat {
    (ticket + 249_999) / 250_000
}

pub proof fn rounding(ticket: nat)
    requires ticket < 256_000_000,
    ensures selected(ticket) <= 1024,
        ticket <= selected(ticket) * 250_000 < ticket + 250_000,
{}

// Each successful absolute sleep advances the public index. EINTR retries
// the same deadline. Stop is represented by truncating the results prefix.
pub open spec fn deadline(eof: nat, index: nat) -> nat {
    if index <= 1024 { eof + 1_000_000_000 + index * 250_000 }
    else { eof + 1_400_000_000 + ((index - 1025) as nat) * 250_000 }
}

pub enum Action { Idle, Write, Close }

pub open spec fn next(eof: nat, index: nat, write: nat, close: nat) -> (nat, Action) {
    (deadline(eof,index), if index == selected(write) { Action::Write }
        else if index == 1025 + selected(close) { Action::Close } else { Action::Idle })
}

pub open spec fn waits(eof: nat, index: nat, write: nat, close: nat, results: Seq<bool>)
    -> Seq<nat> decreases results.len(),
{
    if index >= 2050 || results.len() == 0 { Seq::empty() }
    else {
        let (at, _) = next(eof,index,write,close);
        seq![at] + waits(eof,index + if results[0] {1nat} else {0nat},write,close,results.drop_first())
    }
}

pub proof fn public_prefix(eof: nat,index: nat,w1: nat,c1: nat,w2: nat,c2: nat,results: Seq<bool>)
    ensures waits(eof,index,w1,c1,results) == waits(eof,index,w2,c2,results),
    decreases results.len(),
{
    if index < 2050 && results.len() > 0 {
        public_prefix(eof,index + if results[0] {1nat} else {0nat},w1,c1,w2,c2,results.drop_first());
    }
}

pub proof fn single_release(eof: nat,index: nat,w: nat,c: nat)
    requires w < 256_000_000, c < 256_000_000, index < 2050,
    ensures
        (next(eof,index,w,c).1 == Action::Write) == (index == selected(w)),
        (next(eof,index,w,c).1 == Action::Close) == (index == 1025 + selected(c)),
        next(eof,index,w,c).1 == Action::Write ==>
            eof+1_000_000_000+w <= deadline(eof,index) < eof+1_000_250_000+w,
        next(eof,index,w,c).1 == Action::Close ==>
            eof+1_400_000_000+c <= deadline(eof,index) < eof+1_400_250_000+c,
{
    rounding(w); rounding(c);
}
// Translate measured or assumed post-wake latency into the dispatch envelope
// used in the stopped-view theorem. Keep a separate bound for each event.
pub proof fn dispatch_envelope(eof: nat,w: nat,c: nat,actual: (nat,nat),dw: nat,dc: nat)
    requires w < 256_000_000, c < 256_000_000, actual.0 <= actual.1,
        deadline(eof,selected(w)) <= actual.0 <= deadline(eof,selected(w)) + dw,
        deadline(eof,1025 + selected(c)) <= actual.1 <= deadline(eof,1025 + selected(c)) + dc,
    ensures crate::adaptive_dispatch::on_time(eof+1_000_000_000+w,eof+1_400_000_000+c,
        actual,dw+249_999,dc+249_999),
{
    single_release(eof,selected(w),w,c);
    rounding(w); rounding(c);
    single_release(eof,1025+selected(c),w,c);
}

}
