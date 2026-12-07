// Weaker laws on completed, possibly failed or correlated provider replies.
use vstd::prelude::*;
use crate::history::{self,Draw,Outcome};
use crate::law::{all_original_octets,alphabet,alphabet_bytes,encode,encode_value,power};

verus! {
pub struct Row { pub replies:Seq<Draw>, pub weight:nat }
pub enum Meter { Waiting, Retained(nat), EligibleBytes(Seq<u8>), RejectionWord }
pub open spec fn valid(r:Seq<Row>,n:nat) -> bool {
    forall|j:int| 0<=j<r.len() ==> (#[trigger] r[j]).weight==0 ||
        (r[j].replies.len()>=n && history::valid(r[j].replies))
}
pub open spec fn viewed(h:Seq<Draw>,i:nat,m:Meter) -> bool {
    let before=history::replay(h.take(i as int));
    match m {
        Meter::Waiting => before is Waiting,
        Meter::Retained(y) => before is Scale && before->Scale_1==y,
        Meter::EligibleBytes(b) => before is Waiting && before->Waiting_0<99
            && i<h.len() && h[i as int]==Draw::Imported(b),
        Meter::RejectionWord => before is Waiting && i<h.len() && history::rejected(h[i as int]),
    }
}
pub open spec fn weight(r:Seq<Row>,i:nat,m:Meter) -> nat decreases r.len() {
    if r.len()==0 {0} else {
        weight(r.drop_last(),i,m)+if viewed(r.last().replies,i,m) {r.last().weight} else {0nat}
    }
}
pub proof fn source_step(h:Seq<Draw>,i:nat,y:nat)
    requires history::valid(h), i<h.len(), 0<y<history::prime(),
    ensures viewed(h,i+1,Meter::Retained(y))==
            (viewed(h,i,Meter::Retained(y)) || viewed(h,i,Meter::EligibleBytes(encode(48,y)))),
        !(viewed(h,i,Meter::Retained(y)) && viewed(h,i,Meter::EligibleBytes(encode(48,y)))),
        viewed(h,i+1,Meter::Waiting) ==> viewed(h,i,Meter::RejectionWord)
{
    let pre=h.take(i as int);let post=h.take((i+1) as int);
    assert(pre =~= post.drop_last());
    assert(post.last()==h[i as int]);
    assert forall|j:int| 0<=j<pre.len() implies pre[j]==h[j] by {}
    assert(history::valid(pre));
    history::exact_first_return(pre);
    alphabet_bytes();encode_value(48,y);
    match (history::replay(pre), h[i as int]) {
        (Outcome::Waiting(k), Draw::Imported(b)) => {
            assert(b.len()==48);
            all_original_octets(b);
        },
        _=>{},
    }
}
pub proof fn population_step(r:Seq<Row>,i:nat,y:nat)
    requires valid(r,i+1), 0<y<history::prime(),
    ensures weight(r,i+1,Meter::Retained(y))==weight(r,i,Meter::Retained(y))+
                weight(r,i,Meter::EligibleBytes(encode(48,y))),
        weight(r,i+1,Meter::Waiting)<=weight(r,i,Meter::RejectionWord),
    decreases r.len()
{
    if r.len()>0 {
        let short=r.drop_last();
        assert forall|j:int| 0<=j<short.len() implies short[j]==r[j] by {}
        population_step(short,i,y);
        let last=r.last();assert(last==r[r.len()-1]);
        if last.weight>0 {source_step(last.replies,i,y);}
    }
}
proof fn empty_prefix(r:Seq<Row>,y:nat)
    ensures weight(r,0,Meter::Retained(y))==0, decreases r.len()
{
    if r.len()>0 {
        empty_prefix(r.drop_last(),y);
        assert(r.last().replies.take(0) =~= Seq::<Draw>::empty());
    }
}
// Only the two specified *original encodings* must have equal incoming mass
// at each comparison-eligible position. No restriction is imposed on failed
// replies, rejected words, correlations, or bytes after a terminal return.
pub proof fn symmetric_positive_replies(r:Seq<Row>,n:nat,a:nat,b:nat)
    requires valid(r,n), 0<a<history::prime(), 0<b<history::prime(),
        forall|i:nat| i<n ==> #[trigger] weight(r,i,Meter::EligibleBytes(encode(48,a)))==
                                    weight(r,i,Meter::EligibleBytes(encode(48,b))),
    ensures weight(r,n,Meter::Retained(a))==weight(r,n,Meter::Retained(b)), decreases n
{
    if n==0 {empty_prefix(r,a);empty_prefix(r,b);}
    else {
        let i=(n-1) as nat;
        symmetric_positive_replies(r,i,a,b);
        population_step(r,i,a);population_step(r,i,b);
    }
}
#[verifier::nonlinear]
pub proof fn rejection_tail(r:Seq<Row>,n:nat,num:nat,den:nat)
    requires valid(r,n), 0<den, num<=den,
        forall|i:nat| i<n ==> #[trigger] weight(r,i,Meter::RejectionWord)*den<=
                                    weight(r,i,Meter::Waiting)*num,
    ensures weight(r,n,Meter::Waiting)*power(den,n)<=weight(r,0,Meter::Waiting)*power(num,n),
    decreases n
{
    if n>0 {
        let i=(n-1) as nat;
        population_step(r,i,1);
        rejection_tail(r,i,num,den);
        assert(weight(r,i,Meter::RejectionWord)*den<=weight(r,i,Meter::Waiting)*num);
    }
}
}
