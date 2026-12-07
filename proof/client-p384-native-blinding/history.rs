// Every event is one returning invocation of the native bnrand primitive.
use vstd::prelude::*;

verus! {
pub enum Draw {
    Unavailable,                    // temporary allocation or private RNG
    GrowthFailed(Seq<u8>),          // null import after a required expansion
    Imported(Seq<u8>),              // exact provider bytes, in original order
}
pub enum Outcome {
    Waiting(nat),                   // previous over-range comparisons in this range call
    Unscaled(int),                  // native range failed at this draw
    Scale(int,nat),                 // exact accepted draw ordinal and magnitude
}
pub open spec fn prime() -> nat {
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffffnat
}
pub open spec fn big_endian(b:Seq<u8>) -> nat decreases b.len() {
    if b.len()==0 {0} else {256*big_endian(b.drop_last()) + b.last() as nat}
}
pub open spec fn radix(n:nat) -> nat decreases n {
    if n==0 {1} else {256*radix((n-1) as nat)}
}
pub proof fn magnitude_bound(b:Seq<u8>)
    ensures big_endian(b)<radix(b.len()),
    decreases b.len()
{
    if b.len()>0 {magnitude_bound(b.drop_last());}
}
pub proof fn same_value_same_encoding(a:Seq<u8>,b:Seq<u8>)
    requires a.len()==b.len(), big_endian(a)==big_endian(b),
    ensures a==b,
    decreases a.len()
{
    if a.len()>0 {
        assert(big_endian(a.drop_last())==big_endian(b.drop_last()));
        assert(a.last()==b.last());
        same_value_same_encoding(a.drop_last(), b.drop_last());
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    } else {assert(a =~= b);}
}
pub open spec fn valid(h:Seq<Draw>) -> bool {
    forall|i:int| 0<=i<h.len() ==> match #[trigger] h[i] {
        Draw::Imported(b) => b.len()==48,
        Draw::GrowthFailed(b) => b.len()==48,
        Draw::Unavailable => true,
    }
}
// This transition uses the comparison, zero retry and exhaustion edges of the
// selected native code. Terminal outcomes stop consuming replies.
pub open spec fn advance(prev:Outcome, d:Draw, i:int) -> Outcome {
    match prev {
        Outcome::Waiting(k) => match d {
            Draw::Unavailable | Draw::GrowthFailed(_) => Outcome::Unscaled(i),
            Draw::Imported(b) => {
                let v=big_endian(b);
                if k+1==100 {Outcome::Unscaled(i)}
                else if v>=prime() {Outcome::Waiting(k+1)}
                else if v==0 {Outcome::Waiting(0)}
                else {Outcome::Scale(i,v)}
            }
        },
        _ => prev,
    }
}
pub open spec fn replay(h:Seq<Draw>) -> Outcome decreases h.len() {
    if h.len()==0 { Outcome::Waiting(0) }
    else {advance(replay(h.drop_last()),h.last(),h.len()-1)}
}
// Independent prefix description. The previous zero, if any, begins a new
// range call. Only over-range comparisons since that zero count toward its cap.
pub open spec fn over(d:Draw) -> bool {
    match d {Draw::Imported(b)=>big_endian(b)>=prime(), _=>false}
}
pub open spec fn rejected(d:Draw) -> bool {
    match d {Draw::Imported(b)=>big_endian(b)==0 || big_endian(b)>=prime(), _=>false}
}
pub open spec fn trailing(h:Seq<Draw>) -> nat decreases h.len() {
    if h.len()==0 || !over(h.last()) {0} else {1+trailing(h.drop_last())}
}
pub open spec fn prefix(h:Seq<Draw>,i:int) -> Seq<Draw> {h.subrange(0,i)}
pub open spec fn still_waiting(h:Seq<Draw>) -> bool {
    forall|i:int| 0<=i<h.len() ==>
        rejected(#[trigger] h[i]) && trailing(prefix(h,i))<99
}
pub open spec fn witness(h:Seq<Draw>,i:int) -> bool {
    0<=i<h.len() && still_waiting(prefix(h,i))
}
pub open spec fn terminal(h:Seq<Draw>,v:Outcome) -> bool {
    match v {
        Outcome::Waiting(k) => still_waiting(h) && k==trailing(h) && k<=99,
        Outcome::Unscaled(i) => witness(h,i) && (
            h[i] is Unavailable || h[i] is GrowthFailed || trailing(prefix(h,i))==99),
        Outcome::Scale(i,x) => witness(h,i) && trailing(prefix(h,i))<99 &&
            0<x<prime() && match h[i] {
                Draw::Imported(b) => b.len()==48 && x==big_endian(b),
                _ => false,
            },
    }
}
pub proof fn exact_first_return(h:Seq<Draw>)
    requires valid(h),
    ensures terminal(h,replay(h)),
    decreases h.len()
{
    if h.len()==0 {return;}
    let before=h.drop_last();
    let i=h.len()-1;
    assert(before =~= prefix(h,i));
    assert(h[i]==h.last());
    assert forall|j:int| 0<=j<before.len() implies
        before[j]==h[j] && prefix(before,j)==prefix(h,j) by {
        assert(prefix(before,j) =~= prefix(h,j));
    }
    exact_first_return(before);
    match replay(before) {
        Outcome::Waiting(k) => {
            if rejected(h[i]) && k<99 {
                assert forall|j:int| 0<=j<h.len() implies
                    rejected(#[trigger] h[j]) && trailing(prefix(h,j))<99 by {
                    if j<i { assert(rejected(before[j])); }
                }
            }
        },
        _ => {},
    }
}
// Fix any comparison-eligible prefix and replace just its next reply. A
// successful nonzero field value takes its exact input magnitude. The caller
// applies no folding/reduction or forced bit to the retained value.
pub proof fn choose_last(h:Seq<Draw>, b:Seq<u8>, k:nat)
    requires valid(h), b.len()==48, replay(h)==Outcome::Waiting(k),
             k<99, 0<big_endian(b)<prime(),
    ensures replay(h.push(Draw::Imported(b)))==Outcome::Scale(h.len() as int,big_endian(b))
{
    let next=h.push(Draw::Imported(b));
    assert(next.drop_last() =~= h);
}
pub open spec fn words(v:nat) -> nat {
    if v==0 {0}
    else if v<0x10000000000000000nat {1}
    else if v<0x100000000000000000000000000000000nat {2}
    else if v<0x1000000000000000000000000000000000000000000000000nat {3}
    else if v<0x10000000000000000000000000000000000000000000000000000000000000000nat {4}
    else if v<0x100000000000000000000000000000000000000000000000000000000000000000000000000000000nat {5}
    else {6}
}
// Number of bn_expand2 requests, sum of requested limb bytes, and installed
// capacity. The Failed form charges the request but installs no replacement.
pub struct Storage {pub capacity:nat, pub count:nat, pub bytes:nat}
pub open spec fn grow(s:Storage, b:Seq<u8>, ok:bool) -> Storage {
    let w=words(big_endian(b));
    if w<=s.capacity {s}
    else {Storage{capacity:if ok {w} else {s.capacity}, count:s.count+1, bytes:s.bytes+8*w}}
}
pub open spec fn used(h:Seq<Draw>, initial:nat) -> Storage decreases h.len() {
    if h.len()==0 {Storage{capacity:initial,count:0,bytes:0}}
    else {
        let prev=h.drop_last();
        let s=used(prev,initial);
        if !(replay(prev) is Waiting) {s}
        else {match h.last() {
            Draw::Imported(b)=>grow(s,b,true),
            Draw::GrowthFailed(b)=>grow(s,b,false),
            Draw::Unavailable=>s,
        }}
    }
}
pub proof fn at_most_one_expansion(h:Seq<Draw>, initial:nat)
    requires valid(h),
    ensures used(h,initial).count<=1, used(h,initial).bytes<=48,
            used(h,initial).bytes<=48*used(h,initial).count,
            (replay(h) is Waiting && used(h,initial).count>0) ==> used(h,initial).capacity>=6,
    decreases h.len()
{
    if h.len()==0 {return;}
    let prev=h.drop_last();
    assert forall|i:int| 0<=i<prev.len() implies prev[i]==h[i] by {}
    at_most_one_expansion(prev,initial);
    let s=used(prev,initial);
    match replay(prev) {
        Outcome::Waiting(k) => {
            match h.last() {
                Draw::Imported(b) | Draw::GrowthFailed(b) => {
                    let x=big_endian(b);
                    assert(words(x)<=6);
                    if x>=prime() {assert(words(x)==6);}
                },
                _=>{},
            }
        },
        _=>{},
    }
}
pub open spec fn attempts(h:Seq<Draw>) -> nat decreases h.len() {
    if h.len()==0 {0} else {
        let prev=h.drop_last();
        attempts(prev) + if replay(prev) is Waiting {1nat} else {0nat}
    }
}
pub proof fn requested_bytes(h:Seq<Draw>, initial:nat, field_bytes:nat, field_allocations:nat)
    requires valid(h),
             if replay(h) is Scale { field_bytes<=424 && field_allocations<=7 }
             else {field_bytes==0 && field_allocations==0},
    ensures match replay(h) {
                Outcome::Waiting(_) => attempts(h)==h.len(),
                Outcome::Unscaled(i) | Outcome::Scale(i,_) => attempts(h)==i+1,
            },
            48*attempts(h)+used(h,initial).bytes+field_bytes <= 48*attempts(h)+472,
            used(h,initial).count+field_allocations<=8,
    decreases h.len()
{
    at_most_one_expansion(h,initial);
    if h.len()>0 {
        let prev=h.drop_last();
        assert forall|i:int| 0<=i<prev.len() implies prev[i]==h[i] by {}
        requested_bytes(prev,initial,0,0);
    }
}
}
fn main() {}
