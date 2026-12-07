// One binary tree describes the whole fixed policy, including adaptive histories.
// A node number is its within-level index. False is the left child.
use vstd::prelude::*;

verus! {
pub struct Policy {
    pub vote: spec_fn(nat,nat,bool)->bool,
    pub safe: spec_fn(nat,nat)->bool,
    pub stop: spec_fn(nat,nat)->bool,
}

pub open spec fn power_two(r:nat)->nat decreases r,
{ if r==0 {1} else {2*power_two((r-1) as nat)} }

pub open spec fn need(m:nat,yes:bool)->nat {
    if yes && m>0 {(m-1) as nat} else {m}
}

pub open spec fn child(i:nat,bit:bool)->nat {
    if bit {2*i+1} else {2*i}
}

/// Number of fixed-length binary words with at least m set bits (Pascal recurrence).
pub open spec fn half_tail(r:nat,m:nat)->nat decreases r,
{
    if m==0 {power_two(r)} else if m>r {0}
    else {half_tail((r-1) as nat,m)+half_tail((r-1) as nat,(m-1) as nat)}
}

pub proof fn positive_denominator(r:nat)
    ensures power_two(r)>0, decreases r,
{ if r>0 {positive_denominator((r-1) as nat);} }

pub proof fn tail_size(r:nat,m:nat)
    ensures half_tail(r,m)<=power_two(r),decreases r,
{
    if 0<m<=r {
        tail_size((r-1) as nat,m);
        tail_size((r-1) as nat,(m-1) as nat);
    }
}

pub proof fn tail_monotone(r:nat,m:nat)
    ensures half_tail(r,m+1)<=half_tail(r,m), decreases r,
{
    if m==0 {tail_size(r,1);}
    else if m<r {
        tail_monotone((r-1) as nat,m);tail_monotone((r-1) as nat,(m-1) as nat);
    }
}

pub open spec fn live(p:Policy,level:nat,i:nat,r:nat,m:nat)->bool {
    0<m<=r && !(p.stop)(level,i)
}

/// Only a live, still-covered node constrains the two possible next votes.
/// The subtrees beyond a first unsafe node are unrestricted.
pub open spec fn applicable(p:Policy,level:nat,i:nat,r:nat,m:nat)->bool decreases r,
{
    if !live(p,level,i,r,m) || !(p.safe)(level,i) {true}
    else {
        let l=(p.vote)(level,i,false); let h=(p.vote)(level,i,true);
        &&& !(l && h)
        &&& applicable(p,level+1,child(i,false),(r-1) as nat,need(m,l))
        &&& applicable(p,level+1,child(i,true),(r-1) as nat,need(m,h))
    }
}

/// Actual number of successful full words, even when both branches can vote
/// yes beyond an unsafe node. Terminal success keeps all unconsumed coin bits.
pub open spec fn wins(p:Policy,level:nat,i:nat,r:nat,m:nat)->nat decreases r,
{
    if m==0 {power_two(r)}
    else if !live(p,level,i,r,m) {0}
    else {
        let rest=(r-1) as nat;
        wins(p,level+1,child(i,false),rest,need(m,(p.vote)(level,i,false)))
        +wins(p,level+1,child(i,true),rest,need(m,(p.vote)(level,i,true)))
    }
}

/// Mass of all full words reaching their first live unsafe node. A stopped,
/// already won, or unwinnable path cannot start a new charge.
pub open spec fn escapes(p:Policy,level:nat,i:nat,r:nat,m:nat)->nat decreases r,
{
    if !live(p,level,i,r,m) {0}
    else if !(p.safe)(level,i) {power_two(r)}
    else {
        let rest=(r-1) as nat;
        escapes(p,level+1,child(i,false),rest,need(m,(p.vote)(level,i,false)))
        +escapes(p,level+1,child(i,true),rest,need(m,(p.vote)(level,i,true)))
    }
}

/// Wins for which no live unsafe node was reached before the threshold.
pub open spec fn covered_wins(p:Policy,level:nat,i:nat,r:nat,m:nat)->nat decreases r,
{
    if m==0 {power_two(r)}
    else if !live(p,level,i,r,m) || !(p.safe)(level,i) {0}
    else {
        let rest=(r-1) as nat;
        covered_wins(p,level+1,child(i,false),rest,need(m,(p.vote)(level,i,false)))
        +covered_wins(p,level+1,child(i,true),rest,need(m,(p.vote)(level,i,true)))
    }
}

/// Among the first-escape cylinders, count only the ones that actually vote
/// successfully. The prefix stops charging here; the actual policy may continue.
pub open spec fn escaped_wins(p:Policy,level:nat,i:nat,r:nat,m:nat)->nat decreases r,
{
    if !live(p,level,i,r,m) {0}
    else if !(p.safe)(level,i) {wins(p,level,i,r,m)}
    else {
        let rest=(r-1) as nat;
        escaped_wins(p,level+1,child(i,false),rest,need(m,(p.vote)(level,i,false)))
        +escaped_wins(p,level+1,child(i,true),rest,need(m,(p.vote)(level,i,true)))
    }
}

pub proof fn sizes(p:Policy,level:nat,i:nat,r:nat,m:nat)
    ensures wins(p,level,i,r,m)<=power_two(r), escapes(p,level,i,r,m)<=power_two(r),
    decreases r,
{
    if live(p,level,i,r,m) {
        let rest=(r-1) as nat;
        sizes(p,level+1,child(i,false),rest,need(m,(p.vote)(level,i,false)));
        sizes(p,level+1,child(i,true),rest,need(m,(p.vote)(level,i,true)));
    }
}

pub proof fn partition(p:Policy,level:nat,i:nat,r:nat,m:nat)
    ensures wins(p,level,i,r,m)==covered_wins(p,level,i,r,m)+escaped_wins(p,level,i,r,m),
        escaped_wins(p,level,i,r,m)<=escapes(p,level,i,r,m),
    decreases r,
{
    if live(p,level,i,r,m) {
        if !(p.safe)(level,i) {sizes(p,level,i,r,m);}
        else {
            let rest=(r-1) as nat;
            partition(p,level+1,child(i,false),rest,need(m,(p.vote)(level,i,false)));
            partition(p,level+1,child(i,true),rest,need(m,(p.vote)(level,i,true)));
        }
    }
}

pub proof fn covered_threshold(p:Policy,level:nat,i:nat,r:nat,m:nat)
    requires applicable(p,level,i,r,m),
    ensures covered_wins(p,level,i,r,m)<=half_tail(r,m),
    decreases r,
{
    if live(p,level,i,r,m) && (p.safe)(level,i) {
        let rest=(r-1) as nat;
        let l=(p.vote)(level,i,false);let h=(p.vote)(level,i,true);
        covered_threshold(p,level+1,child(i,false),rest,need(m,l));
        covered_threshold(p,level+1,child(i,true),rest,need(m,h));
        if !l && !h {tail_monotone(rest,(m-1) as nat);}
    }
}

/// Divide all numerators by the same positive denominator power_two(r).
/// This is also valid when continuations are truncated by their finite horizon.
pub proof fn threshold(p:Policy,level:nat,i:nat,r:nat,m:nat)
    requires applicable(p,level,i,r,m),
    ensures power_two(r)>0,
        wins(p,level,i,r,m)<=power_two(r),
        wins(p,level,i,r,m)<=half_tail(r,m)+escapes(p,level,i,r,m),
        wins(p,level,i,r,m)<=half_tail(r,m)+escaped_wins(p,level,i,r,m),
{
    positive_denominator(r);sizes(p,level,i,r,m);partition(p,level,i,r,m);
    covered_threshold(p,level,i,r,m);
}

pub proof fn examples()
    ensures half_tail(3,3)==1,power_two(3)==8,
        half_tail(4,3)==5,power_two(4)==16,
{
    assert(half_tail(3,3)==1 && power_two(3)==8) by(compute);
    assert(half_tail(4,3)==5 && power_two(4)==16) by(compute);
}
}

verus! {
/// Evaluate one full r-bit tape. Numbering uses the most significant remaining
/// bit first; terminal paths may leave a suffix unread. The second component
/// records whether a live unsafe node was encountered before termination.
pub open spec fn tape(p:Policy,level:nat,i:nat,r:nat,m:nat,code:nat)->(bool,bool)
    decreases r,
{
    if !live(p,level,i,r,m) {(m==0,false)}
    else {
        let rest=(r-1) as nat;
        let split=power_two(rest);let bit=code>=split;
        let suffix=if bit {(code-split) as nat}else{code};
        let answer=tape(p,level+1,child(i,bit),rest,need(m,(p.vote)(level,i,bit)),suffix);
        (answer.0,!(p.safe)(level,i) || answer.1)
    }
}
pub open spec fn tally(f:spec_fn(nat)->bool,n:nat)->nat decreases n,
{ if n==0{0}else{tally(f,(n-1) as nat)+if f((n-1) as nat){1nat}else{0nat}} }

proof fn tally_equal(f:spec_fn(nat)->bool,g:spec_fn(nat)->bool,n:nat)
    requires forall|k:nat| k<n ==> #[trigger] f(k)==g(k),
    ensures tally(f,n)==tally(g,n),decreases n,
{ if n>0{tally_equal(f,g,(n-1) as nat);assert(f((n-1) as nat)==g((n-1) as nat));} }
proof fn tally_shift(f:spec_fn(nat)->bool,g:spec_fn(nat)->bool,n:nat,k:nat)
    requires forall|j:nat| j<k ==> f(n+j)==#[trigger] g(j),
    ensures tally(f,n+k)==tally(f,n)+tally(g,k),decreases k,
{
    if k>0{
        let j=(k-1) as nat;tally_shift(f,g,n,j);
        assert(f(n+j)==g(j));
    }
}
proof fn tally_split(f:spec_fn(nat)->bool,l:spec_fn(nat)->bool,h:spec_fn(nat)->bool,n:nat)
    requires forall|k:nat| k<n ==> f(k)==#[trigger] l(k),
        forall|k:nat| k<n ==> f(n+k)==#[trigger] h(k),
    ensures tally(f,2*n)==tally(l,n)+tally(h,n),
{
    assert forall|k:nat| k<n implies #[trigger] f(k)==l(k) by {assert(f(k)==l(k));}
    tally_equal(f,l,n);tally_shift(f,h,n,n);
}
proof fn constant(f:spec_fn(nat)->bool,n:nat,v:bool)
    requires forall|j:nat| j<n ==> #[trigger] f(j)==v,
    ensures tally(f,n)==if v{n}else{0},decreases n,
{
    if n>0{let k=(n-1) as nat;constant(f,k,v);assert(f(k)==v);}
}

pub proof fn tape_counts(p:Policy,level:nat,i:nat,r:nat,m:nat)
    ensures tally(|k:nat|tape(p,level,i,r,m,k).0,power_two(r))==wins(p,level,i,r,m),
        tally(|k:nat|tape(p,level,i,r,m,k).1,power_two(r))==escapes(p,level,i,r,m),
    decreases r,
{
    let hit=|k:nat|tape(p,level,i,r,m,k).0;
    let unsafe_seen=|k:nat|tape(p,level,i,r,m,k).1;
    if !live(p,level,i,r,m){
        constant(hit,power_two(r),m==0);constant(unsafe_seen,power_two(r),false);
    }else{
        let rest=(r-1) as nat;let n=power_two(rest);
        let left=child(i,false);let right=child(i,true);
        let l=need(m,(p.vote)(level,i,false));let h=need(m,(p.vote)(level,i,true));
        tape_counts(p,level+1,left,rest,l);tape_counts(p,level+1,right,rest,h);
        let left_hit=|k:nat|tape(p,level+1,left,rest,l,k).0;
        let right_hit=|k:nat|tape(p,level+1,right,rest,h,k).0;
        tally_split(hit,left_hit,right_hit,n);
        if (p.safe)(level,i){
            let left_escape=|k:nat|tape(p,level+1,left,rest,l,k).1;
            let right_escape=|k:nat|tape(p,level+1,right,rest,h,k).1;
            tally_split(unsafe_seen,left_escape,right_escape,n);
        }else{constant(unsafe_seen,power_two(r),true);}
    }
}
}
