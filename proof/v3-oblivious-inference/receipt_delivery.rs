//! Joint local receipt completion and private output availability at adaptive cuts.
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stage { Writing, Written, Available }

pub open spec fn level(s: Stage) -> nat {
    match s { Stage::Writing => 0, Stage::Written => 1, Stage::Available => 2 }
}

// Zero-indexed poll numbers. A threshold equal to the budget never fires.
pub open spec fn observe(i: nat, written: nat, available: nat) -> Stage {
    if i >= available { Stage::Available } else if i >= written { Stage::Written }
    else { Stage::Writing }
}

pub open spec fn ordered(xs: Seq<Stage>) -> bool {
    forall|i:int,j:int| 0 <= i <= j < xs.len() ==> level(xs[i]) <= level(xs[j])
}

pub proof fn thresholds(xs: Seq<Stage>, limit: nat) -> (pair: (nat,nat))
    requires xs.len() <= limit, ordered(xs),
    ensures pair.0 <= pair.1 <= limit,
            forall|i:int| 0 <= i < xs.len() ==> observe(i as nat,pair.0,pair.1) == xs[i],
    decreases xs.len(),
{
    if xs.len() == 0 { return (limit,limit); }
    let last = xs.len()-1;
    let prefix = xs.drop_last();
    assert forall|i:int,j:int| 0 <= i <= j < prefix.len() implies
        level(prefix[i]) <= level(prefix[j]) by {
        assert(prefix[i] == xs[i] && prefix[j] == xs[j]);
    }
    let (w,a) = thresholds(prefix,last as nat);
    let nw = if w == last && xs[last] == Stage::Writing { limit } else { w };
    let na = if a == last && xs[last] != Stage::Available { limit } else { a };
    if w < last {
        assert(observe(w,w,a) == prefix[w as int]);
        assert(level(xs[w as int]) <= level(xs[last]));
    }
    if a < last {
        assert(observe(a,w,a) == prefix[a as int]);
        assert(level(xs[a as int]) <= level(xs[last]));
    }
    assert forall|i:int| 0 <= i < xs.len() implies observe(i as nat,nw,na) == xs[i] by {
        if i < last {
            assert(observe(i as nat,w,a) == prefix[i]);
        }
    }
    (nw,na)
}

pub type Policy = spec_fn(Seq<Stage>) -> bool;
pub type Truth = spec_fn(Seq<Stage>) -> Stage;

pub open spec fn history(h: Seq<Stage>, fuel: nat, poll: Policy, answer: Truth) -> Seq<Stage>
    decreases fuel,
{
    if fuel == 0 || !poll(h) { h }
    else { history(h.push(answer(h)),(fuel-1) as nat,poll,answer) }
}

proof fn extends(h: Seq<Stage>, fuel: nat, poll: Policy, answer: Truth)
    ensures h.is_prefix_of(history(h,fuel,poll,answer)),
            h.len() <= history(h,fuel,poll,answer).len() <= h.len()+fuel,
    decreases fuel,
{
    if fuel > 0 && poll(h) { extends(h.push(answer(h)),(fuel-1) as nat,poll,answer); }
}

proof fn same_path(h: Seq<Stage>, fuel: nat, poll: Policy, truth: Truth, guess: Truth)
    requires forall|i:int| h.len() <= i < history(h,fuel,poll,truth).len() ==>
        guess(history(h,fuel,poll,truth).take(i)) == history(h,fuel,poll,truth)[i],
    ensures history(h,fuel,poll,truth) == history(h,fuel,poll,guess),
    decreases fuel,
{
    if fuel > 0 && poll(h) {
        let next = h.push(truth(h));
        extends(next,(fuel-1) as nat,poll,truth);
        let xs = history(h,fuel,poll,truth);
        assert(xs.take(h.len() as int) =~= h);
        assert(guess(h) == xs[h.len() as int]);
        assert(next[h.len() as int] == xs[h.len() as int]);
        assert(guess(h) == truth(h));
        same_path(next,(fuel-1) as nat,poll,truth,guess);
    }
}

pub proof fn adaptive_pair(b: nat, poll: Policy, truth: Truth) -> (pair:(nat,nat))
    requires ordered(history(Seq::empty(),b,poll,truth)),
    ensures pair.0 <= pair.1 <= b,
            history(Seq::empty(),b,poll,truth) == history(Seq::empty(),b,poll,
                |h: Seq<Stage>| observe(h.len(),pair.0,pair.1)),
{
    let h = Seq::empty();
    extends(h,b,poll,truth);
    let xs = history(h,b,poll,truth);
    let (w,a) = thresholds(xs,b);
    let guess = |p:Seq<Stage>| observe(p.len(),w,a);
    assert forall|i:int| 0 <= i < xs.len() implies guess(xs.take(i)) == xs[i] by {
        assert(observe(i as nat,w,a) == xs[i]);
    }
    same_path(h,b,poll,truth,guess);
    (w,a)
}

// Row a of the uniform ticket table contains w = 0 through a.
pub open spec fn start(a:nat) -> nat decreases a {
    if a==0 { 0 } else { start((a-1) as nat)+a }
}

pub proof fn row_count(a:nat)
    ensures 2*start(a) == a*(a+1),
    decreases a,
{
    if a>0 {
        row_count((a-1) as nat);
        let prev = (a-1) as nat;
        assert(prev+1 == a);
        assert(2*start(prev) == prev*a);
        assert(start(a) == start(prev)+a);
        assert(prev*a + 2*a == a*(a+1)) by(nonlinear_arith) requires prev+1==a;
        assert(2*start(a)==a*(a+1));
    } else {
        assert(a*(a+1)==0) by(nonlinear_arith) requires a==0;
    }
}

pub proof fn unrank(ticket:nat,b:nat) -> (pair:(nat,nat))
    requires ticket < start(b+1),
    ensures pair.0 <= pair.1 <= b, start(pair.1)+pair.0 == ticket,
    decreases b,
{
    if ticket >= start(b) { ((ticket-start(b)) as nat,b) }
    else { unrank(ticket,(b-1) as nat) }
}

pub proof fn rank_injective(w:nat,a:nat,v:nat,c:nat)
    requires w<=a, v<=c, start(a)+w == start(c)+v,
    ensures w==v && a==c,
    decreases a+c,
{
    if a<c {
        if a+1<c {
            assert(start(a+1)<=start(c)) by { increasing(a+1,c); }
        }
        assert(start(a+1)==start(a)+a+1);
    } else if c<a {
        increasing(c+1,a);
        assert(start(c+1)==start(c)+c+1);
    }
}

proof fn increasing(a:nat,b:nat)
    requires a<=b, ensures start(a)<=start(b), decreases b,
{
    if a<b { increasing(a,(b-1) as nat); }
}

pub open spec fn rank(w:nat,a:nat) -> nat { start(a)+w }

pub proof fn matching_ticket(b:nat, poll:Policy, truth:Truth) -> (ticket:nat)
    requires ordered(history(Seq::empty(),b,poll,truth)),
    ensures ticket < start(b+1), 2*start(b+1) == (b+1)*(b+2),
        forall|w:nat,a:nat| w<=a<=b && (#[trigger] rank(w,a))==ticket ==>
            history(Seq::empty(),b,poll,truth) == history(Seq::empty(),b,poll,
                |h:Seq<Stage>| observe(h.len(),w,a)),
{
    let (w,a) = adaptive_pair(b,poll,truth);
    increasing(a+1,b+1);
    assert(start(a+1) == start(a)+a+1);
    row_count(b+1);
    assert forall|v:nat,c:nat| v<=c<=b && (#[trigger] rank(v,c))==start(a)+w implies
        history(Seq::empty(),b,poll,truth) == history(Seq::empty(),b,poll,
            |h:Seq<Stage>| observe(h.len(),v,c)) by { rank_injective(w,a,v,c); }
    start(a)+w
}

// When all B joint observations are taken, each distinct pair yields a
// distinct history. This gives the counting upper bound on blind prediction.
pub proof fn distinct_histories(b:nat,w:nat,a:nat,v:nat,c:nat)
    requires w<=a<=b, v<=c<=b, w!=v || a!=c,
    ensures exists|i:nat| i<b && observe(i,w,a)!=observe(i,v,c),
{
    let i = if w<v { w } else if v<w { v } else if a<c { a } else { c };
    assert(i<b && observe(i,w,a)!=observe(i,v,c));
}

// The caller samples one uniform ticket before the first observation.
// A u32 budget keeps the product of adjacent row indices in u64.
fn row_start(a:u64) -> (n:u64)
    requires a <= u32::MAX as nat,
    ensures n == start(a as nat),
{
    proof { row_count(a as nat); }
    assert(a*(a+1) <= u64::MAX) by(nonlinear_arith) requires a <= 4294967295;
    a*(a+1)/2
}

pub fn decode_ticket(b:u32, ticket:u64) -> (pair:(u64,u64))
    requires ticket < start(b as nat+1),
    ensures pair.0 <= pair.1 <= b, rank(pair.0 as nat,pair.1 as nat)==ticket,
{
    let mut lo = 0u64;
    let mut hi = b as u64;
    while lo<hi
        invariant lo<=hi<=b, start(lo as nat)<=ticket<start(hi as nat+1),
        decreases hi-lo,
    {
        let mid = lo+(hi-lo+1)/2;
        if row_start(mid)<=ticket { lo=mid; } else { hi=mid-1; }
    }
    (ticket-row_start(lo),lo)
}

pub fn joint_observation(index:u32, pair:(u64,u64)) -> (s:Stage)
    ensures s==observe(index as nat,pair.0 as nat,pair.1 as nat),
{
    if index as u64 >= pair.1 { Stage::Available }
    else if index as u64 >= pair.0 { Stage::Written }
    else { Stage::Writing }
}

}

use crate::{addressed,experiment,joint};

verus! {
pub open spec fn owner_poll(state:experiment::State<()>,owner:addressed::Address,
    destination:addressed::Address,grant:bool,bit:bool)
    -> (experiment::State<()>,(),Seq<joint::PrivateReply>)
{
    addressed::poll(state,destination,grant && destination==owner && bit)
}

pub open spec fn on_time(t:Option<nat>,cut:nat) -> bool {
    t matches Some(v) && v<cut
}

pub open spec fn both_complete(receipt:Option<nat>,record:Option<nat>) -> Option<nat> {
    match (receipt,record) {
        (Some(r),Some(p)) => Some(if r>p {r} else {p}),
        _ => None,
    }
}
}
