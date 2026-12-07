//! All clock cuts of a bracketed, ordered stream of public return events.
use vstd::prelude::*;
verus! {

pub struct Call<V> { pub before: int, pub after: int, pub value: V }

pub open spec fn ordered<V>(calls: Seq<Call<V>>) -> bool {
    &&& forall|i:int| 0<=i<calls.len() ==> calls[i].before<=calls[i].after
    &&& forall|i:int,j:int| 0<=i<j<calls.len() ==> calls[i].after<=calls[j].before
}
pub open spec fn increasing(cuts: Seq<int>) -> bool {
    forall|i:int,j:int| 0<=i<j<cuts.len() ==> cuts[i]<cuts[j]
}
// Bucket k means excluded at cuts 0..k and included from cut k onward.
pub open spec fn legal<V>(c: Call<V>, cuts: Seq<int>, k: nat) -> bool {
    &&& k<=cuts.len()
    &&& k>0 ==> cuts[k-1]<c.after
    &&& k<cuts.len() ==> c.before<=cuts[k as int]
}
pub open spec fn realizes<V>(c: Call<V>, cuts: Seq<int>, k: nat, t: int) -> bool {
    &&& c.before<=t<=c.after
    &&& k<=cuts.len()
    &&& forall|i:int| 0<=i<cuts.len() ==> (t<=cuts[i] <==> k<=i)
}
pub open spec fn earliest<V>(c: Call<V>, cuts: Seq<int>, k:nat) -> int {
    if k==0 || c.before>cuts[k-1] {c.before} else {cuts[k-1]+1}
}
pub proof fn bucket<V>(c: Call<V>, cuts: Seq<int>, k:nat)
    requires increasing(cuts), c.before<=c.after,
    ensures legal(c,cuts,k) <==> exists|t:int| realizes(c,cuts,k,t),
        legal(c,cuts,k) ==> realizes(c,cuts,k,earliest(c,cuts,k)),
{
    if legal(c,cuts,k) {
        let t=earliest(c,cuts,k);
        assert forall|i:int| 0<=i<cuts.len() implies (t<=cuts[i] <==> k<=i) by {
            if i<k && i<k-1 {assert(cuts[i]<cuts[k-1]);}
            if k<i {assert(cuts[k as int]<cuts[i]);}
            if k>0 && k<cuts.len() {assert(cuts[k-1]<cuts[k as int]);}
        }
        assert(realizes(c,cuts,k,t));
    }
    if exists|t:int| realizes(c,cuts,k,t) {
        let t=choose|t:int| realizes(c,cuts,k,t);
        if 0<k<=cuts.len() {assert(t>cuts[k-1]);}
        if k<cuts.len() {assert(t<=cuts[k as int]);}
    }
}

pub open spec fn schedule<V>(calls:Seq<Call<V>>, cuts:Seq<int>, ks:Seq<nat>, times:Seq<int>) -> bool {
    &&& times.len()==calls.len() && ks.len()==calls.len()
    &&& forall|i:int| 0<=i<calls.len() ==> realizes(calls[i],cuts,ks[i],times[i])
    &&& forall|i:int,j:int| 0<=i<j<calls.len() ==> times[i]<=times[j]
}
pub open spec fn compatible<V>(calls:Seq<Call<V>>,cuts:Seq<int>,ks:Seq<nat>) -> bool {
    ks.len()==calls.len() && forall|i:int| 0<=i<calls.len() ==> legal(calls[i],cuts,ks[i])
}
pub open spec fn times<V>(calls:Seq<Call<V>>,cuts:Seq<int>,ks:Seq<nat>) -> Seq<int> {
    Seq::new(calls.len(),|i:int|earliest(calls[i],cuts,ks[i]))
}
pub proof fn stream<V>(calls:Seq<Call<V>>,cuts:Seq<int>,ks:Seq<nat>)
    requires ordered(calls), increasing(cuts),
    ensures compatible(calls,cuts,ks) <==> exists|ts:Seq<int>| schedule(calls,cuts,ks,ts),
        compatible(calls,cuts,ks) ==> schedule(calls,cuts,ks,times(calls,cuts,ks)),
{
    if compatible(calls,cuts,ks) {
        let ts=times(calls,cuts,ks);
        assert forall|i:int| 0<=i<calls.len() implies realizes(calls[i],cuts,ks[i],ts[i]) by {
            bucket(calls[i],cuts,ks[i]);
        }
        assert forall|i:int,j:int| 0<=i<j<calls.len() implies ts[i]<=ts[j] by {
            assert(calls[i].after<=calls[j].before);
        }
        assert(schedule(calls,cuts,ks,ts));
    }
    if exists|ts:Seq<int>| schedule(calls,cuts,ks,ts) {
        let ts=choose|ts:Seq<int>| schedule(calls,cuts,ks,ts);
        assert forall|i:int| 0<=i<calls.len() implies legal(calls[i],cuts,ks[i]) by {
            assert(realizes(calls[i],cuts,ks[i],ts[i])); bucket(calls[i],cuts,ks[i]);
        }
    }
}

// A deadline sees the first n calls, including zero-byte returns as distinct events.
pub open spec fn prefix<V>(calls:Seq<Call<V>>, t:Seq<int>, at:int, n:nat) -> bool {
    n<=calls.len() && forall|i:int| 0<=i<calls.len() ==> (t[i]<=at <==> i<n)
}
pub proof fn observed<V>(calls:Seq<Call<V>>, cuts:Seq<int>, ks:Seq<nat>, t:Seq<int>, j:int, n:nat)
    requires schedule(calls,cuts,ks,t), 0<=j<cuts.len(), n<=calls.len(),
    ensures prefix(calls,t,cuts[j],n) <==> forall|i:int| 0<=i<calls.len() ==> (ks[i]<=j <==> i<n),
{
    assert forall|i:int| 0<=i<calls.len() implies (t[i]<=cuts[j] <==> ks[i]<=j) by {
        assert(realizes(calls[i],cuts,ks[i],t[i]));
    }
}


pub open spec fn fits<V>(a:Call<V>, b:Call<V>, cuts:Seq<int>, k:nat) -> bool {
    legal(a,cuts,k) && legal(b,cuts,k)
}

pub open spec fn shared<V>(a:Call<V>,b:Call<V>,cuts:Seq<int>) -> bool {
    exists|k:nat| #[trigger] fits(a,b,cuts,k)
}
pub open spec fn pick<V>(a:Call<V>,b:Call<V>,cuts:Seq<int>) -> nat {
    choose|k:nat| #[trigger] fits(a,b,cuts,k)
}
pub proof fn pick_fits<V>(a:Call<V>, b:Call<V>, cuts:Seq<int>)
    requires shared(a,b,cuts), ensures fits(a,b,cuts,pick(a,b,cuts)), {}

pub open spec fn common<V>(a:Seq<Call<V>>, b:Seq<Call<V>>, cuts:Seq<int>) -> bool {
    &&& a.len()==b.len()
    &&& forall|i:int| 0<=i<a.len() ==> (#[trigger] a[i]).value==b[i].value &&
        shared(a[i],b[i],cuts)
}

// Equality of the ordinal, value and deadline bucket preserves every
// addressed prefix, even when two successive calls return identical bytes.
pub proof fn common_history<V>(a:Seq<Call<V>>, b:Seq<Call<V>>, cuts:Seq<int>)
    requires ordered(a), ordered(b), increasing(cuts), a.len()==b.len(),
        forall|i:int| 0<=i<a.len() ==> a[i].value==b[i].value,
    ensures common(a,b,cuts) <==> (exists|ks:Seq<nat>,ta:Seq<int>,tb:Seq<int>|
        schedule(a,cuts,ks,ta) && schedule(b,cuts,ks,tb)),
{
    if common(a,b,cuts) {
        let ks=Seq::new(a.len(),|i:int|pick(a[i],b[i],cuts));
        assert forall|i:int| 0<=i<a.len() implies legal(a[i],cuts,ks[i]) && legal(b[i],cuts,ks[i]) by {
            pick_fits(a[i],b[i],cuts);
        }
        stream(a,cuts,ks); stream(b,cuts,ks);
        assert(schedule(a,cuts,ks,times(a,cuts,ks)) && schedule(b,cuts,ks,times(b,cuts,ks)));
    }
    if exists|ks:Seq<nat>,ta:Seq<int>,tb:Seq<int>|schedule(a,cuts,ks,ta) && schedule(b,cuts,ks,tb) {
        let (ks,ta,tb)=choose|ks:Seq<nat>,ta:Seq<int>,tb:Seq<int>|schedule(a,cuts,ks,ta) && schedule(b,cuts,ks,tb);
        stream(a,cuts,ks); stream(b,cuts,ks);
        assert forall|i:int| 0<=i<a.len() implies (#[trigger] a[i]).value==b[i].value && (shared(a[i],b[i],cuts)) by {
            assert(fits(a[i],b[i],cuts,ks[i]));
        }
    }
}

pub open spec fn partition(cuts:Seq<u64>, time:u64, k:nat) -> bool {
    &&& k<=cuts.len()
    &&& forall|i:int| 0<=i<cuts.len() ==> (cuts[i]<time <==> i<k)
}

// First deadline >= time, including the sentinel cuts.len().
pub fn bucket_of(cuts:&[u64], time:u64) -> (k:usize)
    requires forall|i:int,j:int| 0<=i<j<cuts.len() ==> cuts[i]<cuts[j],
    ensures partition(cuts@,time,k as nat),
{
    let mut lo=0usize;
    let mut hi=cuts.len();
    while lo<hi
        invariant lo<=hi<=cuts.len(),
            forall|i:int,j:int| 0<=i<j<cuts.len() ==> cuts[i]<cuts[j],
            forall|i:int| 0<=i<lo ==> cuts[i]<time,
            forall|i:int| hi<=i<cuts.len() ==> cuts[i]>=time,
        decreases hi-lo,
    {
        let mid=lo+(hi-lo)/2;
        if cuts[mid]<time {lo=mid+1;} else {hi=mid;}
    }
    lo
}

pub open spec fn ticks(ds:Seq<u64>)->Seq<int> { ds.map_values(|t:u64| t as int) }

pub fn possible(cuts:&[u64], before:u64, after:u64) -> (range:(usize,usize))
    requires before<=after, forall|i:int,j:int| 0<=i<j<cuts.len() ==> cuts[i]<cuts[j],
    ensures forall|k:nat| range.0<=k<=range.1 <==>
        #[trigger] legal(Call{before:before as int,after:after as int,value:()}, ticks(cuts@),k),
{
    let lo=bucket_of(cuts,before);
    let hi=bucket_of(cuts,after);
    let ghost ds=ticks(cuts@);
    assert forall|k:nat| ((lo<=k<=hi) <==>
        #[trigger] legal(Call{before:before as int,after:after as int,value:()},ds,k)) by {
        if 0<k<=cuts.len() {assert(ds[k-1]==cuts[k-1] as int);}
        if k<cuts.len() {assert(ds[k as int]==cuts[k as int] as int);}
    }
    (lo,hi)
}

// A paired row retains its actual buckets and times, including the weight of
// rows on which the brackets allow several different results.
pub struct Pair<V> {
    pub left:Seq<Call<V>>, pub right:Seq<Call<V>>, pub cuts:Seq<int>,
    pub lk:Seq<nat>, pub rk:Seq<nat>, pub lt:Seq<int>, pub rt:Seq<int>, pub weight:nat,
}
pub open spec fn valid<V>(p:Pair<V>) -> bool {
    &&& ordered(p.left) && ordered(p.right) && increasing(p.cuts)
    &&& p.left.len()==p.right.len()
    &&& forall|i:int| 0<=i<p.left.len() ==> p.left[i].value==p.right[i].value
    &&& schedule(p.left,p.cuts,p.lk,p.lt) && schedule(p.right,p.cuts,p.rk,p.rt)
}
pub open spec fn settled<V>(p:Pair<V>) -> bool {
    forall|i:int,x:nat,y:nat| 0<=i<p.left.len() &&
        #[trigger] legal(p.left[i],p.cuts,x) && #[trigger] legal(p.right[i],p.cuts,y) ==> x==y
}
pub open spec fn mass<V>(rows:Seq<Pair<V>>, which:spec_fn(Pair<V>)->bool) -> nat
    decreases rows.len(),
{
    if rows.len()==0 {0} else {mass(rows.drop_last(),which)+if which(rows.last()){rows.last().weight}else{0}}
}
pub proof fn loss<V>(rows:Seq<Pair<V>>)
    requires forall|i:int| 0<=i<rows.len() ==> valid(rows[i]),
    ensures ({
        let forced=mass(rows,|p:Pair<V>|!common(p.left,p.right,p.cuts));
        let actual=mass(rows,|p:Pair<V>|p.lk!=p.rk);
        let possible=mass(rows,|p:Pair<V>|!settled(p));
        forced<=actual<=possible
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.last(); assert(valid(p));
        stream(p.left,p.cuts,p.lk); stream(p.right,p.cuts,p.rk);
        if p.lk==p.rk {
            assert(exists|ks:Seq<nat>,a:Seq<int>,b:Seq<int>|
                schedule(p.left,p.cuts,ks,a) && schedule(p.right,p.cuts,ks,b)) by {
                assert(schedule(p.left,p.cuts,p.lk,p.lt) && schedule(p.right,p.cuts,p.lk,p.rt));
            }
            common_history(p.left,p.right,p.cuts);
        }
        if settled(p) {
            assert(p.lk =~= p.rk) by {
                assert forall|i:int| 0<=i<p.lk.len() implies p.lk[i]==p.rk[i] by {
                    assert(legal(p.left[i],p.cuts,p.lk[i]) && legal(p.right[i],p.cuts,p.rk[i]));
                }
            }
        }
        assert forall|i:int| 0<=i<rows.drop_last().len() implies valid(rows.drop_last()[i]) by {
            assert(rows.drop_last()[i]==rows[i]);
        }
        loss(rows.drop_last());
    }
}

pub proof fn ballot<V>(rows:Seq<Pair<V>>, vote:spec_fn(Seq<V>,Seq<int>,Seq<nat>)->bool)
    requires forall|i:int| 0<=i<rows.len() ==> valid(rows[i]),
    ensures ({
        let left=mass(rows,|p:Pair<V>|vote(p.left.map_values(|c:Call<V>|c.value),p.cuts,p.lk));
        let right=mass(rows,|p:Pair<V>|vote(p.right.map_values(|c:Call<V>|c.value),p.cuts,p.rk));
        let d=mass(rows,|p:Pair<V>|p.lk!=p.rk);
        left<=right+d && right<=left+d
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.last(); assert(valid(p));
        assert(p.left.map_values(|c:Call<V>|c.value) =~= p.right.map_values(|c:Call<V>|c.value));
        assert forall|i:int| 0<=i<rows.drop_last().len() implies valid(rows.drop_last()[i]) by {
            assert(rows.drop_last()[i]==rows[i]);
        }
        ballot(rows.drop_last(),vote);
    }
}
}
