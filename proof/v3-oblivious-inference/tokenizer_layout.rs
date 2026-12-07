//! Byte-address and line-identity facts for the aligned private tokenizer tables.
use vstd::prelude::*;

verus! {
pub struct Table {
    pub start: nat,
    pub size: nat,
}

pub open spec fn separate(a:Table,b:Table)->bool {
    a.start+a.size<=b.start || b.start+b.size<=a.start
}

pub open spec fn address(t:Table,offset:nat)->nat { t.start+offset }

// A lookup can span an arbitrary number of lines. All aligned tables also
// use the same low six virtual line-index bits for the same byte offset.
pub proof fn placement(page:nat,offset:nat)
    ensures
        (4096*page+offset)/64==64*page+offset/64,
        (4096*page+offset)%64==offset%64,
        ((4096*page+offset)/64)%64==(offset/64)%64,
        (4096*page+offset)/4096==page+offset/4096,
        (4096*page+offset)%4096==offset%4096,
{}

// Give table starts as aligned addresses for blocks of size unit. Two
// distinct, nonoverlapping tables cannot share even a partial last block.
pub proof fn distinct_blocks(a:Table,b:Table,x:nat,y:nat,unit:nat)
    requires unit>0, a.start%unit==0,b.start%unit==0,separate(a,b),
        x<a.size,y<b.size,
    ensures address(a,x)/unit != address(b,y)/unit,
{
    if a.start+a.size<=b.start {
        assert(address(a,x)<b.start);
        assert(address(a,x)/unit<b.start/unit) by(nonlinear_arith)
            requires address(a,x)<b.start, b.start%unit==0, unit>0;
        assert(b.start/unit<=address(b,y)/unit) by(nonlinear_arith)
            requires b.start<=address(b,y),unit>0;
    } else {
        assert(address(b,y)<a.start);
        assert(address(b,y)/unit<a.start/unit) by(nonlinear_arith)
            requires address(b,y)<a.start,a.start%unit==0,unit>0;
        assert(a.start/unit<=address(a,x)/unit) by(nonlinear_arith)
            requires a.start<=address(a,x),unit>0;
    }
}

// For any pair of accesses (including different bytes of a wide load),
// block identity is determined entirely by table identity and byte offsets.
pub proof fn block_identity(a:Table,b:Table,x:nat,y:nat,same:bool,unit:nat)
    requires unit==64 || unit==4096, a.start%4096==0,b.start%4096==0,
        x<a.size,y<b.size, if same { a==b } else { separate(a,b) },
    ensures (address(a,x)/unit==address(b,y)/unit) == (same && x/unit==y/unit),
{
    placement(a.start/4096,x);
    placement(b.start/4096,y);
    if !same { distinct_blocks(a,b,x,y,unit); }
}
}

verus! {
// One true-LRU set, most recent first. A line key can be the pair
// (table identity, relative line) encoded injectively as a natural number.
pub open spec fn without_first(s:Seq<nat>,key:nat)->Seq<nat>
    decreases s.len(),
{
    if s.len()==0 {s} else if s[0]==key {s.drop_first()}
    else {seq![s[0]] + without_first(s.drop_first(),key)}
}

proof fn member(s:Seq<nat>,key:nat)
    requires s.len()>0,
    ensures s.contains(key)==(s[0]==key || s.drop_first().contains(key)),
{
    if s.contains(key) {
        let i=choose|i:int| 0<=i<s.len() && s[i]==key;
        if i>0 { assert(s.drop_first()[i-1]==key); }
    }
    if s.drop_first().contains(key) {
        let i=choose|i:int| 0<=i<s.drop_first().len() && s.drop_first()[i]==key;
        assert(s[i+1]==key);
    }
}

proof fn remove_prefix(p:Seq<nat>,tail:Seq<nat>,key:nat)
    ensures without_first(p+tail,key)==(if p.contains(key) {
        without_first(p,key)+tail
    } else {p+without_first(tail,key)}),
    without_first(p,key).len()==(if p.contains(key) {p.len()-1} else {p.len() as int}),
    decreases p.len(),
{
    if p.len()==0 {assert(p+tail =~= tail); }
    else {
        member(p,key);
        assert((p+tail).drop_first() =~= p.drop_first()+tail);
        if p[0]!=key {
            remove_prefix(p.drop_first(),tail,key);
            assert(seq![p[0]]+p.drop_first() =~= p);
            assert(seq![p[0]]+(without_first(p.drop_first(),key)+tail) =~=
                (seq![p[0]]+without_first(p.drop_first(),key))+tail);
            assert(seq![p[0]]+(p.drop_first()+without_first(tail,key)) =~= p+without_first(tail,key));
        }
    }
}

pub open spec fn trim(s:Seq<nat>,ways:nat)->Seq<nat> {
    s.take(if s.len()<=ways {s.len() as int} else {ways as int})
}

pub open spec fn touch(s:Seq<nat>,key:nat,ways:nat)->Seq<nat> {
    trim(seq![key]+without_first(s,key),ways)
}

proof fn touched_prefix(s:Seq<nat>,p:Seq<nat>,key:nat,ways:nat)
    requires p.len()<=s.len()<=ways, s.take(p.len() as int)==p,
    ensures ({
        let q=touch(p,key,ways);
        let next=touch(s,key,ways);
        &&& q.len()<=next.len()<=ways
        &&& next.take(q.len() as int)==q
        &&& q.len()==(if p.contains(key) || p.len()==ways {p.len()} else {p.len()+1})
        &&& p.contains(key) ==> s.contains(key)
    }),
{
    let tail=s.skip(p.len() as int);
    assert(p+tail =~= s);
    remove_prefix(p,tail,key);
    if p.contains(key) {
        let i=choose|i:int| 0<=i<p.len() && p[i]==key;
        assert(s[i]==key);
    } else {
        assert(without_first(p,key) =~= p) by {
            remove_prefix(p,Seq::empty(),key);
            assert(p+Seq::empty() =~= p);
        }
    }
    let q=touch(p,key,ways);
    let next=touch(s,key,ways);
    assert(next.take(q.len() as int) =~= q);
}

pub struct SetState {
    pub real:Seq<nat>,
    pub cover:Seq<nat>,
    pub common:Seq<nat>,
}

pub open spec fn legal(s:SetState,ways:nat)->bool {
    let n=s.common.len();
    n<=s.real.len()<=ways && n<=s.cover.len()<=ways &&
        s.real.take(n as int)==s.common && s.cover.take(n as int)==s.common
}

pub open spec fn remaining(sets:Seq<SetState>,ways:nat)->nat
    decreases sets.len(),
{
    if sets.len()==0 {0} else {
        remaining(sets.drop_last(),ways)+(ways-sets.last().common.len()) as nat
    }
}

proof fn replace_credit(sets:Seq<SetState>,i:int,next:SetState,ways:nat)
    requires 0<=i<sets.len(),
    ensures remaining(sets.update(i,next),ways)+(ways-sets[i].common.len()) as nat ==
        remaining(sets,ways)+(ways-next.common.len()) as nat,
    decreases sets.len(),
{
    if i<sets.len()-1 {
        assert(sets.update(i,next).drop_last() =~= sets.drop_last().update(i,next));
        replace_credit(sets.drop_last(),i,next,ways);
    } else {assert(sets.update(i,next).drop_last() =~= sets.drop_last());}
}

pub enum Access {
    Common(nat),
    // Stops or foreign accesses can invalidate everything known about one
    // set. Count disagreement on the common accesses separately.
    Disturb(Seq<nat>,Seq<nat>),
}
pub struct Visit { pub set:int, pub access:Access }

pub open spec fn legal_visit(v:Visit,number:nat,ways:nat)->bool {
    0<=v.set<number && match v.access {
        Access::Common(_) => true,
        Access::Disturb(a,b) => a.len()<=ways && b.len()<=ways,
    }
}

pub open spec fn after(s:SetState,v:Access,ways:nat)->SetState {
    match v {
        Access::Common(k)=>SetState {
            real:touch(s.real,k,ways),cover:touch(s.cover,k,ways),common:touch(s.common,k,ways),
        },
        Access::Disturb(a,b)=>SetState { real:a,cover:b,common:Seq::empty() },
    }
}

pub open spec fn differs(s:SetState,v:Access)->nat {
    match v {
        Access::Common(k) => if s.real.contains(k)!=s.cover.contains(k) {1} else {0},
        Access::Disturb(_,_)=>0,
    }
}

pub open spec fn differences(sets:Seq<SetState>,trace:Seq<Visit>,ways:nat)->nat
    decreases trace.len(),
{
    if trace.len()==0 {0} else {
        let v=trace[0];
        let s=sets[v.set];
        differs(s,v.access)+differences(sets.update(v.set,after(s,v.access,ways)),trace.drop_first(),ways)
    }
}

pub open spec fn disturbances(trace:Seq<Visit>)->nat
    decreases trace.len(),
{
    if trace.len()==0 {0} else {
        (if trace[0].access is Disturb {1nat} else {0nat})+disturbances(trace.drop_first())
    }
}

pub proof fn stopped_cache(sets:Seq<SetState>,trace:Seq<Visit>,ways:nat)
    requires forall|i:int| 0<=i<sets.len() ==> legal(#[trigger] sets[i],ways),
        forall|i:int| 0<=i<trace.len() ==> legal_visit(#[trigger] trace[i],sets.len(),ways),
    ensures differences(sets,trace,ways)<=remaining(sets,ways)+ways*disturbances(trace),
    decreases trace.len(),
{
    if trace.len()>0 {
        let v=trace[0];
        let s=sets[v.set];
        let next=after(s,v.access,ways);
        let updated=sets.update(v.set,next);
        let rest=trace.drop_first();
        let d=differs(s,v.access);
        match v.access {
            Access::Common(k)=>{
                touched_prefix(s.real,s.common,k,ways);
                touched_prefix(s.cover,s.common,k,ways);
                if s.common.len()==ways {assert(s.real =~= s.common); assert(s.cover =~= s.common);}
                assert(d+s.common.len()<=next.common.len());
            },
            Access::Disturb(a,b)=>{
                assert(a.take(0) =~= Seq::empty());
                assert(b.take(0) =~= Seq::empty());
                assert(ways*disturbances(trace)==ways*disturbances(rest)+ways)
                    by(nonlinear_arith) requires disturbances(trace)==disturbances(rest)+1;
            },
        }
        assert forall|j:int| 0<=j<rest.len() implies legal_visit(#[trigger] rest[j],updated.len(),ways)
            by { assert(rest[j]==trace[j+1]); }
        assert(legal(next,ways));
        assert forall|j:int| 0<=j<updated.len() implies legal(#[trigger] updated[j],ways) by {
            if j!=v.set {assert(updated[j]==sets[j]);}
        }
        replace_credit(sets,v.set,next,ways);
        stopped_cache(updated,rest,ways);
    }
}

proof fn capacity(sets:Seq<SetState>,ways:nat)
    requires forall|i:int| 0<=i<sets.len() ==> legal(#[trigger] sets[i],ways),
    ensures remaining(sets,ways)<=sets.len()*ways,
    decreases sets.len(),
{
    if sets.len()>0 {
        let p=sets.drop_last();
        assert(sets.last()==sets[sets.len()-1]);
        assert forall|i:int| 0<=i<p.len() implies legal(#[trigger] p[i],ways) by { assert(p[i]==sets[i]); }
        capacity(p,ways);
        assert((ways-sets.last().common.len()) as nat<=ways);
        assert(p.len()*ways+ways==sets.len()*ways) by(nonlinear_arith) requires p.len()+1==sets.len();
    }
}

pub proof fn example_geometry(sets:Seq<SetState>,trace:Seq<Visit>)
    requires sets.len()==64,
        forall|i:int| 0<=i<sets.len() ==> legal(#[trigger] sets[i],12),
        forall|i:int| 0<=i<trace.len() ==> legal_visit(#[trigger] trace[i],64,12),
    ensures differences(sets,trace,12)<=768+12*disturbances(trace),
{
    capacity(sets,12);
    stopped_cache(sets,trace,12);
}
}

verus! {
// Times are elapsed ticks in the two arms. Residual ticks account for every
// differential cost outside the modeled hit/miss penalty, including costs
// on common hits, common misses, disturbances and work outside the loop.
pub struct Cost {
    pub real:nat,
    pub cover:nat,
    pub residual:nat,
}

pub open spec fn signed_cost(c:Seq<Cost>)->int
    decreases c.len(),
{
    if c.len()==0 {0} else {c[0].real-c[0].cover+signed_cost(c.drop_first())}
}

pub open spec fn residual_cost(c:Seq<Cost>)->nat
    decreases c.len(),
{
    if c.len()==0 {0} else {c[0].residual+residual_cost(c.drop_first())}
}

pub open spec fn priced(sets:Seq<SetState>,trace:Seq<Visit>,ways:nat,c:Seq<Cost>,penalty:nat)->bool
    decreases trace.len(),
{
    &&& c.len()==trace.len()
    &&& if trace.len()==0 {true} else {
        let v=trace[0];
        let s=sets[v.set];
        let limit=c[0].residual+penalty*differs(s,v.access);
        &&& -limit<=c[0].real-c[0].cover<=limit
        &&& priced(sets.update(v.set,after(s,v.access,ways)),trace.drop_first(),ways,
            c.drop_first(),penalty)
    }
}

proof fn elapsed_cost(sets:Seq<SetState>,trace:Seq<Visit>,ways:nat,c:Seq<Cost>,penalty:nat)
    requires priced(sets,trace,ways,c,penalty),
    ensures ({
        let limit=residual_cost(c)+penalty*differences(sets,trace,ways);
        -limit<=signed_cost(c)<=limit
    }),
    decreases trace.len(),
{
    if trace.len()>0 {
        let v=trace[0];
        let s=sets[v.set];
        let next=sets.update(v.set,after(s,v.access,ways));
        let tail=differences(next,trace.drop_first(),ways);
        elapsed_cost(next,trace.drop_first(),ways,c.drop_first(),penalty);
        assert(penalty*differences(sets,trace,ways)==penalty*differs(s,v.access)+penalty*tail)
            by(nonlinear_arith) requires differences(sets,trace,ways)==differs(s,v.access)+tail;
    }
}

pub open spec fn late(duration:int,delay:int)->int {
    if duration>delay {duration-delay} else {0}
}
pub open spec fn smaller(a:int,b:int)->int { if a<b {a} else {b} }

// Equal delay measured from each arm's own clock sample. Real eligibility
// can be later only by the portion of the cost gap that exceeds cover slack.
// In the other direction it can move earlier only by cover's actual lateness.
pub proof fn preparation_gate(genuine:nat,cover:nat,delay:nat,bound:nat)
    requires -bound<=genuine-cover<=bound,
    ensures -smaller(bound as int,late(cover as int,delay as int)) <=
        late(genuine as int,delay as int)-late(cover as int,delay as int) <=
            late(bound as int,late(delay as int,cover as int)),
{}

pub proof fn priced_release(sets:Seq<SetState>,trace:Seq<Visit>,ways:nat,costs:Seq<Cost>,
    penalty:nat,genuine:nat,cover:nat,outside:nat,delay:nat)
    requires forall|i:int| 0<=i<sets.len() ==> legal(#[trigger] sets[i],ways),
        forall|i:int| 0<=i<trace.len() ==> legal_visit(#[trigger] trace[i],sets.len(),ways),
        priced(sets,trace,ways,costs,penalty),
        -outside<=genuine-cover-signed_cost(costs)<=outside,
    ensures ({
        let bound=outside+residual_cost(costs)+penalty*(remaining(sets,ways)+ways*disturbances(trace));
        let delta=late(genuine as int,delay as int)-late(cover as int,delay as int);
        &&& -smaller(bound as int,late(cover as int,delay as int))<=delta
        &&& delta<=late(bound as int,late(delay as int,cover as int))
        &&& cover+bound<=delay ==> delta==0
    }),
{
    elapsed_cost(sets,trace,ways,costs,penalty);
    stopped_cache(sets,trace,ways);
    let count=remaining(sets,ways)+ways*disturbances(trace);
    assert(penalty*differences(sets,trace,ways)<=penalty*count) by(nonlinear_arith)
        requires differences(sets,trace,ways)<=count, 0<=penalty;
    preparation_gate(genuine,cover,delay,outside+residual_cost(costs)+penalty*count);
}

// A serial collector timestamps the first forwarded handshake frame before
// sending the final handshake frame. The client arms after that handshake.
// The request sample follows preparation, successful wait, and forwarding.
pub proof fn observed_gate(first:int,arm:int,prepared:int,delay:nat,request:int)
    requires first<=arm<=prepared<=request,arm+delay<=request,
    ensures ({
        let excess=request-first-delay;
        let lateness=late(prepared-arm,delay as int);
        &&& 0<=lateness<=excess
        &&& (arm-first)+lateness+(request-(arm+delay+lateness))==excess
        &&& 0<=request-(arm+delay+lateness)<=excess
    }),
{}
}

verus! {
// Earliest possible progress followed by nonnegative kernel/forwarding delay.
pub open spec fn forwarded(arm:int,duration:nat,delay:nat,post:nat)->int {
    arm+delay+late(duration as int,delay as int)+post
}
pub open spec fn seen(at:int,cut:int)->Option<int> {
    if at<=cut {Some(at)} else {None}
}

// At a common stopped history use the same cut in both experiments. The
// interval accounts for different clock samples and post-wait delays.
pub proof fn stopped_forward(genuine:nat,cover:nat,delay:nat,bound:nat,
    real_arm:int,cover_arm:int,real_post:nat,cover_post:nat,cut:int)
    requires -bound<=genuine-cover<=bound,
    ensures ({
        let reference=forwarded(cover_arm,cover,delay,cover_post);
        let actual=forwarded(real_arm,genuine,delay,real_post);
        let shift=real_arm-cover_arm+real_post-cover_post;
        let low=reference+shift-smaller(bound as int,late(cover as int,delay as int));
        let high=reference+shift+late(bound as int,late(delay as int,cover as int));
        &&& low<=actual<=high
        &&& cut<low ==> seen(actual,cut).is_none()
        &&& high<=cut ==> seen(actual,cut).is_some()
        &&& low==reference==high ==> seen(actual,cut)==seen(reference,cut)
        &&& cover+bound<=delay ==> actual-reference==shift
    }),
{
    preparation_gate(genuine,cover,delay,bound);
}

// Under only the duration-gap premise, both bounds are attainable. This
// claim is about the gate arithmetic, independently of hardware feasibility.
pub proof fn gate_extremes(cover:nat,delay:nat,bound:nat)
    ensures ({
        let hi=cover+bound;
        let lo=if cover<bound {0nat} else {(cover-bound) as nat};
        &&& -bound<=lo-cover<=bound && -bound<=hi-cover<=bound
        &&& late(hi as int,delay as int)-late(cover as int,delay as int)==
            late(bound as int,late(delay as int,cover as int))
        &&& late(cover as int,delay as int)-late(lo as int,delay as int)==
            smaller(bound as int,late(cover as int,delay as int))
    }),
{}
}

verus! {
// A trusted-side sample taken while cover is already in its request wait
// gives a lower bound on headroom even if the actual wait entry was earlier.
pub proof fn sampled_headroom(arm:int,delay:nat,cover:nat,genuine:nat,observed:int,bound:nat,
    g_arm:int,c_post:nat,g_post:nat)
    requires arm+cover<=observed<=arm+delay, bound<=arm+delay-observed,
        -bound<=genuine-cover<=bound,
    ensures cover<=delay,genuine<=delay,
        forwarded(g_arm,genuine,delay,g_post)-forwarded(arm,cover,delay,c_post)
                ==g_arm-arm+g_post-c_post,
{
    preparation_gate(genuine,cover,delay,bound);
}
}

verus! {
// Alternative elapsed-cost bound for a counter that covers the charged
// misses. The two arms may have different access traces and replacement
// policies. Each element is the marginal elapsed cost assigned to one miss.
pub open spec fn miss_time(costs:Seq<nat>)->nat
    decreases costs.len(),
{
    if costs.len()==0 {0} else {costs.last()+miss_time(costs.drop_last())}
}

pub open spec fn price_limit(costs:Seq<nat>,price:nat,upper:bool)->bool {
    forall|i:int| 0<=i<costs.len() ==> if upper {#[trigger] costs[i]<=price} else {costs[i]>=price}
}

proof fn total_limit(costs:Seq<nat>,price:nat,upper:bool)
    requires price_limit(costs,price,upper),
    ensures if upper {miss_time(costs)<=price*costs.len()} else {miss_time(costs)>=price*costs.len()},
    decreases costs.len(),
{
    if costs.len()>0 {
        let p=costs.drop_last();
        assert forall|i:int| 0<=i<p.len() implies
            (if upper {#[trigger] p[i]<=price} else {p[i]>=price}) by {assert(p[i]==costs[i]);}
        assert(costs.last()==costs[costs.len()-1]);
        total_limit(p,price,upper);
        assert(price*costs.len()==price*p.len()+price) by(nonlinear_arith) requires p.len()+1==costs.len();
    }
}

// Only a one-sided bound is needed to show the genuine arm is also early.
// An upper count for genuine and a lower count for cover are sufficient.
pub proof fn counter_gate(g:Seq<nat>,c:Seq<nat>,high:nat,low:nat,gmax:nat,cmin:nat,
    genuine:nat,cover:nat,rest:int,delay:nat)
    requires price_limit(g,high,true),price_limit(c,low,false),
        g.len()<=gmax,cmin<=c.len(),
        genuine-cover-(miss_time(g)-miss_time(c))<=rest,
    ensures ({
        let upper=rest+high*gmax-low*cmin;
        &&& genuine-cover<=upper
        &&& cover<=delay && cover+upper<=delay ==> late(genuine as int,delay as int)==0
            && late(cover as int,delay as int)==0
    }),
{
    total_limit(g,high,true);
    total_limit(c,low,false);
    assert(high*g.len()<=high*gmax && low*cmin<=low*c.len()) by(nonlinear_arith)
        requires g.len()<=gmax,cmin<=c.len(),0<=high,0<=low;
}

}

verus! {
// Relative u32 word indices and access direction for the two workspace
// arrays inside a reduction round. Stack, result and table operands are
// outside this projection. The pinned native check establishes the loops.
pub enum WorkAccess { CacheRead(nat), CacheWrite(nat), ScratchRead(nat), ScratchWrite(nat) }

pub open spec fn merge_access(i:nat)->WorkAccess {
    if i<520 {
        WorkAccess::CacheRead(i)
    } else if i<781 {
        WorkAccess::ScratchRead((i-520) as nat)
    } else if i<783 {
        WorkAccess::CacheRead((i-781) as nat)
    } else if i<1823 {
        let j=(i-783) as nat;
        let word=2*(j/4)+j%2;
        if j%4<2 { WorkAccess::CacheRead(word+2) } else { WorkAccess::CacheWrite(word) }
    } else {
        let j=(i-1823) as nat;
        if j%3<2 { WorkAccess::ScratchRead(j/3+j%3) } else { WorkAccess::ScratchWrite(j/3) }
    }
}

pub proof fn merge_extent(i:nat)
    requires i<2603,
    ensures match merge_access(i) {
        WorkAccess::CacheRead(k) | WorkAccess::CacheWrite(k) => k<522,
        WorkAccess::ScratchRead(k) | WorkAccess::ScratchWrite(k) => k<261,
    },
{}

// A host can stop on a timer or other observations. The number of
// retired projected accesses at that stop can then be private-dependent.
pub open spec fn merge_prefix(count:nat)->Seq<WorkAccess> {
    Seq::new(count, |i:int| merge_access((i%2603) as nat))
}

// Every test on the transcript plus auxiliary observations pulls back to
// a test on (count,aux). Conversely count is recovered by taking length.
// Thus their distinguishing advantages agree, even for correlated stops.
pub proof fn merge_stopped_tests<A>(count:nat, aux:A,
    transcript_test:spec_fn(Seq<WorkAccess>,A)->bool, count_test:spec_fn(nat,A)->bool)
    requires count<=260*2603,
    ensures
        (|n:nat,a:A| transcript_test(merge_prefix(n),a))(count,aux)
            ==transcript_test(merge_prefix(count),aux),
        (|s:Seq<WorkAccess>,a:A| count_test(s.len(),a))(merge_prefix(count),aux)
            ==count_test(count,aux),
        merge_prefix(count)==merge_prefix(260*2603).take(count as int),
{
    assert(merge_prefix(count) =~= merge_prefix(260*2603).take(count as int));
}
}

verus! {
// Only raw/row operands in prepare, and row/scratch/cache operands in the
// piece initialization loop. Offsets and widths are in bytes.
pub enum InitAccess {
    RawRead(nat), RowRead(nat,nat), RowWrite(nat,nat), ScratchRead(nat), ScratchWrite(nat), CacheRead(nat), CacheWrite(nat),
}

pub open spec fn prepare_at(i:nat)->InitAccess {
    if i<783 {
        let k=i/3;
        if i%3==0 { InitAccess::RawRead(k) } else if i%3==1 {
            InitAccess::RowWrite(12*k,4)
        } else { InitAccess::RowWrite(12*k+4,8) }
    } else if i==783 { InitAccess::RowRead(0,4) } else {
        let j=(i-784) as nat;
        let k=j/3;
        if j%3==0 { InitAccess::RowRead(12*(k+1),4) } else if j%3==1 {
            InitAccess::RowWrite(12*k+4,4)
        } else { InitAccess::RowWrite(12*k+8,4) }
    }
}

pub open spec fn byte_at(i:nat,k:nat)->InitAccess {
    if i<522 {
        let off=12*(i/2);
        if i%2==0 { InitAccess::RowRead(off+8,4) } else { InitAccess::RowRead(off,8) }
    } else if i==522 { InitAccess::ScratchWrite(4*k) } else { InitAccess::CacheWrite(8*k) }
}

pub proof fn init_extent(i:nat,k:nat)
    requires k<261,
    ensures i<1564 ==> match prepare_at(i) {
        InitAccess::RawRead(off)=>off<261,
        InitAccess::RowRead(off,w) | InitAccess::RowWrite(off,w)=>off+w<=3132,
        _=>false,
    },
    i<524 ==> match byte_at(i,k) {
        InitAccess::RowRead(off,w)=>off+w<=3132,
        InitAccess::ScratchWrite(off)=>off+4<=1044, InitAccess::CacheWrite(off)=>off+8<=2088,
        _=>false,
    },
{}

pub open spec fn piece_indices(lengths:Seq<nat>)->Seq<nat> decreases lengths.len() {
    if lengths.len()==0 {Seq::empty()} else {
        piece_indices(lengths.drop_last()) + Seq::new(lengths.last(),|k:int| k as nat)
    }
}

pub open spec fn read_indices(s:Seq<nat>)->Seq<nat> decreases s.len() {
    if s.len()==0 {Seq::empty()} else {
        let prior=read_indices(s.drop_last());
        if s.last()==0 {prior.push(1)} else if prior.len()==0 {prior}
        else {prior.drop_last().push(s.last()+1)}
    }
}

proof fn read_piece(prefix:Seq<nat>,n:nat)
    requires n>0,
    ensures read_indices(prefix+Seq::new(n,|k:int| k as nat))==read_indices(prefix).push(n),
    decreases n,
{
    let s=prefix+Seq::new(n,|k:int| k as nat);
    assert(s.last()==n-1);
    if n==1 { assert(s.drop_last() =~= prefix); } else {
        assert(s.drop_last() =~= prefix+Seq::new((n-1) as nat,|k:int| k as nat));
        read_piece(prefix,(n-1) as nat);
        assert(read_indices(prefix).push((n-1) as nat).drop_last() =~= read_indices(prefix));
    }
}

pub proof fn recover_pieces(lengths:Seq<nat>)
    requires forall|i:int| 0<=i<lengths.len() ==> 1<= #[trigger] lengths[i]<=261,
    ensures read_indices(piece_indices(lengths))==lengths,
    decreases lengths.len(),
{
    if lengths.len()>0 {
        let p=lengths.drop_last();
        assert forall|i:int| 0<=i<p.len() implies 1<= #[trigger] p[i]<=261 by {assert(p[i]==lengths[i]);}
        recover_pieces(p);
        assert(lengths.last()==lengths[lengths.len()-1]);
        read_piece(piece_indices(p),lengths.last());
        assert(p.push(lengths.last()) =~= lengths);
    }
}

pub open spec fn init_trace(indices:Seq<nat>)->Seq<InitAccess> {
    Seq::new(1564+524*indices.len(), |i:int|
        if i<1564 {prepare_at(i as nat)} else { byte_at(((i-1564)%524) as nat,indices[(i-1564)/524]) })
}

pub proof fn init_injective(a:Seq<nat>,b:Seq<nat>)
    requires init_trace(a)==init_trace(b),
    ensures a==b,
{
    assert(init_trace(a).len()==1564+524*a.len());
    assert(init_trace(b).len()==1564+524*b.len());
    assert(a.len()==b.len());
    assert forall|j:int| 0<=j<a.len() implies #[trigger] a[j]==b[j] by {
        let i=1564+524*j+523;
        assert(init_trace(a)[i]==InitAccess::CacheWrite(8*a[j]));
        assert(init_trace(b)[i]==InitAccess::CacheWrite(8*b[j]));
    }
    assert(a =~= b);
}

pub proof fn completed_piece_view(a:Seq<nat>,b:Seq<nat>)
    requires forall|i:int| 0<=i<a.len() ==> 1<= #[trigger] a[i]<=261,
             forall|i:int| 0<=i<b.len() ==> 1<= #[trigger] b[i]<=261,
    ensures (init_trace(piece_indices(a))==init_trace(piece_indices(b))) == (a==b),
{
    if init_trace(piece_indices(a))==init_trace(piece_indices(b)) {
        init_injective(piece_indices(a),piece_indices(b));
        recover_pieces(a);
        recover_pieces(b);
    }
}

// In a partial 524-access byte group the first 522 addresses are fixed.
// Access 523 (one-based) writes scratch and already identifies the index.
pub open spec fn visible_indices(count:nat)->nat {
    if count<=1564 {0} else {((count-1564+1)/524) as nat}
}

pub proof fn stopped_piece_view(a:Seq<nat>,b:Seq<nat>,na:nat,nb:nat)
    requires na<=init_trace(a).len(), nb<=init_trace(b).len(),
    ensures (init_trace(a).take(na as int)==init_trace(b).take(nb as int)) ==
        (na==nb && a.take(visible_indices(na) as int)==b.take(visible_indices(nb) as int)),
{
    let x=init_trace(a).take(na as int);
    let y=init_trace(b).take(nb as int);
    let k=visible_indices(na);
    assert(init_trace(a).len()==1564+524*a.len());
    assert(init_trace(b).len()==1564+524*b.len());
    assert(x.len()==na && y.len()==nb);
    if na==nb {
        assert(k<=a.len() && k<=b.len());
        if x==y {
            assert forall|j:int| 0<=j<k implies a.take(k as int)[j]==b.take(k as int)[j] by {
                let i=1564+524*j+522;
                assert(0<=i<na);
                assert(x[i]==InitAccess::ScratchWrite(4*a[j]));
                assert(y[i]==InitAccess::ScratchWrite(4*b[j]));
            }
            assert(a.take(k as int) =~= b.take(k as int));
        }
        if a.take(k as int)==b.take(k as int) {
            assert forall|i:int| 0<=i<na implies x[i]==y[i] by {
                assert(x[i]==init_trace(a)[i] && y[i]==init_trace(b)[i]);
                if i>=1564 && (i-1564)%524>=522 {
                    let j=(i-1564)/524;
                    assert(0<=j<k);
                    assert(a[j]==a.take(k as int)[j] && b[j]==b.take(k as int)[j]);
                }
            }
            assert(x =~= y);
        }
    }
}

// Fixed-initialization profile. All per-byte destinations are swept. The
// finalizer spends the unconsumed portion of the same public byte budget.
pub open spec fn fixed_init_at(i:nat)->InitAccess {
    let j=((i-1564)%1566) as nat;
    if i<1564 { prepare_at(i) } else if j<522 { byte_at(j,0) } else if j<1044 {
        let off=4*(((j-522)/2) as nat);
        if j%2==0 { InitAccess::ScratchRead(off) } else { InitAccess::ScratchWrite(off) }
    } else {
        let off=8*(((j-1044)/2) as nat);
        if j%2==0 { InitAccess::CacheRead(off) } else { InitAccess::CacheWrite(off) }
    }
}

pub open spec fn fixed_init_prefix(count:nat)->Seq<InitAccess> {
    Seq::new(count,|i:int| fixed_init_at(i as nat))
}

pub proof fn fixed_init_stop(used:nat,padding:nat,count:nat,other:nat)
    requires used+padding==261, count<=1564+1566*(used+padding),other<=410290,
    ensures count<=410290,
        fixed_init_prefix(count)==fixed_init_prefix(410290).take(count as int),
        (fixed_init_prefix(count)==fixed_init_prefix(other))==(count==other),
{
    assert(fixed_init_prefix(count) =~= fixed_init_prefix(410290).take(count as int));
    assert(fixed_init_prefix(count).len()==count && fixed_init_prefix(other).len()==other);
}
}

verus! {
// A completed pair is charged to exactly one of the two record budgets.
// Its companion has a local unit counter and spends no record credit.
pub enum Charge { Init, Merge }
pub enum PairedAccess { Init(InitAccess), Merge(WorkAccess) }

pub open spec fn credits(s:Seq<Charge>)->(int,int) decreases s.len() {
    if s.len()==0 {(261,260)} else {
        let (i,m)=credits(s.drop_last());
        match s.last() { Charge::Init=>(i-1,m), Charge::Merge=>(i,m-1) }
    }
}

pub proof fn pair_count(s:Seq<Charge>)
    ensures credits(s).0+credits(s).1+s.len()==521,
    decreases s.len(),
{
    if s.len()>0 { pair_count(s.drop_last()); }
}

pub open spec fn paired_at(i:nat)->PairedAccess {
    let j=((i-1564)%4169) as nat;
    if i<1564 { PairedAccess::Init(prepare_at(i)) }
    else if j<1566 { PairedAccess::Init(fixed_init_at(1564+j)) }
    else { PairedAccess::Merge(merge_access((j-1566) as nat)) }
}

// At any adaptive stop the two kernels can be distinguished by their entry
// labels. Charge and the call site that selected it are outside the view.
pub open spec fn paired_prefix(n:nat)->Seq<PairedAccess> {
    Seq::new(n,|j:int| paired_at(j as nat))
}

pub proof fn paired_stops(s:Seq<Charge>,n:nat,m:nat)
    requires credits(s)==(0int,0int), n<=1564+4169*s.len(), m<=2173613,
    ensures s.len()==521, n<=2173613,
        paired_prefix(n)==paired_prefix(2173613).take(n as int),
        (paired_prefix(n)==paired_prefix(m))==(n==m),
{
    pair_count(s);
    assert(paired_prefix(n) =~= paired_prefix(2173613).take(n as int));
    assert(paired_prefix(n).len()==n && paired_prefix(m).len()==m);
}
}

verus! {
// Native counts for a completed preparation and each completed pair.
// Keep all other jointly observed host information in H. Translation is
// invertible even when the observer chooses its test using that history.
pub open spec fn bpe_instructions(pairs:nat)->nat {
    3897583030 + pairs * 30025167
}

pub proof fn completed_counter_tests<H>(
    charges:Seq<Charge>, host:H, outside:nat,
    whole_test:spec_fn(H,nat)->bool, outside_test:spec_fn(H,nat)->bool,
)
    requires credits(charges)==(0int,0int),
    ensures ({
        let total=outside+bpe_instructions(charges.len());
        let simulate_whole=|h:H,n:nat| whole_test(h,n+19540695037);
        let recover_outside=|h:H,n:nat| outside_test(h,(n-19540695037) as nat);
        &&& simulate_whole(host,outside)==whole_test(host,total)
        &&& recover_outside(host,total)==outside_test(host,outside)
    }),
{
    pair_count(charges);
}
}

verus! {
// One charged piece call gathers three character rows and runs four
// classification scans. Every sweep traverses the same complete allocation.
pub open spec fn piece_row_prefix(n:nat)->Seq<(nat,nat)> {
    Seq::new(n,|i:int| (((i/261)%7) as nat,(i%261) as nat))
}

pub proof fn piece_budget_projection(live:nat,pad:nat,left:nat,n:nat)
    requires live+pad+left==261, n<=(live+pad)*1827,
    ensures n<=476847,
        left==0 ==> (live+pad)*1827==476847,
        piece_row_prefix(n)==piece_row_prefix(476847).take(n as int),
{
    assert(piece_row_prefix(n) =~= piece_row_prefix(476847).take(n as int));
}
}

verus! {
// In the 261-output-word profile each successful nonempty plain piece
// consumes at least one output word. Added tokens can further reduce the
// next available suffix. A capacity error is terminal and can appear last.
pub open spec fn falling_suffix(rows:Seq<nat>,cap:nat)->bool decreases rows.len() {
    rows.len()==0 || (rows[0]<=cap && (rows.len()==1 ||
        (rows[0]>0 && falling_suffix(rows.drop_first(),(rows[0]-1) as nat))))
}

pub open spec fn copy_counts(rows:Seq<nat>)->(nat,nat) decreases rows.len() {
    if rows.len()==0 {(0,0)} else {
        let rest=copy_counts(rows.drop_first());
        (rows[0]+rest.0,(if rows[0]==0 {8nat} else {18+16*rows[0]})+rest.1)
    }
}

pub proof fn copy_suffix_bound(rows:Seq<nat>,cap:nat)
    requires falling_suffix(rows,cap),
    ensures 2*copy_counts(rows).0<=cap*(cap+1),
        copy_counts(rows).1<=18*rows.len()+16*copy_counts(rows).0,
    decreases rows.len(),
{
    if rows.len()>0 {
        let n=rows[0];
        let tail=rows.drop_first();
        if rows.len()==1 {
            assert(tail.len()==0);
            assert(2*n<=cap*(cap+1)) by(nonlinear_arith) requires n<=cap;
        } else {
            copy_suffix_bound(tail,(n-1) as nat);
            assert((n-1)*n+2*n<=cap*(cap+1)) by(nonlinear_arith) requires 1<=n<=cap;
        }
    }
}

pub proof fn record_copy_bound(rows:Seq<nat>)
    requires rows.len()<=261,falling_suffix(rows,261),
    ensures copy_counts(rows).0<=34191,copy_counts(rows).1<=551754,
{
    copy_suffix_bound(rows,261);
}
}

verus! {
pub enum TokenCopyAddress { ScratchRead(nat), OutRead(nat), OutWrite(nat) }

pub open spec fn token_copy_prefix(n:nat)->Seq<TokenCopyAddress> {
    Seq::new(n,|i:int| {
        let j=i%783;
        if j<261 {TokenCopyAddress::ScratchRead(j as nat)}
        else if j%2==1 {TokenCopyAddress::OutRead(((j-261)/2) as nat)}
        else {TokenCopyAddress::OutWrite(((j-261)/2) as nat)}
    })
}

// Each transfer has the same typed relative addresses even if the record
// finalizer is spending an unused credit or the caller emits a literal.
pub proof fn token_copy_stops(spent:nat,left:nat,a:nat,b:nat)
    requires spent+left==261,a<=783*spent,b<=204363,
    ensures left==0 ==> 783*spent==204363,
        token_copy_prefix(a)==token_copy_prefix(204363).take(a as int),
        (token_copy_prefix(a)==token_copy_prefix(b))==(a==b),
{
    assert(token_copy_prefix(a) =~= token_copy_prefix(204363).take(a as int));
    assert(token_copy_prefix(a).len()==a && token_copy_prefix(b).len()==b);
}
}

verus! {
// Number of retired array accesses after k retired instructions *inside*
// one pinned transfer. Count the load at instruction 5 of the first loop
// and the load/store at instructions 4 and 11 of the second loop.
pub open spec fn transfer_progress(k:nat)->nat {
    if k<=4 {0} else if k<3397 {
        let n=(k-4) as nat;
        n/13 + (if n%13>=5 {1nat} else {0nat})
    } else if k<=3399 {261} else if k<7053 {
        let n=(k-3399) as nat;
        261 + 2*(n/14) + (if n%14>=4 {1nat} else {0nat}) + (if n%14>=11 {1nat} else {0nat})
    } else {783}
}

pub proof fn transfer_instruction_stop(done:nat,k:nat)
    requires done<261,k<=7056,
    ensures transfer_progress(k)<=783,
        token_copy_prefix(783*done+transfer_progress(k))==
            token_copy_prefix(204363).take((783*done+transfer_progress(k)) as int),
        k==7056 ==> 783*done+transfer_progress(k)==783*(done+1),
        k<7056 ==> transfer_progress(k)<=transfer_progress(k+1)<=transfer_progress(k)+1,
{
    let n=783*done+transfer_progress(k);
    assert(token_copy_prefix(n) =~= token_copy_prefix(204363).take(n as int));
}
}
