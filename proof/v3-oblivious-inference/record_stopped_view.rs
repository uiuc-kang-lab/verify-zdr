//! Remove reconstructible machine rows while retaining every interleaved
//! observation and the exact position of an adaptive stop.
use vstd::prelude::*;

verus! {
// One observation interval ends at each externally visible event or stop.
// O includes its timestamp, thread, outcome and any other exposed data.
// The label K is the enrolled public entry layout for this invocation.
pub struct Interval<A,O> { pub instructions:Seq<A>, pub observation:O }
pub type Counts<O> = Seq<(nat,O)>;

pub open spec fn erase<A,O>(rows:Seq<Interval<A,O>>) -> Counts<O>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let row=rows.first();
        seq![(row.instructions.len(),row.observation)]+erase(rows.drop_first())
    }
}

pub open spec fn expand<K,A,O>(schedule:spec_fn(K,nat)->A,layout:K,
    position:nat,rows:Counts<O>)->Seq<Interval<A,O>>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (n,obs)=rows.first();
        let trace=Seq::new(n,|i:int| schedule(layout,(position+i) as nat));
        seq![Interval{instructions:trace,observation:obs}]
            +expand(schedule,layout,position+n,rows.drop_first())
    }
}

pub open spec fn follows<K,A,O>(schedule:spec_fn(K,nat)->A,layout:K,
    position:nat,rows:Seq<Interval<A,O>>)->bool
    decreases rows.len(),
{
    rows.len()==0 || ({
        let r=rows.first();
        &&& forall|i:int| 0<=i<r.instructions.len() ==>
            #[trigger] r.instructions[i]==schedule(layout,(position+i) as nat)
        &&& follows(schedule,layout,position+r.instructions.len(),rows.drop_first())
    })
}

pub proof fn restore<K,A,O>(s:spec_fn(K,nat)->A,k:K,pos:nat,rows:Seq<Interval<A,O>>)
    requires follows(s,k,pos,rows),
    ensures expand(s,k,pos,erase(rows))==rows,
    decreases rows.len(),
{
    if rows.len()>0 {
        let r=rows.first();
        let rest=rows.drop_first();
        let smaller=erase(rest);
        let counts=erase(rows);
        assert(counts.first()==(r.instructions.len(),r.observation));
        assert(counts.drop_first() =~= smaller);
        assert(r.instructions =~= Seq::new(r.instructions.len(),|i:int| s(k,(pos+i) as nat)));
        restore(s,k,pos+r.instructions.len(),rest);
        assert(rows =~= seq![r]+rest);
    }
}

pub struct Sample<K,A,O> { pub layout:K,pub rows:Seq<Interval<A,O>>,pub weight:nat }
pub type Laws<K,A,O> = Seq<Sample<K,A,O>>;
pub type FullTest<K,A,O> = spec_fn(K,Seq<Interval<A,O>>)->bool;
pub type CountTest<K,O> = spec_fn(K,Counts<O>)->bool;

pub open spec fn valid<K,A,O>(s:spec_fn(K,nat)->A,runs:Laws<K,A,O>)->bool {
    forall|i:int| 0<=i<runs.len() && (#[trigger] runs[i]).weight>0 ==>
        follows(s,runs[i].layout,0,runs[i].rows)
}

pub open spec fn yes<K,A,O>(runs:Laws<K,A,O>,test:FullTest<K,A,O>)->nat
    decreases runs.len(),
{
    if runs.len()==0 {0} else {
        let r=runs.last();
        yes(runs.drop_last(),test)+(if test(r.layout,r.rows) {r.weight} else {0nat})
    }
}

pub open spec fn observe_counts<K,A,O>(test:CountTest<K,O>)->FullTest<K,A,O> {
    |k:K,h:Seq<Interval<A,O>>| test(k,erase(h))
}
pub open spec fn observe_full<K,A,O>(s:spec_fn(K,nat)->A,test:FullTest<K,A,O>)->CountTest<K,O> {
    |k:K,h:Counts<O>| test(k,expand(s,k,0,h))
}

// Each compressed test is already a test of the original history by erase.
// Conversely this reproduces each original test under either law. The same
// count test works for both laws, including unequal weights and zero rows.
pub proof fn same_mass<K,A,O>(s:spec_fn(K,nat)->A,runs:Laws<K,A,O>,test:FullTest<K,A,O>)
    requires valid(s,runs),
    ensures yes(runs,test)==yes(runs,observe_counts(observe_full(s,test))),
    decreases runs.len(),
{
    if runs.len()>0 {
        let p=runs.drop_last();
        let r=runs.last();
        assert(r==runs[runs.len()-1]);
        assert forall|i:int| 0<=i<p.len() implies #[trigger] p[i]==runs[i] by {};
        same_mass(s,p,test);
        if r.weight>0 {restore(s,r.layout,0,r.rows);}
    }
}

// Cross-multiplication permits different total weights. With positive arm
// totals L,R, budget/(L*R) is the normalized advantage upper bound.
pub open spec fn within(a:nat,b:nat,l:nat,r:nat,budget:nat)->bool {
    a*r<=b*l+budget && b*l<=a*r+budget
}
pub proof fn equivalent_bounds<K,A,O>(s:spec_fn(K,nat)->A,
    a:Laws<K,A,O>,b:Laws<K,A,O>,l:nat,r:nat,budget:nat)
    requires valid(s,a),valid(s,b),
    ensures
        (forall|f:FullTest<K,A,O>| within(#[trigger] yes(a,f),yes(b,f),l,r,budget)) <==>
        (forall|g:CountTest<K,O>| within(#[trigger] yes(a,observe_counts(g)),
            yes(b,observe_counts(g)),l,r,budget)),
{
    if forall|g:CountTest<K,O>| within(#[trigger] yes(a,observe_counts(g)),
            yes(b,observe_counts(g)),l,r,budget) {
        assert forall|f:FullTest<K,A,O>| within(#[trigger] yes(a,f),yes(b,f),l,r,budget) by {
            same_mass(s,a,f);same_mass(s,b,f);
        }
    }
}

// Every prefix is allowed, including a stop inside the final interval.
pub proof fn stop_in_interval<K,A,O>(s:spec_fn(K,nat)->A,k:K,pos:nat,
    trace:Seq<A>,cut:nat,obs:O)
    requires cut<=trace.len(), forall|i:int| 0<=i<trace.len() ==>
        #[trigger] trace[i]==s(k,(pos+i) as nat),
    ensures expand(s,k,pos,seq![(cut,obs)])==
        seq![Interval{instructions:trace.take(cut as int),observation:obs}],
{
    reveal_with_fuel(follows,2);
    reveal_with_fuel(erase,2);
    let rows=seq![Interval{instructions:trace.take(cut as int),observation:obs}];
    assert(rows.drop_first() =~= Seq::<Interval<A,O>>::empty());
    assert(rows.first().instructions =~= trace.take(cut as int));
    assert forall|i:int| 0<=i<cut implies #[trigger] rows.first().instructions[i]==s(k,(pos+i) as nat)
        by {assert(rows.first().instructions[i]==trace[i]);}
    restore(s,k,pos,rows);
    assert(erase(rows) =~= seq![(cut,obs)]);
}

// A history can enter different audited routines at different layouts. Keep
// that entry information with the segment where it first becomes visible.
// Each segment starts at its own instruction zero. Inside it, every host or
// private observation splits an interval, including a stop before return.
pub struct Segment<K,A,O> { pub entry:K, pub rows:Seq<Interval<A,O>> }
pub type Segments<K,A,O> = Seq<Segment<K,A,O>>;
pub type SegmentCounts<K,O> = Seq<(K,Counts<O>)>;

pub open spec fn compact_segments<K,A,O>(h:Segments<K,A,O>)->SegmentCounts<K,O> {
    h.map(|_:int, seg:Segment<K,A,O>| (seg.entry,erase(seg.rows)))
}
pub open spec fn expand_segments<K,A,O>(s:spec_fn(K,nat)->A,h:SegmentCounts<K,O>)
    ->Segments<K,A,O> {
    h.map(|_:int, seg:(K,Counts<O>)|
        Segment{entry:seg.0,rows:expand(s,seg.0,0,seg.1)})
}

// Use K to identify the routine and its observed entry layout. O retains all
// surrounding events. The same reconstruction works at each observed prefix,
// without learning the next routine's layout or assuming equal progress.
pub proof fn restore_segments<K,A,O>(s:spec_fn(K,nat)->A,h:Segments<K,A,O>)
    requires forall|i:int| 0<=i<h.len() ==>
        follows(s,(#[trigger] h[i]).entry,0,h[i].rows),
    ensures expand_segments(s,compact_segments(h))==h,
{
    assert forall|i:int| 0<=i<h.len() implies
        #[trigger] expand_segments(s,compact_segments(h))[i]==h[i] by {
        restore(s,h[i].entry,0,h[i].rows);
    }
    assert(expand_segments(s,compact_segments(h)) =~= h);
}
}
