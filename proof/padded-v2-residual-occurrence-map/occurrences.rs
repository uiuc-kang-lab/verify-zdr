//! Relate residual ranks to the exact ordered original weighted occurrences.
use vstd::prelude::*;

verus! {

pub enum Class { Synchronized, Disagreement, Residual }

pub struct Occurrence<Id> {
    pub row: Id,
    pub weight: nat,
    pub class: Class,
}

pub open spec fn residual<Id>(occurrence: Occurrence<Id>) -> nat {
    if occurrence.class is Residual { occurrence.weight } else { 0 }
}

pub open spec fn prefix<Id>(rows: Seq<Occurrence<Id>>, end: nat) -> nat
    decreases end,
{
    if end == 0 { 0 } else {
        let previous = (end - 1) as nat;
        prefix(rows,previous) + residual(rows[previous as int])
    }
}

pub proof fn prefix_step<Id>(rows: Seq<Occurrence<Id>>, i: nat)
    requires i < rows.len(),
    ensures prefix(rows,i+1) == prefix(rows,i) + residual(rows[i as int]),
{}

pub proof fn prefix_monotone<Id>(rows: Seq<Occurrence<Id>>, i: nat, j: nat)
    requires i <= j <= rows.len(),
    ensures prefix(rows,i) <= prefix(rows,j),
    decreases j,
{
    if i < j {
        prefix_monotone(rows,i,(j-1) as nat);
        prefix_step(rows,(j-1) as nat);
    }
}

pub open spec fn original_unit<Id>(rows: Seq<Occurrence<Id>>, i: nat, offset: nat) -> bool {
    &&& i < rows.len()
    &&& rows[i as int].class is Residual
    &&& offset < rows[i as int].weight
}

pub open spec fn rank_of<Id>(rows: Seq<Occurrence<Id>>, i: nat, offset: nat) -> nat {
    prefix(rows,i) + offset
}

pub open spec fn contains<Id>(rows: Seq<Occurrence<Id>>, i: nat, rank: nat) -> bool {
    i < rows.len() && prefix(rows,i) <= rank < prefix(rows,i+1)
}

pub open spec fn locate<Id>(rows: Seq<Occurrence<Id>>, end: nat, rank: nat) -> (nat,nat)
    decreases end,
{
    if end == 0 { (0,0) } else {
        let i = (end-1) as nat;
        let start = prefix(rows,i);
        if rank >= start { (i,(rank-start) as nat) } else { locate(rows,i,rank) }
    }
}

pub proof fn rank_locates_unit<Id>(rows: Seq<Occurrence<Id>>, end: nat, rank: nat)
    requires end <= rows.len(), rank < prefix(rows,end),
    ensures ({
        let (i,offset) = locate(rows,end,rank);
        &&& i < end
        &&& contains(rows,i,rank)
        &&& original_unit(rows,i,offset)
        &&& rank_of(rows,i,offset) == rank
    }),
    decreases end,
{
    if end > 0 {
        let i = (end-1) as nat;
        prefix_step(rows,i);
        if rank < prefix(rows,i) {
            rank_locates_unit(rows,i,rank);
        }
    }
}

pub proof fn no_overlapping_ranges<Id>(rows: Seq<Occurrence<Id>>, i: nat, j: nat, rank: nat)
    requires contains(rows,i,rank), contains(rows,j,rank),
    ensures i == j,
{
    if i < j {
        prefix_monotone(rows,i+1,j);
    } else if j < i {
        prefix_monotone(rows,j+1,i);
    }
}

pub proof fn unit_locates_back<Id>(rows: Seq<Occurrence<Id>>, i: nat, offset: nat)
    requires original_unit(rows,i,offset),
    ensures ({
        let rank = rank_of(rows,i,offset);
        &&& rank < prefix(rows,rows.len())
        &&& locate(rows,rows.len(),rank) == (i,offset)
    }),
{
    let rank = rank_of(rows,i,offset);
    prefix_step(rows,i);
    prefix_monotone(rows,i+1,rows.len());
    rank_locates_unit(rows,rows.len(),rank);
    let pair = locate(rows,rows.len(),rank);
    no_overlapping_ranges(rows,i,pair.0,rank);
}

pub struct Range<Id> {
    pub original_index: nat,
    pub row: Id,
    pub start: nat,
}

pub open spec fn entry<Id>(rows: Seq<Occurrence<Id>>, i: nat) -> Range<Id> {
    Range { original_index:i, row:rows[i as int].row, start:prefix(rows,i) }
}

pub open spec fn retained<Id>(rows: Seq<Occurrence<Id>>, end: nat) -> Seq<Range<Id>>
    decreases end,
{
    if end == 0 { Seq::empty() } else {
        let i = (end-1) as nat;
        let old = retained(rows,i);
        if residual(rows[i as int]) > 0 { old.push(entry(rows,i)) } else { old }
    }
}

pub proof fn retained_origin<Id>(rows: Seq<Occurrence<Id>>, end: nat, k: int)
    requires end <= rows.len(), 0 <= k < retained(rows,end).len(),
    ensures ({
        let r = retained(rows,end)[k];
        &&& r.original_index < end
        &&& original_unit(rows,r.original_index,0)
        &&& r == entry(rows,r.original_index)
    }),
    decreases end,
{
    if end > 0 {
        let i = (end-1) as nat;
        if k < retained(rows,i).len() {
            retained_origin(rows,i,k);
        }
    }
}

pub proof fn retained_index<Id>(rows: Seq<Occurrence<Id>>, end: nat, i: nat) -> (k: int)
    requires i < end <= rows.len(), original_unit(rows,i,0),
    ensures 0 <= k < retained(rows,end).len(), retained(rows,end)[k] == entry(rows,i),
    decreases end,
{
    let last = (end-1) as nat;
    if i == last {
        retained(rows,last).len() as int
    } else {
        retained_index(rows,last,i)
    }
}

pub proof fn retained_order<Id>(rows: Seq<Occurrence<Id>>, end: nat, a: int, b: int)
    requires end <= rows.len(), 0 <= a < b < retained(rows,end).len(),
    ensures retained(rows,end)[a].original_index < retained(rows,end)[b].original_index,
        retained(rows,end)[a].start < retained(rows,end)[b].start,
    decreases end,
{
    let last = (end-1) as nat;
    if b < retained(rows,last).len() {
        retained_order(rows,last,a,b);
    } else {
        retained_origin(rows,last,a);
        let i = retained(rows,last)[a].original_index;
        prefix_step(rows,i);
        prefix_monotone(rows,i+1,last);
    }
}

// The partition boundary returned by bisect_right on the retained starts.
pub open spec fn right_partition<Id>(ranges: Seq<Range<Id>>, rank: nat, boundary: int) -> bool {
    &&& 0 <= boundary <= ranges.len()
    &&& forall|j:int| 0 <= j < boundary ==> (#[trigger] ranges[j]).start <= rank
    &&& forall|j:int| boundary <= j < ranges.len() ==> (#[trigger] ranges[j]).start > rank
}

pub proof fn bisect_right_matches_original<Id>(rows: Seq<Occurrence<Id>>, rank: nat) -> (boundary: int)
    requires rank < prefix(rows,rows.len()),
    ensures right_partition(retained(rows,rows.len()),rank,boundary), boundary > 0,
        ({
            let (i,offset) = locate(rows,rows.len(),rank);
            let selected = retained(rows,rows.len())[boundary-1];
            &&& selected.original_index == i
            &&& selected.row == rows[i as int].row
            &&& selected.start + offset == rank
            &&& original_unit(rows,i,offset)
        }),
{
    let end = rows.len();
    let ranges = retained(rows,end);
    rank_locates_unit(rows,end,rank);
    let (i,offset) = locate(rows,end,rank);
    let k = retained_index(rows,end,i);
    assert forall|j:int| 0 <= j < k+1 implies (#[trigger] ranges[j]).start <= rank by {
        if j < k {
            retained_order(rows,end,j,k);
        }
    }
    assert forall|j:int| k+1 <= j < ranges.len() implies (#[trigger] ranges[j]).start > rank by {
        retained_order(rows,end,k,j);
        retained_origin(rows,end,j);
        prefix_monotone(rows,i+1,ranges[j].original_index);
    }
    k+1
}

pub proof fn bisect_partition_unique<Id>(ranges: Seq<Range<Id>>, rank: nat, first: int, second: int)
    requires right_partition(ranges,rank,first), right_partition(ranges,rank,second),
    ensures first == second,
{
    if first < second {
        assert(0 <= first < ranges.len());
        assert(ranges[first].start > rank);
        assert(ranges[first].start <= rank);
    } else if second < first {
        assert(0 <= second < ranges.len());
        assert(ranges[second].start > rank);
        assert(ranges[second].start <= rank);
    }
}

}
