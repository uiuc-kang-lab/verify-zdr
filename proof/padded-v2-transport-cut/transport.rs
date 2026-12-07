//! Bound retained transport mass by an explicit bipartite cut.
use vstd::prelude::*;

verus! {

pub struct Edge {
    pub left: int,
    pub right: int,
    pub weight: nat,
}

pub type Mask = spec_fn(Edge) -> bool;
pub type Side = spec_fn(Edge) -> int;
pub type Vertices = spec_fn(int) -> bool;
pub type Good = spec_fn(int,int) -> bool;

pub open spec fn left() -> Side { |e:Edge| e.left }
pub open spec fn right() -> Side { |e:Edge| e.right }

pub open spec fn weight(edges:Seq<Edge>, includes:Mask) -> nat
    decreases edges.len(),
{
    if edges.len() == 0 { 0 } else {
        let e = edges.last();
        weight(edges.drop_last(),includes) + if includes(e) { e.weight } else { 0nat }
    }
}

pub open spec fn total(edges:Seq<Edge>) -> nat {
    weight(edges,|_:Edge| true)
}

pub open spec fn at_vertex(side:Side, vertex:int) -> Mask {
    |e:Edge| side(e) == vertex
}

pub open spec fn marginal(edges:Seq<Edge>, side:Side, vertex:int) -> nat {
    weight(edges,at_vertex(side,vertex))
}

pub open spec fn vertices(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>) -> bool {
    forall|i:int| 0 <= i < edges.len() ==> {
        let e = #[trigger] edges[i];
        0 <= e.left < supply.len() && 0 <= e.right < demand.len()
    }
}

pub open spec fn bounded(edges:Seq<Edge>, side:Side, limits:Seq<nat>) -> bool {
    forall|i:int| 0 <= i < limits.len() ==> #[trigger] marginal(edges,side,i) <= limits[i]
}

pub open spec fn exact(edges:Seq<Edge>, side:Side, limits:Seq<nat>) -> bool {
    forall|i:int| 0 <= i < limits.len() ==> #[trigger] marginal(edges,side,i) == limits[i]
}

pub open spec fn subflow(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>, good:Good) -> bool {
    &&& vertices(edges,supply,demand)
    &&& bounded(edges,left(),supply)
    &&& bounded(edges,right(),demand)
    &&& forall|i:int| 0 <= i < edges.len() ==> {
        let e = #[trigger] edges[i];
        good(e.left,e.right)
    }
}

pub open spec fn coupling(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>) -> bool {
    &&& vertices(edges,supply,demand)
    &&& exact(edges,left(),supply)
    &&& exact(edges,right(),demand)
}

pub open spec fn capacity(limits:Seq<nat>, chosen:Vertices, end:nat) -> nat
    decreases end,
{
    if end == 0 { 0 } else {
        let last = (end-1) as nat;
        capacity(limits,chosen,last) + if chosen(last as int) { limits[last as int] } else { 0nat }
    }
}

pub open spec fn cut(supply:Seq<nat>, demand:Seq<nat>, l:Vertices, r:Vertices) -> nat {
    capacity(supply,|i:int| !l(i),supply.len()) + capacity(demand,r,demand.len())
}

pub open spec fn closed_cut(supply:Seq<nat>, demand:Seq<nat>, good:Good, l:Vertices, r:Vertices) -> bool {
    forall|i:int,j:int| 0 <= i < supply.len() && 0 <= j < demand.len() && l(i) && #[trigger] good(i,j) ==> r(j)
}

proof fn weight_le(edges:Seq<Edge>, a:Mask, b:Mask)
    requires forall|i:int| 0 <= i < edges.len() && a(#[trigger] edges[i]) ==> b(edges[i]),
    ensures weight(edges,a) <= weight(edges,b),
    decreases edges.len(),
{
    if edges.len() > 0 {
        let prior = edges.drop_last();
        assert forall|i:int| 0 <= i < prior.len() && a(#[trigger] prior[i]) implies b(prior[i]) by {
            assert(prior[i] == edges[i]);
        }
        weight_le(prior,a,b);
        assert(edges.last() == edges[edges.len()-1]);
    }
}

proof fn weight_cover(edges:Seq<Edge>, a:Mask, b:Mask)
    requires forall|i:int| 0 <= i < edges.len() ==> a(#[trigger] edges[i]) || b(edges[i]),
    ensures total(edges) <= weight(edges,a) + weight(edges,b),
    decreases edges.len(),
{
    if edges.len() > 0 {
        let prior = edges.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies a(#[trigger] prior[i]) || b(prior[i]) by {
            assert(prior[i] == edges[i]);
        }
        weight_cover(prior,a,b);
        assert(edges.last() == edges[edges.len()-1]);
    }
}

proof fn weight_partition(edges:Seq<Edge>, whole:Mask, a:Mask, b:Mask)
    requires forall|i:int| 0 <= i < edges.len() ==> {
        let e = #[trigger] edges[i];
        &&& whole(e) == (a(e) || b(e))
        &&& !(a(e) && b(e))
    },
    ensures weight(edges,whole) == weight(edges,a) + weight(edges,b),
    decreases edges.len(),
{
    if edges.len() > 0 {
        let prior = edges.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies {
            let e = #[trigger] prior[i];
            &&& whole(e) == (a(e) || b(e))
            &&& !(a(e) && b(e))
        } by {
            assert(prior[i] == edges[i]);
        }
        weight_partition(prior,whole,a,b);
        assert(edges.last() == edges[edges.len()-1]);
    }
}

pub open spec fn side_prefix(side:Side, chosen:Vertices, end:nat) -> Mask {
    |e:Edge| 0 <= side(e) < end && chosen(side(e))
}

proof fn side_capacity(edges:Seq<Edge>, side:Side, limits:Seq<nat>, chosen:Vertices, end:nat)
    requires bounded(edges,side,limits), end <= limits.len(),
    ensures weight(edges,side_prefix(side,chosen,end)) <= capacity(limits,chosen,end),
        exact(edges,side,limits) ==> weight(edges,side_prefix(side,chosen,end)) == capacity(limits,chosen,end),
    decreases end,
{
    if end > 0 {
        let last = (end-1) as nat;
        let whole = side_prefix(side,chosen,end);
        let without_last = side_prefix(side,chosen,last);
        side_capacity(edges,side,limits,chosen,last);
        if chosen(last as int) {
            let at = last as int;
            let added = at_vertex(side,at);
            weight_partition(edges,whole,without_last,added);
            assert(weight(edges,added) == marginal(edges,side,at));
            assert(marginal(edges,side,at) <= limits[at]);
            if exact(edges,side,limits) {
                assert(marginal(edges,side,at) == limits[at]);
            }
            assert(capacity(limits,chosen,end) == capacity(limits,chosen,last) + limits[at]);
        } else {
            assert(whole =~= without_last);
            assert(capacity(limits,chosen,end) == capacity(limits,chosen,last));
        }
    } else {
        assert(side_prefix(side,chosen,end) =~= (|_:Edge| false));
        zero_weight(edges);
    }
}

proof fn zero_weight(edges:Seq<Edge>)
    ensures weight(edges,|_:Edge| false) == 0,
    decreases edges.len(),
{
    if edges.len() > 0 { zero_weight(edges.drop_last()); }
}

pub proof fn good_subflow_le_cut(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>, good:Good, l:Vertices, r:Vertices)
    requires subflow(edges,supply,demand,good), closed_cut(supply,demand,good,l,r),
    ensures total(edges) <= cut(supply,demand,l,r),
{
    let out_left = |i:int| !l(i);
    let a = side_prefix(left(),out_left,supply.len());
    let b = side_prefix(right(),r,demand.len());
    assert forall|i:int| 0 <= i < edges.len() implies a(#[trigger] edges[i]) || b(edges[i]) by {
        let e = edges[i];
        assert(good(e.left,e.right));
    }
    weight_cover(edges,a,b);
    side_capacity(edges,left(),supply,out_left,supply.len());
    side_capacity(edges,right(),demand,r,demand.len());
}

pub open spec fn good_only(edges:Seq<Edge>, good:Good) -> Seq<Edge> {
    edges.filter(|e:Edge| good(e.left,e.right))
}

pub open spec fn retained(edges:Seq<Edge>, good:Good) -> nat {
    weight(edges,|e:Edge| good(e.left,e.right))
}

proof fn filtered_weight(edges:Seq<Edge>, keep:Mask, count:Mask)
    ensures weight(edges.filter(keep),count) == weight(edges,|e:Edge| keep(e) && count(e)),
    decreases edges.len(),
{
    if edges.len() > 0 {
        let old = edges.drop_last();
        let last = edges.last();
        filtered_weight(old,keep,count);
        assert(old.push(last) =~= edges);
        old.lemma_filter_push(last,keep);
        if keep(last) {
            assert(edges.filter(keep).drop_last() =~= old.filter(keep));
        }
    } else {
        assert(edges.filter(keep).len() == 0);
    }
}

pub proof fn coupling_good_part(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>, good:Good)
    requires coupling(edges,supply,demand),
    ensures subflow(good_only(edges,good),supply,demand,good),
        total(good_only(edges,good)) == retained(edges,good),
{
    let keep = |e:Edge| good(e.left,e.right);
    let part = good_only(edges,good);
    assert forall|i:int| 0 <= i < part.len() implies {
        let e = #[trigger] part[i];
        &&& 0 <= e.left < supply.len() && 0 <= e.right < demand.len()
        &&& good(e.left,e.right)
    } by {
        let e = part[i];
        assert(part.contains(e));
        edges.lemma_filter_pred(keep,i);
        edges.lemma_filter_contains_rev(keep,e);
        assert(edges.contains(e) && keep(e));
        let j = choose|j:int| 0 <= j < edges.len() && edges[j] == e;
        assert(0 <= edges[j].left < supply.len() && 0 <= edges[j].right < demand.len());
    }
    assert forall|i:int| 0 <= i < supply.len() implies #[trigger] marginal(part,left(),i) <= supply[i] by {
        let match_row = at_vertex(left(),i);
        let chosen = |e:Edge| keep(e) && match_row(e);
        filtered_weight(edges,keep,match_row);
        weight_le(edges,chosen,match_row);
        assert(marginal(edges,left(),i) == supply[i]);
    }
    assert forall|i:int| 0 <= i < demand.len() implies #[trigger] marginal(part,right(),i) <= demand[i] by {
        let match_row = at_vertex(right(),i);
        let chosen = |e:Edge| keep(e) && match_row(e);
        filtered_weight(edges,keep,match_row);
        weight_le(edges,chosen,match_row);
        assert(marginal(edges,right(),i) == demand[i]);
    }
    let all = |_:Edge| true;
    filtered_weight(edges,keep,all);
    assert((|e:Edge| keep(e) && all(e)) =~= keep);
}

pub proof fn full_coupling_le_cut(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>, good:Good, l:Vertices, r:Vertices)
    requires coupling(edges,supply,demand), closed_cut(supply,demand,good,l,r),
    ensures retained(edges,good) <= cut(supply,demand,l,r),
{
    coupling_good_part(edges,supply,demand,good);
    good_subflow_le_cut(good_only(edges,good),supply,demand,good,l,r);
}

proof fn full_side_mass(edges:Seq<Edge>, side:Side, limits:Seq<nat>)
    requires exact(edges,side,limits),
        forall|i:int| 0 <= i < edges.len() ==> 0 <= side(#[trigger] edges[i]) < limits.len(),
    ensures total(edges) == capacity(limits,|_:int| true,limits.len()),
{
    let all = |_:Edge| true;
    let chosen = |_:int| true;
    let included = side_prefix(side,chosen,limits.len());
    assert(bounded(edges,side,limits));
    side_capacity(edges,side,limits,chosen,limits.len());
    weight_le(edges,all,included);
    weight_le(edges,included,all);
}

pub open spec fn unretained(edges:Seq<Edge>, good:Good) -> nat {
    weight(edges,|e:Edge| !good(e.left,e.right))
}

pub proof fn full_coupling_mass(edges:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>, good:Good)
    requires coupling(edges,supply,demand),
    ensures retained(edges,good) + unretained(edges,good) == total(edges),
        total(edges) == capacity(supply,|_:int| true,supply.len()),
        total(edges) == capacity(demand,|_:int| true,demand.len()),
{
    full_side_mass(edges,left(),supply);
    full_side_mass(edges,right(),demand);
    let all = |_:Edge| true;
    let keep = |e:Edge| good(e.left,e.right);
    let lose = |e:Edge| !good(e.left,e.right);
    weight_partition(edges,all,keep,lose);
}

pub proof fn cut_witness_is_optimal(witness:Seq<Edge>, competitor:Seq<Edge>, supply:Seq<nat>, demand:Seq<nat>,
    good:Good, l:Vertices, r:Vertices,
)
    requires coupling(witness,supply,demand), coupling(competitor,supply,demand),
        closed_cut(supply,demand,good,l,r), retained(witness,good) == cut(supply,demand,l,r),
    ensures retained(competitor,good) <= retained(witness,good),
        unretained(witness,good) <= unretained(competitor,good),
{
    full_coupling_le_cut(competitor,supply,demand,good,l,r);
    full_coupling_mass(witness,supply,demand,good);
    full_coupling_mass(competitor,supply,demand,good);
}

}
