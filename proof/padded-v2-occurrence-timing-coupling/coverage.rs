//! Restrict continuation credit at original occurrence indices.
use crate::{adaptive_law as law, optimum, transport};
use vstd::prelude::*;

verus! {

pub struct Edge {
    pub arc: transport::Arc,
    pub child: Option<nat>,
}

pub struct Mask {
    pub left: Seq<bool>,
    pub right: Seq<bool>,
}

pub open spec fn raw(edges:Seq<Edge>) -> Seq<transport::Arc> {
    edges.map_values(|edge:Edge| edge.arc)
}

pub open spec fn allowed(mask:Mask, edge:Edge) -> bool {
    let a=edge.arc;
    a.left<mask.left.len() && a.right<mask.right.len()
        && mask.left[a.left as int] && mask.right[a.right as int]
}

pub open spec fn erase(mask:Mask, edge:Edge) -> Edge {
    if allowed(mask,edge) { edge } else { Edge { child:None, ..edge } }
}

pub open spec fn credited(mask:Mask, edges:Seq<Edge>) -> Seq<Edge> {
    edges.map_values(|edge:Edge| erase(mask,edge))
}

pub proof fn original_edges(mask:Mask, edges:Seq<Edge>)
    ensures credited(mask,edges).len()==edges.len(),
        raw(credited(mask,edges))==raw(edges),
        forall|k:int| 0<=k<edges.len() ==> ({
            let e=#[trigger] edges[k];
            let after=credited(mask,edges)[k];
            &&& after.arc==e.arc
            &&& after.child==if allowed(mask,e) {e.child} else {None}
        }),
{
    assert(raw(credited(mask,edges)) =~= raw(edges));
}

pub open spec fn scale_roster<T>(rows:transport::Weighted<T>, mul:nat) -> transport::Weighted<T> {
    rows.map_values(|r:(T,nat)| (r.0,mul*r.1))
}

pub open spec fn scale_arcs(arcs:Seq<transport::Arc>, mul:nat) -> Seq<transport::Arc> {
    arcs.map_values(|a:transport::Arc| transport::Arc {weight:mul*a.weight,..a})
}

pub open spec fn left() -> spec_fn(transport::Arc)->nat { |a:transport::Arc| a.left }
pub open spec fn right() -> spec_fn(transport::Arc)->nat { |a:transport::Arc| a.right }

pub proof fn original_scaled_mass(
    arcs:Seq<transport::Arc>, mul:nat, index:spec_fn(transport::Arc)->nat, i:nat,
)
    requires forall|a:transport::Arc,n:nat| #[trigger] index(transport::Arc { weight:n, ..a })==index(a),
    ensures
        transport::arc_mass(scale_arcs(arcs,mul),index,i)==mul*transport::arc_mass(arcs,index,i),
    decreases arcs.len(),
{
    let scaled=scale_arcs(arcs,mul);
    if arcs.len()>0 {
        let before=arcs.drop_last();
        let a=arcs.last();
        original_scaled_mass(before,mul,index,i);
        assert(scaled.drop_last() =~= scale_arcs(before,mul));
        assert(scaled.last()==transport::Arc {weight:mul*a.weight,..a});
        assert(index(scaled.last())==index(a));
        let n=transport::arc_mass(before,index,i);
        let nscaled=transport::arc_mass(scale_arcs(before,mul),index,i);
        let w=if index(a)==i {a.weight} else {0nat};
        let u=if index(a)==i {mul*a.weight} else {0nat};
        assert(transport::arc_mass(arcs,index,i)==n+w);
        assert(transport::arc_mass(scaled,index,i)==nscaled+u);
        assert(u==mul*w) by(nonlinear_arith)
            requires u==if index(a)==i {mul*a.weight} else {0nat}, w==if index(a)==i {a.weight} else {0nat};
        assert(mul*(n+w)==mul*n+u) by(nonlinear_arith) requires u==mul*w;
    } else {
        assert(scaled.len()==0 && transport::arc_mass(scaled,index,i)==0 && transport::arc_mass(arcs,index,i)==0);
    }
}

pub proof fn original_roster_mass<T>(rows:transport::Weighted<T>, mul:nat, score:spec_fn(T)->nat)
    ensures transport::weighted(scale_roster(rows,mul),score)==mul*transport::weighted(rows,score),
    decreases rows.len(),
{
    let scaled=scale_roster(rows,mul);
    if rows.len()>0 {
        let before=rows.drop_last();
        let (v,w)=rows.last();
        original_roster_mass(before,mul,score);
        assert(scaled.drop_last() =~= scale_roster(before,mul));
        assert(scaled.last()==(v,mul*w));
        let n=transport::weighted(before,score);
        let k=transport::weighted(scale_roster(before,mul),score);
        assert(transport::weighted(rows,score)==n+w*score(v));
        assert(transport::weighted(scaled,score)==k+(mul*w)*score(v));
        assert(mul*(n+w*score(v))==mul*n+(mul*w)*score(v)) by(nonlinear_arith);
    } else {
        assert(scaled.len()==0 && transport::weighted(scaled,score)==0 && transport::weighted(rows,score)==0);
    }
}

pub struct Scales { pub lhs:nat, pub rhs:nat, pub joint:nat, pub width:nat }

pub open spec fn exact_original<L,R>(
    l:transport::Weighted<L>, r:transport::Weighted<R>, edges:Seq<Edge>, s:Scales,
) -> bool {
    let a=raw(edges);
    &&& s.lhs>0 && s.rhs>0 && s.joint>0 && s.width>0
    &&& s.lhs*transport::total(l)==s.width && s.rhs*transport::total(r)==s.width
    &&& s.joint*law::sum(a,|e:transport::Arc| e.weight)==s.width
    &&& forall|k:int| 0<=k<a.len() ==> (#[trigger] a[k]).left<l.len() && a[k].right<r.len()
    &&& forall|i:nat| i<l.len() ==> s.lhs*(#[trigger] l[i as int]).1
        ==s.joint*transport::arc_mass(a,left(),i)
    &&& forall|i:nat| i<r.len() ==> s.rhs*(#[trigger] r[i as int]).1
        ==s.joint*transport::arc_mass(a,right(),i)
}

proof fn balanced_scale<T>(
    rows:transport::Weighted<T>, arcs:Seq<transport::Arc>, own:nat, joint:nat, index:spec_fn(transport::Arc)->nat,
)
    requires forall|a:transport::Arc,n:nat| #[trigger] index(transport::Arc { weight:n, ..a })==index(a),
        forall|k:int| 0<=k<arcs.len() ==> index(#[trigger] arcs[k])<rows.len(),
        forall|i:nat| i<rows.len() ==> own*(#[trigger] rows[i as int]).1==joint*transport::arc_mass(arcs,index,i),
    ensures transport::balanced(scale_roster(rows,own),scale_arcs(arcs,joint),index),
{
    let column=scale_roster(rows,own);
    let scaled=scale_arcs(arcs,joint);
    assert forall|k:int| 0<=k<scaled.len() implies index(#[trigger] scaled[k])<column.len() by {
        assert(scaled[k]==transport::Arc {weight:joint*arcs[k].weight,..arcs[k]});
    }
    assert forall|i:nat| i<column.len() implies #[trigger] transport::arc_mass(scaled,index,i)==column[i as int].1 by {
        original_scaled_mass(arcs,joint,index,i);
        assert(column[i as int].1==own*rows[i as int].1);
    }
}

pub proof fn normalized_original<L,R>(
    l:transport::Weighted<L>, r:transport::Weighted<R>, edges:Seq<Edge>, mask:Mask, s:Scales,
    score_left:spec_fn(L)->nat, score_right:spec_fn(R)->nat,
)
    requires exact_original(l,r,edges,s),
    ensures ({
        let same=scale_arcs(raw(credited(mask,edges)),s.joint);
        let lcol=scale_roster(l,s.lhs);
        let rcol=scale_roster(r,s.rhs);
        &&& transport::exact_transport(lcol,rcol,same)
        &&& transport::total(lcol)==s.width && transport::total(rcol)==s.width
        &&& law::sum(same,transport::edge_score(lcol,left(),score_left))==s.lhs*transport::weighted(l,score_left)
        &&& law::sum(same,transport::edge_score(rcol,right(),score_right))==s.rhs*transport::weighted(r,score_right)
    }),
{
    let a=raw(edges);
    let same=scale_arcs(raw(credited(mask,edges)),s.joint);
    let lcol=scale_roster(l,s.lhs);
    let rcol=scale_roster(r,s.rhs);
    original_edges(mask,edges);
    balanced_scale(l,a,s.lhs,s.joint,left());
    balanced_scale(r,a,s.rhs,s.joint,right());
    let il=|a:transport::Arc| a.left;
    let ir=|a:transport::Arc| a.right;
    assert(left() =~= il);
    assert(right() =~= ir);
    original_roster_mass(l,s.lhs,score_left);
    original_roster_mass(r,s.rhs,score_right);
    original_roster_mass(l,s.lhs,|_:L| 1nat);
    original_roster_mass(r,s.rhs,|_:R| 1nat);
    transport::marginal(lcol,same,left(),score_left);
    transport::marginal(rcol,same,right(),score_right);
}

// The legacy branch evaluates its exact original child/reserve after the
// detached timing adapter erases unsupported continuation nominations.
pub open spec fn branch(mask:Mask, edges:Seq<Edge>, factor:nat) -> optimum::Action {
    optimum::Action {
        factor,
        arcs:credited(mask,edges).map_values(|e:Edge| optimum::Arc {child:e.child,weight:e.arc.weight,timely:true}),
    }
}

pub open spec fn contribution(mask:Mask,e:Edge,reserves:Seq<nat>) -> nat {
    if allowed(mask,e) && e.child.is_some() {e.arc.weight*reserves[e.child.unwrap() as int]} else {0}
}

pub proof fn original_reserve(mask:Mask,edges:Seq<Edge>,factor:nat,reserves:Seq<nat>)
    ensures optimum::raw_mass(branch(mask,edges,factor))==law::sum(raw(edges),|e:transport::Arc| e.weight),
        law::sum(branch(mask,edges,factor).arcs,|a:optimum::Arc| optimum::contribution(a,reserves))
            ==law::sum(edges,|e:Edge| contribution(mask,e,reserves)),
        optimum::credit(branch(mask,edges,factor),reserves)
            ==factor*law::sum(edges,|e:Edge| contribution(mask,e,reserves)),
    decreases edges.len(),
{
    if edges.len()>0 {
        let prev=edges.drop_last();
        original_reserve(mask,prev,factor,reserves);
        assert(branch(mask,edges,factor).arcs.drop_last() =~= branch(mask,prev,factor).arcs);
        assert(raw(edges).drop_last() =~= raw(prev));
        let e=edges.last();
        assert(raw(edges).last()==e.arc);
        let c=branch(mask,edges,factor).arcs.last();
        assert(c.weight==e.arc.weight && c.child==erase(mask,e).child && c.timely);
        assert(optimum::contribution(c,reserves)==contribution(mask,e,reserves));
        let raw_total=law::sum(edges,|e:Edge| contribution(mask,e,reserves));
        assert(law::sum(branch(mask,edges,factor).arcs,|a:optimum::Arc| optimum::contribution(a,reserves))==raw_total);
    } else {
        assert(branch(mask,edges,factor).arcs.len()==0 && raw(edges).len()==0);
    }
}

pub open spec fn depth_ordered<A>(graph:Seq<optimum::Node<A>>) -> bool {
    forall|i:int,j:int| 0<=i<=j<graph.len() ==> (#[trigger] graph[i]).depth<=(#[trigger] graph[j]).depth
}

pub proof fn qualified_child<L,R,A>(
    l:transport::Weighted<L>, r:transport::Weighted<R>, edges:Seq<Edge>, mask:Mask, s:Scales,
    graph:Seq<optimum::Node<A>>, node:nat, reserves:Seq<nat>, support:spec_fn(L,R,nat)->bool,
)
    requires node<graph.len(), exact_original(l,r,edges,s),
        mask.left.len()==l.len(), mask.right.len()==r.len(),
        forall|i:int| 0<=i<edges.len() && allowed(mask,#[trigger] edges[i]) && edges[i].child.is_some() ==> ({
            let e=edges[i]; let child=e.child.unwrap();
            &&& child<graph.len() && graph[child as int].depth+1==graph[node as int].depth
            &&& support(transport::at(l,e.arc.left),transport::at(r,e.arc.right),child)
        }),
    ensures depth_ordered(graph) ==> optimum::normal(graph,node,branch(mask,edges,s.joint),s.width),
        forall|i:int| 0<=i<branch(mask,edges,s.joint).arcs.len()
            && (#[trigger] branch(mask,edges,s.joint).arcs[i]).child.is_some() ==> ({
                let c=branch(mask,edges,s.joint).arcs[i].child.unwrap();
                c<graph.len() && graph[c as int].depth+1==graph[node as int].depth
            }),
        optimum::credit(branch(mask,edges,s.joint),reserves)
            ==s.joint*law::sum(edges,|e:Edge| contribution(mask,e,reserves)),
        forall|i:int| 0<=i<edges.len() && contribution(mask,#[trigger] edges[i],reserves)>0 ==> ({
            let e=edges[i]; let child=e.child.unwrap();
            &&& mask.left[e.arc.left as int] && mask.right[e.arc.right as int]
            &&& child<graph.len() && graph[child as int].depth+1==graph[node as int].depth
            &&& support(transport::at(l,e.arc.left),transport::at(r,e.arc.right),child)
        }),
{
    original_edges(mask,edges);
    original_reserve(mask,edges,s.joint,reserves);
    let action=branch(mask,edges,s.joint);
    assert forall|i:int| 0<=i<action.arcs.len() && (#[trigger] action.arcs[i]).child.is_some() implies ({
        let child=action.arcs[i].child.unwrap();
        child<graph.len() && graph[child as int].depth+1==graph[node as int].depth
    }) by {
        let e=edges[i];
        let child=action.arcs[i].child.unwrap();
        assert(action.arcs[i].child==erase(mask,e).child);
        assert(allowed(mask,e) && e.child.is_some());
        assert(child==e.child.unwrap());
    }
    if depth_ordered(graph) {
        assert forall|i:int| 0<=i<action.arcs.len() && (#[trigger] action.arcs[i]).child.is_some() implies ({
            let child=action.arcs[i].child.unwrap();
            child<node && graph[child as int].depth+1==graph[node as int].depth
        }) by {
            let child=action.arcs[i].child.unwrap();
            if child>=node {
                assert(graph[node as int].depth<=graph[child as int].depth);
            }
        }
    }
    assert forall|i:int| 0<=i<edges.len() && contribution(mask,#[trigger] edges[i],reserves)>0 implies ({
        let e=edges[i]; let child=e.child.unwrap();
        &&& mask.left[e.arc.left as int] && mask.right[e.arc.right as int]
        &&& child<graph.len() && graph[child as int].depth+1==graph[node as int].depth
        &&& support(transport::at(l,e.arc.left),transport::at(r,e.arc.right),child)
    }) by { assert(allowed(mask,edges[i]) && edges[i].child.is_some()); }
}

pub proof fn distinct_occurrence(mask:Mask, denied:Edge, qualified:Edge, reserves:Seq<nat>)
    requires denied.arc.left<mask.left.len(), !mask.left[denied.arc.left as int],
        allowed(mask,qualified),
    ensures erase(mask,denied).child.is_none(), contribution(mask,denied,reserves)==0,
        erase(mask,qualified)==qualified,
{}

} // verus!
