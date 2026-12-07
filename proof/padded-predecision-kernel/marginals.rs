//! Instantiate the finite-law theorem on the existing stopped population's complete vote counts.
use vstd::prelude::*;
use confined_boundary::{finite_oracle as f,receipt_public_law as tv};
use crate::{header_overlap as hist,kernel as k,presence::{self,Row}};
verus! {
// A stopped row may carry the entire view and its own ballot at termination.
// This tag belongs in the view only when the policy actually learns the distinction.
pub enum Cut<P,S>{Reached(P),Stopped(S)}
pub open spec fn law<V>(rows:Seq<Row<V>>)->f::Law<Row<V>> decreases rows.len(){
    if rows.len()==0{seq![]}else{law(rows.drop_last()).push((rows.last(),rows.last().weight))}
}
proof fn votes<V>(rows:Seq<Row<V>>,vote:spec_fn(Row<V>)->bool)
    ensures k::yes(law(rows),vote)==presence::weighted(rows,vote),decreases rows.len(),
{
    if rows.len()>0{
        let p=law(rows.drop_last());let all=law(rows);
        votes(rows.drop_last(),vote);assert(all.drop_last() =~= p);assert(all.len()>0);
        assert(all.last()==(rows.last(),rows.last().weight));
    }
}
pub open spec fn ideal<V,C>(rows:Seq<Row<V>>,coins:f::Law<C>,view:spec_fn(Row<V>)->V,program:spec_fn(V,C)->bool)->nat{
    f::expectation(coins,|c:C|presence::weighted(rows,|t:Row<V>|program(view(t),c)))
}
proof fn old_score<V,C>(rows:Seq<Row<V>>,coins:f::Law<C>,view:spec_fn(Row<V>)->V,program:spec_fn(V,C)->bool)
    ensures ideal(rows,coins,view,program)==k::simulated(law(rows),view,coins,program),
{
    let a=|c:C|presence::weighted(rows,|t:Row<V>|program(view(t),c));
    let b=|c:C|k::yes(law(rows),|t:Row<V>|program(view(t),c));
    assert forall|c:C|#[trigger] a(c)==b(c) by{votes(rows,|t:Row<V>|program(view(t),c));}
    f::agree(coins,a,b);
}
pub proof fn complete_votes<P,S,C>(rows:Seq<Row<Cut<P,S>>>,coins:f::Law<C>,program:spec_fn(Cut<P,S>,C)->bool)
    ensures ({
        let w=f::weight(law(rows));let n=f::weight(coins);
        let l=|r:Row<Cut<P,S>>|r.left;let r=|r:Row<Cut<P,S>>|r.right;
        let p=hist::project(law(rows),l);let q=hist::project(law(rows),r);
        let al=presence::weighted(rows,|t:Row<Cut<P,S>>|t.actual_left)*w*n;
        let ar=presence::weighted(rows,|t:Row<Cut<P,S>>|t.actual_right)*w*n;
        let dl=k::gap(al,ideal(rows,coins,l,program)*w);
        let dr=k::gap(ar,ideal(rows,coins,r,program)*w);
        k::gap(al,ar)<=2*(if dl>=dr{dl}else{dr})+n*tv::excess_sum(p,q,p)
    }),
{
    let l=|r:Row<Cut<P,S>>|r.left;let r=|r:Row<Cut<P,S>>|r.right;
    let a=|t:Row<Cut<P,S>>|t.actual_left;let b=|t:Row<Cut<P,S>>|t.actual_right;
    votes(rows,a);votes(rows,b);old_score(rows,coins,l,program);old_score(rows,coins,r,program);
    k::margins(law(rows),law(rows),l,r,a,b,coins,program);
}
}
