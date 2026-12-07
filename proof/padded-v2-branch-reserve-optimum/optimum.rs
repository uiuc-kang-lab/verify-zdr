//! Optimize the qualified finite release branch graph, holding its scope fixed.
use crate::adaptive_law as law;
use vstd::prelude::*;

verus! {

pub enum Mode {
    Missing,
    SelectedStop,
    ActionMinimum,
}

#[verifier::reject_recursive_types(A)]
pub struct Node<A> {
    pub depth: nat,
    pub mode: Mode,
    // A selected-action audit supplies a singleton. An all-action audit
    // supplies the exact original authorized registry at this public view.
    pub actions: Seq<A>,
}

pub struct Arc {
    pub child: Option<nat>,
    pub weight: nat,
    pub timely: bool,
}

pub struct Action {
    pub factor: nat,
    pub arcs: Seq<Arc>,
}

pub type Plan<A> = spec_fn(nat,A)->Action;

pub open spec fn raw_mass(action:Action) -> nat {
    law::sum(action.arcs,|e:Arc| e.weight)
}

pub open spec fn contribution(edge:Arc,reserves:Seq<nat>) -> nat {
    if edge.timely && edge.child.is_some() {edge.weight*reserves[edge.child.unwrap() as int]} else {0}
}

pub open spec fn credit(action:Action,reserves:Seq<nat>) -> nat {
    action.factor*law::sum(action.arcs,|e:Arc| contribution(e,reserves))
}

pub open spec fn use_actions<A>(node:Node<A>) -> bool {
    node.depth>0 && node.mode is ActionMinimum
}

pub open spec fn for_action<A>(graph:Seq<Node<A>>,i:nat,act:A) -> bool {
    i<graph.len() && use_actions(graph[i as int]) && graph[i as int].actions.contains(act)
}

pub open spec fn normal<A>(g:Seq<Node<A>>,i:nat,action:Action,width:nat) -> bool {
    &&& action.factor>0 && action.factor*raw_mass(action)==width
    &&& forall|j:int| 0<=j<action.arcs.len() && (#[trigger] action.arcs[j]).child.is_some() ==> ({
        let c=action.arcs[j].child.unwrap();
        c<i && g[c as int].depth+1==g[i as int].depth
    })
}

pub open spec fn feasible<A>(graph:Seq<Node<A>>,plan:Plan<A>,width:nat) -> bool {
    forall|i:nat,a:A| for_action(graph,i,a) ==> normal(graph,i,#[trigger] plan(i,a),width)
}

pub open spec fn min_score<A>(actions:Seq<A>,score:spec_fn(A)->nat) -> nat
    decreases actions.len(),
{
    if actions.len()==0 {0}
    else if actions.len()==1 {score(actions.last())}
    else {
        let before=min_score(actions.drop_last(),score);
        let last=score(actions.last());
        if before<=last {before} else {last}
    }
}

pub open spec fn node_score<A>(node:Node<A>, plan:Plan<A>, i:nat,width:nat,reserves:Seq<nat>) -> nat {
    if node.depth==0 {1}
    else {
        match node.mode {
            Mode::Missing=>0,
            Mode::SelectedStop=>law::volume(width,node.depth),
            Mode::ActionMinimum=>min_score(node.actions,|a:A| credit(plan(i,a),reserves)),
        }
    }
}

pub open spec fn replay<A>(graph:Seq<Node<A>>,plan:Plan<A>,width:nat,steps:nat) -> Seq<nat>
    decreases steps,
{
    if steps==0 {seq![]}
    else {
        let i=(steps-1) as nat;
        let before=replay(graph,plan,width,i);
        before.push(node_score(graph[i as int],plan,i,width,before))
    }
}

pub open spec fn vector_le(left:Seq<nat>,right:Seq<nat>) -> bool {
    &&& left.len()==right.len()
    &&& forall|i:int| 0<=i<left.len() ==> (#[trigger] left[i])<=right[i]
}

proof fn arc_monotone(edge:Arc,small:Seq<nat>,large:Seq<nat>)
    requires vector_le(small,large), edge.child.is_some() ==> edge.child.unwrap()<small.len(),
    ensures contribution(edge,small)<=contribution(edge,large),
{
    if edge.timely && edge.child.is_some() {
        let c=edge.child.unwrap() as int;
        let a=small[c];
        let b=large[c];
        assert(a<=b);
        assert(edge.weight*a<=edge.weight*b) by(nonlinear_arith) requires a<=b;
    }
}

pub proof fn sum_monotone<T>(rows:Seq<T>,l:spec_fn(T)->nat,r:spec_fn(T)->nat)
    requires forall|i:int| 0<=i<rows.len() ==> l(#[trigger] rows[i])<=r(rows[i]),
    ensures law::sum(rows,l)<=law::sum(rows,r),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();
        assert forall|i:int| 0<=i<prev.len() implies l(#[trigger] prev[i])<=r(prev[i]) by {
            assert(prev[i]==rows[i]);
        }
        sum_monotone(prev,l,r);
        assert(rows.last()==rows[rows.len()-1]);
    }
}

pub proof fn action_monotone(action:Action,small:Seq<nat>,large:Seq<nat>)
    requires vector_le(small,large),
        forall|j:int| 0<=j<action.arcs.len() && (#[trigger] action.arcs[j]).child.is_some()
            ==> action.arcs[j].child.unwrap()<small.len(),
    ensures credit(action,small)<=credit(action,large),
{
    let l=|e:Arc| contribution(e,small);
    let r=|e:Arc| contribution(e,large);
    assert forall|j:int| 0<=j<action.arcs.len() implies l(#[trigger] action.arcs[j])<=r(action.arcs[j]) by {
        arc_monotone(action.arcs[j],small,large);
    }
    sum_monotone(action.arcs,l,r);
    assert(action.factor*law::sum(action.arcs,l)<=action.factor*law::sum(action.arcs,r))
        by(nonlinear_arith) requires law::sum(action.arcs,l)<=law::sum(action.arcs,r);
}

pub proof fn minimum_monotone<A>(actions:Seq<A>,small:spec_fn(A)->nat,large:spec_fn(A)->nat)
    requires forall|i:int| 0<=i<actions.len() ==> small(#[trigger] actions[i])<=large(actions[i]),
    ensures min_score(actions,small)<=min_score(actions,large),
    decreases actions.len(),
{
    if actions.len()>1 {
        let prev=actions.drop_last();
        assert forall|i:int| 0<=i<prev.len() implies small(#[trigger] prev[i])<=large(prev[i]) by {
            assert(prev[i]==actions[i]);
        }
        minimum_monotone(prev,small,large);
    }
    if actions.len()>0 {
        assert(actions.last()==actions[actions.len()-1]);
    }
}

pub proof fn minimum_at_action<A>(actions:Seq<A>,score:spec_fn(A)->nat,at:int)
    requires 0<=at<actions.len(),
    ensures min_score(actions,score)<=score(actions[at]),
    decreases actions.len(),
{
    if at==actions.len()-1 {
        assert(actions[at]==actions.last());
    } else {
        let prev=actions.drop_last();
        assert(prev[at]==actions[at]);
        minimum_at_action(prev,score,at);
    }
}

proof fn minimum_bound<A>(actions:Seq<A>,score:spec_fn(A)->nat,cap:nat)
    requires forall|i:int| 0<=i<actions.len() ==> score(#[trigger] actions[i])<=cap,
    ensures min_score(actions,score)<=cap,
{
    if actions.len()>0 {
        assert(actions.last()==actions[actions.len()-1]);
    }
}

pub proof fn replay_length<A>(g:Seq<Node<A>>,p:Plan<A>,width:nat,steps:nat)
    ensures replay(g,p,width,steps).len()==steps,
    decreases steps,
{
    if steps>0 { replay_length(g,p,width,(steps-1) as nat); }
}

pub open spec fn active(edge:Arc) -> bool {
    edge.timely && edge.child.is_some()
}

pub open spec fn coefficient(action:Action,c:nat) -> nat {
    action.factor*law::sum(action.arcs,|e:Arc| if active(e) && e.child==Some(c) {e.weight} else {0})
}

pub open spec fn prefix_credit(action:Action,reserves:Seq<nat>,length:nat) -> nat {
    action.factor*law::sum(action.arcs,|e:Arc|
        if active(e) && e.child.unwrap()<length {contribution(e,reserves)} else {0})
}

pub open spec fn dot(action:Action,reserves:Seq<nat>,length:nat) -> nat
    decreases length,
{
    if length==0 {0}
    else {
        let k=(length-1) as nat;
        dot(action,reserves,k)+coefficient(action,k)*reserves[k as int]
    }
}

proof fn sum_scope_split(arcs:Seq<Arc>,reserves:Seq<nat>,k:nat)
    requires k<reserves.len(),
    ensures ({
        let lo=|e:Arc| if active(e) && e.child.unwrap()<k {contribution(e,reserves)} else {0};
        let hi=|e:Arc| if active(e) && e.child.unwrap()<k+1 {contribution(e,reserves)} else {0};
        let cnt=|e:Arc| if active(e) && e.child==Some(k) {e.weight} else {0};
        law::sum(arcs,hi)==law::sum(arcs,lo)+law::sum(arcs,cnt)*reserves[k as int]
    }),
    decreases arcs.len(),
{
    let lo=|e:Arc| if active(e) && e.child.unwrap()<k {contribution(e,reserves)} else {0};
    let hi=|e:Arc| if active(e) && e.child.unwrap()<k+1 {contribution(e,reserves)} else {0};
    let cnt=|e:Arc| if active(e) && e.child==Some(k) {e.weight} else {0};
    let value=reserves[k as int];
    if arcs.len()>0 {
        let prev=arcs.drop_last();
        let last=arcs.last();
        sum_scope_split(prev,reserves,k);
        let a=law::sum(prev,lo);
        let b=law::sum(prev,hi);
        let old=law::sum(prev,cnt);
        let new=law::sum(arcs,cnt);
        assert(hi(last)==lo(last)+cnt(last)*value) by {
            if active(last) && last.child==Some(k) {
                assert(hi(last)==last.weight*value);
            } else {
                assert(hi(last)==lo(last));
                assert(0nat*value==0) by(nonlinear_arith);
            }
        }
        assert(b+hi(last)==a+lo(last)+new*value) by(nonlinear_arith)
            requires b==a+old*value, hi(last)==lo(last)+cnt(last)*value, new==old+cnt(last);
    } else {
        assert(0nat*value==0) by(nonlinear_arith);
    }
}

proof fn prefix_to_dot(action:Action,reserves:Seq<nat>,length:nat)
    requires length<=reserves.len(),
    ensures prefix_credit(action,reserves,length)==dot(action,reserves,length),
    decreases length,
{
    if length>0 {
        let k=(length-1) as nat;
        let value=reserves[k as int];
        prefix_to_dot(action,reserves,k);
        sum_scope_split(action.arcs,reserves,k);
        let lo=|e:Arc| if active(e) && e.child.unwrap()<k {contribution(e,reserves)} else {0};
        let hi=|e:Arc| if active(e) && e.child.unwrap()<k+1 {contribution(e,reserves)} else {0};
        let cnt=|e:Arc| if active(e) && e.child==Some(k) {e.weight} else {0};
        let a=law::sum(action.arcs,lo);
        let b=law::sum(action.arcs,hi);
        let counts=law::sum(action.arcs,cnt);
        let scale=action.factor;
        assert(scale*b==scale*a+(scale*counts)*value) by(nonlinear_arith)
            requires b==a+counts*value;
    } else {
        let z=|_:Arc| 0nat;
        let local=|e:Arc| if active(e) && e.child.unwrap()<0 {contribution(e,reserves)} else {0};
        assert(local =~= z);
        sum_monotone(action.arcs,z,local);
        zero_sum(action.arcs);
        assert(action.factor*0nat==0) by(nonlinear_arith);
    }
}

proof fn zero_sum<T>(rows:Seq<T>)
    ensures law::sum(rows,|_:T| 0nat)==0,
    decreases rows.len(),
{
    if rows.len()>0 {zero_sum(rows.drop_last());}
}

pub proof fn release_credit_is_dot(action:Action,reserves:Seq<nat>)
    requires forall|i:int| 0<=i<action.arcs.len() && (#[trigger] action.arcs[i]).child.is_some()
        ==> action.arcs[i].child.unwrap()<reserves.len(),
    ensures credit(action,reserves)==dot(action,reserves,reserves.len()),
{
    let k=reserves.len();
    let partial=|e:Arc| if active(e) && e.child.unwrap()<k {contribution(e,reserves)} else {0};
    let complete=|e:Arc| contribution(e,reserves);
    assert forall|i:int| 0<=i<action.arcs.len() implies
        partial(#[trigger] action.arcs[i])==complete(action.arcs[i]) by {}
    sum_monotone(action.arcs,partial,complete);
    sum_monotone(action.arcs,complete,partial);
    prefix_to_dot(action,reserves,k);
}

proof fn dot_monotone(chosen:Action,alternative:Action,reserves:Seq<nat>,length:nat)
    requires length<=reserves.len(),
        forall|c:nat| c<length ==> #[trigger] coefficient(alternative,c)<=coefficient(chosen,c),
    ensures dot(alternative,reserves,length)<=dot(chosen,reserves,length),
    decreases length,
{
    if length>0 {
        let k=(length-1) as nat;
        dot_monotone(chosen,alternative,reserves,k);
        let value=reserves[k as int];
        let lo=coefficient(alternative,k);
        let hi=coefficient(chosen,k);
        assert(lo<=hi);
        assert(lo*value<=hi*value) by(nonlinear_arith) requires lo<=hi;
    }
}

pub proof fn coefficient_dominance(chosen:Action,alternative:Action,reserves:Seq<nat>)
    requires forall|c:nat| c<reserves.len() ==> #[trigger] coefficient(alternative,c)<=coefficient(chosen,c),
        forall|i:int| 0<=i<chosen.arcs.len() && (#[trigger] chosen.arcs[i]).child.is_some()
            ==> chosen.arcs[i].child.unwrap()<reserves.len(),
        forall|i:int| 0<=i<alternative.arcs.len() && (#[trigger] alternative.arcs[i]).child.is_some()
            ==> alternative.arcs[i].child.unwrap()<reserves.len(),
    ensures credit(alternative,reserves)<=credit(chosen,reserves),
{
    release_credit_is_dot(chosen,reserves);
    release_credit_is_dot(alternative,reserves);
    dot_monotone(chosen,alternative,reserves,reserves.len());
}

// pointwise comparison at the selected plan's own child vector suffices.
// It does not require a single action pairing to win on every other vector.
pub open spec fn optimal_locals<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>,width:nat) -> bool {
    forall|i:nat,a:A| for_action(g,i,a) ==> ({
        let r=replay(g,chosen,width,i);
        credit(#[trigger] alternative(i,a),r)<=credit(chosen(i,a),r)
    })
}

pub open spec fn dominates_vectors<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>) -> bool {
    forall|i:nat,a:A,r:Seq<nat>| for_action(g,i,a) && r.len()==i ==>
        #[trigger] credit(alternative(i,a),r)<=credit(chosen(i,a),r)
}

pub open spec fn dominates_coefficients<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>) -> bool {
    forall|i:nat,a:A,c:nat| for_action(g,i,a) && c<i ==>
        #[trigger] coefficient(alternative(i,a),c)<=coefficient(chosen(i,a),c)
}

pub proof fn coefficients_dominate_all_vectors<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>,width:nat)
    requires feasible(g,chosen,width),feasible(g,alternative,width),dominates_coefficients(g,chosen,alternative),
    ensures dominates_vectors(g,chosen,alternative),
{
    assert forall|i:nat,a:A,r:Seq<nat>| for_action(g,i,a) && r.len()==i implies
        #[trigger] credit(alternative(i,a),r)<=credit(chosen(i,a),r) by {
        assert(normal(g,i,chosen(i,a),width) && normal(g,i,alternative(i,a),width));
        coefficient_dominance(chosen(i,a),alternative(i,a),r);
    }
}

pub proof fn vector_dominance_implies_local<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>,width:nat)
    requires dominates_vectors(g,chosen,alternative),
    ensures optimal_locals(g,chosen,alternative,width),
{
    assert forall|i:nat,a:A| for_action(g,i,a) implies ({
        let r=replay(g,chosen,width,i);
        credit(#[trigger] alternative(i,a),r)<=credit(chosen(i,a),r)
    }) by {
        replay_length(g,chosen,width,i);
        assert(credit(alternative(i,a),replay(g,chosen,width,i))<=credit(chosen(i,a),replay(g,chosen,width,i)));
    }
}

proof fn next_is_optimal<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>,width:nat,i:nat,small:Seq<nat>)
    requires i<g.len(), feasible(g,alternative,width), optimal_locals(g,chosen,alternative,width),
        vector_le(small,replay(g,chosen,width,i)),
    ensures node_score(g[i as int],alternative,i,width,small)
        <=node_score(g[i as int],chosen,i,width,replay(g,chosen,width,i)),
{
    let large=replay(g,chosen,width,i);
    replay_length(g,chosen,width,i);
    let node=g[i as int];
    if use_actions(node) {
        let l=|a:A| credit(alternative(i,a),small);
        let r=|a:A| credit(chosen(i,a),large);
        assert forall|j:int| 0<=j<node.actions.len() implies l(#[trigger] node.actions[j])<=r(node.actions[j]) by {
            let a=node.actions[j];
            assert(for_action(g,i,a));
            let action=alternative(i,a);
            assert(normal(g,i,action,width));
            action_monotone(action,small,large);
            assert(credit(action,large)<=credit(chosen(i,a),large));
        }
        minimum_monotone(node.actions,l,r);
    }
}

pub proof fn optimum_for_alternative<A>(g:Seq<Node<A>>,chosen:Plan<A>,alternative:Plan<A>,width:nat,steps:nat)
    requires steps<=g.len(), feasible(g,chosen,width), feasible(g,alternative,width),
        optimal_locals(g,chosen,alternative,width),
    ensures vector_le(replay(g,alternative,width,steps),replay(g,chosen,width,steps)),
    decreases steps,
{
    if steps>0 {
        let i=(steps-1) as nat;
        let low=replay(g,alternative,width,i);
        let high=replay(g,chosen,width,i);
        optimum_for_alternative(g,chosen,alternative,width,i);
        replay_length(g,chosen,width,i);
        next_is_optimal(g,chosen,alternative,width,i,low);
        let l=replay(g,alternative,width,steps);
        let r=replay(g,chosen,width,steps);
        assert forall|j:int| 0<=j<l.len() implies #[trigger] l[j]<=r[j] by {
            if j<i { assert(l[j]==low[j] && r[j]==high[j]); }
        }
    }
}

pub open spec fn wins_at_children<A>(g:Seq<Node<A>>,chosen:Plan<A>,legal:spec_fn(nat,A,Action)->bool,width:nat) -> bool {
    forall|i:nat,a:A,b:Action| for_action(g,i,a) && #[trigger] legal(i,a,b) ==>
        credit(b,replay(g,chosen,width,i))<=credit(chosen(i,a),replay(g,chosen,width,i))
}

pub open spec fn available<A>(g:Seq<Node<A>>,plan:Plan<A>,legal:spec_fn(nat,A,Action)->bool) -> bool {
    forall|i:nat,a:A| for_action(g,i,a) ==> #[trigger] legal(i,a,plan(i,a))
}

// The feasible class is tied to the original marginals and eligibility by
// the caller; the optimum is over that class and this original graph.
pub proof fn optimum_in_class<A>(g:Seq<Node<A>>,chosen:Plan<A>,legal:spec_fn(nat,A,Action)->bool,width:nat)
    requires width>0, feasible(g,chosen,width), available(g,chosen,legal), wins_at_children(g,chosen,legal,width),
    ensures available(g,chosen,legal),
        forall|other:Plan<A>| feasible(g,other,width) && #[trigger] available(g,other,legal)
            ==> vector_le(replay(g,other,width,g.len()),replay(g,chosen,width,g.len())),
{
    assert forall|other:Plan<A>| feasible(g,other,width) && #[trigger] available(g,other,legal)
        implies vector_le(replay(g,other,width,g.len()),replay(g,chosen,width,g.len())) by {
        assert forall|i:nat,a:A| for_action(g,i,a) implies ({
            let r=replay(g,chosen,width,i);
            credit(#[trigger] other(i,a),r)<=credit(chosen(i,a),r)
        }) by {
            assert(legal(i,a,other(i,a)));
        }
        optimum_for_alternative(g,chosen,other,width,g.len());
    }
}

pub proof fn boundary_modes<A>(node:Node<A>,plan:Plan<A>,i:nat,width:nat,reserves:Seq<nat>)
    ensures node.depth==0 ==> node_score(node,plan,i,width,reserves)==1,
        node.depth>0 && node.mode is Missing ==> node_score(node,plan,i,width,reserves)==0,
        node.depth>0 && node.mode is SelectedStop ==> node_score(node,plan,i,width,reserves)==law::volume(width,node.depth),
        use_actions(node) && node.actions.len()==0 ==> node_score(node,plan,i,width,reserves)==0,
        use_actions(node) && node.actions.len()==1 ==> node_score(node,plan,i,width,reserves)
            ==credit(plan(i,node.actions[0]),reserves),
{}

pub proof fn blocked_or_missing_credit_zero(edge:Arc,reserves:Seq<nat>)
    requires !edge.timely || edge.child.is_none(),
    ensures contribution(edge,reserves)==0,
{}

proof fn sum_scaling<T>(items:Seq<T>,score:spec_fn(T)->nat,multiplier:nat)
    ensures law::sum(items,|x:T| score(x)*multiplier)==law::sum(items,score)*multiplier,
    decreases items.len(),
{
    let scaled=|x:T| score(x)*multiplier;
    if items.len()>0 {
        let prev=items.drop_last();
        sum_scaling(prev,score,multiplier);
        let base=law::sum(prev,score);
        let x=score(items.last());
        let total=law::sum(items,score);
        assert(total*multiplier==base*multiplier+x*multiplier) by(nonlinear_arith)
            requires total==base+x;
    } else {
        assert(0nat*multiplier==0) by(nonlinear_arith);
    }
}

pub proof fn action_volume_cap<A>(g:Seq<Node<A>>,i:nat,action:Action,width:nat,reserves:Seq<nat>)
    requires i<g.len(), g[i as int].depth>0, reserves.len()==i,normal(g,i,action,width),
        forall|j:int| 0<=j<reserves.len() ==> (#[trigger] reserves[j])<=law::volume(width,g[j].depth),
    ensures credit(action,reserves)<=law::volume(width,g[i as int].depth),
{
    let depth=g[i as int].depth;
    let future=law::volume(width,(depth-1) as nat);
    let l=|e:Arc| contribution(e,reserves);
    let weight=|e:Arc| e.weight;
    let r=|e:Arc| weight(e)*future;
    assert forall|j:int| 0<=j<action.arcs.len() implies l(#[trigger] action.arcs[j])<=r(action.arcs[j]) by {
        let e=action.arcs[j];
        if e.timely && e.child.is_some() {
            let c=e.child.unwrap() as int;
            let child=reserves[c];
            assert(child<=future);
            assert(e.weight*child<=e.weight*future) by(nonlinear_arith) requires child<=future;
        }
    }
    sum_monotone(action.arcs,l,r);
    sum_scaling(action.arcs,weight,future);
    let scored=law::sum(action.arcs,l);
    let m=raw_mass(action);
    let f=action.factor;
    assert(f*scored<=width*future) by(nonlinear_arith) requires scored<=m*future, f*m==width;
}

pub proof fn replay_volume_cap<A>(g:Seq<Node<A>>,plan:Plan<A>,width:nat,steps:nat)
    requires steps<=g.len(), feasible(g,plan,width),
    ensures forall|j:int| 0<=j<steps ==> (#[trigger] replay(g,plan,width,steps)[j])<=law::volume(width,g[j].depth),
    decreases steps,
{
    if steps>0 {
        let i=(steps-1) as nat;
        let prefix=replay(g,plan,width,i);
        replay_length(g,plan,width,i);
        replay_volume_cap(g,plan,width,i);
        let node=g[i as int];
        let cap=law::volume(width,node.depth);
        if use_actions(node) {
            let score=|a:A| credit(plan(i,a),prefix);
            assert forall|j:int| 0<=j<node.actions.len() implies score(#[trigger] node.actions[j])<=cap by {
                let a=node.actions[j];
                assert(for_action(g,i,a));
                assert(normal(g,i,plan(i,a),width));
                action_volume_cap(g,i,plan(i,a),width,prefix);
            }
            minimum_bound(node.actions,score,cap);
        }
        assert(node_score(node,plan,i,width,prefix)<=cap);
        assert forall|j:int| 0<=j<steps implies (#[trigger] replay(g,plan,width,steps)[j])<=law::volume(width,g[j].depth) by {
            if j<i {
                assert(replay(g,plan,width,steps)[j]==prefix[j]);
            }
        }
    }
}

pub open spec fn root_limit(root:Option<nat>,authorized:bool,reserves:Seq<nat>) -> nat {
    if authorized && root.is_some() {reserves[root.unwrap() as int]} else {0}
}

pub proof fn root_monotone(root:Option<nat>,authorized:bool,small:Seq<nat>,large:Seq<nat>)
    requires vector_le(small,large), root.is_some() ==> root.unwrap()<small.len(),
    ensures root_limit(root,authorized,small)<=root_limit(root,authorized,large),
        !authorized || root.is_none() ==> root_limit(root,authorized,small)==0,
{}

pub struct Root {
    pub node: Option<nat>,
    pub authorized: bool,
    pub weight: nat,
}

pub open spec fn root_mass(roots:Seq<Root>,reserves:Seq<nat>) -> nat {
    law::sum(roots,|r:Root| r.weight*root_limit(r.node,r.authorized,reserves))
}

pub proof fn original_root_weights_monotone(roots:Seq<Root>,small:Seq<nat>,large:Seq<nat>)
    requires vector_le(small,large), forall|j:int| 0<=j<roots.len() && (#[trigger] roots[j]).node.is_some()
        ==> roots[j].node.unwrap()<small.len(),
    ensures root_mass(roots,small)<=root_mass(roots,large),
{
    let l=|r:Root| r.weight*root_limit(r.node,r.authorized,small);
    let u=|r:Root| r.weight*root_limit(r.node,r.authorized,large);
    assert forall|j:int| 0<=j<roots.len() implies l(#[trigger] roots[j])<=u(roots[j]) by {
        let r=roots[j];
        root_monotone(r.node,r.authorized,small,large);
        let a=root_limit(r.node,r.authorized,small);
        let b=root_limit(r.node,r.authorized,large);
        assert(r.weight*a<=r.weight*b) by(nonlinear_arith) requires a<=b;
    }
    sum_monotone(roots,l,u);
}

}
