//! All-action graph continuation credit for original paired execution kernels.
use crate::transfer as law;
use vstd::prelude::*;

verus! {

pub type Node<L,R,V> = law::Pair<L,R,V>;

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(A)]
pub struct Graph<L,R,V,A> {
    pub nodes: Set<(nat,Node<L,R,V>)>,
    pub roots: law::Distribution<Node<L,R,V>>,
    pub actions: spec_fn(V) -> Seq<A>,
    pub common: law::Next<Node<L,R,V>,A>,
    pub reserve: spec_fn(nat,Node<L,R,V>) -> real,
}

pub open spec fn ballot<L,R,V,A>(arm: law::Arm<L,R,V,A>, x: Node<L,R,V>) -> real {
    law::indicator((arm.left_test)(x.left) == (arm.right_test)(x.right))
}

pub open spec fn stop_ballot<L,R,V,A>(arm: law::Arm<L,R,V,A>, x: Node<L,R,V>) -> real {
    law::indicator((arm.left_test)(law::stopped(x.left)) == (arm.right_test)(law::stopped(x.right)))
}

pub open spec fn credited<L,R,V>(
    rows: law::Distribution<Node<L,R,V>>, common: law::Distribution<Node<L,R,V>>,
) -> bool {
    law::positive(common)
    && (common.len() == 0 || (forall|f: law::Probe<Node<L,R,V>>| #[trigger] law::expect(common,f)
        == law::expect(rows, |x: Node<L,R,V>| if x.matched { f(x) } else { 0real })))
}

pub open spec fn minimum<A>(xs: Seq<A>, score: law::Probe<A>, other: real) -> real
    decreases xs.len(),
{
    if xs.len() == 0 {
        other
    } else {
        let s = score(xs.last());
        let rest = minimum(xs.drop_last(),score,other);
        if s <= rest { s } else { rest }
    }
}

pub open spec fn child<L,R,V,A>(g: Graph<L,R,V,A>, i: nat, x: Node<L,R,V>, action: A) -> real {
    law::expect((g.common)(i,x,action), |y: Node<L,R,V>| (g.reserve)(i+1,y))
}

pub open spec fn recurrence<L,R,V,A>(
    g: Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, i: nat, x: Node<L,R,V>, end: nat,
) -> real {
    if i == end {
        ballot(arm,x)
    } else if x.left.stopped {
        stop_ballot(arm,x)
    } else {
        minimum((g.actions)(x.left.view), |a: A| child(g,i,x,a), stop_ballot(arm,x))
    }
}

pub open spec fn closed<L,R,V,A>(g: Graph<L,R,V,A>, i: nat, x: Node<L,R,V>, a: A) -> bool {
    law::on_support((g.common)(i,x,a),
        |y: Node<L,R,V>| y.matched && g.nodes.contains((i+1,y)))
}

pub open spec fn node_ok<L,R,V,A>(
    g: Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, i: nat, x: Node<L,R,V>, end: nat,
) -> bool {
    &&& i <= end
    &&& (arm.support)(i,x)
    &&& x.matched
    &&& law::agreed(x)
    &&& 0real <= (g.reserve)(i,x)
    &&& (g.reserve)(i,x) == recurrence(g,arm,i,x,end)
    &&& (forall|a: A| i < end && !x.left.stopped && (g.actions)(x.left.view).contains(a)
        ==> #[trigger] closed(g,i,x,a)
            && credited((arm.joint)(i,x,Some(a),Some(a)),(g.common)(i,x,a)))
}

// The explicit finite node registry contains every credited positive successor
// of every authorized action, regardless of the policy used in a particular run.
pub open spec fn graph_ok<L,R,V,A>(
    g: Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, end: nat,
) -> bool {
    &&& credited(arm.jd,g.roots)
    &&& law::on_support(g.roots, |x: Node<L,R,V>| x.matched && g.nodes.contains((0nat,x)))
    &&& (forall|i: nat, x: Node<L,R,V>| #[trigger] g.nodes.contains((i,x))
        ==> node_ok(g,arm,i,x,end))
}

pub open spec fn lawful<T,V,A>(policy: law::Policy<T,V,A>, tape: T, actions: spec_fn(V)->Seq<A>) -> bool {
    forall|view: V| #[trigger] policy(tape,view) matches Some(a) ==> actions(view).contains(a)
}

// These dummy certificate tests and retention values establish only the
// original normalized laws and their projected marginals. The graph
// separately scores the actual terminal tests, including disagreements.
pub open spec fn carrier<L,R,V,A>(arm: law::Arm<L,R,V,A>) -> law::Arm<L,R,V,A> {
    law::Arm {
        keep: |_: nat| 0real,
        initial_keep: 0real,
        left_test: |_: law::Run<L,V>| false,
        right_test: |_: law::Run<R,V>| false,
        ..arm
    }
}

pub open spec fn initial_reserve<L,R,V,A>(g: Graph<L,R,V,A>) -> real {
    law::expect(g.roots, |x: Node<L,R,V>| (g.reserve)(0,x))
}

pub open spec fn positive_at<S>(rows: law::Distribution<S>, child: S) -> bool {
    exists|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).0 == child && rows[j].1 > 0real
}

pub open spec fn common_path<L,R,V,A>(
    g: Graph<L,R,V,A>, nodes: Seq<Node<L,R,V>>, actions: Seq<A>,
) -> bool {
    &&& nodes.len() == actions.len()+1
    &&& positive_at(g.roots,nodes[0])
    &&& (forall|j: int| 0 <= j < actions.len() ==> ({
        let a = #[trigger] actions[j];
        let parent = nodes[j];
        &&& !parent.left.stopped
        &&& (g.actions)(parent.left.view).contains(a)
        &&& positive_at((g.common)(j as nat,parent,a),nodes[j+1])
    }))
}

pub proof fn every_reachable_registered<L,R,V,A>(
    g: Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, nodes: Seq<Node<L,R,V>>,
    actions: Seq<A>, i: nat, end: nat,
)
    requires graph_ok(g,arm,end), common_path(g,nodes,actions), i <= actions.len(), i <= end,
    ensures g.nodes.contains((i,nodes[i as int])),
    decreases i,
{
    if i == 0 {
        let j = choose|j: int| 0 <= j < g.roots.len() && (#[trigger] g.roots[j]).0 == nodes[0]
            && g.roots[j].1 > 0real;
        assert(g.nodes.contains((0nat,g.roots[j].0)));
    } else {
        let prev = (i-1) as nat;
        let parent = nodes[prev as int];
        let a = actions[prev as int];
        every_reachable_registered(g,arm,nodes,actions,prev,end);
        assert(node_ok(g,arm,prev,parent,end));
        assert(closed(g,prev,parent,a));
        let rows = (g.common)(prev,parent,a);
        let j = choose|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).0 == nodes[i as int]
            && rows[j].1 > 0real;
        assert(g.nodes.contains((i,rows[j].0)));
    }
}

proof fn minimum_bounds<A>(xs: Seq<A>, score: law::Probe<A>, other: real, a: A)
    ensures minimum(xs,score,other) <= other,
        xs.contains(a) ==> minimum(xs,score,other) <= score(a),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let tail = xs.drop_last();
        minimum_bounds(tail,score,other,a);
        if xs.contains(a) && xs.last() != a {
            let j = choose|j: int| 0 <= j < xs.len() && xs[j] == a;
            assert(tail.len()+1 == xs.len());
            assert(xs[xs.len()-1] == xs.last());
            assert(j < tail.len() && xs[j] == tail[j]);
            assert(tail.contains(a));
        }
    }
}

proof fn constant<S>(rows: law::Distribution<S>, c: real)
    ensures law::expect(rows, |_: S| c) == c*law::expect(rows,law::one()),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rest = rows.drop_last();
        constant(rest,c);
        let total = law::expect(rest,law::one());
        let w = rows.last().1;
        assert(c*total+w*c == c*(total+w)) by (nonlinear_arith);
    }
}

proof fn rollout_fold<S>(k: law::Kernel<S>, i: nat, rows: law::Distribution<S>, d: nat, f: law::Probe<S>)
    ensures law::rollout(k,i,rows,d,f) == law::expect(rows, |s: S| law::value(k,i,s,d,f)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        rollout_fold(k,i,rows.drop_last(),d,f);
    }
}

proof fn step<S>(k: law::Kernel<S>, i: nat, x: S, depth: nat, f: law::Probe<S>)
    requires depth > 0,
    ensures law::value(k,i,x,depth,f)
        == law::expect(k(i,x), |s: S| law::value(k,i+1,s,(depth-1) as nat,f)),
{
    rollout_fold(k,i+1,k(i,x),(depth-1) as nat,f);
}

proof fn supported_expect_same<S>(rows: law::Distribution<S>, f: law::Probe<S>, g: law::Probe<S>)
    requires law::positive(rows), law::on_support(rows,|s: S| f(s) == g(s)),
    ensures law::expect(rows,f) == law::expect(rows,g),
{
    assert(law::on_support(rows, |s: S| f(s) <= g(s)));
    assert(law::on_support(rows, |s: S| g(s) <= f(s)));
    law::expect_order(rows,f,g);
    law::expect_order(rows,g,f);
}

pub open spec fn joint_ballot<L,R,V,A>(arm: law::Arm<L,R,V,A>) -> law::Probe<Node<L,R,V>> {
    |x: Node<L,R,V>| ballot(arm,x)
}

pub open spec fn coupled_agreement<L,R,V,A,T>(
    arm: law::Arm<L,R,V,A>, p: law::Policy<T,V,A>, tape: T, end: nat,
) -> real {
    law::full(arm.jd,law::pair_world(arm.joint,p,tape),end,joint_ballot(arm))
}

proof fn stopped_value<L,R,V,A,T>(
    arm: law::Arm<L,R,V,A>, p: law::Policy<T,V,A>, tape: T, end: nat,
    i: nat, x: Node<L,R,V>, d: nat,
)
    requires law::qualified(carrier(arm),p,tape,end), i+d == end, (arm.support)(i,x),
        law::action(p,tape,x.left).is_none(), law::action(p,tape,x.right).is_none(),
    ensures law::value(law::pair_world(arm.joint,p,tape),i,x,d,joint_ballot(arm))
        == if d == 0 { ballot(arm,x) } else { stop_ballot(arm,x) },
    decreases d,
{
    if d > 0 {
        let kl = law::run_world(arm.left,p,tape);
        let kr = law::run_world(arm.right,p,tape);
        let k = law::pair_world(arm.joint,p,tape);
        let rows = k(i,x);
        let rest = (d-1) as nat;
        let f = joint_ballot(arm);
        let next = |s: Node<L,R,V>| law::value(k,i+1,s,rest,f);
        let c = stop_ballot(arm,x);
        let value = |_: Node<L,R,V>| c;
        assert(law::cut(kl,kr,k,p,tape,arm.support,carrier(arm).keep,end,i,x));
        assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real
            implies next(rows[j].0) == c by {
            let child = rows[j].0;
            assert((arm.support)(i+1,child));
            assert(child.left == law::stopped(x.left));
            assert(child.right == law::stopped(x.right));
            assert(law::action(p,tape,child.left).is_none());
            assert(law::action(p,tape,child.right).is_none());
            stopped_value(arm,p,tape,end,i+1,child,rest);
        }
        assert(law::on_support(rows,|s: Node<L,R,V>| next(s) == value(s)));
        supported_expect_same(rows,next,value);
        constant(rows,c);
        step(k,i,x,d,f);
    }
}

pub open spec fn bounded_ballots(l: real, r: real, same: real) -> bool {
    &&& 0real <= l <= 1real
    &&& 0real <= r <= 1real
    &&& 0real <= same <= 1real
    &&& l-r <= 1real-same
    &&& r-l <= 1real-same
}

proof fn lift_ballots<S>(rows: law::Distribution<S>, l: law::Probe<S>, r: law::Probe<S>, same: law::Probe<S>)
    requires law::probability_law(rows), law::on_support(rows,|s: S| bounded_ballots(l(s),r(s),same(s))),
    ensures bounded_ballots(law::expect(rows,l),law::expect(rows,r),law::expect(rows,same)),
{
    // Work with normalized local comparisons via partial masses.
    sum_ballots(rows,l,r,same);
}

proof fn sum_ballots<S>(rows: law::Distribution<S>, l: law::Probe<S>, r: law::Probe<S>, same: law::Probe<S>)
    requires law::positive(rows), law::on_support(rows,|s: S| bounded_ballots(l(s),r(s),same(s))),
    ensures ({
        let m = law::expect(rows,law::one());
        let a = law::expect(rows,l);
        let b = law::expect(rows,r);
        let c = law::expect(rows,same);
        &&& 0real <= a <= m
        &&& 0real <= b <= m
        &&& 0real <= c <= m
        &&& a-b <= m-c
        &&& b-a <= m-c
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let tail = rows.drop_last();
        assert(tail.len()+1 == rows.len());
        assert forall|j: int| 0 <= j < tail.len() implies (#[trigger] tail[j]).1 >= 0real by {
            assert(tail[j] == rows[j]);
        }
        assert forall|j: int| 0 <= j < tail.len() && (#[trigger] tail[j]).1 > 0real
            implies bounded_ballots(l(tail[j].0),r(tail[j].0),same(tail[j].0)) by {
            assert(tail[j] == rows[j]);
        }
        sum_ballots(tail,l,r,same);
        assert(rows[rows.len()-1] == rows.last());
        let (s,w) = rows.last();
        let a = l(s);
        let b = r(s);
        let c = same(s);
        assert(w >= 0real && (w > 0real ==> bounded_ballots(a,b,c)));
        if w == 0real {
            assert(w*a == 0real && w*b == 0real && w*c == 0real) by (nonlinear_arith)
                requires w == 0real;
        } else {
            assert(0real <= w*a <= w && 0real <= w*b <= w && 0real <= w*c <= w)
                by (nonlinear_arith) requires w > 0real, 0real <= a <= 1real,
                    0real <= b <= 1real, 0real <= c <= 1real;
            assert(w*a-w*b <= w-w*c && w*b-w*a <= w-w*c) by (nonlinear_arith)
                requires w > 0real, a-b <= 1real-c, b-a <= 1real-c;
        }
    }
}

proof fn tree_ballots<L,R,V,A,T>(
    arm: law::Arm<L,R,V,A>, p: law::Policy<T,V,A>, tape: T, end: nat,
    i: nat, x: Node<L,R,V>, d: nat,
)
    requires law::qualified(carrier(arm),p,tape,end), (arm.support)(i,x), i+d == end,
    ensures ({
        let k = law::pair_world(arm.joint,p,tape);
        bounded_ballots(
            law::value(k,i,x,d,law::left_on_pair(arm)),
            law::value(k,i,x,d,law::right_on_pair(arm)),
            law::value(k,i,x,d,joint_ballot(arm)))
    }),
    decreases d,
{
    let k = law::pair_world(arm.joint,p,tape);
    if d == 0 {
        assert(bounded_ballots(law::left_on_pair(arm)(x),law::right_on_pair(arm)(x),ballot(arm,x)));
    } else {
        let kl = law::run_world(arm.left,p,tape);
        let kr = law::run_world(arm.right,p,tape);
        let rows = k(i,x);
        let next = (d-1) as nat;
        let l = |s: Node<L,R,V>| law::value(k,i+1,s,next,law::left_on_pair(arm));
        let r = |s: Node<L,R,V>| law::value(k,i+1,s,next,law::right_on_pair(arm));
        let c = |s: Node<L,R,V>| law::value(k,i+1,s,next,joint_ballot(arm));
        assert(law::cut(kl,kr,k,p,tape,arm.support,carrier(arm).keep,end,i,x));
        assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real
            implies bounded_ballots(l(rows[j].0),r(rows[j].0),c(rows[j].0)) by {
            let s = rows[j].0;
            assert((arm.support)(i+1,s));
            tree_ballots(arm,p,tape,end,i+1,s,next);
        }
        assert(law::on_support(rows,|s: Node<L,R,V>| bounded_ballots(l(s),r(s),c(s))));
        lift_ballots(rows,l,r,c);
        step(k,i,x,d,law::left_on_pair(arm));
        step(k,i,x,d,law::right_on_pair(arm));
        step(k,i,x,d,joint_ballot(arm));
    }
}

proof fn retained_expect<L,R,V>(
    rows: law::Distribution<Node<L,R,V>>, common: law::Distribution<Node<L,R,V>>,
    f: law::Probe<Node<L,R,V>>,
)
    requires credited(rows,common), law::positive(rows),
        law::on_support(rows, |x: Node<L,R,V>| f(x) >= 0real),
    ensures law::expect(common,f) <= law::expect(rows,f),
{
    let trunc = |x: Node<L,R,V>| if x.matched { f(x) } else { 0real };
    if common.len() == 0 {
        law::expect_order(rows,|_: Node<L,R,V>| 0real,f);
        constant(rows,0real);
    } else {
        assert(law::on_support(rows, |x: Node<L,R,V>| trunc(x) <= f(x)));
        assert(law::expect(common,f) == law::expect(rows,trunc));
        law::expect_order(rows,trunc,f);
    }
}

pub proof fn selected_lower<L,R,V,A,T>(
    g: Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, p: law::Policy<T,V,A>, tape: T,
    i: nat, x: Node<L,R,V>, d: nat, end: nat,
)
    requires graph_ok(g,arm,end), law::qualified(carrier(arm),p,tape,end), lawful(p,tape,g.actions),
        i+d == end, g.nodes.contains((i,x)),
    ensures (g.reserve)(i,x)
        <= law::value(law::pair_world(arm.joint,p,tape),i,x,d,joint_ballot(arm)),
    decreases d,
{
    let k = law::pair_world(arm.joint,p,tape);
    assert(node_ok(g,arm,i,x,end));
    if d > 0 {
        law::common_action(p,tape,x);
        let actions = (g.actions)(x.left.view);
        let score = |a: A| child(g,i,x,a);
        let stop = stop_ballot(arm,x);
        match law::action(p,tape,x.left) {
            None => {
                if !x.left.stopped {
                    minimum_bounds(actions,score,stop,arbitrary::<A>());
                }
                assert((g.reserve)(i,x) <= stop);
                stopped_value(arm,p,tape,end,i,x,d);
            },
            Some(selected) => {
                assert(p(tape,x.left.view) == Some(selected));
                assert(actions.contains(selected));
                minimum_bounds(actions,score,stop,selected);
                assert((g.reserve)(i,x) <= child(g,i,x,selected));
                let common = (g.common)(i,x,selected);
                let rows = k(i,x);
                let rest = (d-1) as nat;
                let next = |s: Node<L,R,V>| law::value(k,i+1,s,rest,joint_ballot(arm));
                let credit = |s: Node<L,R,V>| (g.reserve)(i+1,s);
                assert(closed(g,i,x,selected));
                assert(credited(rows,common));
                assert forall|j: int| 0 <= j < common.len() && (#[trigger] common[j]).1 > 0real
                    implies credit(common[j].0) <= next(common[j].0) by {
                    let s = common[j].0;
                    assert(g.nodes.contains((i+1,s)));
                    selected_lower(g,arm,p,tape,i+1,s,rest,end);
                }
                assert(law::on_support(common,|s: Node<L,R,V>| credit(s) <= next(s)));
                law::expect_order(common,credit,next);
                assert(law::cut(law::run_world(arm.left,p,tape),law::run_world(arm.right,p,tape),
                    k,p,tape,arm.support,carrier(arm).keep,end,i,x));
                assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real
                    implies next(rows[j].0) >= 0real by {
                    let s = rows[j].0;
                    assert((arm.support)(i+1,s));
                    tree_ballots(arm,p,tape,end,i+1,s,rest);
                }
                assert(law::on_support(rows, |s: Node<L,R,V>| next(s) >= 0real));
                retained_expect(rows,common,next);
                step(k,i,x,d,joint_ballot(arm));
            },
        }
    }
}

pub proof fn graph_survivor<L,R,V,A,T>(
    g: Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, p: law::Policy<T,V,A>, tape: T, end: nat,
)
    requires graph_ok(g,arm,end), law::qualified(carrier(arm),p,tape,end), lawful(p,tape,g.actions),
    ensures
        0real <= initial_reserve(g) <= coupled_agreement(arm,p,tape,end) <= 1real,
        0real <= law::deployment(arm,p,tape,end) <= 1real,
        0real <= law::model(arm,p,tape,end) <= 1real,
        law::deployment(arm,p,tape,end)-law::model(arm,p,tape,end) <= 1real-initial_reserve(g),
        law::model(arm,p,tape,end)-law::deployment(arm,p,tape,end) <= 1real-initial_reserve(g),
{
    let k = law::pair_world(arm.joint,p,tape);
    let credit = |s: Node<L,R,V>| (g.reserve)(0,s);
    let l = |s: Node<L,R,V>| law::value(k,0,s,end,law::left_on_pair(arm));
    let r = |s: Node<L,R,V>| law::value(k,0,s,end,law::right_on_pair(arm));
    let same = |s: Node<L,R,V>| law::value(k,0,s,end,joint_ballot(arm));
    let roots = g.roots;
    let rows = arm.jd;

    assert forall|j: int| 0 <= j < roots.len() && (#[trigger] roots[j]).1 > 0real
        implies 0real <= credit(roots[j].0) <= same(roots[j].0) by {
        let s = roots[j].0;
        assert(g.nodes.contains((0nat,s)));
        assert(node_ok(g,arm,0,s,end));
        selected_lower(g,arm,p,tape,0,s,end,end);
    }
    assert(law::on_support(roots,|s: Node<L,R,V>| credit(s) <= same(s)));
    assert(law::on_support(roots,|s: Node<L,R,V>| 0real <= credit(s)));
    law::expect_order(roots,credit,same);
    law::expect_order(roots,|_: Node<L,R,V>| 0real,credit);
    constant(roots,0real);

    assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real
        implies bounded_ballots(l(rows[j].0),r(rows[j].0),same(rows[j].0)) by {
        let s = rows[j].0;
        assert((arm.support)(0,s));
        tree_ballots(arm,p,tape,end,0,s,end);
    }
    assert(law::on_support(rows,|s: Node<L,R,V>| bounded_ballots(l(s),r(s),same(s))));
    lift_ballots(rows,l,r,same);
    assert(law::on_support(rows,|s: Node<L,R,V>| same(s) >= 0real));
    retained_expect(rows,roots,same);
    let f = law::vote(arm.left_test);
    let j = law::vote(arm.right_test);
    law::path_marginals(carrier(arm),p,tape,end,end,f,j);
    assert(law::left_on_pair(arm) =~= |x: Node<L,R,V>| f(x.left));
    assert(law::right_on_pair(arm) =~= |x: Node<L,R,V>| j(x.right));
}

pub proof fn deployment_graph_gap<L0,R0,L1,R1,V,A,T>(
    real_graph: Graph<L0,R0,V,A>, real_arm: law::Arm<L0,R0,V,A>,
    ideal_graph: Graph<L1,R1,V,A>, ideal_arm: law::Arm<L1,R1,V,A>,
    p: law::Policy<T,V,A>, tape: T, end: nat, reviewed: real,
)
    requires
        graph_ok(real_graph,real_arm,end), graph_ok(ideal_graph,ideal_arm,end),
        law::qualified(carrier(real_arm),p,tape,end), law::qualified(carrier(ideal_arm),p,tape,end),
        lawful(p,tape,real_graph.actions), lawful(p,tape,ideal_graph.actions),
        0real <= reviewed <= 1real,
        law::model(real_arm,p,tape,end)-law::model(ideal_arm,p,tape,end) <= reviewed,
        law::model(ideal_arm,p,tape,end)-law::model(real_arm,p,tape,end) <= reviewed,
    ensures ({
        let a = law::deployment(real_arm,p,tape,end);
        let b = law::deployment(ideal_arm,p,tape,end);
        let cap = law::cap_one(reviewed+(1real-initial_reserve(real_graph))+(1real-initial_reserve(ideal_graph)));
        &&& a-b <= cap
        &&& b-a <= cap
    }),
{
    graph_survivor(real_graph,real_arm,p,tape,end);
    graph_survivor(ideal_graph,ideal_arm,p,tape,end);
}

} // verus!
