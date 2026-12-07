//! Adaptive transfer from qualified paired deployment and model path laws.
use vstd::prelude::*;

verus! {

pub type Distribution<S> = Seq<(S, real)>;
pub type Probe<S> = spec_fn(S) -> real;
pub type Kernel<S> = spec_fn(nat, S) -> Distribution<S>;
pub type Next<S, A> = spec_fn(nat, S, A) -> Distribution<S>;

pub open spec fn expect<S>(rows: Distribution<S>, f: Probe<S>) -> real
    decreases rows.len(),
{
    if rows.len() == 0 {
        0real
    } else {
        let (state, weight) = rows.last();
        expect(rows.drop_last(), f) + weight * f(state)
    }
}

pub open spec fn one<S>() -> Probe<S> { |_: S| 1real }

pub open spec fn positive<S>(rows: Distribution<S>) -> bool {
    forall|j: int| 0 <= j < rows.len() ==> (#[trigger] rows[j]).1 >= 0real
}

pub open spec fn probability_law<S>(rows: Distribution<S>) -> bool {
    positive(rows) && expect(rows, one()) == 1real
}

pub open spec fn on_support<S>(rows: Distribution<S>, p: spec_fn(S) -> bool) -> bool {
    forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real ==> p(rows[j].0)
}

proof fn linear<S>(rows: Distribution<S>, f: Probe<S>, g: Probe<S>, a: real, b: real)
    ensures expect(rows, |s: S| a*f(s)+b*g(s)) == a*expect(rows,f)+b*expect(rows,g),
    decreases rows.len(),
{
    if rows.len() != 0 {
        let prefix = rows.drop_last();
        linear(prefix,f,g,a,b);
        let (s,w) = rows.last();
        let x = expect(prefix,f);
        let y = expect(prefix,g);
        let u = f(s);
        let v = g(s);
        let au = a*u;
        let bv = b*v;
        let wu = w*u;
        let wv = w*v;
        assert(w*(au+bv) == w*au+w*bv) by (nonlinear_arith);
        assert(w*au == a*wu) by (nonlinear_arith) requires au == a*u, wu == w*u;
        assert(w*bv == b*wv) by (nonlinear_arith) requires bv == b*v, wv == w*v;
        assert(a*(x+wu) == a*x+a*wu) by (nonlinear_arith);
        assert(b*(y+wv) == b*y+b*wv) by (nonlinear_arith);
    }
}

pub proof fn expect_order<S>(rows: Distribution<S>, f: Probe<S>, g: Probe<S>)
    requires positive(rows), on_support(rows, |s: S| f(s) <= g(s)),
    ensures expect(rows, f) <= expect(rows, g),
    decreases rows.len(),
{
    if rows.len() != 0 {
        let prefix = rows.drop_last();
        assert(prefix.len()+1 == rows.len());
        assert forall|j: int| 0 <= j < prefix.len() implies (#[trigger] prefix[j]).1 >= 0real by {
            assert(prefix[j] == rows[j]);
        }
        assert forall|j: int| 0 <= j < prefix.len() && (#[trigger] prefix[j]).1 > 0real
            implies f(prefix[j].0) <= g(prefix[j].0) by {
            assert(prefix[j] == rows[j]);
        }
        expect_order(prefix, f, g);
        assert(rows[rows.len()-1] == rows.last());
        let (s,w) = rows.last();
        assert(w >= 0real && (w > 0real ==> f(s) <= g(s)));
        let a = f(s);
        let b = g(s);
        assert(w*a <= w*b) by (nonlinear_arith) requires w >= 0real, w > 0real ==> a <= b;
    }
}

proof fn expect_same<S>(rows: Distribution<S>, f: Probe<S>, g: Probe<S>)
    requires positive(rows), on_support(rows, |s: S| f(s) == g(s)),
    ensures expect(rows, f) == expect(rows, g),
{
    assert(on_support(rows, |s: S| f(s) <= g(s)));
    assert(on_support(rows, |s: S| g(s) <= f(s)));
    expect_order(rows,f,g);
    expect_order(rows,g,f);
}

proof fn constants<S>(rows: Distribution<S>, a: real)
    ensures expect(rows, |_: S| a) == a*expect(rows, one()),
    decreases rows.len(),
{
    if rows.len() != 0 {
        let prefix = rows.drop_last();
        constants(prefix,a);
        let x = expect(prefix, one());
        let w = rows.last().1;
        assert(a*x+w*a == a*(x+w)) by (nonlinear_arith);
    }
}

pub open spec fn value<S>(k: Kernel<S>, level: nat, start: S, depth: nat, f: Probe<S>) -> real
    decreases depth, 0nat,
{
    if depth == 0 {
        f(start)
    } else {
        rollout(k,level+1,k(level,start),(depth-1) as nat,f)
    }
}

pub open spec fn rollout<S>(k: Kernel<S>, level: nat, rows: Distribution<S>, depth: nat, f: Probe<S>)
    -> real
    decreases depth, rows.len()+1,
{
    if rows.len() == 0 {
        0real
    } else {
        let (s,w) = rows.last();
        rollout(k,level,rows.drop_last(),depth,f) + w*value(k,level,s,depth,f)
    }
}

pub open spec fn full<S>(initial: Distribution<S>, k: Kernel<S>, depth: nat, f: Probe<S>) -> real {
    expect(initial, |s: S| value(k,0,s,depth,f))
}

proof fn rollout_expect<S>(k: Kernel<S>, i: nat, rows: Distribution<S>, d: nat, f: Probe<S>)
    ensures rollout(k,i,rows,d,f) == expect(rows, |next: S| value(k,i,next,d,f)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        rollout_expect(k,i,rows.drop_last(),d,f);
    }
}

proof fn value_step<S>(k: Kernel<S>, i: nat, s: S, depth: nat, f: Probe<S>)
    requires depth > 0,
    ensures value(k,i,s,depth,f) == expect(k(i,s), |next: S| value(k,i+1,next,(depth-1) as nat,f)),
{
    rollout_expect(k,i+1,k(i,s),(depth-1) as nat,f);
}

pub struct Run<R, V> {
    pub record: R,
    pub view: V,
    pub stopped: bool,
}

pub struct Pair<L, R, V> {
    pub left: Run<L, V>,
    pub right: Run<R, V>,
    pub matched: bool,
}

pub type Policy<T,V,A> = spec_fn(T, V) -> Option<A>;
pub type PairKernel<L,R,V,A> = spec_fn(nat, Pair<L,R,V>, Option<A>, Option<A>)
    -> Distribution<Pair<L,R,V>>;

pub open spec fn stopped<R,V>(s: Run<R,V>) -> Run<R,V> {
    Run { stopped: true, ..s }
}

pub open spec fn action<R,V,T,A>(p: Policy<T,V,A>, tape: T, s: Run<R,V>) -> Option<A> {
    if s.stopped { None } else { p(tape,s.view) }
}

pub proof fn common_action<L,R,V,T,A>(p: Policy<T,V,A>, tape: T, s: Pair<L,R,V>)
    requires s.left.view == s.right.view, s.left.stopped == s.right.stopped,
    ensures action(p,tape,s.left) == action(p,tape,s.right),
{}

pub open spec fn run_world<S,V,T,A>(source: Next<Run<S,V>,A>, p: Policy<T,V,A>, tape: T)
    -> Kernel<Run<S,V>>
{
    |i: nat, s: Run<S,V>| match action(p,tape,s) {
        Some(chosen) => source(i,s,chosen),
        None => seq![(stopped(s),1real)],
    }
}

pub open spec fn pair_world<L,R,V,T,A>(source: PairKernel<L,R,V,A>, p: Policy<T,V,A>, tape: T)
    -> Kernel<Pair<L,R,V>>
{
    |i: nat, s: Pair<L,R,V>| source(i,s,action(p,tape,s.left),action(p,tape,s.right))
}

// Equality for all probes is equality of the finite projected probability
// laws, even with repeated occurrences or different atom ordering.
pub open spec fn columns<L,R,V>(
    joint: Distribution<Pair<L,R,V>>, left: Distribution<Run<L,V>>, right: Distribution<Run<R,V>>,
) -> bool {
    &&& probability_law(joint)
    &&& probability_law(left)
    &&& probability_law(right)
    &&& (forall|f: Probe<Run<L,V>>| #[trigger] expect(left,f)
        == expect(joint, |s: Pair<L,R,V>| f(s.left)))
    &&& (forall|f: Probe<Run<R,V>>| #[trigger] expect(right,f)
        == expect(joint, |s: Pair<L,R,V>| f(s.right)))
}

pub open spec fn agreed<L,R,V>(s: Pair<L,R,V>) -> bool {
    s.left.view == s.right.view && s.left.stopped == s.right.stopped
}

pub open spec fn indicator(b: bool) -> real {
    if b { 1real } else { 0real }
}
pub open spec fn match_vote<L,R,V>() -> Probe<Pair<L,R,V>> {
    |s: Pair<L,R,V>| indicator(s.matched)
}

pub open spec fn product(keep: spec_fn(nat) -> real, level: nat, depth: nat) -> real
    decreases depth,
{
    if depth == 0 {
        1real
    } else {
        keep(level) * product(keep,level+1,(depth-1) as nat)
    }
}

pub open spec fn normalized(keep: spec_fn(nat) -> real, end: nat) -> bool {
    forall|i: nat| i < end ==> 0real <= #[trigger] keep(i) <= 1real
}

// A private paired-support certificate may restrict this obligation to
// reached histories. Marginals always refer to the full original cut law.
pub open spec fn cut<L,R,V,T,A>(
    kl: Kernel<Run<L,V>>, kr: Kernel<Run<R,V>>, kj: Kernel<Pair<L,R,V>>,
    policy: Policy<T,V,A>, tape: T, support: spec_fn(nat,Pair<L,R,V>) -> bool,
    keep: spec_fn(nat) -> real, end: nat, i: nat, s: Pair<L,R,V>,
) -> bool {
    let j = kj(i,s);
    &&& i < end
    &&& columns(j,kl(i,s.left),kr(i,s.right))
    &&& (s.matched ==> agreed(s))
    &&& (s.matched ==> expect(j,match_vote()) >= keep(i))
    &&& on_support(j, |next: Pair<L,R,V>| {
        &&& support(i+1,next)
        &&& (next.matched ==> s.matched && agreed(next))
        &&& (action(policy,tape,s.left).is_none() ==> next.left == stopped(s.left))
        &&& (action(policy,tape,s.right).is_none() ==> next.right == stopped(s.right))
    })
}

pub open spec fn conditional<L,R,V,T,A>(
    kl: Kernel<Run<L,V>>, kr: Kernel<Run<R,V>>, kj: Kernel<Pair<L,R,V>>,
    policy: Policy<T,V,A>, tape: T, support: spec_fn(nat,Pair<L,R,V>) -> bool,
    keep: spec_fn(nat) -> real, end: nat,
) -> bool {
    &&& normalized(keep,end)
    &&& (forall|i: nat, s: Pair<L,R,V>| i < end && #[trigger] support(i,s)
        ==> cut(kl,kr,kj,policy,tape,support,keep,end,i,s))
}

pub open spec fn terminal<L,R,V>(
    support: spec_fn(nat,Pair<L,R,V>) -> bool, end: nat,
    left_test: spec_fn(Run<L,V>) -> bool, right_test: spec_fn(Run<R,V>) -> bool,
) -> bool {
    forall|s: Pair<L,R,V>| #[trigger] support(end,s) && s.matched
        ==> left_test(s.left) == right_test(s.right)
}

pub proof fn matched_cut_choice<L,R,V,T,A>(
    kl: Kernel<Run<L,V>>, kr: Kernel<Run<R,V>>, kj: Kernel<Pair<L,R,V>>,
    policy: Policy<T,V,A>, tape: T, support: spec_fn(nat,Pair<L,R,V>) -> bool,
    keep: spec_fn(nat) -> real, end: nat, i: nat, s: Pair<L,R,V>,
)
    requires cut(kl,kr,kj,policy,tape,support,keep,end,i,s), s.matched,
    ensures action(policy,tape,s.left) == action(policy,tape,s.right),
{
    common_action(policy,tape,s);
}

pub open spec fn vote<S>(test: spec_fn(S) -> bool) -> Probe<S> {
    |s: S| indicator(test(s))
}

pub open spec fn balances(a: real, b: real, retained: real) -> bool {
    &&& 0real <= a <= 1real
    &&& 0real <= b <= 1real
    &&& 0real <= retained <= 1real
    &&& a <= b + 1real-retained
    &&& b <= a + 1real-retained
}

proof fn lift_range<S>(rows: Distribution<S>, f: Probe<S>)
    requires probability_law(rows), on_support(rows, |s: S| 0real <= f(s) <= 1real),
    ensures 0real <= expect(rows,f) <= 1real,
{
    let zero = |_: S| 0real;
    assert(on_support(rows, |s: S| zero(s) <= f(s)));
    assert(on_support(rows, |s: S| f(s) <= one()(s)));
    constants(rows,0real);
    expect_order(rows,zero,f);
    expect_order(rows,f,one());
}

proof fn lift_balances<S>(rows: Distribution<S>, f: Probe<S>, g: Probe<S>, m: Probe<S>)
    requires probability_law(rows), on_support(rows, |s: S| balances(f(s),g(s),m(s))),
    ensures balances(expect(rows,f),expect(rows,g),expect(rows,m)),
{
    assert(on_support(rows, |s: S| 0real <= f(s) <= 1real));
    assert(on_support(rows, |s: S| 0real <= g(s) <= 1real));
    assert(on_support(rows, |s: S| 0real <= m(s) <= 1real));
    lift_range(rows,f);
    lift_range(rows,g);
    lift_range(rows,m);
    let unmatched = |s: S| 1real-m(s);
    linear(rows,one(),m,1real,-1real);
    assert(unmatched =~= |s: S| 1real*one()(s) + (-1real)*m(s));
    linear(rows,f,unmatched,1real,1real);
    linear(rows,g,unmatched,1real,1real);
    assert((|s: S| f(s)+unmatched(s)) =~= (|s: S| 1real*f(s)+1real*unmatched(s)));
    assert((|s: S| g(s)+unmatched(s)) =~= (|s: S| 1real*g(s)+1real*unmatched(s)));
    assert(on_support(rows, |s: S| f(s) <= g(s)+unmatched(s)));
    assert(on_support(rows, |s: S| g(s) <= f(s)+unmatched(s)));
    expect_order(rows,f,|s: S| g(s)+unmatched(s));
    expect_order(rows,g,|s: S| f(s)+unmatched(s));
}

proof fn lift_match<S>(rows: Distribution<S>, future: Probe<S>, now: Probe<S>, factor: real)
    requires probability_law(rows), on_support(rows, |s: S| factor*now(s) <= future(s)),
    ensures factor*expect(rows,now) <= expect(rows,future),
{
    linear(rows,now,one(),factor,0real);
    assert((|s: S| factor*now(s)) =~= (|s: S| factor*now(s)+0real*one()(s)));
    expect_order(rows,|s: S| factor*now(s),future);
}

pub proof fn matched_mass_step<L,R,V,T,A>(
    kl: Kernel<Run<L,V>>, kr: Kernel<Run<R,V>>, kj: Kernel<Pair<L,R,V>>,
    policy: Policy<T,V,A>, tape: T, support: spec_fn(nat,Pair<L,R,V>) -> bool,
    keep: spec_fn(nat) -> real, end: nat, i: nat, current: Distribution<Pair<L,R,V>>,
)
    requires conditional(kl,kr,kj,policy,tape,support,keep,end), i < end,
        probability_law(current), on_support(current, |s: Pair<L,R,V>| support(i,s)),
    ensures expect(current, |s: Pair<L,R,V>| expect(kj(i,s),match_vote()))
        >= keep(i)*expect(current,match_vote()),
{
    let after = |s: Pair<L,R,V>| expect(kj(i,s),match_vote());
    assert forall|j: int| 0 <= j < current.len() && (#[trigger] current[j]).1 > 0real implies
        keep(i)*match_vote()(current[j].0) <= after(current[j].0) by {
        let s = current[j].0;
        assert(support(i,s));
        assert(cut(kl,kr,kj,policy,tape,support,keep,end,i,s));
        if !s.matched {
            assert(on_support(kj(i,s),|x: Pair<L,R,V>| 0real <= match_vote()(x) <= 1real));
            lift_range(kj(i,s),match_vote());
        }
    }
    assert(on_support(current, |s: Pair<L,R,V>| keep(i)*match_vote()(s) <= after(s)));
    lift_match(current,after,match_vote(),keep(i));
}

pub proof fn probability_product(keep: spec_fn(nat)->real, i: nat, depth: nat, end: nat)
    requires i+depth <= end, normalized(keep,end),
    ensures 0real <= product(keep,i,depth) <= 1real,
    decreases depth,
{
    if depth > 0 {
        let rest = (depth-1) as nat;
        probability_product(keep,i+1,rest,end);
        let p = product(keep,i+1,rest);
        let k = keep(i);
        assert(0real <= k*p <= 1real) by (nonlinear_arith)
            requires 0real <= k <= 1real, 0real <= p <= 1real;
    }
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(A)]
pub struct Arm<L,R,V,A> {
    pub left: Next<Run<L,V>,A>,
    pub right: Next<Run<R,V>,A>,
    pub joint: PairKernel<L,R,V,A>,
    pub ld: Distribution<Run<L,V>>,
    pub rd: Distribution<Run<R,V>>,
    pub jd: Distribution<Pair<L,R,V>>,
    pub support: spec_fn(nat,Pair<L,R,V>)->bool,
    pub keep: spec_fn(nat)->real,
    pub initial_keep: real,
    pub left_test: spec_fn(Run<L,V>)->bool,
    pub right_test: spec_fn(Run<R,V>)->bool,
}

pub open spec fn qualified<L,R,V,A,T>(a: Arm<L,R,V,A>, p: Policy<T,V,A>, tape: T, end: nat) -> bool {
    &&& columns(a.jd,a.ld,a.rd)
    &&& 0real <= a.initial_keep <= 1real
    &&& expect(a.jd,match_vote()) >= a.initial_keep
    &&& on_support(a.jd, |s: Pair<L,R,V>| (a.support)(0,s) && (s.matched ==> agreed(s)))
    &&& conditional(run_world(a.left,p,tape),run_world(a.right,p,tape),pair_world(a.joint,p,tape),
        p,tape,a.support,a.keep,end)
    &&& terminal(a.support,end,a.left_test,a.right_test)
}

pub open spec fn left_on_pair<L,R,V,A>(a: Arm<L,R,V,A>) -> Probe<Pair<L,R,V>> {
    |s: Pair<L,R,V>| indicator((a.left_test)(s.left))
}

pub open spec fn right_on_pair<L,R,V,A>(a: Arm<L,R,V,A>) -> Probe<Pair<L,R,V>> {
    |s: Pair<L,R,V>| indicator((a.right_test)(s.right))
}

pub open spec fn arm_retained<L,R,V,A>(a: Arm<L,R,V,A>, end: nat) -> real {
    a.initial_keep * product(a.keep,0,end)
}

pub open spec fn deployment<L,R,V,A,T>(a: Arm<L,R,V,A>, p: Policy<T,V,A>, tape: T, end: nat) -> real {
    full(a.ld,run_world(a.left,p,tape),end,vote(a.left_test))
}

pub open spec fn model<L,R,V,A,T>(a: Arm<L,R,V,A>, p: Policy<T,V,A>, tape: T, end: nat) -> real {
    full(a.rd,run_world(a.right,p,tape),end,vote(a.right_test))
}

proof fn tree_projections<L,R,V,T,A>(
    kl: Kernel<Run<L,V>>, kr: Kernel<Run<R,V>>, k: Kernel<Pair<L,R,V>>,
    p: Policy<T,V,A>, tape: T, support: spec_fn(nat,Pair<L,R,V>)->bool,
    keep: spec_fn(nat)->real, x: Pair<L,R,V>, i: nat, d: nat, end: nat,
    f: Probe<Run<L,V>>, g: Probe<Run<R,V>>,
)
    requires conditional(kl,kr,k,p,tape,support,keep,end), i+d <= end, support(i,x),
    ensures
        value(k,i,x,d,|s: Pair<L,R,V>| f(s.left)) == value(kl,i,x.left,d,f),
        value(k,i,x,d,|s: Pair<L,R,V>| g(s.right)) == value(kr,i,x.right,d,g),
    decreases d,
{
    if d > 0 {
        let l = |s: Pair<L,R,V>| f(s.left);
        let r = |s: Pair<L,R,V>| g(s.right);
        let rows = k(i,x);
        let next = (d-1) as nat;
        let f1 = |s: Run<L,V>| value(kl,i+1,s,next,f);
        let g1 = |s: Run<R,V>| value(kr,i+1,s,next,g);
        let l1 = |s: Pair<L,R,V>| value(k,i+1,s,next,l);
        let r1 = |s: Pair<L,R,V>| value(k,i+1,s,next,r);
        assert(cut(kl,kr,k,p,tape,support,keep,end,i,x));
        assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real
            implies l1(rows[j].0) == f1(rows[j].0.left) && r1(rows[j].0) == g1(rows[j].0.right) by {
            let s = rows[j].0;
            assert(support(i+1,s));
            tree_projections(kl,kr,k,p,tape,support,keep,s,i+1,next,end,f,g);
        }
        assert(on_support(rows,|s: Pair<L,R,V>| l1(s) == f1(s.left)));
        assert(on_support(rows,|s: Pair<L,R,V>| r1(s) == g1(s.right)));
        expect_same(rows,l1,|s: Pair<L,R,V>| f1(s.left));
        expect_same(rows,r1,|s: Pair<L,R,V>| g1(s.right));
        assert(expect(kl(i,x.left),f1) == expect(rows,|s: Pair<L,R,V>| f1(s.left)));
        assert(expect(kr(i,x.right),g1) == expect(rows,|s: Pair<L,R,V>| g1(s.right)));
        value_step(k,i,x,d,l);
        value_step(k,i,x,d,r);
        value_step(kl,i,x.left,d,f);
        value_step(kr,i,x.right,d,g);
    }
}

pub proof fn path_marginals<L,R,V,A,T>(
    a: Arm<L,R,V,A>, p: Policy<T,V,A>, tape: T, end: nat, d: nat,
    f: Probe<Run<L,V>>, g: Probe<Run<R,V>>,
)
    requires qualified(a,p,tape,end), d <= end,
    ensures
        full(a.jd,pair_world(a.joint,p,tape),d,|s: Pair<L,R,V>| f(s.left))
            == full(a.ld,run_world(a.left,p,tape),d,f),
        full(a.jd,pair_world(a.joint,p,tape),d,|s: Pair<L,R,V>| g(s.right))
            == full(a.rd,run_world(a.right,p,tape),d,g),
{
    let k = pair_world(a.joint,p,tape);
    let kl = run_world(a.left,p,tape);
    let kr = run_world(a.right,p,tape);
    let left = |s: Pair<L,R,V>| f(s.left);
    let right = |s: Pair<L,R,V>| g(s.right);
    let l = |s: Pair<L,R,V>| value(k,0,s,d,left);
    let r = |s: Pair<L,R,V>| value(k,0,s,d,right);
    let lf = |s: Run<L,V>| value(kl,0,s,d,f);
    let rg = |s: Run<R,V>| value(kr,0,s,d,g);
    let rows = a.jd;
    assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real
        implies l(rows[j].0) == lf(rows[j].0.left) && r(rows[j].0) == rg(rows[j].0.right) by {
        let s = rows[j].0;
        assert((a.support)(0,s));
        tree_projections(kl,kr,k,p,tape,a.support,a.keep,s,0,d,end,f,g);
    }
    assert(on_support(rows,|s: Pair<L,R,V>| l(s) == lf(s.left)));
    assert(on_support(rows,|s: Pair<L,R,V>| r(s) == rg(s.right)));
    expect_same(rows,l,|s: Pair<L,R,V>| lf(s.left));
    expect_same(rows,r,|s: Pair<L,R,V>| rg(s.right));
    assert(expect(a.ld,lf) == expect(rows,|s: Pair<L,R,V>| lf(s.left)));
    assert(expect(a.rd,rg) == expect(rows,|s: Pair<L,R,V>| rg(s.right)));
}

pub proof fn tree<L,R,V,A,T>(
    a: Arm<L,R,V,A>, p: Policy<T,V,A>, tape: T, s: Pair<L,R,V>, i: nat, depth: nat, end: nat,
)
    requires
        qualified(a,p,tape,end), i+depth == end, (a.support)(i,s),
    ensures ({
        let k = pair_world(a.joint,p,tape);
        let l = value(k,i,s,depth,left_on_pair(a));
        let r = value(k,i,s,depth,right_on_pair(a));
        let m = value(k,i,s,depth,match_vote());
        &&& balances(l,r,m)
        &&& m >= indicator(s.matched)*product(a.keep,i,depth)
        &&& (!s.matched ==> m == 0real)
    }),
    decreases depth,
{
    let k = pair_world(a.joint,p,tape);
    if depth == 0 {
        if s.matched {
            assert((a.left_test)(s.left) == (a.right_test)(s.right));
        }
        assert(balances(left_on_pair(a)(s),right_on_pair(a)(s),match_vote()(s)));
        assert(indicator(s.matched)*product(a.keep,i,depth) == match_vote()(s));
    } else {
        let kl = run_world(a.left,p,tape);
        let kr = run_world(a.right,p,tape);
        let rows = k(i,s);
        let d = (depth-1) as nat;
        let l = |next: Pair<L,R,V>| value(k,i+1,next,d,left_on_pair(a));
        let r = |next: Pair<L,R,V>| value(k,i+1,next,d,right_on_pair(a));
        let m = |next: Pair<L,R,V>| value(k,i+1,next,d,match_vote());
        let tail = product(a.keep,i+1,d);
        assert(cut(kl,kr,k,p,tape,a.support,a.keep,end,i,s));
        assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real implies ({
            let x = rows[j].0;
            &&& balances(l(x),r(x),m(x))
            &&& tail*indicator(x.matched) <= m(x)
            &&& (!s.matched ==> m(x) == 0real)
        }) by {
            let x = rows[j].0;
            assert((a.support)(i+1,x));
            tree(a,p,tape,x,i+1,d,end);
            let h = indicator(x.matched);
            assert(tail*h == h*tail) by (nonlinear_arith);
            if !s.matched {
                assert(!x.matched);
            }
        }
        assert(on_support(rows,|x: Pair<L,R,V>| balances(l(x),r(x),m(x))));
        lift_balances(rows,l,r,m);
        value_step(k,i,s,depth,left_on_pair(a));
        value_step(k,i,s,depth,right_on_pair(a));
        value_step(k,i,s,depth,match_vote());
        assert(value(k,i,s,depth,left_on_pair(a)) == expect(rows,l));
        assert(value(k,i,s,depth,right_on_pair(a)) == expect(rows,r));
        assert(value(k,i,s,depth,match_vote()) == expect(rows,m));
        if s.matched {
            assert(on_support(rows,|x: Pair<L,R,V>| tail*match_vote()(x) <= m(x)));
            lift_match(rows,m,match_vote(),tail);
            probability_product(a.keep,i+1,d,end);
            let step = (a.keep)(i);
            let kept = expect(rows,match_vote());
            assert(kept >= step);
            assert(tail*kept >= step*tail) by (nonlinear_arith)
                requires tail >= 0real, kept >= step;
            assert(expect(rows,m) >= product(a.keep,i,depth));
        } else {
            assert(indicator(s.matched)*product(a.keep,i,depth) == 0real);
            let zero = |_: Pair<L,R,V>| 0real;
            assert(on_support(rows,|x: Pair<L,R,V>| m(x) == zero(x)));
            expect_same(rows,m,zero);
            constants(rows,0real);
        }
    }
}

pub proof fn one_arm<L,R,V,A,T>(a: Arm<L,R,V,A>, p: Policy<T,V,A>, tape: T, end: nat)
    requires qualified(a,p,tape,end),
    ensures ({
        let l = deployment(a,p,tape,end);
        let r = model(a,p,tape,end);
        let m = full(a.jd,pair_world(a.joint,p,tape),end,match_vote());
        &&& l == full(a.jd,pair_world(a.joint,p,tape),end,left_on_pair(a))
        &&& r == full(a.jd,pair_world(a.joint,p,tape),end,right_on_pair(a))
        &&& balances(l,r,m)
        &&& m >= arm_retained(a,end)
        &&& 0real <= arm_retained(a,end) <= 1real
    }),
{
    let k = pair_world(a.joint,p,tape);
    let l = |x: Pair<L,R,V>| value(k,0,x,end,left_on_pair(a));
    let r = |x: Pair<L,R,V>| value(k,0,x,end,right_on_pair(a));
    let m = |x: Pair<L,R,V>| value(k,0,x,end,match_vote());
    let tail = product(a.keep,0,end);
    let rows = a.jd;
    let f = vote(a.left_test);
    let g = vote(a.right_test);
    path_marginals(a,p,tape,end,end,f,g);
    assert(left_on_pair(a) =~= |x: Pair<L,R,V>| f(x.left));
    assert(right_on_pair(a) =~= |x: Pair<L,R,V>| g(x.right));
    assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).1 > 0real implies ({
        let x = rows[j].0;
        &&& balances(l(x),r(x),m(x))
        &&& tail*indicator(x.matched) <= m(x)
    }) by {
        let x = rows[j].0;
        assert((a.support)(0,x));
        tree(a,p,tape,x,0,end,end);
        let h = indicator(x.matched);
        assert(tail*h == h*tail) by (nonlinear_arith);
    }
    assert(on_support(rows,|x: Pair<L,R,V>| balances(l(x),r(x),m(x))));
    lift_balances(rows,l,r,m);
    assert(on_support(rows,|x: Pair<L,R,V>| tail*match_vote()(x) <= m(x)));
    lift_match(rows,m,match_vote(),tail);
    probability_product(a.keep,0,end,end);
    let early = a.initial_keep;
    let kept = expect(rows,match_vote());
    assert(tail*kept >= early*tail && 0real <= early*tail <= 1real) by (nonlinear_arith)
        requires 0real <= tail <= 1real, 0real <= early <= 1real, kept >= early;
}

pub open spec fn cap_one(x: real) -> real {
    if x <= 1real { x } else { 1real }
}

pub proof fn deployment_gap<L0,R0,L1,R1,V,A,T>(
    real_arm: Arm<L0,R0,V,A>, ideal_arm: Arm<L1,R1,V,A>, p: Policy<T,V,A>, tape: T,
    end: nat, reviewed: real,
)
    requires
        qualified(real_arm,p,tape,end), qualified(ideal_arm,p,tape,end),
        0real <= reviewed <= 1real,
        model(real_arm,p,tape,end)-model(ideal_arm,p,tape,end) <= reviewed,
        model(ideal_arm,p,tape,end)-model(real_arm,p,tape,end) <= reviewed,
    ensures ({
        let a = deployment(real_arm,p,tape,end);
        let b = deployment(ideal_arm,p,tape,end);
        let bound = cap_one(reviewed+(1real-arm_retained(real_arm,end))+(1real-arm_retained(ideal_arm,end)));
        &&& a-b <= bound
        &&& b-a <= bound
    }),
{
    one_arm(real_arm,p,tape,end);
    one_arm(ideal_arm,p,tape,end);
}

pub proof fn common_tape_average<T>(
    tapes: Distribution<T>, real_votes: Probe<T>, ideal_votes: Probe<T>, bound: Probe<T>,
)
    requires probability_law(tapes), on_support(tapes, |t: T| {
        &&& 0real <= bound(t) <= 1real
        &&& real_votes(t)-ideal_votes(t) <= bound(t)
        &&& ideal_votes(t)-real_votes(t) <= bound(t)
    }),
    ensures
        expect(tapes,real_votes)-expect(tapes,ideal_votes) <= expect(tapes,bound),
        expect(tapes,ideal_votes)-expect(tapes,real_votes) <= expect(tapes,bound),
        0real <= expect(tapes,bound) <= 1real,
{
    let forward = |t: T| real_votes(t)-ideal_votes(t);
    let reverse = |t: T| ideal_votes(t)-real_votes(t);
    linear(tapes,real_votes,ideal_votes,1real,-1real);
    linear(tapes,ideal_votes,real_votes,1real,-1real);
    assert(forward =~= |t: T| 1real*real_votes(t)+(-1real)*ideal_votes(t));
    assert(reverse =~= |t: T| 1real*ideal_votes(t)+(-1real)*real_votes(t));
    assert(on_support(tapes,|t: T| forward(t) <= bound(t)));
    assert(on_support(tapes,|t: T| reverse(t) <= bound(t)));
    assert(on_support(tapes,|t: T| 0real <= bound(t) <= 1real));
    expect_order(tapes,forward,bound);
    expect_order(tapes,reverse,bound);
    lift_range(tapes,bound);
}

} // verus!
