//! Exact deployment couplings retaining only independently certified submass.
use crate::{graph, transfer as law};
use vstd::prelude::*;

verus! {

pub struct Bin<L,R,V> {
    pub left: law::Run<L,V>,
    pub right: law::Run<R,V>,
    pub actual_left: real,
    pub actual_right: real,
    pub lower_left: real,
    pub lower_right: real,
}

pub type Bins<L,R,V> = Seq<Bin<L,R,V>>;
pub type Node<L,R,V> = law::Pair<L,R,V>;

pub open spec fn matched<L,R,V>(b: Bin<L,R,V>) -> Node<L,R,V> {
    Node { left: b.left, right: b.right, matched: true }
}

pub open spec fn lower_overlap<L,R,V>(b: Bin<L,R,V>) -> real {
    if b.lower_left <= b.lower_right { b.lower_left } else { b.lower_right }
}

pub open spec fn sum<B>(rows: Seq<B>, f: spec_fn(B)->real) -> real
    decreases rows.len(),
{
    if rows.len() == 0 { 0real } else { sum(rows.drop_last(),f)+f(rows.last()) }
}

pub open spec fn gather<B,S>(rows: Seq<B>, atom: spec_fn(B)->(S,real)) -> law::Distribution<S>
    decreases rows.len(),
{
    if rows.len() == 0 {
        seq![]
    } else {
        gather(rows.drop_last(),atom).push(atom(rows.last()))
    }
}

proof fn gather_at<B,S>(rows: Seq<B>, atom: spec_fn(B)->(S,real))
    ensures gather(rows,atom).len() == rows.len(),
        forall|j: int| 0 <= j < rows.len() ==> #[trigger] gather(rows,atom)[j] == atom(rows[j]),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        gather_at(prefix,atom);
        assert(prefix.len()+1 == rows.len());
        assert(rows[rows.len()-1] == rows.last());
        assert forall|j: int| 0 <= j < rows.len()
            implies #[trigger] gather(rows,atom)[j] == atom(rows[j]) by {
            if j < prefix.len() {
                assert(prefix[j] == rows[j]);
            }
        }
    }
}

proof fn expect_concat<S>(a: law::Distribution<S>, b: law::Distribution<S>, f: law::Probe<S>)
    ensures law::expect(a+b,f) == law::expect(a,f)+law::expect(b,f),
    decreases b.len(),
{
    if b.len() > 0 {
        expect_concat(a,b.drop_last(),f);
        assert((a+b).drop_last() =~= a+b.drop_last());
        assert((a+b).last() == b.last());
    } else {
        assert(a+b =~= a);
    }
}

proof fn gather_expect<B,S>(rows: Seq<B>, atom: spec_fn(B)->(S,real), f: law::Probe<S>)
    ensures law::expect(gather(rows,atom),f) == sum(rows,|b: B| atom(b).1*f(atom(b).0)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        gather_expect(prefix,atom,f);
        let before = gather(prefix,atom);
        let a = atom(rows.last());
        assert(before.push(a).drop_last() =~= before);
        assert(before.push(a).last() == a);
    }
}

proof fn sum_scale<B>(rows: Seq<B>, f: spec_fn(B)->real, c: real)
    ensures sum(rows,|b: B| c*f(b)) == c*sum(rows,f),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let p = rows.drop_last();
        sum_scale(p,f,c);
        let a = sum(p,f);
        let b = f(rows.last());
        assert(c*a+c*b == c*(a+b)) by (nonlinear_arith);
    }
}

pub open spec fn actual_left<L,R,V>(rows: Bins<L,R,V>) -> law::Distribution<law::Run<L,V>> {
    gather(rows,|b: Bin<L,R,V>| (b.left,b.actual_left))
}

pub open spec fn actual_right<L,R,V>(rows: Bins<L,R,V>) -> law::Distribution<law::Run<R,V>> {
    gather(rows,|b: Bin<L,R,V>| (b.right,b.actual_right))
}

pub open spec fn common<L,R,V>(rows: Bins<L,R,V>) -> law::Distribution<Node<L,R,V>> {
    gather(rows,|b: Bin<L,R,V>| (matched(b),lower_overlap(b)))
}

pub open spec fn left_residual<L,R,V>(rows: Bins<L,R,V>) -> law::Distribution<law::Run<L,V>> {
    gather(rows,|b: Bin<L,R,V>| (b.left,b.actual_left-lower_overlap(b)))
}

pub open spec fn right_residual<L,R,V>(rows: Bins<L,R,V>) -> law::Distribution<law::Run<R,V>> {
    gather(rows,|b: Bin<L,R,V>| (b.right,b.actual_right-lower_overlap(b)))
}

pub open spec fn remainder<L,R,V>(rows: Bins<L,R,V>) -> real {
    1real-law::expect(common(rows),law::one())
}

pub open spec fn bounded_bin<L,R,V>(b: Bin<L,R,V>) -> bool {
    &&& 0real <= b.lower_left <= b.actual_left
    &&& 0real <= b.lower_right <= b.actual_right
    &&& (lower_overlap(b) > 0real ==> law::agreed(matched(b)))
}

pub open spec fn qualified<L,R,V>(rows: Bins<L,R,V>) -> bool {
    &&& law::probability_law(actual_left(rows))
    &&& law::probability_law(actual_right(rows))
    &&& (forall|j: int| 0 <= j < rows.len() ==> bounded_bin(#[trigger] rows[j]))
}

pub proof fn aligned_columns<L,R,V>(
    rows: Bins<L,R,V>, f: law::Probe<law::Run<L,V>>, g: law::Probe<law::Run<R,V>>,
)
    ensures law::expect(actual_left(rows),f)
            == law::expect(common(rows),|s: Node<L,R,V>| f(s.left))
                + law::expect(left_residual(rows),f),
        law::expect(actual_right(rows),g)
            == law::expect(common(rows),|s: Node<L,R,V>| g(s.right))
                + law::expect(right_residual(rows),g),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        aligned_columns(prefix,f,g);
        let b = rows.last();
        let l = f(b.left);
        let r = g(b.right);
        let d = lower_overlap(b);
        assert(b.actual_left*l == d*l+(b.actual_left-d)*l) by (nonlinear_arith);
        assert(b.actual_right*r == d*r+(b.actual_right-d)*r) by (nonlinear_arith);
        assert(actual_left(rows).drop_last() =~= actual_left(prefix));
        assert(actual_right(rows).drop_last() =~= actual_right(prefix));
        assert(common(rows).drop_last() =~= common(prefix));
        assert(left_residual(rows).drop_last() =~= left_residual(prefix));
        assert(right_residual(rows).drop_last() =~= right_residual(prefix));
    }
}

proof fn nonnegative_mass<S>(d: law::Distribution<S>)
    requires law::positive(d),
    ensures 0real <= law::expect(d,law::one()),
    decreases d.len(),
{
    if d.len() > 0 {
        let tail = d.drop_last();
        assert(tail.len()+1 == d.len());
        assert forall|j: int| 0 <= j < tail.len() implies (#[trigger] tail[j]).1 >= 0real by {
            assert(tail[j] == d[j]);
        }
        assert(d[d.len()-1] == d.last());
        nonnegative_mass(tail);
    }
}

proof fn mass_zero<S>(d: law::Distribution<S>, f: law::Probe<S>)
    requires law::positive(d), law::expect(d,law::one()) == 0real,
    ensures law::expect(d,f) == 0real,
    decreases d.len(),
{
    if d.len() > 0 {
        let tail = d.drop_last();
        assert(tail.len()+1 == d.len());
        assert forall|j: int| 0 <= j < tail.len() implies (#[trigger] tail[j]).1 >= 0real by {
            assert(tail[j] == d[j]);
        }
        assert(d[d.len()-1] == d.last());
        nonnegative_mass(tail);
        assert(d.last().1 == 0real && law::expect(tail,law::one()) == 0real);
        mass_zero(tail,f);
    }
}

pub proof fn residual_masses<L,R,V>(rows: Bins<L,R,V>)
    requires qualified(rows),
    ensures law::positive(common(rows)), law::positive(left_residual(rows)),
        law::positive(right_residual(rows)), 0real <= remainder(rows) <= 1real,
        law::expect(left_residual(rows),law::one()) == remainder(rows),
        law::expect(right_residual(rows),law::one()) == remainder(rows),
        law::on_support(common(rows),|s: Node<L,R,V>| s.matched && law::agreed(s)),
{
    let c = common(rows);
    let l = left_residual(rows);
    let r = right_residual(rows);
    gather_at(rows,|b: Bin<L,R,V>| (matched(b),lower_overlap(b)));
    gather_at(rows,|b: Bin<L,R,V>| (b.left,b.actual_left-lower_overlap(b)));
    gather_at(rows,|b: Bin<L,R,V>| (b.right,b.actual_right-lower_overlap(b)));
    assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] c[j]).1 >= 0real
        && (#[trigger] l[j]).1 >= 0real && (#[trigger] r[j]).1 >= 0real by {
        assert(bounded_bin(rows[j]));
    }
    assert forall|j: int| 0 <= j < c.len() && (#[trigger] c[j]).1 > 0real
        implies c[j].0.matched && law::agreed(c[j].0) by {
        assert(bounded_bin(rows[j]));
    }
    assert(law::positive(c) && law::positive(l) && law::positive(r));
    let f = law::one::<law::Run<L,V>>();
    let g = law::one::<law::Run<R,V>>();
    aligned_columns(rows,f,g);
    assert((|s: Node<L,R,V>| f(s.left)) =~= law::one::<Node<L,R,V>>());
    assert((|s: Node<L,R,V>| g(s.right)) =~= law::one::<Node<L,R,V>>());
    nonnegative_mass(c);
    nonnegative_mass(l);
}

pub open spec fn unmarked<L,R,V>(l: law::Run<L,V>, r: law::Run<R,V>) -> Node<L,R,V> {
    Node { left: l, right: r, matched: false }
}

pub open spec fn product_row<L,R,V>(
    a: (law::Run<L,V>,real), right: law::Distribution<law::Run<R,V>>, scale: real,
) -> law::Distribution<Node<L,R,V>> {
    gather(right, |b: (law::Run<R,V>,real)| (unmarked(a.0,b.0),(a.1*scale)*b.1))
}

pub open spec fn tensor<L,R,V>(
    left: law::Distribution<law::Run<L,V>>, right: law::Distribution<law::Run<R,V>>, scale: real,
) -> law::Distribution<Node<L,R,V>>
    decreases left.len(),
{
    if left.len() == 0 {
        seq![]
    } else {
        tensor(left.drop_last(),right,scale) + product_row(left.last(),right,scale)
    }
}

pub open spec fn marks<S>(rows: law::Distribution<S>) -> real {
    law::expect(rows,law::one())
}

proof fn expect_as_sum<S>(rows: law::Distribution<S>, f: law::Probe<S>)
    ensures law::expect(rows,f) == sum(rows,|a: (S,real)| a.1*f(a.0)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        expect_as_sum(rows.drop_last(),f);
    }
}

proof fn expect_const<S>(rows: law::Distribution<S>, p: real)
    ensures law::expect(rows,|_: S| p) == p*marks(rows),
{
    let f = |_: S| p;
    let weight = |a: (S,real)| a.1;
    expect_as_sum(rows,f);
    expect_as_sum(rows,law::one());
    sum_scale(rows,weight,p);
    assert((|a: (S,real)| a.1*law::one()(a.0)) =~= weight);
    assert((|a: (S,real)| a.1*f(a.0)) =~= (|a: (S,real)| p*weight(a))) by {
        assert forall|a: (S,real)| a.1*f(a.0) == p*weight(a) by {
            let w = a.1;
            assert(w*p == p*w) by (nonlinear_arith);
        }
    }
}

proof fn tensor_marginals<L,R,V>(
    left: law::Distribution<law::Run<L,V>>, right: law::Distribution<law::Run<R,V>>, scale: real,
    f: law::Probe<law::Run<L,V>>, g: law::Probe<law::Run<R,V>>,
)
    ensures
        law::expect(tensor(left,right,scale),|s: Node<L,R,V>| f(s.left))
            == law::expect(left,f)*(scale*marks(right)),
        law::expect(tensor(left,right,scale),|s: Node<L,R,V>| g(s.right))
            == (scale*marks(left))*law::expect(right,g),
    decreases left.len(),
{
    let lf = |s: Node<L,R,V>| f(s.left);
    let rg = |s: Node<L,R,V>| g(s.right);
    if left.len() == 0 {
        assert(0real*(scale*marks(right)) == 0real) by (nonlinear_arith);
        assert((scale*0real)*law::expect(right,g) == 0real) by (nonlinear_arith);
    } else {
        let prefix = left.drop_last();
        let a = left.last();
        let weight = a.1*scale;
        let l = f(a.0);
        let atom = |b: (law::Run<R,V>,real)| (unmarked(a.0,b.0),weight*b.1);
        let frow = |_: law::Run<R,V>| l;
        let fw = |b: (law::Run<R,V>,real)| b.1*frow(b.0);
        let gw = |b: (law::Run<R,V>,real)| b.1*g(b.0);
        let t = product_row(a,right,scale);
        tensor_marginals(prefix,right,scale,f,g);
        gather_expect(right,atom,lf);
        gather_expect(right,atom,rg);
        expect_as_sum(right,frow);
        expect_as_sum(right,g);
        expect_const(right,l);
        sum_scale(right,fw,weight);
        sum_scale(right,gw,weight);
        assert((|b: (law::Run<R,V>,real)| atom(b).1*lf(atom(b).0)) =~=
            (|b: (law::Run<R,V>,real)| weight*fw(b))) by {
            assert forall|b: (law::Run<R,V>,real)| (#[trigger] atom(b)).1*lf(atom(b).0) == weight*fw(b) by {
                let w = b.1;
                assert((weight*w)*l == weight*(w*l)) by (nonlinear_arith);
            }
        }
        assert((|b: (law::Run<R,V>,real)| atom(b).1*rg(atom(b).0)) =~=
            (|b: (law::Run<R,V>,real)| weight*gw(b))) by {
            assert forall|b: (law::Run<R,V>,real)| (#[trigger] atom(b)).1*rg(atom(b).0) == weight*gw(b) by {
                let w = b.1;
                let v = g(b.0);
                assert((weight*w)*v == weight*(w*v)) by (nonlinear_arith);
            }
        }
        assert(law::expect(t,lf) == weight*(l*marks(right)));
        assert(law::expect(t,rg) == weight*law::expect(right,g));
        expect_concat(tensor(prefix,right,scale),t,lf);
        expect_concat(tensor(prefix,right,scale),t,rg);
        let rl = marks(right);
        let lp = law::expect(prefix,f);
        let lm = marks(prefix);
        let rp = law::expect(right,g);
        let w = a.1;
        let sr = scale*rl;
        let wl = w*l;
        assert(weight*(l*rl) == wl*sr) by (nonlinear_arith)
            requires weight == w*scale, wl == w*l, sr == scale*rl;
        assert((lp+wl)*sr == lp*sr + wl*sr) by (nonlinear_arith);
        assert(scale*(lm+w) == scale*lm+weight) by (nonlinear_arith)
            requires weight == w*scale;
        let ml = scale*lm;
        assert((ml+weight)*rp == ml*rp+weight*rp) by (nonlinear_arith);
    }
}

proof fn concat_valid<S>(
    a: law::Distribution<S>, b: law::Distribution<S>, p: spec_fn(S)->bool,
)
    requires law::positive(a), law::positive(b), law::on_support(a,p), law::on_support(b,p),
    ensures law::positive(a+b), law::on_support(a+b,p),
{
    let all = a+b;
    assert forall|j: int| 0 <= j < all.len() implies (#[trigger] all[j]).1 >= 0real by {
        if j < a.len() { assert(all[j] == a[j]); }
        else { assert(all[j] == b[j-a.len()]); }
    }
    assert forall|j: int| 0 <= j < all.len() && (#[trigger] all[j]).1 > 0real
        implies p(all[j].0) by {
        if j < a.len() { assert(all[j] == a[j]); }
        else { assert(all[j] == b[j-a.len()]); }
    }
}

proof fn multiply_nonnegative(a: real, b: real)
    requires a >= 0real, b >= 0real,
    ensures a*b >= 0real,
{
    assert(a*b >= 0real) by (nonlinear_arith) requires a >= 0real, b >= 0real;
}

proof fn tensor_valid<L,R,V>(
    left: law::Distribution<law::Run<L,V>>, right: law::Distribution<law::Run<R,V>>, scale: real,
)
    requires law::positive(left), law::positive(right), scale >= 0real,
    ensures law::positive(tensor(left,right,scale)),
        law::on_support(tensor(left,right,scale), |s: Node<L,R,V>| !s.matched),
    decreases left.len(),
{
    if left.len() > 0 {
        let prefix = left.drop_last();
        assert(prefix.len()+1 == left.len());
        assert forall|j: int| 0 <= j < prefix.len() implies (#[trigger] prefix[j]).1 >= 0real by {
            assert(prefix[j] == left[j]);
        }
        tensor_valid(prefix,right,scale);
        let a = left.last();
        assert(a == left[left.len()-1]);
        let mass = a.1;
        let weight = mass*scale;
        multiply_nonnegative(mass,scale);
        let atom = |b: (law::Run<R,V>,real)| (unmarked(a.0,b.0),weight*b.1);
        let rows = product_row(a,right,scale);
        gather_at(right,atom);
        assert forall|j: int| 0 <= j < rows.len() implies (#[trigger] rows[j]).1 >= 0real
            && !rows[j].0.matched by {
            multiply_nonnegative(weight,right[j].1);
        }
        concat_valid(tensor(prefix,right,scale),rows,|s: Node<L,R,V>| !s.matched);
    }
}

pub open spec fn joint<L,R,V>(rows: Bins<L,R,V>) -> law::Distribution<Node<L,R,V>> {
    let r = remainder(rows);
    if r == 0real {
        common(rows)
    } else {
        common(rows) + tensor(left_residual(rows),right_residual(rows),1real/r)
    }
}

proof fn agree_on_support<S>(rows: law::Distribution<S>, f: law::Probe<S>, g: law::Probe<S>)
    requires law::positive(rows), law::on_support(rows,|s: S| f(s) == g(s)),
    ensures law::expect(rows,f) == law::expect(rows,g),
{
    assert(law::on_support(rows,|s: S| f(s) <= g(s)));
    assert(law::on_support(rows,|s: S| g(s) <= f(s)));
    law::expect_order(rows,f,g);
    law::expect_order(rows,g,f);
}

pub proof fn exact_coupling<L,R,V>(rows: Bins<L,R,V>)
    requires qualified(rows),
    ensures
        law::columns(joint(rows),actual_left(rows),actual_right(rows)),
        graph::credited(joint(rows),common(rows)),
        law::on_support(common(rows), |s: Node<L,R,V>| s.matched && law::agreed(s)),
        law::on_support(joint(rows), |s: Node<L,R,V>| s.matched ==> law::agreed(s)),
{
    residual_masses(rows);
    let left = left_residual(rows);
    let right = right_residual(rows);
    let c = common(rows);
    let r = remainder(rows);
    let j = joint(rows);
    let factor = 1real/r;
    let extra = tensor(left,right,factor);
    if r > 0real {
        assert(factor >= 0real && factor*r == 1real) by (nonlinear_arith)
            requires r > 0real, factor == 1real/r;
        tensor_valid(left,right,factor);
        let sound = |s: Node<L,R,V>| s.matched ==> law::agreed(s);
        assert(law::on_support(c,sound));
        assert(law::on_support(extra,sound));
        concat_valid(c,extra,sound);
    }
    assert(law::positive(j));
    assert forall|f: law::Probe<law::Run<L,V>>| #[trigger] law::expect(actual_left(rows),f)
        == law::expect(j,|s: Node<L,R,V>| f(s.left)) by {
        let probe = |s: Node<L,R,V>| f(s.left);
        let zero = |_: law::Run<R,V>| 0real;
        aligned_columns(rows,f,zero);
        if r > 0real {
            tensor_marginals(left,right,factor,f,zero);
            expect_concat(c,extra,probe);
        } else {
            mass_zero(left,f);
        }
    }
    assert forall|g: law::Probe<law::Run<R,V>>| #[trigger] law::expect(actual_right(rows),g)
        == law::expect(j,|s: Node<L,R,V>| g(s.right)) by {
        let probe = |s: Node<L,R,V>| g(s.right);
        let zero = |_: law::Run<L,V>| 0real;
        aligned_columns(rows,zero,g);
        if r > 0real {
            tensor_marginals(left,right,factor,zero,g);
            expect_concat(c,extra,probe);
        } else {
            mass_zero(right,g);
        }
    }
    let one = law::one::<law::Run<L,V>>();
    assert((|s: Node<L,R,V>| one(s.left)) =~= law::one::<Node<L,R,V>>());
    assert(law::expect(actual_left(rows),one) == marks(j));
    assert forall|f: law::Probe<Node<L,R,V>>| #[trigger] law::expect(c,f)
        == law::expect(j, |s: Node<L,R,V>| if s.matched { f(s) } else { 0real }) by {
        let probe = |s: Node<L,R,V>| if s.matched { f(s) } else { 0real };
        assert(law::on_support(c,|s: Node<L,R,V>| f(s) == probe(s)));
        agree_on_support(c,f,probe);
        if r > 0real {
            let zero = |_: Node<L,R,V>| 0real;
            assert(law::on_support(extra,|s: Node<L,R,V>| probe(s) == zero(s)));
            agree_on_support(extra,probe,zero);
            expect_const(extra,0real);
            expect_concat(c,extra,probe);
        }
    }
}

pub proof fn exact_child_credit<L,R,V>(
    rows: Bins<L,R,V>, v: law::Probe<Node<L,R,V>>,
)
    requires qualified(rows), law::on_support(common(rows),|s: Node<L,R,V>| 0real <= v(s) <= 1real),
    ensures
        law::expect(common(rows),v) == sum(rows,|b: Bin<L,R,V>| lower_overlap(b)*v(matched(b))),
        0real <= law::expect(common(rows),v) <= 1real-remainder(rows),
{
    residual_masses(rows);
    let c = common(rows);
    let atom = |b: Bin<L,R,V>| (matched(b),lower_overlap(b));
    gather_expect(rows,atom,v);
    assert((|b: Bin<L,R,V>| atom(b).1*v(atom(b).0)) =~=
        (|b: Bin<L,R,V>| lower_overlap(b)*v(matched(b))));
    let zero = |_: Node<L,R,V>| 0real;
    assert(law::on_support(c,|s: Node<L,R,V>| zero(s) <= v(s)));
    assert(law::on_support(c,|s: Node<L,R,V>| v(s) <= law::one()(s)));
    law::expect_order(c,zero,v);
    law::expect_order(c,v,law::one());
    expect_const(c,0real);
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(A)]
pub struct Claims<L,R,V,A> {
    pub initial: Option<Bins<L,R,V>>,
    pub at: spec_fn(nat,Node<L,R,V>,A)->Option<Bins<L,R,V>>,
}

pub open spec fn attachment<L,R,V>(
    a: Option<Bins<L,R,V>>, original: law::Distribution<Node<L,R,V>>,
    credit: law::Distribution<Node<L,R,V>>,
) -> bool {
    match a {
        Some(rows) => qualified(rows) && original == joint(rows) && credit == common(rows),
        None => credit.len() == 0,
    }
}

proof fn attached_credit<L,R,V>(
    a: Option<Bins<L,R,V>>, original: law::Distribution<Node<L,R,V>>,
    credit: law::Distribution<Node<L,R,V>>,
)
    requires attachment(a,original,credit),
    ensures graph::credited(original,credit),
{
    if let Some(rows) = a {
        exact_coupling(rows);
    }
}

pub open spec fn attached_node<L,R,V,A>(
    c: Claims<L,R,V,A>, g: graph::Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, i: nat, x: Node<L,R,V>,
    end: nat,
) -> bool {
    &&& i <= end
    &&& (arm.support)(i,x)
    &&& x.matched
    &&& law::agreed(x)
    &&& 0real <= (g.reserve)(i,x)
    &&& (g.reserve)(i,x) == graph::recurrence(g,arm,i,x,end)
    &&& (forall|a: A| i < end && !x.left.stopped && (g.actions)(x.left.view).contains(a)
        ==> #[trigger] graph::closed(g,i,x,a)
            && attachment((c.at)(i,x,a),(arm.joint)(i,x,Some(a),Some(a)),(g.common)(i,x,a)))
}

pub open spec fn attached_graph<L,R,V,A>(
    c: Claims<L,R,V,A>, g: graph::Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, end: nat,
) -> bool {
    &&& attachment(c.initial,arm.jd,g.roots)
    &&& law::on_support(g.roots, |x: Node<L,R,V>| x.matched && g.nodes.contains((0nat,x)))
    &&& (forall|i: nat, x: Node<L,R,V>| #[trigger] g.nodes.contains((i,x))
        ==> attached_node(c,g,arm,i,x,end))
}

proof fn assembled_node<L,R,V,A>(
    g: graph::Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, i: nat, x: Node<L,R,V>, end: nat,
)
    requires
        i <= end, (arm.support)(i,x), x.matched, law::agreed(x), 0real <= (g.reserve)(i,x),
        (g.reserve)(i,x) == graph::recurrence(g,arm,i,x,end),
        forall|a: A| i < end && !x.left.stopped && (g.actions)(x.left.view).contains(a)
            ==> #[trigger] graph::closed(g,i,x,a)
                && graph::credited((arm.joint)(i,x,Some(a),Some(a)),(g.common)(i,x,a)),
    ensures graph::node_ok(g,arm,i,x,end),
{
    reveal(graph::node_ok);
}

pub proof fn qualify_graph<L,R,V,A>(
    c: Claims<L,R,V,A>, g: graph::Graph<L,R,V,A>, arm: law::Arm<L,R,V,A>, end: nat,
)
    requires attached_graph(c,g,arm,end),
    ensures graph::graph_ok(g,arm,end),
{
    attached_credit(c.initial,arm.jd,g.roots);
    assert forall|i: nat, x: Node<L,R,V>| #[trigger] g.nodes.contains((i,x))
        implies graph::node_ok(g,arm,i,x,end) by {
        assert(attached_node(c,g,arm,i,x,end));
        assert forall|a: A| i < end && !x.left.stopped && (g.actions)(x.left.view).contains(a)
            implies #[trigger] graph::closed(g,i,x,a)
                && graph::credited((arm.joint)(i,x,Some(a),Some(a)),(g.common)(i,x,a)) by {
            assert(graph::closed(g,i,x,a));
            attached_credit((c.at)(i,x,a),(arm.joint)(i,x,Some(a),Some(a)),(g.common)(i,x,a));
        }
        assembled_node(g,arm,i,x,end);
    }
}

pub proof fn partial_deployment_gap<L0,R0,L1,R1,V,A,T>(
    real_claims: Claims<L0,R0,V,A>, real_graph: graph::Graph<L0,R0,V,A>, real_arm: law::Arm<L0,R0,V,A>,
    ideal_claims: Claims<L1,R1,V,A>, ideal_graph: graph::Graph<L1,R1,V,A>, ideal_arm: law::Arm<L1,R1,V,A>,
    p: law::Policy<T,V,A>, tape: T, end: nat, reviewed: real,
)
    requires
        attached_graph(real_claims,real_graph,real_arm,end), attached_graph(ideal_claims,ideal_graph,ideal_arm,end),
        law::qualified(graph::carrier(real_arm),p,tape,end),
        law::qualified(graph::carrier(ideal_arm),p,tape,end),
        graph::lawful(p,tape,real_graph.actions), graph::lawful(p,tape,ideal_graph.actions),
        0real <= reviewed <= 1real,
        law::model(real_arm,p,tape,end)-law::model(ideal_arm,p,tape,end) <= reviewed,
        law::model(ideal_arm,p,tape,end)-law::model(real_arm,p,tape,end) <= reviewed,
    ensures ({
        let a = law::deployment(real_arm,p,tape,end);
        let b = law::deployment(ideal_arm,p,tape,end);
        let cap = law::cap_one(reviewed+(1real-graph::initial_reserve(real_graph))
            +(1real-graph::initial_reserve(ideal_graph)));
        &&& a-b <= cap
        &&& b-a <= cap
    }),
{
    qualify_graph(real_claims,real_graph,real_arm,end);
    qualify_graph(ideal_claims,ideal_graph,ideal_arm,end);
    graph::deployment_graph_gap(real_graph,real_arm,ideal_graph,ideal_arm,p,tape,end,reviewed);
}

} // verus!
