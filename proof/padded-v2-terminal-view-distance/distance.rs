//! Exact total variation of two finite laws on distinct complete terminal views.
use crate::adaptive_law as law;
use vstd::prelude::*;

verus! {

pub struct Bin<V> {
    pub view: V,
    pub left: nat,
    pub right: nat,
}

pub type Test<V> = spec_fn(V)->bool;

pub open spec fn distinct<V>(bins: Seq<Bin<V>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < bins.len()
        ==> (#[trigger] bins[i]).view != (#[trigger] bins[j]).view
}

pub open spec fn left_total<V>(bins: Seq<Bin<V>>) -> nat {
    law::sum(bins,|bin: Bin<V>| bin.left)
}

pub open spec fn right_total<V>(bins: Seq<Bin<V>>) -> nat {
    law::sum(bins,|bin: Bin<V>| bin.right)
}

pub open spec fn left_yes<V>(bins: Seq<Bin<V>>, test: Test<V>) -> nat {
    law::sum(bins,|bin: Bin<V>| if test(bin.view) { bin.left } else { 0 })
}

pub open spec fn right_yes<V>(bins: Seq<Bin<V>>, test: Test<V>) -> nat {
    law::sum(bins,|bin: Bin<V>| if test(bin.view) { bin.right } else { 0 })
}

pub open spec fn signed_at<V>(bin: Bin<V>, l: nat, r: nat) -> int {
    (bin.left as int)*(r as int)-(bin.right as int)*(l as int)
}

pub open spec fn positive(x: int) -> nat {
    if x > 0 { x as nat } else { 0 }
}

pub open spec fn positive_mass<V>(bins: Seq<Bin<V>>, l: nat, r: nat) -> nat {
    law::sum(bins,|bin: Bin<V>| positive(signed_at(bin,l,r)))
}

pub open spec fn negative_mass<V>(bins: Seq<Bin<V>>, l: nat, r: nat) -> nat {
    law::sum(bins,|bin: Bin<V>| positive(-signed_at(bin,l,r)))
}

pub open spec fn numerator<V>(bins: Seq<Bin<V>>) -> nat {
    positive_mass(bins,left_total(bins),right_total(bins))
}

pub open spec fn denominator<V>(bins: Seq<Bin<V>>) -> nat {
    left_total(bins)*right_total(bins)
}

pub open spec fn score_at<V>(bins: Seq<Bin<V>>, test: Test<V>, l: nat, r: nat) -> int {
    (left_yes(bins,test) as int)*(r as int)-(right_yes(bins,test) as int)*(l as int)
}

pub open spec fn score<V>(bins: Seq<Bin<V>>, test: Test<V>) -> int {
    score_at(bins,test,left_total(bins),right_total(bins))
}

pub open spec fn best<V>(bins: Seq<Bin<V>>) -> Test<V> {
    |view: V| exists|i: int| 0 <= i < bins.len() && (#[trigger] bins[i]).view == view
        && signed_at(bins[i],left_total(bins),right_total(bins)) > 0
}

pub open spec fn invert<V>(test: Test<V>) -> Test<V> {
    |view: V| !test(view)
}

pub open spec fn all<V>() -> Test<V> { |_: V| true }

proof fn add_scaled<V>(bins: Seq<Bin<V>>, test: Test<V>, l: nat, r: nat)
    requires bins.len() > 0,
    ensures score_at(bins,test,l,r) == score_at(bins.drop_last(),test,l,r)
        + if test(bins.last().view) { signed_at(bins.last(),l,r) } else { 0 },
{
    let p = bins.drop_last();
    let row = bins.last();
    let a = left_yes(p,test) as int;
    let b = right_yes(p,test) as int;
    let x = row.left as int;
    let y = row.right as int;
    let m = l as int;
    let n = r as int;
    if test(row.view) {
        assert(left_yes(bins,test) as int == a+x && right_yes(bins,test) as int == b+y);
        assert((a+x)*n-(b+y)*m == (a*n-b*m)+(x*n-y*m)) by (nonlinear_arith);
    }
}

proof fn signed_totals<V>(bins: Seq<Bin<V>>, l: nat, r: nat)
    ensures score_at(bins,all(),l,r)
        == (positive_mass(bins,l,r) as int)-(negative_mass(bins,l,r) as int),
        left_yes(bins,all()) == left_total(bins),
        right_yes(bins,all()) == right_total(bins),
    decreases bins.len(),
{
    if bins.len() > 0 {
        signed_totals(bins.drop_last(),l,r);
        add_scaled(bins,all(),l,r);
        let d = signed_at(bins.last(),l,r);
        assert(d == (positive(d) as int)-(positive(-d) as int));
    } else {
        assert((0int)*(l as int) == 0 && (0int)*(r as int) == 0) by (nonlinear_arith);
    }
}

proof fn score_bounded<V>(bins: Seq<Bin<V>>, test: Test<V>, l: nat, r: nat)
    ensures score_at(bins,test,l,r) <= positive_mass(bins,l,r),
        -score_at(bins,test,l,r) <= negative_mass(bins,l,r),
        left_yes(bins,test) <= left_total(bins), right_yes(bins,test) <= right_total(bins),
    decreases bins.len(),
{
    if bins.len() > 0 {
        let p = bins.drop_last();
        let row = bins.last();
        let d = signed_at(row,l,r);
        score_bounded(p,test,l,r);
        add_scaled(bins,test,l,r);
        let added = if test(row.view) { d } else { 0 };
        assert(added <= positive(d) && -added <= positive(-d));
    } else {
        assert((0int)*(l as int) == 0 && (0int)*(r as int) == 0) by (nonlinear_arith);
    }
}

pub proof fn scaled_masses_balance<V>(bins: Seq<Bin<V>>)
    ensures positive_mass(bins,left_total(bins),right_total(bins))
        == negative_mass(bins,left_total(bins),right_total(bins)),
{
    let l = left_total(bins);
    let r = right_total(bins);
    signed_totals(bins,l,r);
    assert(score_at(bins,all(),l,r) == 0);
}

pub proof fn bound_test<V>(bins: Seq<Bin<V>>, test: Test<V>)
    ensures score(bins,test) <= numerator(bins), -score(bins,test) <= numerator(bins),
{
    let l = left_total(bins);
    let r = right_total(bins);
    score_bounded(bins,test,l,r);
    scaled_masses_balance(bins);
}

proof fn positive_selected<V>(bins: Seq<Bin<V>>, i: int)
    requires distinct(bins), 0 <= i < bins.len(),
    ensures best(bins)(bins[i].view) == (signed_at(bins[i],left_total(bins),right_total(bins)) > 0),
{
    let z = bins[i].view;
    let l = left_total(bins);
    let r = right_total(bins);
    if signed_at(bins[i],l,r) > 0 {
        assert(exists|k: int| 0 <= k < bins.len() && (#[trigger] bins[k]).view == z
            && signed_at(bins[k],l,r) > 0);
    } else if best(bins)(z) {
        let j = choose|k: int| 0 <= k < bins.len() && (#[trigger] bins[k]).view == z
            && signed_at(bins[k],l,r) > 0;
        if i < j {
            assert(bins[i].view != bins[j].view);
        } else if j < i {
            assert(bins[j].view != bins[i].view);
        }
        assert(i == j);
    }
}

proof fn use_signs<V>(bins: Seq<Bin<V>>, test: Test<V>, l: nat, r: nat)
    requires forall|i: int| 0 <= i < bins.len() ==> test((#[trigger] bins[i]).view) == (signed_at(bins[i],l,r) > 0),
    ensures score_at(bins,test,l,r) == positive_mass(bins,l,r),
        score_at(bins,invert(test),l,r) == -(negative_mass(bins,l,r) as int),
    decreases bins.len(),
{
    if bins.len() > 0 {
        let p = bins.drop_last();
        let row = bins.last();
        assert(p.len()+1 == bins.len());
        assert(row == bins[bins.len()-1]);
        assert forall|i: int| 0 <= i < p.len()
            implies test((#[trigger] p[i]).view) == (signed_at(p[i],l,r) > 0) by {
            assert(p[i] == bins[i]);
        }
        use_signs(p,test,l,r);
        add_scaled(bins,test,l,r);
        add_scaled(bins,invert(test),l,r);
        let d = signed_at(row,l,r);
        assert(test(row.view) == (d > 0));
        assert((if test(row.view) { d } else { 0 }) == positive(d));
        assert((if invert(test)(row.view) { d } else { 0 }) == -(positive(-d) as int));
    } else {
        assert((0int)*(l as int) == 0 && (0int)*(r as int) == 0) by (nonlinear_arith);
    }
}

pub proof fn exact_total_variation<V>(bins: Seq<Bin<V>>)
    requires distinct(bins), left_total(bins) > 0, right_total(bins) > 0,
    ensures
        0 < denominator(bins) && numerator(bins) <= denominator(bins),
        score(bins,best(bins)) == numerator(bins),
        -score(bins,invert(best(bins))) == numerator(bins),
        forall|test: Test<V>| (#[trigger] score(bins,test)) <= numerator(bins)
            && -score(bins,test) <= numerator(bins),
{
    let l = left_total(bins);
    let r = right_total(bins);
    let f = best(bins);
    assert forall|i: int| 0 <= i < bins.len()
        implies f((#[trigger] bins[i]).view) == (signed_at(bins[i],l,r) > 0) by {
        positive_selected(bins,i);
    }
    use_signs(bins,f,l,r);
    scaled_masses_balance(bins);
    assert forall|test: Test<V>| (#[trigger] score(bins,test)) <= numerator(bins)
        && -score(bins,test) <= numerator(bins) by {
        bound_test(bins,test);
    }
    score_bounded(bins,f,l,r);
    let x = left_yes(bins,f) as int;
    let y = right_yes(bins,f) as int;
    let a = l as int;
    let b = r as int;
    assert(0 < a*b && x*b-y*a <= a*b) by (nonlinear_arith)
        requires 0 < a, 0 < b, 0 <= x <= a, 0 <= y;
}

pub open spec fn arm_rate(accepted: nat, total: nat) -> real {
    (accepted as real)/(total as real)
}

pub open spec fn gap<V>(bins: Seq<Bin<V>>, test: Test<V>) -> real {
    arm_rate(left_yes(bins,test),left_total(bins))-arm_rate(right_yes(bins,test),right_total(bins))
}

pub open spec fn variation<V>(bins: Seq<Bin<V>>) -> real {
    (numerator(bins) as real)/(denominator(bins) as real)
}

proof fn cast_mul(a: int, b: int)
    ensures (a*b) as real == (a as real)*(b as real),
{
    assert((a*b) as real == (a as real)*(b as real)) by (nonlinear_arith);
}

pub proof fn normalized_score<V>(bins: Seq<Bin<V>>, test: Test<V>)
    requires left_total(bins) > 0, right_total(bins) > 0,
    ensures denominator(bins) > 0, gap(bins,test) == (score(bins,test) as real)/(denominator(bins) as real),
{
    let ix = left_yes(bins,test) as int;
    let iy = right_yes(bins,test) as int;
    let il = left_total(bins) as int;
    let ir = right_total(bins) as int;
    let n = denominator(bins) as real;
    let x = ix as real;
    let y = iy as real;
    let l = il as real;
    let r = ir as real;
    cast_mul(ix,ir);
    cast_mul(iy,il);
    cast_mul(il,ir);
    assert(score(bins,test) as real == x*r-y*l && n == l*r);
    let g = gap(bins,test);
    let z = score(bins,test) as real;
    assert(0real < n && n*g == z) by (nonlinear_arith)
        requires 0real < l, 0real < r, n == l*r, g == x/l-y/r, z == x*r-y*l;
    assert(g == z/n) by (nonlinear_arith)
        requires n > 0real, n*g == z;
}

pub proof fn normalized_total_variation<V>(bins: Seq<Bin<V>>)
    requires distinct(bins), left_total(bins) > 0, right_total(bins) > 0,
    ensures
        0real <= variation(bins) <= 1real,
        gap(bins,best(bins)) == variation(bins),
        -gap(bins,invert(best(bins))) == variation(bins),
        forall|test: Test<V>| (#[trigger] gap(bins,test)) <= variation(bins) && -gap(bins,test) <= variation(bins),
{
    exact_total_variation(bins);
    let f = best(bins);
    let g = invert(f);
    normalized_score(bins,f);
    normalized_score(bins,g);
    let n = denominator(bins) as real;
    let v = numerator(bins) as real;
    let low = score(bins,g) as real;
    assert(0real <= v/n <= 1real && -(low/n) == v/n) by (nonlinear_arith)
        requires n > 0real, 0real <= v <= n, -low == v;
    assert forall|test: Test<V>| (#[trigger] gap(bins,test)) <= variation(bins)
        && -gap(bins,test) <= variation(bins) by {
        normalized_score(bins,test);
        let delta = score(bins,test) as real;
        assert(-v <= delta <= v);
        assert(delta/n <= v/n && -(delta/n) <= v/n) by (nonlinear_arith)
            requires n > 0real, -v <= delta <= v;
    }
}

pub type LowerCounts<V> = spec_fn(V)->nat;

pub open spec fn known_common<V>(view: V, left: LowerCounts<V>, right: LowerCounts<V>) -> nat {
    if left(view) <= right(view) { left(view) } else { right(view) }
}

pub open spec fn known_common_mass<V>(bins: Seq<Bin<V>>, left: LowerCounts<V>, right: LowerCounts<V>) -> nat {
    law::sum(bins,|b: Bin<V>| known_common(b.view,left,right))
}

pub open spec fn certified_counts<V>(bins: Seq<Bin<V>>, left: LowerCounts<V>, right: LowerCounts<V>) -> bool {
    forall|i: int| 0 <= i < bins.len() ==> ({
        let bin = #[trigger] bins[i];
        &&& left(bin.view) <= bin.left
        &&& right(bin.view) <= bin.right
    })
}

proof fn qualified_common<V>(bins: Seq<Bin<V>>, l: LowerCounts<V>, r: LowerCounts<V>, total: nat)
    requires certified_counts(bins,l,r),
    ensures known_common_mass(bins,l,r) <= left_total(bins),
        positive_mass(bins,total,total) + total*known_common_mass(bins,l,r) <= total*left_total(bins),
    decreases bins.len(),
{
    if bins.len() == 0 {
        assert(total*0nat == 0) by (nonlinear_arith);
    } else {
        let p = bins.drop_last();
        let b = bins.last();
        assert(p.len()+1 == bins.len() && b == bins[bins.len()-1]);
        assert forall|i: int| 0 <= i < p.len() implies ({
            let bin = #[trigger] p[i];
            &&& l(bin.view) <= bin.left
            &&& r(bin.view) <= bin.right
        }) by { assert(p[i] == bins[i]); }
        qualified_common(p,l,r,total);
        let k = known_common(b.view,l,r);
        let x = b.left;
        let y = b.right;
        assert(k <= x && k <= y);
        let delta = signed_at(b,total,total);
        let d = positive(delta);
        assert(d+total*k <= total*x) by (nonlinear_arith)
            requires k <= x, k <= y, total >= 0,
                d == (if delta > 0 { delta as nat } else { 0 }),
                delta == (x as int)*(total as int)-(y as int)*(total as int);
        let a = left_total(p);
        let c = known_common_mass(p,l,r);
        assert(total*(a+x) == total*a+total*x && total*(c+k) == total*c+total*k)
            by (nonlinear_arith);
    }
}

pub proof fn lower_counts_bound<V>(bins: Seq<Bin<V>>, left: LowerCounts<V>, right: LowerCounts<V>, total: nat)
    requires distinct(bins), total > 0, left_total(bins) == total, right_total(bins) == total,
        certified_counts(bins,left,right),
    ensures ({
        let matched = known_common_mass(bins,left,right);
        let unmatched = (total-matched) as nat;
        &&& matched <= total
        &&& numerator(bins) <= total*unmatched
        &&& variation(bins) <= arm_rate(unmatched,total)
        &&& forall|test: Test<V>| (#[trigger] gap(bins,test)) <= arm_rate(unmatched,total)
            && -gap(bins,test) <= arm_rate(unmatched,total)
    }),
{
    qualified_common(bins,left,right,total);
    let matched = known_common_mass(bins,left,right);
    let remaining = (total-matched) as nat;
    assert(total*remaining+total*matched == total*total) by (nonlinear_arith)
        requires remaining+matched == total;
    let n = total as real;
    let v = numerator(bins) as real;
    let m = remaining as real;
    cast_mul(total as int,total as int);
    cast_mul(total as int,remaining as int);
    assert(v <= n*m && denominator(bins) as real == n*n);
    assert(v/(n*n) <= m/n) by (nonlinear_arith)
        requires n > 0real, v <= n*m;
    assert forall|test: Test<V>| (#[trigger] gap(bins,test)) <= arm_rate(remaining,total)
        && -gap(bins,test) <= arm_rate(remaining,total) by {
        bound_test(bins,test);
        normalized_score(bins,test);
        let delta = score(bins,test) as real;
        assert(-v <= delta <= v);
        assert(delta/(n*n) <= v/(n*n) && -(delta/(n*n)) <= v/(n*n)) by (nonlinear_arith)
            requires n > 0real, -v <= delta <= v;
    }
}

} // verus!
