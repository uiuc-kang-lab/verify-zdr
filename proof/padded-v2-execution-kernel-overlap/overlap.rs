//! Exact maximal overlap for two finite laws on complete joint outcomes.
use vstd::prelude::*;

verus! {

pub type Mass = spec_fn(nat) -> nat;
pub type Joint = spec_fn(nat,nat) -> nat;

pub struct Histograms {
    pub size: nat,
    pub left: Mass,
    pub right: Mass,
}

pub open spec fn sum(size:nat, weights:Mass) -> nat
    decreases size,
{
    if size == 0 { 0 } else {
        let prior = (size-1) as nat;
        sum(prior,weights)+weights(prior)
    }
}

proof fn sum_le(size:nat, a:Mass, b:Mass)
    requires forall|i:nat| i < size ==> #[trigger] a(i) <= b(i),
    ensures sum(size,a) <= sum(size,b),
    decreases size,
{
    if size > 0 {
        let prior = (size-1) as nat;
        sum_le(prior,a,b);
        assert(a(prior) <= b(prior));
    }
}

proof fn sum_equal(size:nat, a:Mass, b:Mass)
    requires forall|i:nat| i < size ==> #[trigger] a(i) == b(i),
    ensures sum(size,a) == sum(size,b),
    decreases size,
{
    if size > 0 {
        let prior = (size-1) as nat;
        sum_equal(prior,a,b);
        assert(a(prior) == b(prior));
    }
}

proof fn sum_add(size:nat, a:Mass, b:Mass, both:Mass)
    requires forall|i:nat| i < size ==> #[trigger] both(i) == a(i) + b(i),
    ensures sum(size,both) == sum(size,a) + sum(size,b),
    decreases size,
{
    if size > 0 {
        let prior = (size-1) as nat;
        sum_add(prior,a,b,both);
        assert(both(prior) == a(prior)+b(prior));
    }
}

proof fn sum_scale(size:nat, a:Mass, multiplier:nat)
    ensures sum(size,|i:nat| a(i)*multiplier) == sum(size,a)*multiplier,
    decreases size,
{
    if size > 0 {
        let prior = (size-1) as nat;
        sum_scale(prior,a,multiplier);
        let before = sum(prior,a);
        let last = a(prior);
        let whole = sum(size,a);
        assert(whole*multiplier == before*multiplier+last*multiplier) by(nonlinear_arith)
            requires whole == before+last;
    } else {
        assert(0nat*multiplier==0) by(nonlinear_arith);
    }
}

proof fn sum_point_le(size:nat, a:Mass, i:nat)
    requires i < size,
    ensures a(i) <= sum(size,a),
    decreases size,
{
    let prior = (size-1) as nat;
    if i < prior {
        sum_point_le(prior,a,i);
    }
}

pub open spec fn normalized_left(h:Histograms) -> Mass {
    |i:nat| (h.left)(i)*sum(h.size,h.right)
}

pub open spec fn normalized_right(h:Histograms) -> Mass {
    |i:nat| (h.right)(i)*sum(h.size,h.left)
}

pub open spec fn width(h:Histograms) -> nat {
    sum(h.size,h.left)*sum(h.size,h.right)
}

pub open spec fn diagonal(h:Histograms) -> Mass {
    |i:nat| {
        let a = normalized_left(h)(i);
        let b = normalized_right(h)(i);
        if a <= b { a } else { b }
    }
}

pub open spec fn left_residual(h:Histograms) -> Mass {
    |i:nat| (normalized_left(h)(i)-diagonal(h)(i)) as nat
}

pub open spec fn right_residual(h:Histograms) -> Mass {
    |i:nat| (normalized_right(h)(i)-diagonal(h)(i)) as nat
}

pub open spec fn overlap(h:Histograms) -> nat {
    sum(h.size,diagonal(h))
}

pub open spec fn residual(h:Histograms) -> nat {
    (width(h)-overlap(h)) as nat
}

pub proof fn normalized_histograms(h:Histograms)
    ensures sum(h.size,normalized_left(h)) == width(h), sum(h.size,normalized_right(h)) == width(h),
        sum(h.size,left_residual(h)) == residual(h), sum(h.size,right_residual(h)) == residual(h),
        overlap(h) + residual(h) == width(h),
{
    sum_scale(h.size,h.left,sum(h.size,h.right));
    sum_scale(h.size,h.right,sum(h.size,h.left));
    let n = sum(h.size,h.left);
    let m = sum(h.size,h.right);
    assert(m*n == n*m) by(nonlinear_arith);
    let left = normalized_left(h);
    let right = normalized_right(h);
    let common = diagonal(h);
    let lx = left_residual(h);
    let rx = right_residual(h);
    sum_add(h.size,common,lx,left);
    sum_add(h.size,common,rx,right);
}

pub open spec fn replication(h:Histograms) -> nat {
    if residual(h) > 0 { residual(h) } else { 1 }
}

pub open spec fn shared_at(h:Histograms, i:nat) -> Mass {
    |j:nat| if i == j { diagonal(h)(i)*replication(h) } else { 0 }
}

pub open spec fn coupling(h:Histograms) -> Joint {
    |i:nat,j:nat| shared_at(h,i)(j) + left_residual(h)(i)*right_residual(h)(j)
}

pub open spec fn row(size:nat, joint:Joint, i:nat) -> nat {
    sum(size,|j:nat| joint(i,j))
}

pub open spec fn column(size:nat, joint:Joint, j:nat) -> nat {
    sum(size,|i:nat| joint(i,j))
}

pub open spec fn at_point(point:nat, value:nat) -> Mass {
    |i:nat| if i == point { value } else { 0nat }
}

proof fn sum_single(size:nat, point:nat, value:nat)
    ensures sum(size,at_point(point,value)) == if point < size { value } else { 0 },
    decreases size,
{
    if size > 0 {
        sum_single((size-1) as nat,point,value);
    }
}

proof fn margin(h:Histograms, i:nat, use_left:bool)
    requires i < h.size,
    ensures if use_left {
        row(h.size,coupling(h),i) == normalized_left(h)(i)*replication(h)
    } else {
        column(h.size,coupling(h),i) == normalized_right(h)(i)*replication(h)
    },
{
    normalized_histograms(h);
    let s = replication(h);
    let r = residual(h);
    let d = diagonal(h)(i);
    let own = if use_left { left_residual(h) } else { right_residual(h) };
    let other = if use_left { right_residual(h) } else { left_residual(h) };
    let shares = if use_left { normalized_left(h) } else { normalized_right(h) };
    let shared = shared_at(h,i);
    let product = |j:nat| other(j)*own(i);
    let slice = |j:nat| if use_left { coupling(h)(i,j) } else { coupling(h)(j,i) };
    assert forall|j:nat| j < h.size implies #[trigger] slice(j) == shared(j)+product(j) by {
        let a = own(i);
        let b = other(j);
        assert(a*b == b*a) by(nonlinear_arith);
    }
    sum_add(h.size,shared,product,slice);
    let fixed = d*s;
    sum_single(h.size,i,fixed);
    assert(shared =~= at_point(i,fixed));
    assert(sum(h.size,shared) == fixed);
    let x = own(i);
    sum_scale(h.size,other,x);
    assert(product =~= (|j:nat| other(j)*x));
    assert(sum(h.size,product) == r*x);
    if r == 0 {
        sum_point_le(h.size,own,i);
        assert(own(i) == 0);
    }
    let value = shares(i);
    assert(d*s+r*x == value*s) by(nonlinear_arith)
        requires value==d+x, r==s || x==0;
    if use_left {
        assert(slice =~= (|j:nat| coupling(h)(i,j)));
    } else {
        assert(slice =~= (|j:nat| coupling(h)(j,i)));
    }
}

pub open spec fn agreements(size:nat, joint:Joint) -> nat {
    sum(size,|i:nat| joint(i,i))
}

pub open spec fn total(size:nat, joint:Joint) -> nat {
    sum(size,|i:nat| row(size,joint,i))
}

pub open spec fn mismatch(size:nat, joint:Joint) -> nat {
    (total(size,joint)-agreements(size,joint)) as nat
}

pub proof fn mismatch_counts_all_off_diagonal_cells(size:nat, joint:Joint)
    ensures mismatch(size,joint) == sum(size,
        |i:nat| sum(size,|j:nat| if i != j { joint(i,j) } else { 0nat })),
{
    let rows = |i:nat| row(size,joint,i);
    let common = |i:nat| joint(i,i);
    let different = |i:nat| sum(size,|j:nat| if i != j { joint(i,j) } else { 0nat });
    assert forall|i:nat| i < size implies #[trigger] rows(i) == common(i)+different(i) by {
        let one = joint(i,i);
        let equal = at_point(i,one);
        let unequal = |j:nat| if i != j { joint(i,j) } else { 0nat };
        let complete = |j:nat| joint(i,j);
        sum_single(size,i,one);
        assert(sum(size,equal) == one);
        sum_add(size,equal,unequal,complete);
        assert(sum(size,complete) == sum(size,equal)+sum(size,unequal));
        assert(different(i) == sum(size,unequal));
        assert(rows(i) == sum(size,complete));
        assert(common(i) == one);
    }
    sum_add(size,common,different,rows);
}

pub open spec fn exact(h:Histograms, joint:Joint, scale:nat) -> bool {
    &&& forall|i:nat| i < h.size ==> #[trigger] row(h.size,joint,i) == normalized_left(h)(i)*scale
    &&& forall|i:nat| i < h.size ==> #[trigger] column(h.size,joint,i) == normalized_right(h)(i)*scale
}

proof fn totals(h:Histograms, joint:Joint, scale:nat)
    requires exact(h,joint,scale),
    ensures total(h.size,joint) == width(h)*scale,
{
    normalized_histograms(h);
    let rows = |i:nat| row(h.size,joint,i);
    let scaled = |i:nat| normalized_left(h)(i)*scale;
    sum_equal(h.size,rows,scaled);
    sum_scale(h.size,normalized_left(h),scale);
}

pub proof fn attain_exact_overlap(h:Histograms)
    requires sum(h.size,h.left) > 0, sum(h.size,h.right) > 0,
    ensures exact(h,coupling(h),replication(h)), width(h)*replication(h)>0,
        total(h.size,coupling(h)) == width(h)*replication(h),
        agreements(h.size,coupling(h)) == overlap(h)*replication(h),
        mismatch(h.size,coupling(h)) == residual(h)*replication(h),
{
    let joint = coupling(h);
    let s = replication(h);
    assert forall|i:nat| i < h.size implies #[trigger] row(h.size,joint,i) == normalized_left(h)(i)*s by {
        margin(h,i,true);
    }
    assert forall|i:nat| i < h.size implies #[trigger] column(h.size,joint,i) == normalized_right(h)(i)*s by {
        margin(h,i,false);
    }
    totals(h,joint,s);
    normalized_histograms(h);
    let entries = |i:nat| joint(i,i);
    let scaled = |i:nat| diagonal(h)(i)*s;
    assert forall|i:nat| i < h.size implies #[trigger] entries(i) == scaled(i) by {
        assert(left_residual(h)(i)==0 || right_residual(h)(i)==0);
    }
    sum_equal(h.size,entries,scaled);
    sum_scale(h.size,diagonal(h),s);
    let w = width(h);
    let c = overlap(h);
    let r = residual(h);
    assert(s > 0);
    assert(w*s > 0) by(nonlinear_arith)
        requires w==sum(h.size,h.left)*sum(h.size,h.right), sum(h.size,h.left)>0, sum(h.size,h.right)>0, s>0;
    assert(w*s==c*s+r*s) by(nonlinear_arith) requires w==c+r;
}

pub proof fn any_exact_coupling_has_residual_mismatch(h:Histograms, other:Joint, scale:nat)
    requires exact(h,other,scale),
    ensures agreements(h.size,other) <= overlap(h)*scale,
        residual(h)*scale <= mismatch(h.size,other),
{
    normalized_histograms(h);
    totals(h,other,scale);
    let entries = |i:nat| other(i,i);
    let cap = |i:nat| diagonal(h)(i)*scale;
    assert forall|i:nat| i < h.size implies #[trigger] entries(i) <= cap(i) by {
        sum_point_le(h.size,|j:nat| other(i,j),i);
        sum_point_le(h.size,|j:nat| other(j,i),i);
        if normalized_left(h)(i) <= normalized_right(h)(i) {
            assert(row(h.size,other,i) == cap(i));
        } else {
            assert(column(h.size,other,i) == cap(i));
        }
    }
    sum_le(h.size,entries,cap);
    sum_scale(h.size,diagonal(h),scale);
    let w = width(h);
    let c = overlap(h);
    let r = residual(h);
    assert(w*scale==c*scale+r*scale) by(nonlinear_arith) requires w==c+r;
}

}
