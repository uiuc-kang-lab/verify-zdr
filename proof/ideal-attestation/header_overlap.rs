// Coverage certificates for unequal finite public probability laws.
use confined_boundary::finite_oracle::{weight, Law};
use confined_boundary::receipt_public_law::{atom, excess, excess_sum, indicator, restricted, support, test_gap};
use vstd::prelude::*;

verus! {

pub open spec fn covered<X>(actual: Law<X>, known: Law<X>) -> bool {
    forall|x: X| #[trigger] atom(known,x) <= #[trigger] atom(actual,x)
}

// Each certificate ticket uses the product of the two original denominators.
pub open spec fn fits<X>(common: Law<X>, left: Law<X>, right: Law<X>) -> bool {
    forall|x: X| #[trigger] atom(common,x) <= #[trigger] atom(left,x) * weight(right)
}

spec fn on<X>(table: Law<X>, keys: Set<X>) -> nat {
    restricted(table,keys,|_: X| true)
}

proof fn insert<X>(table: Law<X>, keys: Set<X>, x: X)
    requires !keys.contains(x),
    ensures on(table,keys.insert(x)) == on(table,keys) + atom(table,x),
    decreases table.len(),
{
    if table.len()>0 { insert(table.drop_last(),keys,x); }
}

proof fn limits<X>(table: Law<X>, keys: Set<X>)
    ensures on(table,keys) <= weight(table),
        support(table).subset_of(keys) ==> on(table,keys)==weight(table),
        keys.is_empty() ==> on(table,keys)==0,
    decreases table.len(),
{
    if table.len()>0 {
        if support(table).subset_of(keys) { assert(support(table.drop_last()).subset_of(keys)); }
        limits(table.drop_last(),keys);
    }
}

proof fn scan_bound<X>(a: Law<X>, b: Law<X>, common: Law<X>, scan: Law<X>)
    requires fits(common,a,b), fits(common,b,a),
    ensures excess_sum(a,b,scan) + on(common,support(scan)) <= on(a,support(scan))*weight(b),
    decreases scan.len(),
{
    let keys=support(scan);
    if scan.len()==0 {
        limits(common,keys);
        limits(a,keys);
    } else {
        let prior=scan.drop_last(); let seen=support(prior); let x=scan.last().0;
        scan_bound(a,b,common,prior);
        if seen.contains(x) {
            assert(keys =~= seen);
        } else {
            insert(common,seen,x); insert(a,seen,x);
            assert(atom(common,x)<=atom(a,x)*weight(b));
            assert(atom(common,x)<=atom(b,x)*weight(a));
            assert(excess(a,b,x)+atom(common,x)<=atom(a,x)*weight(b));
            assert((on(a,seen)+atom(a,x))*weight(b)
                   ==on(a,seen)*weight(b)+atom(a,x)*weight(b)) by(nonlinear_arith);
        }
    }
}

// A scan of all rows of a followed by the certificate covers the certificate,
// including any zero-weight labels absent from a.
proof fn extend<X>(a: Law<X>, b: Law<X>, suffix: Law<X>)
    ensures support(suffix).subset_of(support(a+suffix)),
        excess_sum(a,b,a) <= excess_sum(a,b,a+suffix),
    decreases suffix.len(),
{
    if suffix.len()==0 {
        assert(a+suffix =~= a);
    } else {
        let prior=suffix.drop_last();
        extend(a,b,prior);
        assert((a+suffix).drop_last() =~= a+prior);
        assert((a+suffix).last()==suffix.last());
    }
}

proof fn one_direction<X>(a: Law<X>, b: Law<X>, common: Law<X>)
    requires fits(common,a,b), fits(common,b,a),
    ensures excess_sum(a,b,a)+weight(common)<=weight(a)*weight(b),
{
    let scan=a+common;
    extend(a,b,common);
    scan_bound(a,b,common,scan);
    limits(common,support(scan)); limits(a,support(scan));
    vstd::arithmetic::mul::lemma_mul_inequality(on(a,support(scan)) as int,weight(a) as int,weight(b) as int);
}

pub proof fn overlap_bound<X>(a: Law<X>, b: Law<X>, common: Law<X>)
    requires fits(common,a,b), fits(common,b,a),
    ensures excess_sum(a,b,a)+weight(common)<=weight(a)*weight(b),
            excess_sum(b,a,b)+weight(common)<=weight(a)*weight(b),
{
    one_direction(a,b,common); one_direction(b,a,common);
    assert(weight(a)*weight(b)==weight(b)*weight(a)) by(nonlinear_arith);
}

pub open spec fn shared<X>(known: Law<X>, reference: Law<X>, total: nat, x: X) -> nat {
    let l=atom(known,x)*weight(reference); let r=atom(reference,x)*total;
    if l<r {l} else {r}
}

// Keep one row per observed label, even if the supplied lower counts are split
// into several differently weighted rows for that label.
pub open spec fn certificate<X>(known: Law<X>, reference: Law<X>, total: nat, scan: Law<X>) -> Law<X>
    decreases scan.len(),
{
    if scan.len()==0 {Seq::empty()} else {
        let prior=scan.drop_last(); let x=scan.last().0;
        let out=certificate(known,reference,total,prior);
        if support(prior).contains(x) {out} else {out.push((x,shared(known,reference,total,x)))}
    }
}

proof fn certificate_atom<X>(known: Law<X>, reference: Law<X>, total: nat, scan: Law<X>, x: X)
    ensures atom(certificate(known,reference,total,scan),x) ==
        (if support(scan).contains(x) {shared(known,reference,total,x)} else {0nat}),
    decreases scan.len(),
{
    if scan.len()>0 {
        let prior=scan.drop_last(); let last=scan.last().0;
        certificate_atom(known,reference,total,prior,x);
        let out=certificate(known,reference,total,prior);
        assert(out.push((last,shared(known,reference,total,last))).drop_last() =~= out);
    }
}

pub proof fn partial_coverage<X>(a: Law<X>, b: Law<X>, known: Law<X>, pass: spec_fn(X)->bool)
    requires covered(a,known),
    ensures ({
        let total=weight(a)*weight(b);
        let common=weight(certificate(known,b,weight(a),known));
        let u=confined_boundary::finite_oracle::expectation(a,indicator(pass))*weight(b);
        let v=confined_boundary::finite_oracle::expectation(b,indicator(pass))*weight(a);
        &&& common<=total
        &&& excess_sum(a,b,a)+common<=total
        &&& excess_sum(b,a,b)+common<=total
        &&& u+common<=v+total && v+common<=u+total
    }),
{
    let c=certificate(known,b,weight(a),known);
    assert forall|x: X| #[trigger] atom(c,x)<=#[trigger] atom(a,x)*weight(b) by {
        certificate_atom(known,b,weight(a),known,x);
        assert(atom(known,x)<=atom(a,x));
        vstd::arithmetic::mul::lemma_mul_inequality(atom(known,x) as int,atom(a,x) as int,weight(b) as int);
    }
    assert forall|x: X| #[trigger] atom(c,x)<=#[trigger] atom(b,x)*weight(a) by {
        certificate_atom(known,b,weight(a),known,x);
    }
    overlap_bound(a,b,c);
    test_gap(a,b,pass); test_gap(b,a,pass);
}

proof fn complete_scan<X>(a: Law<X>, b: Law<X>, scan: Law<X>)
    ensures excess_sum(a,b,scan)+weight(certificate(a,b,weight(a),scan))
        ==on(a,support(scan))*weight(b),
    decreases scan.len(),
{
    if scan.len()==0 {
        limits(a,support(scan));
    } else {
        let p=scan.drop_last(); let seen=support(p); let x=scan.last().0;
        complete_scan(a,b,p);
        if seen.contains(x) {
            assert(support(scan) =~= seen);
        } else {
            insert(a,seen,x);
            let c=certificate(a,b,weight(a),p);
            assert(certificate(a,b,weight(a),scan).drop_last() =~= c);
            assert(shared(a,b,weight(a),x)+excess(a,b,x)==atom(a,x)*weight(b));
            assert((on(a,seen)+atom(a,x))*weight(b)==on(a,seen)*weight(b)+atom(a,x)*weight(b))
                by(nonlinear_arith);
        }
    }
}

pub proof fn complete_coverage<X>(a: Law<X>, b: Law<X>)
    ensures excess_sum(a,b,a)+weight(certificate(a,b,weight(a),a))==weight(a)*weight(b),
{
    complete_scan(a,b,a);
    limits(a,support(a));
}

// Project tickets before aggregating equal public labels. A partially checked
// row can contribute up to its original multiplicity, including zero.
pub open spec fn project<T,X>(rows: Law<T>, label: spec_fn(T)->X) -> Law<X>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (r,w)=rows.last();
        project(rows.drop_last(),label).push((label(r),w))
    }
}

pub open spec fn certified_rows<T,X>(rows: Law<T>, label: spec_fn(T)->X,
    checked: spec_fn(int,T)->nat) -> Law<X>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (r,w)=rows.last(); let n=checked(rows.len() as int-1,r);
        certified_rows(rows.drop_last(),label,checked).push((label(r),if n<w {n} else {w}))
    }
}

proof fn last_atom<X>(table: Law<X>, x: X)
    requires table.len()>0,
    ensures atom(table,x)==atom(table.drop_last(),x)+(if table.last().0==x {table.last().1} else {0nat}),
{
    let f=confined_boundary::finite_oracle::atom(x);
    let y=table.last().0; let w=table.last().1;
    assert(atom(table,x)==confined_boundary::finite_oracle::expectation(table,f));
    assert(atom(table.drop_last(),x)==confined_boundary::finite_oracle::expectation(table.drop_last(),f));
    assert(atom(table,x)==atom(table.drop_last(),x)+w*f(y));
    if y==x { assert(f(y)==1 && w*f(y)==w); } else { assert(f(y)==0 && w*f(y)==0); }
}

pub proof fn partial_projection<T,X>(rows: Law<T>, label: spec_fn(T)->X, checked: spec_fn(int,T)->nat)
    ensures covered(project(rows,label),certified_rows(rows,label,checked)),
        weight(project(rows,label))==weight(rows),
    decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();
        partial_projection(prev,label,checked);
        let actual=project(rows,label); let lower=certified_rows(rows,label,checked);
        assert(actual.drop_last() =~= project(prev,label));
        assert(lower.drop_last() =~= certified_rows(prev,label,checked));
        assert forall|x:X| #[trigger] atom(lower,x)<=#[trigger] atom(actual,x) by {
            last_atom(actual,x); last_atom(lower,x);
            assert(atom(certified_rows(prev,label,checked),x)<=atom(project(prev,label),x));
        }
    }
}
}
