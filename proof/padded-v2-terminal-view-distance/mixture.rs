//! Weight each conditional law on its original observable host tape.
use crate::distance as d;
use vstd::prelude::*;

verus! {

pub type Law<C,V> = spec_fn(C)->Seq<d::Bin<V>>;
pub type Test<C,V> = spec_fn(C,V)->bool;

pub open spec fn total<C>(rows:Seq<(C,nat)>) -> nat
    decreases rows.len(),
{
    if rows.len()==0 { 0 } else { total(rows.drop_last())+rows.last().1 }
}

pub open spec fn weighted<C>(rows:Seq<(C,nat)>, f:spec_fn(C)->real) -> real
    decreases rows.len(),
{
    if rows.len()==0 { 0real } else {
        weighted(rows.drop_last(),f) + rows.last().1 as real * f(rows.last().0)
    }
}

pub open spec fn per_tape<C,V>(law:Law<C,V>, test:Test<C,V>) -> spec_fn(C)->real {
    |c:C| d::gap(law(c),|v:V| test(c,v))
}

pub open spec fn maxima<C,V>(law:Law<C,V>) -> spec_fn(C)->real {
    |c:C| d::variation(law(c))
}

pub open spec fn best<C,V>(law:Law<C,V>) -> Test<C,V> {
    |c:C,v:V| d::best(law(c))(v)
}

pub open spec fn worst<C,V>(law:Law<C,V>) -> Test<C,V> {
    |c:C,v:V| d::invert(d::best(law(c)))(v)
}

pub open spec fn qualified<C,V>(rows:Seq<(C,nat)>, law:Law<C,V>) -> bool {
    forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==> {
        let bins = law(rows[i].0);
        &&& d::distinct(bins)
        &&& d::left_total(bins)>0 && d::right_total(bins)>0
    }
}

proof fn accumulate<C,V>(rows:Seq<(C,nat)>, law:Law<C,V>, test:Test<C,V>)
    requires qualified(rows,law),
    ensures ({
        let m = weighted(rows,maxima(law));
        &&& -m <= weighted(rows,per_tape(law,test)) <= m
        &&& weighted(rows,per_tape(law,best(law))) == m
        &&& weighted(rows,per_tape(law,worst(law))) == -m
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let pre = rows.drop_last();
        assert forall|i:int| 0 <= i < pre.len() && (#[trigger] pre[i]).1 > 0 implies ({
            let b = law(pre[i].0);
            &&& d::distinct(b) && d::left_total(b)>0 && d::right_total(b)>0
        }) by { assert(pre[i] == rows[i]); }
        accumulate(pre,law,test);
        let (c,w) = rows.last();
        assert(rows.last() == rows[rows.len()-1]);
        if w > 0 {
            let b = law(c);
            d::normalized_total_variation(b);
            let t = |v:V| test(c,v);
            let hi = |v:V| best(law)(c,v);
            let lo = |v:V| worst(law)(c,v);
            assert(hi =~= d::best(b));
            assert(lo =~= d::invert(d::best(b)));
            let m = d::variation(b);
            let g = d::gap(b,t);
            assert(-m <= g <= m);
            assert(-(w as real*m) <= w as real*g <= w as real*m) by(nonlinear_arith)
                requires w > 0, -m <= g <= m;
            assert(w as real*(-m) == -(w as real*m)) by(nonlinear_arith);
            assert(per_tape(law,best(law))(c) == m);
            assert(per_tape(law,worst(law))(c) == -m);
        } else {
            assert(w as real == 0real);
        }
        reveal(weighted);
        let m = maxima(law)(c);
        assert(w as real * per_tape(law,worst(law))(c) == -(w as real*m));
        assert(w as real * per_tape(law,best(law))(c) == w as real*m);
        assert(-(w as real*m) <= w as real*per_tape(law,test)(c) <= w as real*m);
    }
}

pub proof fn visible_tape_distance<C,V>(rows:Seq<(C,nat)>, law:Law<C,V>)
    requires qualified(rows,law), total(rows)>0,
    ensures ({
        let n = total(rows) as real;
        let m = weighted(rows,maxima(law))/n;
        &&& forall|test:Test<C,V>| -m <= (#[trigger] weighted(rows,per_tape(law,test)))/n <= m
        &&& weighted(rows,per_tape(law,best(law)))/n == m
        &&& weighted(rows,per_tape(law,worst(law)))/n == -m
    }),
{
    let n = total(rows) as real;
    let u = weighted(rows,maxima(law));
    accumulate(rows,law,best(law));
    assert forall|test:Test<C,V>| -u/n <= (#[trigger] weighted(rows,per_tape(law,test)))/n <= u/n by {
        accumulate(rows,law,test);
        let a = weighted(rows,per_tape(law,test));
        assert(-u/n <= a/n <= u/n) by(nonlinear_arith) requires n>0real, -u <= a <= u;
    }
    assert((-u)/n == -(u/n)) by(nonlinear_arith) requires n>0real;
}

} // verus!
