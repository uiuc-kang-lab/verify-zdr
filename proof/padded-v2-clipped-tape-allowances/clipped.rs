//! Clip each conditional score before averaging over the exact original law.
use crate::{adaptive_law as law, mixture as mix};
use vstd::prelude::*;

verus! {

pub open spec fn clip<T>(r:mix::Row<T>, d:nat) -> mix::Row<T> {
    mix::Row { allowance: if r.allowance < d { r.allowance } else { d }, ..r }
}

pub proof fn clip_row<T>(r:mix::Row<T>, a:nat, b:nat, d:nat)
    requires mix::qualified(r,a,b,d),
    ensures mix::qualified(clip(r,d),a,b,d),
{
    if d < r.allowance {
        let l = r.real.ballots as int;
        let m = r.real.total as int;
        let v = r.ideal.ballots as int;
        let n = r.ideal.total as int;
        let s = mix::signed(r.real.ballots,r.real.total,r.ideal.ballots,r.ideal.total);
        assert(-m*n <= s <= m*n) by(nonlinear_arith)
            requires 0 <= l <= m, 0 <= v <= n, s == l*n-v*m;
        assert((d as int)*s <= d*m*n && -(d as int)*s <= d*m*n)
            by(nonlinear_arith) requires -m*n <= s <= m*n;
    }
}

pub open spec fn clipped<T>(rows:Seq<mix::Row<T>>, d:nat) -> Seq<mix::Row<T>> {
    rows.map_values(|r:mix::Row<T>| clip(r,d))
}

pub proof fn scores<T>(rows:Seq<mix::Row<T>>, d:nat)
    ensures ({
        let c = clipped(rows,d);
        &&& mix::real(c) == mix::real(rows) && mix::ideal(c) == mix::ideal(rows)
        &&& mix::tape_law(c) == mix::tape_law(rows) && mix::weight(c) == mix::weight(rows)
        &&& mix::allowances(c) == law::sum(rows,|r:mix::Row<T>| r.weight*clip(r,d).allowance)
    }),
    decreases rows.len(),
{
    let c = clipped(rows,d);
    assert(mix::tape_law(c) =~= mix::tape_law(rows));
    if rows.len() > 0 {
        scores(rows.drop_last(),d);
        assert(c.drop_last() =~= clipped(rows.drop_last(),d));
        assert(c.last() == clip(rows.last(),d));
    }
}

pub proof fn average_clipped<T>(rows:Seq<mix::Row<T>>, a:nat,b:nat,d:nat)
    requires a>0, b>0, d>0, mix::weight(rows)>0,
        forall|i:int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0 ==> mix::qualified(rows[i],a,b,d),
    ensures ({
        let s = mix::signed(mix::real(rows),a,mix::ideal(rows),b);
        let fee = law::sum(rows,|r:mix::Row<T>| r.weight*clip(r,d).allowance);
        &&& (d as int)*s <= (a*b)*fee && -(d as int)*s <= (a*b)*fee
    }),
{
    let c = clipped(rows,d);
    assert forall|i:int| 0 <= i < c.len() && (#[trigger] c[i]).weight > 0 implies mix::qualified(c[i],a,b,d) by {
        assert(c[i] == clip(rows[i],d));
        clip_row(rows[i],a,b,d);
    }
    mix::average(c,a,b,d);
    scores(rows,d);
}

}
