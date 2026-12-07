//! Average fixed-tape scored bounds under the original common host tape law.
use crate::adaptive_law as law;
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub struct Rate {
    pub ballots: nat,
    pub total: nat,
}

pub struct Row<T> {
    pub tape: T,
    pub weight: nat,
    pub real: Rate,
    pub ideal: Rate,
    pub real_scale: nat,
    pub ideal_scale: nat,
    pub allowance: nat,
}

pub open spec fn signed(a: nat, am: nat, b: nat, bm: nat) -> int {
    (a as int) * (bm as int) - (b as int) * (am as int)
}

pub open spec fn qualified<T>(row: Row<T>, a: nat, b: nat, precision: nat) -> bool {
    let left = row.real;
    let right = row.ideal;
    let diff = signed(left.ballots, left.total, right.ballots, right.total);
    let fee = row.allowance * left.total * right.total;
    &&& left.total > 0 && right.total > 0
    &&& left.ballots <= left.total && right.ballots <= right.total
    &&& row.real_scale * left.total == a && row.ideal_scale * right.total == b
    &&& (precision as int) * diff <= fee && -(precision as int) * diff <= fee
}

pub open spec fn real<T>(rows: Seq<Row<T>>) -> nat {
    law::sum(rows, |row: Row<T>| row.weight * (row.real_scale * row.real.ballots))
}

pub open spec fn ideal<T>(rows: Seq<Row<T>>) -> nat {
    law::sum(rows, |row: Row<T>| row.weight * (row.ideal_scale * row.ideal.ballots))
}

pub open spec fn allowances<T>(rows: Seq<Row<T>>) -> nat {
    law::sum(rows, |row: Row<T>| row.weight * row.allowance)
}

pub open spec fn weight<T>(rows: Seq<Row<T>>) -> nat {
    law::sum(rows, |row: Row<T>| row.weight)
}

pub open spec fn tape_law<T>(rows: Seq<Row<T>>) -> Seq<(T, nat)> {
    rows.map_values(|row: Row<T>| (row.tape, row.weight))
}

proof fn scaled_row<T>(row: Row<T>, a: nat, b: nat, d: nat)
    requires qualified(row, a, b, d),
    ensures ({
        let s = signed(row.real_scale * row.real.ballots, a, row.ideal_scale * row.ideal.ballots, b);
        &&& (d as int) * s <= (a * b) * row.allowance
        &&& -(d as int) * s <= (a * b) * row.allowance
    }),
{
    let l = row.real.ballots as int;
    let r = row.ideal.ballots as int;
    let lm = row.real.total as int;
    let rm = row.ideal.total as int;
    let ls = row.real_scale as int;
    let rs = row.ideal_scale as int;
    let old = l * rm - r * lm;
    let new = signed(row.real_scale * row.real.ballots, a, row.ideal_scale * row.ideal.ballots, b);
    let scale = ls * rs;
    let fee = (row.allowance as int) * lm * rm;
    assert((ls * l) * (b as int) == scale * (l * rm)) by(nonlinear_arith)
        requires rs * rm == b, scale == ls * rs;
    assert((rs * r) * (a as int) == scale * (r * lm)) by(nonlinear_arith)
        requires ls * lm == a, scale == ls * rs;
    let u = l * rm;
    let v = r * lm;
    assert(scale * (u - v) == scale * u - scale * v) by(nonlinear_arith);
    assert(new == scale * old);
    assert(0 <= scale) by(nonlinear_arith) requires 0 <= ls, 0 <= rs, scale == ls * rs;
    lemma_mul_inequality((d as int) * old, fee, scale);
    lemma_mul_inequality(-(d as int) * old, fee, scale);
    assert(fee * scale == (row.allowance as int) * ((ls * lm) * (rs * rm))) by(nonlinear_arith)
        requires fee == (row.allowance as int) * lm * rm, scale == ls * rs;
    assert(ls * lm == a as int && rs * rm == b as int);
    assert(fee * scale == (row.allowance as int) * ((a as int) * (b as int)));
    assert(fee * scale == ((a * b) * row.allowance) as int) by(nonlinear_arith)
        requires fee * scale == (row.allowance as int) * ((a as int) * (b as int));
    assert((d as int) * new == ((d as int) * old) * scale &&
        -(d as int) * new == (-(d as int) * old) * scale) by(nonlinear_arith)
        requires new == scale * old;
}

proof fn add_scaled(a: int, b: int, l0: int, r0: int, l: int, r: int, w: int)
    ensures (l0 + w * l) * b - (r0 + w * r) * a == l0 * b - r0 * a + w * (l * b - r * a),
{
    assert((l0 + w * l) * b - (r0 + w * r) * a == l0 * b - r0 * a + w * (l * b - r * a))
        by(nonlinear_arith);
}

proof fn add_weighted_bound(d: int, old: int, entry: int, w: int, prev: int, next: int)
    requires w >= 0, d * old <= prev, -d * old <= prev,
        w > 0 ==> d * entry <= next && -d * entry <= next,
    ensures d * (old + w * entry) <= prev + w * next && -d * (old + w * entry) <= prev + w * next,
{
    if w == 0 {
        assert(w * entry == 0 && w * next == 0) by(nonlinear_arith) requires w == 0;
    } else {
        lemma_mul_inequality(d * entry, next, w);
        lemma_mul_inequality(-d * entry, next, w);
        assert(d * (old + w * entry) == d * old + w * (d * entry)) by(nonlinear_arith);
        assert(-d * (old + w * entry) == -d * old + w * (-d * entry)) by(nonlinear_arith);
    }
}

pub proof fn average<T>(rows: Seq<Row<T>>, a: nat, b: nat, d: nat)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).weight > 0
        ==> qualified(rows[i], a, b, d),
    ensures ({
        let s = signed(real(rows), a, ideal(rows), b);
        &&& (d as int) * s <= (a * b) * allowances(rows)
        &&& -(d as int) * s <= (a * b) * allowances(rows)
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prev = rows.drop_last();
        assert(prev.len() + 1 == rows.len());
        assert forall|i: int| 0 <= i < prev.len() && (#[trigger] prev[i]).weight > 0
            implies qualified(prev[i], a, b, d) by { assert(prev[i] == rows[i]); }
        average(prev, a, b, d);
        let row = rows.last();
        assert(row == rows[rows.len() - 1]);
        let s = signed(row.real_scale * row.real.ballots, a, row.ideal_scale * row.ideal.ballots, b);
        let old = signed(real(prev), a, ideal(prev), b);
        let new = signed(real(rows), a, ideal(rows), b);
        let w = row.weight as int;
        let common = (a * b) as int;
        if w > 0 { scaled_row(row, a, b, d); }
        add_scaled(a as int, b as int, real(prev) as int, ideal(prev) as int,
            (row.real_scale * row.real.ballots) as int, (row.ideal_scale * row.ideal.ballots) as int, w);
        assert(new == old + w * s);
        add_weighted_bound(d as int, old, s, w, common * (allowances(prev) as int), common * (row.allowance as int));
        assert(common * (allowances(rows) as int) ==
            common * (allowances(prev) as int) + w * (common * (row.allowance as int))) by(nonlinear_arith)
            requires allowances(rows) == allowances(prev) + row.weight * row.allowance, w == row.weight;
        assert((d as int) * new <= common * (allowances(rows) as int));
        assert(-(d as int) * new <= common * (allowances(rows) as int));
    } else {
        assert(real(rows) == 0 && ideal(rows) == 0 && allowances(rows) == 0);
        assert(signed(0, a, 0, b) == 0) by(nonlinear_arith);
        assert((d as int) * 0 == 0 && -(d as int) * 0 == 0) by(nonlinear_arith);
    }
}

}
