//! Charge discrepancies between modeled ballot counts and original scored packet rates.
use crate::{adaptive_law as law, composition as combined};
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub open spec fn rate_gap(c: combined::Counts, roster: nat, scored: nat) -> nat {
    combined::distance(c.modeled * roster, scored * c.total)
}

pub open spec fn numerator(a: combined::Counts, b: combined::Counts, p: combined::Packet,
    slack_real: nat, slack_ideal: nat) -> nat {
    combined::numer(a, b, p) + p.precision * (slack_real * b.total + slack_ideal * a.total)
}

proof fn signed_distance(a: nat, b: nat, limit: nat)
    requires combined::distance(a, b) <= limit,
    ensures a as int - b as int <= limit, b as int - a as int <= limit,
{}

proof fn direction(a: combined::Counts, b: combined::Counts, p: combined::Packet,
    ra: nat, rb: nat, sa: nat, sb: nat)
    requires combined::covered(a), combined::covered(b),
        rate_gap(a, p.roster, ra) <= sa, rate_gap(b, p.roster, rb) <= sb,
        p.precision as int * (ra as int - rb as int) <= p.fee,
    ensures (p.precision * p.roster) as int * combined::score(a, b) <= numerator(a, b, p, sa, sb),
{
    let x = a.total as int;
    let y = b.total as int;
    let r = p.roster as int;
    let d = p.precision as int;
    let ma = a.modeled as int;
    let mb = b.modeled as int;
    let pa = ra as int;
    let pb = rb as int;
    let va = a.deployment as int;
    let vb = b.deployment as int;
    let ca = combined::charge(a) as int;
    let cb = combined::charge(b) as int;
    let gap_a = ma * r - pa * x;
    let gap_b = pb * y - mb * r;
    let outer_a = va - ma;
    let outer_b = mb - vb;
    let factor = d * r;
    let mass = x * y;
    let outer = outer_a * y + outer_b * x;
    let gaps = gap_a * y + gap_b * x;
    let middle = d * (pa - pb);

    signed_distance(a.modeled * p.roster, ra * a.total, sa);
    signed_distance(b.modeled * p.roster, rb * b.total, sb);
    assert(gap_a == (a.modeled * p.roster) as int - (ra * a.total) as int)
        by(nonlinear_arith)
        requires gap_a == ma * r - pa * x, ma == a.modeled, r == p.roster, pa == ra, x == a.total;
    assert(gap_b == (rb * b.total) as int - (b.modeled * p.roster) as int)
        by(nonlinear_arith)
        requires gap_b == pb * y - mb * r, mb == b.modeled, r == p.roster, pb == rb, y == b.total;
    assert(a.retained <= a.total && b.retained <= b.total);
    lemma_mul_inequality(outer_a, ca, y);
    lemma_mul_inequality(outer_b, cb, x);
    lemma_mul_inequality(gap_a, sa as int, y);
    lemma_mul_inequality(gap_b, sb as int, x);
    assert(factor >= 0 && mass >= 0) by(nonlinear_arith)
        requires d >= 0, r >= 0, x >= 0, y >= 0, factor == d * r, mass == x * y;
    lemma_mul_inequality(outer, ca * y + cb * x, factor);
    lemma_mul_inequality(gaps, sa as int * y + sb as int * x, d);
    lemma_mul_inequality(middle, p.fee as int, mass);

    assert(r * (ma * y - mb * x) == mass * (pa - pb) + gaps) by(nonlinear_arith)
        requires mass == x * y, gaps == gap_a * y + gap_b * x,
            gap_a == ma * r - pa * x, gap_b == pb * y - mb * r;
    assert(va * y - vb * x == ma * y - mb * x + outer) by(nonlinear_arith)
        requires outer == outer_a * y + outer_b * x, outer_a == va - ma, outer_b == mb - vb;
    assert(factor * (va * y - vb * x) == middle * mass + factor * outer + d * gaps)
        by(nonlinear_arith)
        requires factor == d * r, middle == d * (pa - pb),
            r * (ma * y - mb * x) == mass * (pa - pb) + gaps,
            va * y - vb * x == ma * y - mb * x + outer;
    assert((a.total * b.total * p.fee) as int == (p.fee as int) * mass) by(nonlinear_arith)
        requires mass == x * y, x == a.total, y == b.total;
    assert(((p.precision * p.roster)
        * (combined::charge(a) * b.total + combined::charge(b) * a.total)) as int
        == (ca * y + cb * x) * factor) by(nonlinear_arith)
        requires factor == d * r, d == p.precision, r == p.roster,
            ca == combined::charge(a), cb == combined::charge(b), x == a.total, y == b.total;
    assert((p.precision * (sa * b.total + sb * a.total)) as int
        == (sa as int * y + sb as int * x) * d) by(nonlinear_arith)
        requires d == p.precision, x == a.total, y == b.total;
}

pub proof fn combine(a: combined::Counts, b: combined::Counts, p: combined::Packet,
    slack_real: nat, slack_ideal: nat)
    requires combined::covered(a), combined::covered(b), combined::middle(p),
        rate_gap(a, p.roster, p.real) <= slack_real,
        rate_gap(b, p.roster, p.ideal) <= slack_ideal,
    ensures
        (p.precision * p.roster) as int * combined::score(a, b)
            <= numerator(a, b, p, slack_real, slack_ideal),
        -(p.precision * p.roster) as int * combined::score(a, b)
            <= numerator(a, b, p, slack_real, slack_ideal),
{
    signed_distance(p.precision * p.real, p.precision * p.ideal, p.fee);
    assert(p.precision as int * (p.real as int - p.ideal as int)
        == (p.precision * p.real) as int - (p.precision * p.ideal) as int) by(nonlinear_arith);
    assert(p.precision as int * (p.ideal as int - p.real as int)
        == (p.precision * p.ideal) as int - (p.precision * p.real) as int) by(nonlinear_arith);
    direction(a, b, p, p.real, p.ideal, slack_real, slack_ideal);
    direction(b, a, p, p.ideal, p.real, slack_ideal, slack_real);
    assert(combined::score(b, a) == -combined::score(a, b));
    assert((p.precision * p.roster) as int * combined::score(b, a)
        == -(p.precision * p.roster) as int * combined::score(a, b)) by(nonlinear_arith)
        requires combined::score(b, a) == -combined::score(a, b);
    assert(a.total * b.total * p.fee == b.total * a.total * p.fee) by(nonlinear_arith);
    assert(numerator(a, b, p, slack_real, slack_ideal) == numerator(b, a, p, slack_ideal, slack_real));
}

pub proof fn exact_special_case(a: combined::Counts, b: combined::Counts, p: combined::Packet)
    requires combined::covered(a), combined::covered(b), combined::middle(p), combined::compatible(a, b, p),
    ensures
        numerator(a, b, p, 0, 0) == combined::numer(a, b, p),
        (p.precision * p.roster) as int * combined::score(a, b) <= numerator(a, b, p, 0, 0),
        -(p.precision * p.roster) as int * combined::score(a, b) <= numerator(a, b, p, 0, 0),
{
    combined::combine(a, b, p);
    assert(p.precision * (0nat * b.total + 0nat * a.total) == 0) by(nonlinear_arith);
}

// The witness uses one common integer scale for the two original marginals.
// Unresolved rows keep their original weight in the full population.
pub struct Ballot {
    pub mass: nat,
    pub modeled: bool,
    pub scored: bool,
    pub resolved: bool,
}

pub open spec fn modeled_vote(b: Ballot) -> nat { if b.modeled { b.mass } else { 0 } }
pub open spec fn scored_vote(b: Ballot) -> nat { if b.scored { b.mass } else { 0 } }
pub open spec fn unresolved(b: Ballot) -> nat { if b.resolved { 0 } else { b.mass } }

pub open spec fn modeled_mass(rows: Seq<Ballot>) -> nat { law::sum(rows, |b| modeled_vote(b)) }
pub open spec fn scored_mass(rows: Seq<Ballot>) -> nat { law::sum(rows, |b| scored_vote(b)) }
pub open spec fn unresolved_mass(rows: Seq<Ballot>) -> nat { law::sum(rows, |b| unresolved(b)) }

pub proof fn weighted_gap(rows: Seq<Ballot>)
    requires forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).resolved
        ==> rows[i].modeled == rows[i].scored,
    ensures combined::distance(modeled_mass(rows), scored_mass(rows)) <= unresolved_mass(rows),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        let last = rows.last();
        assert forall|i: int| 0 <= i < prefix.len() && (#[trigger] prefix[i]).resolved
            implies prefix[i].modeled == prefix[i].scored by { assert(prefix[i] == rows[i]); }
        weighted_gap(prefix);
        assert(last == rows[rows.len() - 1]);
        assert(modeled_vote(last) as int - scored_vote(last) as int <= unresolved(last));
        assert(scored_vote(last) as int - modeled_vote(last) as int <= unresolved(last));
        signed_distance(modeled_mass(prefix), scored_mass(prefix), unresolved_mass(prefix));
        reveal(law::sum);
    }
}

pub proof fn weighted_rate_gap(a: combined::Counts, roster: nat, scored: nat, rows: Seq<Ballot>)
    requires law::sum(rows, |b: Ballot| b.mass) == a.total * roster,
        modeled_mass(rows) == a.modeled * roster,
        scored_mass(rows) == scored * a.total,
        forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).resolved
            ==> rows[i].modeled == rows[i].scored,
    ensures rate_gap(a, roster, scored) <= unresolved_mass(rows),
{
    weighted_gap(rows);
}

pub proof fn different_masses()
{
    let a = combined::Counts { total: 10, deployment: 7, modeled: 6, retained: 9 };
    let b = combined::Counts { total: 12, deployment: 1, modeled: 3, retained: 10 };
    let p = combined::Packet { real: 3, ideal: 2, roster: 6, precision: 2, fee: 2 };
    assert(combined::covered(a) && combined::covered(b) && combined::middle(p));
    assert(rate_gap(a, p.roster, p.real) == 6 && rate_gap(b, p.roster, p.ideal) == 6);
    combine(a, b, p, 6, 6);
    assert(combined::score(a, b) == 74);
    assert(combined::numer(
        combined::Counts { total: 10, deployment: 7, modeled: 6, retained: 9 },
        combined::Counts { total: 12, deployment: 1, modeled: 3, retained: 10 },
        combined::Packet { real: 3, ideal: 2, roster: 6, precision: 2, fee: 2 },
    ) == 624) by(compute);
    assert(p.precision * (6nat * b.total + 6nat * a.total) == 264) by(nonlinear_arith)
        requires p.precision == 2, b.total == 12, a.total == 10;
    assert(numerator(a, b, p, 6, 6) == 888);
    assert((p.precision * p.roster) as int * combined::score(a, b) == 888) by(nonlinear_arith)
        requires p.precision == 2, p.roster == 6, combined::score(a, b) == 74;
}

} // verus!
