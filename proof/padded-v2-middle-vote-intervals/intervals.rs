//! Signed comparison of independently weighted original stopped votes.
use crate::bridge;
use vstd::prelude::*;

verus! {

pub struct Row {
    pub weight: nat,
    pub known: Option<bool>,
}

pub struct Mass {
    pub lower: nat,
    pub upper: nat,
    pub total: nat,
}

pub open spec fn mass(rows: Seq<Row>) -> Mass
    decreases rows.len(),
{
    if rows.len() == 0 { Mass { lower: 0, upper: 0, total: 0 } }
    else {
        let prior = mass(rows.drop_last());
        let r = rows.last();
        Mass {
            lower: prior.lower + if r.known == Some(true) { r.weight } else { 0 },
            upper: prior.upper + if r.known == Some(false) { 0 } else { r.weight },
            total: prior.total + r.weight,
        }
    }
}

pub open spec fn compatible(rows: Seq<Row>, votes: Seq<bool>) -> bool {
    &&& rows.len() == votes.len()
    &&& forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).known.is_some()
        ==> votes[i] == rows[i].known.unwrap()
}

pub open spec fn yes(rows: Seq<Row>, votes: Seq<bool>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 }
    else { yes(rows.drop_last(), votes.drop_last()) + if votes.last() { rows.last().weight } else { 0 } }
}

pub open spec fn fill(rows: Seq<Row>, value: bool) -> Seq<bool> {
    rows.map(|_: int, row: Row| match row.known { Some(v) => v, None => value })
}

pub proof fn kept_bounds(rows: Seq<Row>, votes: Seq<bool>)
    requires compatible(rows,votes),
    ensures mass(rows).lower <= yes(rows,votes) <= mass(rows).upper <= mass(rows).total,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rp = rows.drop_last();
        let vp = votes.drop_last();
        assert forall|i: int| 0 <= i < rp.len() && (#[trigger] rp[i]).known.is_some()
            implies vp[i] == rp[i].known.unwrap() by {
            assert(rp[i] == rows[i] && vp[i] == votes[i]);
        }
        kept_bounds(rp,vp);
        assert(rows.last() == rows[rows.len()-1] && votes.last() == votes[rows.len()-1]);
    }
}

pub proof fn fill_bounds(rows: Seq<Row>, value: bool)
    ensures compatible(rows,fill(rows,value)),
        yes(rows,fill(rows,value)) == if value { mass(rows).upper } else { mass(rows).lower },
    decreases rows.len(),
{
    let votes = fill(rows,value);
    assert forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).known.is_some()
        implies votes[i] == rows[i].known.unwrap() by {};
    if rows.len()>0 {
        let prior = rows.drop_last();
        fill_bounds(prior,value);
        assert(votes.drop_last() =~= fill(prior,value));
        assert(votes.last() == if rows.last().known.is_some() { rows.last().known.unwrap() } else { value });
    }
}

pub open spec fn share(votes: nat, total: nat) -> real { (votes as real) / (total as real) }

pub proof fn share_order(a: nat, b: nat, total: nat)
    requires a <= b, total > 0,
    ensures share(a,total) <= share(b,total),
{
    let d = total as real;
    let x = share(a,total);
    let y = share(b,total);
    assert(x*d == a as real && y*d == b as real) by (nonlinear_arith)
        requires d > 0real, x == (a as real)/d, y == (b as real)/d;
    assert(x <= y) by (nonlinear_arith) requires d > 0real, x*d <= y*d;
}

pub proof fn shares_of_unit(total: nat)
    requires total > 0,
    ensures share(0,total) == 0real, share(total,total) == 1real,
{
    assert(share(0,total) == 0real && share(total,total) == 1real) by (nonlinear_arith)
        requires total > 0, share(0,total) == 0real/(total as real),
            share(total,total) == (total as real)/(total as real);
}

pub open spec fn rate(rows: Seq<Row>, votes: Seq<bool>) -> real {
    share(yes(rows,votes),mass(rows).total)
}

pub open spec fn low(rows: Seq<Row>) -> real {
    share(mass(rows).lower,mass(rows).total)
}

pub open spec fn high(rows: Seq<Row>) -> real {
    share(mass(rows).upper,mass(rows).total)
}

pub struct Directed {
    pub lower: real,
    pub upper: real,
}

pub open spec fn middle(left: Seq<Row>, right: Seq<Row>) -> Directed {
    Directed { lower: low(left)-high(right), upper: high(left)-low(right) }
}

pub proof fn rate_bounds(rows: Seq<Row>, votes: Seq<bool>)
    requires compatible(rows,votes), mass(rows).total > 0,
    ensures 0real <= low(rows) <= rate(rows,votes) <= high(rows) <= 1real,
{
    let m = mass(rows);
    kept_bounds(rows,votes);
    shares_of_unit(m.total);
    share_order(0,m.lower,m.total);
    share_order(m.lower,yes(rows,votes),m.total);
    share_order(yes(rows,votes),m.upper,m.total);
    share_order(m.upper,m.total,m.total);
}

pub proof fn directed(left: Seq<Row>, right: Seq<Row>, l: Seq<bool>, r: Seq<bool>)
    requires compatible(left,l), compatible(right,r), mass(left).total > 0, mass(right).total > 0,
    ensures ({
        let bounds = middle(left,right);
        &&& -1real <= bounds.lower <= rate(left,l)-rate(right,r) <= bounds.upper <= 1real
    }),
{
    rate_bounds(left,l);
    rate_bounds(right,r);
}

pub proof fn tight(left: Seq<Row>, right: Seq<Row>)
    requires mass(left).total > 0, mass(right).total > 0,
    ensures ({
        let bounds = middle(left,right);
        &&& compatible(left,fill(left,false)) && compatible(right,fill(right,true))
        &&& rate(left,fill(left,false))-rate(right,fill(right,true)) == bounds.lower
        &&& compatible(left,fill(left,true)) && compatible(right,fill(right,false))
        &&& rate(left,fill(left,true))-rate(right,fill(right,false)) == bounds.upper
    }),
{
    fill_bounds(left,false);
    fill_bounds(right,true);
    fill_bounds(left,true);
    fill_bounds(right,false);
}

pub open spec fn stop_bounds(bounds: Directed, release: real, response: real) -> Directed {
    let lower = bounds.lower-release-response;
    let upper = bounds.upper+release+response;
    Directed {
        lower: if lower > -1real { lower } else { -1real },
        upper: if upper < 1real { upper } else { 1real },
    }
}

pub proof fn compose_price(
    bounds: Directed, real_rate: real, reviewed: real, alternate: real, installed: real,
    release: real, response: real,
)
    requires
        0real <= real_rate <= 1real, 0real <= installed <= 1real,
        bounds.lower <= reviewed-alternate <= bounds.upper,
        bridge::within(real_rate,reviewed,release), bridge::within(alternate,installed,response),
    ensures ({
        let stop = stop_bounds(bounds,release,response);
        -1real <= stop.lower <= real_rate-installed <= stop.upper <= 1real
    }),
{}

pub proof fn composed(
    reference: Seq<Row>, alternate: Seq<Row>, left_votes: Seq<bool>, right_votes: Seq<bool>,
    real_rate: real, installed: real, release: real, response: real,
)
    requires
        compatible(reference,left_votes), compatible(alternate,right_votes),
        mass(reference).total > 0, mass(alternate).total > 0,
        0real <= real_rate <= 1real, 0real <= installed <= 1real,
        bridge::within(real_rate,rate(reference,left_votes),release),
        bridge::within(rate(alternate,right_votes),installed,response),
    ensures ({
        let stop = stop_bounds(middle(reference,alternate),release,response);
        -1real <= stop.lower <= real_rate-installed <= stop.upper <= 1real
    }),
{
    directed(reference,alternate,left_votes,right_votes);
    compose_price(middle(reference,alternate),real_rate,rate(reference,left_votes),
        rate(alternate,right_votes),installed,release,response);
}

} // verus!
