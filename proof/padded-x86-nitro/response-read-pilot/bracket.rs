//! A fixed read pattern and a fair choice of two public header delays.
use vstd::prelude::*;

verus! {

pub struct Row {
    pub pattern: Seq<nat>,
    pub delay: u64,
    pub weight: nat,
}

pub type Test = spec_fn(Seq<nat>, bool) -> bool;

pub open spec fn mass(rows: Seq<Row>, event: spec_fn(Row)->bool) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else {
        let last = rows.last();
        mass(rows.drop_last(), event) + if event(last) { last.weight } else { 0nat }
    }
}

pub fn delay(fast: u64, slow: u64, late: bool) -> (ns: u64)
    ensures ns == if late { slow } else { fast },
{
    if late { slow } else { fast }
}

// A fair bit gives the two endpoint delays equal mass, independent of the real trial.
pub open spec fn endpoint_votes(pattern: Seq<nat>, fast: u64, slow: u64, d: u64, test: Test) -> nat {
    (if test(pattern,fast <= d) { 1nat } else { 0nat })
    + (if test(pattern,slow <= d) { 1nat } else { 0nat })
}

proof fn tally(rows: Seq<Row>, covered: spec_fn(Row)->bool, yes: spec_fn(Row)->bool,
    simulator_votes: nat)
    requires simulator_votes <= 2,
        forall|r:Row| #[trigger] covered(r) ==> (simulator_votes == 0 ==> !yes(r))
            && (simulator_votes == 2 ==> yes(r)),
    ensures ({
        let n = mass(rows,|r:Row| true);
        let m = mass(rows,covered);
        let v = mass(rows,yes);
        &&& v <= n && m <= n
        &&& simulator_votes == 0 ==> v + m <= n
        &&& simulator_votes == 2 ==> m <= v
    }),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let last = rows.last();
        tally(rows.drop_last(),covered,yes,simulator_votes);
        if covered(last) { assert(simulator_votes == 0 ==> !yes(last)); }
    }
}

pub proof fn joint_deadline(rows: Seq<Row>, pattern: Seq<nat>, fast:u64, slow:u64, d:u64, test:Test)
    requires fast <= slow, mass(rows,|r:Row| true) > 0,
    ensures ({
        let n = mass(rows,|r:Row| true);
        let covered = mass(rows,|r:Row| r.pattern == pattern && fast <= r.delay <= slow);
        let ideal = endpoint_votes(pattern,fast,slow,d,test);
        let accepted = mass(rows,|r:Row| test(r.pattern,r.delay <= d));
        let credit = if 2*covered <= n { 2*covered } else { n };
        &&& 2*accepted + credit <= n*ideal + 2*n
        &&& n*ideal + credit <= 2*accepted + 2*n
    }),
{
    let yes = |r:Row| test(r.pattern,r.delay <= d);
    let matched = |r:Row| r.pattern == pattern && fast <= r.delay <= slow;
    let k = endpoint_votes(pattern,fast,slow,d,test);
    assert forall|r:Row| #[trigger] matched(r) implies
        (k == 0 ==> !yes(r)) && (k == 2 ==> yes(r)) by {
        if r.delay <= d { assert(fast <= d); } else { assert(slow > d); }
    }
    tally(rows,matched,yes,k);
    assert(k == 0 || k == 1 || k == 2);
    if k == 0 {} else if k == 1 {} else {}
}

// w indexes (single,late), (single,on time), (split,late), (split,on time).
pub proof fn split_deadline(w: [nat; 4], d: u64, horizon: u64, test: spec_fn(bool, bool) -> bool)
    requires d <= horizon < u64::MAX,
    ensures ({
        let a = test(false, horizon + 1 <= d);
        let b = test(false, 0 <= d);
        let c = test(true, horizon + 1 <= d);
        let e = test(true, 0 <= d);
        let k = (a as nat) + (b as nat) + (c as nat) + (e as nat);
        let n = w[0] + w[1] + w[2] + w[3];
        let accepted = (if test(false,false) {w[0]} else {0nat})
                 + (if test(false,true) {w[1]} else {0nat})
                 + (if test(true,false) {w[2]} else {0nat})
                 + (if test(true,true) {w[3]} else {0nat});
        &&& 4*accepted <= n*k + 3*n
        &&& n*k <= 4*accepted + 3*n
    }),
{
    let n = w[0] + w[1] + w[2] + w[3];
    let k = (test(false,false) as nat) + (test(false,true) as nat)
          + (test(true,false) as nat) + (test(true,true) as nat);
    let accepted = (if test(false,false) {w[0]} else {0nat})
                 + (if test(false,true) {w[1]} else {0nat})
                 + (if test(true,false) {w[2]} else {0nat})
                 + (if test(true,true) {w[3]} else {0nat});
    assert(horizon + 1 > d && 0 <= d);
    assert(accepted <= n);
    if k == 0 {
        assert(!test(false,false) && !test(false,true) && !test(true,false) && !test(true,true));
        assert(accepted == 0 && n*k == 0);
    } else if k == 4 {
        assert(test(false,false) && test(false,true) && test(true,false) && test(true,true));
        assert(accepted == n);
        assert(n*k == 4*n) by(nonlinear_arith) requires k == 4;
    } else {
        assert(1 <= k <= 3);
        assert(n <= n*k <= 3*n) by(nonlinear_arith)
            requires 1 <= k <= 3, n >= 0;
    }
    assert(4 * accepted <= n * k + 3 * n && n * k <= 4 * accepted + 3 * n);
}
}
