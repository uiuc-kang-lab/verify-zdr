//! Receipt-relative integer times for the serial collector's read calls.
//! Each row includes the whole returned chunk. A final empty chunk records EOF.
//! The report must bracket every return that can be visible at the chosen stop.
//! A weighted report law describes the deployment only if its marginal is valid.
use vstd::prelude::*;

verus! {

pub struct Call {
    pub start: int,
    pub end: int,
    pub data: Seq<u8>,
}

pub type Clock = spec_fn(Call) -> int;
pub type History = Seq<Seq<u8>>;
pub type Test = spec_fn(History) -> bool;

pub open spec fn serial(rows: Seq<Call>) -> bool {
    &&& forall|i:int| 0 <= i < rows.len() ==> #[trigger] rows[i].start <= rows[i].end
    &&& forall|i:int,j:int| 0 <= i < j < rows.len() ==> rows[i].end <= rows[j].start
}

pub open spec fn within(rows: Seq<Call>, clock: Clock) -> bool {
    forall|i:int| 0 <= i < rows.len() ==> rows[i].start <= #[trigger] clock(rows[i]) <= rows[i].end
}

pub open spec fn prefix(rows: Seq<Call>, clock: Clock, stop: int) -> History
    decreases rows.len(),
{
    if rows.len() == 0 || clock(rows[0]) > stop { seq![] }
    else { seq![rows[0].data] + prefix(rows.drop_first(), clock, stop) }
}

pub open spec fn early() -> Clock { |c:Call| c.start }
pub open spec fn late() -> Clock { |c:Call| c.end }

// Only one serial call can straddle a stop strictly before its end. The
// endpoints realize both possible prefixes under the bracketing constraints.
pub proof fn exact_support(rows: Seq<Call>, clock: Clock, stop: int)
    requires serial(rows), within(rows, clock),
    ensures
        within(rows, early()), within(rows, late()),
        prefix(rows, clock, stop) == prefix(rows, early(), stop)
            || prefix(rows, clock, stop) == prefix(rows, late(), stop),
    decreases rows.len(),
{
    reveal_with_fuel(prefix, 2);
    if rows.len() > 0 {
        assert(rows[0].start <= clock(rows[0]) <= rows[0].end);
        let tail = rows.drop_first();
        assert forall|i:int| 0 <= i < tail.len() implies #[trigger] tail[i] == rows[i + 1] by {}
        assert(serial(tail) && within(tail, clock));
        exact_support(tail, clock, stop);
        if rows[0].end <= stop {
            assert(clock(rows[0]) <= stop);
        } else if rows[0].start <= stop {
            if tail.len() > 0 {
                assert(rows[0].end <= rows[1].start);
                assert(tail[0].start <= clock(tail[0]));
            }
            assert(prefix(tail, clock, stop).len() == 0);
            assert(prefix(tail, early(), stop).len() == 0);
            if clock(rows[0]) <= stop {
                assert(prefix(tail, clock, stop) =~= prefix(tail, early(), stop));
            }
        }
    }
}

pub type Law = spec_fn(nat) -> Seq<Call>;
pub type Clocks = spec_fn(nat) -> Clock;
pub type Weight = spec_fn(nat) -> real;

pub open spec fn mass(n: nat, w: Weight, event: spec_fn(nat) -> bool) -> real
    decreases n,
{
    if n == 0 { 0real } else {
        let i = (n - 1) as nat;
        mass(i, w, event) + if event(i) { w(i) } else { 0real }
    }
}

pub open spec fn accepted(rows: Law, clocks: Clocks, stop: int, test: Test) -> spec_fn(nat) -> bool {
    |i:nat| test(prefix(rows(i), clocks(i), stop))
}

// For any one test (including a nonmonotone test on returned bytes and EOF),
// choose the accepting endpoint on each report if one exists for the upper
// bound; choose a rejecting endpoint if one exists for the lower bound.
pub open spec fn endpoint(rows: Law, stop: int, test: Test, upper: bool) -> Clocks {
    |i:nat| if test(prefix(rows(i), early(), stop)) == upper { early() } else { late() }
}

pub proof fn sharp_mass(n: nat, rows: Law, w: Weight, clocks: Clocks, stop: int, test: Test)
    requires forall|i:nat| i < n ==> #[trigger] w(i) >= 0real
        && serial(rows(i)) && within(rows(i), clocks(i)),
    ensures ({
        let lo = endpoint(rows, stop, test, false);
        let hi = endpoint(rows, stop, test, true);
        &&& forall|i:nat| i < n ==> within(#[trigger] rows(i), lo(i)) && within(rows(i), hi(i))
        &&& mass(n, w, accepted(rows, lo, stop, test))
            <= mass(n, w, accepted(rows, clocks, stop, test))
            <= mass(n, w, accepted(rows, hi, stop, test))
    }),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        assert(w(i) >= 0real);
        sharp_mass(i, rows, w, clocks, stop, test);
        exact_support(rows(i), clocks(i), stop);
    }
}

// Subtract independently attained endpoints. The two laws may have different
// supports and weights; normalization to unit mass gives a probability gap.
pub proof fn stopped_gap(n: nat, left: Law, p: Weight, a: Clocks,
                         m: nat, right: Law, q: Weight, b: Clocks, stop: int, test: Test)
    requires
        forall|i:nat| i < n ==> #[trigger] p(i) >= 0real && serial(left(i)) && within(left(i), a(i)),
        forall|i:nat| i < m ==> #[trigger] q(i) >= 0real && serial(right(i)) && within(right(i), b(i)),
    ensures ({
        let votes = |r:Law,c:Clocks| accepted(r,c,stop,test);
        let extremum = |r:Law,upper:bool| endpoint(r,stop,test,upper);
        let gap = mass(n,p,votes(left,a)) - mass(m,q,votes(right,b));
        &&& mass(n,p,votes(left,extremum(left,false))) - mass(m,q,votes(right,extremum(right,true))) <= gap
        &&& gap <= mass(n,p,votes(left,extremum(left,true))) - mass(m,q,votes(right,extremum(right,false)))
    }),
{
    sharp_mass(n, left, p, a, stop, test);
    sharp_mass(m, right, q, b, stop, test);
}

// Even with identical publication, receipt and answer, the bracket-only
// model permits point laws with the same read entry and distinct returns.
pub proof fn no_delay_law(stop: int, bytes: Seq<u8>)
    requires bytes.len() > 0,
    ensures ({
        let call = Call { start: stop - 1, end: stop + 1, data: bytes };
        let rows = seq![call];
        &&& serial(rows) && within(rows, early()) && within(rows, late())
        &&& prefix(rows, early(), stop) == seq![bytes]
        &&& prefix(rows, late(), stop) == Seq::<Seq<u8>>::empty()
    }),
{
    reveal_with_fuel(prefix, 2);
    let call = Call { start: stop - 1, end: stop + 1, data: bytes };
    let rows = seq![call];
    assert(rows[0] == call);
    assert(rows.drop_first().len() == 0);
    assert(prefix(rows,early(),stop) =~= seq![bytes]);
}

}
