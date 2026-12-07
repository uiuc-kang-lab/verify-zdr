//! The original application allowance is unchanged by the terminal journal test.
use crate::{application_gap as app_gap, envelope as host, gap,
    host_composition as combined, optional_application as app, optional_arm as arm,
    packet_distance as packet, packet_views, prepending_terminal as terminal, serial_timing as serial,
    substitution as sub, timing_session as timed, transport};
use crate::raw_application::packet_rate as rate;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support};
use vstd::prelude::*;

verus! {

pub open spec fn numerator(b:app_gap::Bound) -> nat {
    gap::numerator(b.real,b.ideal,b.packet,b.real_uncovered,b.ideal_uncovered)
}

pub open spec fn denominator(b:app_gap::Bound) -> nat {
    (b.packet.precision * b.packet.roster) * (b.real.total * b.ideal.total)
}

pub open spec fn same_costs(a:app_gap::Bound, b:app_gap::Bound) -> bool {
    &&& a.real.total == b.real.total &&& a.ideal.total == b.ideal.total
    &&& a.real.retained == b.real.retained &&& a.ideal.retained == b.ideal.retained
    &&& a.real_uncovered == b.real_uncovered &&& a.ideal_uncovered == b.ideal_uncovered
    &&& a.packet.fee == b.packet.fee &&& a.packet.roster == b.packet.roster
    &&& a.packet.precision == b.packet.precision
    &&& numerator(a) == numerator(b) &&& denominator(a) == denominator(b)
}

pub proof fn invariant_counts<X,L,M,Z,A,H,E>(old:arm::Arm<L,M,A,H,E>, new:arm::Arm<L,M,A,H,E>,
    rows:f::Law<X>, map:rate::MapStart<X,L,M,Z>, policy:host::Policy<Z,A,H>,
    old_test:host::Test<Z,A,H,E>, new_test:host::Test<Z,A,H,E>)
    requires old.left == new.left, old.right == new.right, old.history == new.history,
        old.width == new.width, old.depth == new.depth,
    ensures ({
        let a = arm::counts(old,rows,map,policy,old_test);
        let b = arm::counts(new,rows,map,policy,new_test);
        a.total == b.total && a.retained == b.retained
    }),
{
    let old_row = |x:X| arm::row_for(old,x,map,policy,old_test);
    let new_row = |x:X| arm::row_for(new,x,map,policy,new_test);
    let a = |x:X| old_row(x).retained;
    let b = |x:X| new_row(x).retained;
    assert(a =~= b) by {
        assert forall|x:X| #[trigger] a(x) == b(x) by {
            assert(arm::row_for(old,x,map,policy,old_test).retained ==
                arm::row_for(new,x,map,policy,new_test).retained);
        }
    }
    reveal(arm::counts);
    assert(arm::counts(old,rows,map,policy,old_test).retained == f::expectation(rows,a));
    assert(arm::counts(new,rows,map,policy,new_test).retained == f::expectation(rows,b));
}

pub open spec fn result<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    fixed:packet::Fixed<P,B,C,G,K,Q,V,Z>, keys:Seq<packet_views::Journal<Q,V>>,
    test:sub::Test<Z,Q,V>, precision:nat, real_arm:app::Arm<L,M,Q,V>, ideal_arm:app::Arm<R,I,Q,V>,
    real_cuts:app::Attachment<X,L,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    ideal_cuts:app::Attachment<Y,R,I,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
) -> app_gap::Bound {
    let p = sub::retest(fixed.setup,test);
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,fixed.boundary,fixed.returns,fixed.stops,
        seq![fixed.worker],fixed.body,fixed.epoch,fixed.address,fixed.fuel);
    let units = packet::units(packet::packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys));
    let middle = packet::packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,units);
    app_gap::original_allowance::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        p,fixed.stops,game,real_arm,ideal_arm,real_cuts,ideal_cuts,middle)
}

pub open spec fn probability_gap(b:app_gap::Bound) -> real {
    b.real.deployment as real / b.real.total as real
        - b.ideal.deployment as real / b.ideal.total as real
}

pub open spec fn allowance(b:app_gap::Bound) -> real {
    (numerator(b) as real) / (denominator(b) as real)
}

proof fn cast_product(a:int,b:int)
    ensures (a*b) as real == (a as real)*(b as real),
{
    assert((a*b) as real == (a as real)*(b as real)) by (nonlinear_arith);
}

pub proof fn normalize(b:app_gap::Bound)
    requires app_gap::bounded(b), b.packet.precision > 0, b.packet.roster > 0,
    ensures denominator(b) > 0, -allowance(b) <= probability_gap(b) <= allowance(b),
{
    let il = b.real.total as int;
    let ir = b.ideal.total as int;
    let ix = b.real.deployment as int;
    let iy = b.ideal.deployment as int;
    let l = il as real;
    let r = ir as real;
    let x = ix as real;
    let y = iy as real;
    let scale = b.packet.precision*b.packet.roster;
    let s = scale as real;
    let d = denominator(b) as real;
    let n = numerator(b) as real;
    let cross = combined::score(b.real,b.ideal);
    assert(scale > 0) by (nonlinear_arith)
        requires scale == b.packet.precision*b.packet.roster, b.packet.precision > 0, b.packet.roster > 0;
    assert(l > 0real && r > 0real && s > 0real);
    cast_product(il,ir);
    cast_product(scale as int,il*ir);
    assert(d == s*(l*r));
    assert(d > 0real) by (nonlinear_arith) requires d == s*(l*r), l > 0real, r > 0real, s > 0real;
    cast_product(ix,ir);
    cast_product(iy,il);
    assert(cross as real == x*r-y*l);
    reveal(app_gap::bounded);
    let upper = (scale as int)*cross;
    let lower = -(scale as int)*cross;
    assert(upper <= numerator(b) && lower <= numerator(b));
    assert(upper as real <= n && lower as real <= n);
    cast_product(scale as int,cross);
    cast_product(-(scale as int),cross);
    assert(upper as real == s*(cross as real) && lower as real == (-s)*(cross as real));
    assert((-s)*(cross as real) == -(s*(cross as real))) by (nonlinear_arith);
    assert(-n <= s*(cross as real) <= n);
    let a = x/l;
    let c = y/r;
    assert(a*l == x && c*r == y) by (nonlinear_arith)
        requires a == x/l, c == y/r, l > 0real, r > 0real;
    assert((a-c)*d == s*(cross as real)) by (nonlinear_arith)
        requires d == s*(l*r), cross as real == x*r-y*l, a*l == x, c*r == y;
    let bound = n/d;
    assert(bound*d == n) by (nonlinear_arith) requires bound == n/d, d > 0real;
    assert(-bound <= a-c <= bound) by (nonlinear_arith)
        requires d > 0real, bound*d == n, -n <= (a-c)*d <= n;
}

pub proof fn all_test<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    fixed:packet::Fixed<P,B,C,G,K,Q,V,Z>, keys:Seq<packet_views::Journal<Q,V>>,
    precision:nat, test:sub::Test<Z,Q,V>, real_arm:app::Arm<L,M,Q,V>, ideal_arm:app::Arm<R,I,Q,V>,
    real_cuts:app::Attachment<X,L,M,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    ideal_cuts:app::Attachment<Y,R,I,serial::Session<B,C,G,K,Q,V>,Z,Q,V>,
    real_missing: crate::adaptive_law::Missing<L,timed::Round<Q,V>>,
    ideal_missing: crate::adaptive_law::Missing<R,timed::Round<Q,V>>,
)
    requires packet::covered_packet::<N,D,_,_,_,_,_,_,_,_>(fixed,keys), precision > 0,
        support::worker_mass(fixed.worker.start.law) > 0,
        ({
            let p = fixed.setup;
            let roster = seq![fixed.worker];
            let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,fixed.boundary,fixed.returns,fixed.stops,
                roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel);
            &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,fixed.stops,game,real_arm,real_cuts,true)
            &&& app::qualifies::<N,D,_,_,_,_,_,_,_,_,_,_,_>(p,fixed.stops,game,ideal_arm,ideal_cuts,false)
            &&& transport::qualified_tape::<N,D,P,X,L,M,B,C,G,K,Q,V,Z>(p,fixed.boundary,fixed.returns,fixed.stops,
                roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel,real_cuts,true)
            &&& transport::qualified_tape::<N,D,P,Y,R,I,B,C,G,K,Q,V,Z>(p,fixed.boundary,fixed.returns,fixed.stops,
                roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel,ideal_cuts,false)
        }),
    ensures ({
        let tape = fixed.setup.native.tape;
        let left = transport::retest_arm(real_arm,tape,test,real_missing);
        let right = transport::retest_arm(ideal_arm,tape,test,ideal_missing);
        let baseline = result::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
            fixed,keys,fixed.setup.test,precision,real_arm,ideal_arm,real_cuts,ideal_cuts);
        let retested = result::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
            fixed,keys,test,precision,left,right,real_cuts,ideal_cuts);
        &&& same_costs(baseline,retested) &&& app_gap::bounded(retested)
        &&& denominator(baseline) > 0
        &&& -allowance(baseline) <= probability_gap(retested) <= allowance(baseline)
    }),
{
    let p = fixed.setup;
    let roster = seq![fixed.worker];
    let tape = p.native.tape;
    let left = transport::retest_arm(real_arm,tape,test,real_missing);
    let right = transport::retest_arm(ideal_arm,tape,test,ideal_missing);
    transport::qualifies::<N,D,P,X,L,M,B,C,G,K,Q,V,Z>(p,test,fixed.boundary,fixed.returns,fixed.stops,
        roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel,real_arm,real_cuts,true,real_missing);
    transport::qualifies::<N,D,P,Y,R,I,B,C,G,K,Q,V,Z>(p,test,fixed.boundary,fixed.returns,fixed.stops,
        roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel,ideal_arm,ideal_cuts,false,ideal_missing);
    transport::same_mask::<N,D,P,X,B,C,G,K,Q,V,Z>(p,test,fixed.boundary,fixed.returns,fixed.stops,
        roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel,real_cuts.claimed,true);
    transport::same_mask::<N,D,P,Y,B,C,G,K,Q,V,Z>(p,test,fixed.boundary,fixed.returns,fixed.stops,
        roster,fixed.body,fixed.epoch,fixed.address,fixed.fuel,ideal_cuts.claimed,false);
    app_gap::selected_histogram::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(fixed,test,keys,precision,
        left,right,real_cuts,ideal_cuts);
    let original = result::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        fixed,keys,p.test,precision,real_arm,ideal_arm,real_cuts,ideal_cuts);
    let replaced = result::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        fixed,keys,test,precision,left,right,real_cuts,ideal_cuts);
    let roots = crate::population::rows(crate::hybrid::laws(roster));
    invariant_counts(real_arm,left,crate::raw_application::paired(roots,real_cuts.kernel),
        real_cuts.map,p.policy,p.test,test);
    invariant_counts(ideal_arm,right,crate::raw_application::paired(roots,ideal_cuts.kernel),
        ideal_cuts.map,p.policy,p.test,test);
    assert(same_costs(original,replaced));
    normalize(replaced);
}

} // verus!
