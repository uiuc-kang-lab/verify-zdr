//! Fixed x86 numerical allowances on the original modeled and deployed tests.
use crate::{all_policy_application as app, audited_exterior as audited, envelope as host,
    host_composition as combined, hybrid, mixture as mix, native_scored as native,
    optional_host_mixture as opt, serial_timing as serial, soundness, timing_session as timed,
    transfer, uniform};
use app::same_row as paired;
use confined_boundary::{effects::Hash, finite_oracle as f, noise_nk::Primitives};
use roster::{noise, support};
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub open spec fn resolution() -> nat { 65536 }

pub open spec fn bound(real_denominator: nat, ideal_denominator: nat) -> app::Limit {
    app::Limit { real_denominator, ideal_denominator, precision: resolution(), allowance: 5 }
}

pub open spec fn five_terms(a: combined::Counts, b: combined::Counts, packet: combined::Packet,
    audit: uniform::Audit) -> bool {
    &&& audit.retained_real <= a.total
    &&& audit.retained_ideal <= b.total
    &&& resolution() * packet.fee <= packet.precision * packet.roster
    &&& resolution() * (a.total - audit.retained_real) <= a.total
    &&& resolution() * (b.total - audit.retained_ideal) <= b.total
    &&& resolution() * audit.uncovered_real <= packet.roster * a.total
    &&& resolution() * audit.uncovered_ideal <= packet.roster * b.total
}

proof fn scaled_term(charge: nat, denominator: nat, multiplier: nat)
    requires resolution()*charge <= denominator,
    ensures resolution()*(multiplier*charge) <= multiplier*denominator,
{
    let x = charge as int;
    let r = resolution() as int;
    let m = multiplier as int;
    let d = denominator as int;
    lemma_mul_inequality(r*x,d,m);
    assert(r*(m*x) == (r*x)*m && d*m == m*d) by(nonlinear_arith);
}

pub proof fn compact_fits(a: combined::Counts, b: combined::Counts, packet: combined::Packet,
    audit: uniform::Audit)
    requires five_terms(a,b,packet,audit),
    ensures resolution() * uniform::compact_budget(a,b,packet,audit)
        <= (packet.precision * packet.roster) * (5 * a.total * b.total),
{
    let l = a.total;
    let r = b.total;
    let q = packet.precision;
    let roster = packet.roster;
    let unit = q*roster;
    let lr = (l-audit.retained_real) as nat;
    let ir = (r-audit.retained_ideal) as nat;
    let m = l*r;
    let cap = unit*m;
    let t1 = m*packet.fee;
    let t2 = (unit*r)*lr;
    let t3 = (unit*l)*ir;
    let t4 = (q*r)*audit.uncovered_real;
    let t5 = (q*l)*audit.uncovered_ideal;
    scaled_term(packet.fee,unit,m);
    scaled_term(lr,l,unit*r);
    scaled_term(ir,r,unit*l);
    scaled_term(audit.uncovered_real,roster*l,q*r);
    scaled_term(audit.uncovered_ideal,roster*r,q*l);
    assert(m*unit == cap && (unit*r)*l == cap && (unit*l)*r == cap) by(nonlinear_arith)
        requires unit == q*roster, m == l*r, cap == unit*m;
    assert((q*r)*(roster*l) == cap && (q*l)*(roster*r) == cap) by(nonlinear_arith)
        requires unit == q*roster, m == l*r, cap == unit*m;
    let outer = unit*(lr*r+ir*l);
    let partial = q*(audit.uncovered_real*r+audit.uncovered_ideal*l);
    assert(outer == t2+t3) by(nonlinear_arith)
        requires outer == unit*(lr*r+ir*l), t2 == (unit*r)*lr, t3 == (unit*l)*ir;
    let u = audit.uncovered_real;
    let v = audit.uncovered_ideal;
    assert(partial == t4+t5) by(nonlinear_arith)
        requires partial == q*(u*r+v*l), t4 == (q*r)*u, t5 == (q*l)*v;
    assert(uniform::compact_budget(a,b,packet,audit) == t1+t2+t3+t4+t5);
    let d = resolution();
    assert(d*(t1+t2+t3+t4+t5) == d*t1+d*t2+d*t3+d*t4+d*t5) by(nonlinear_arith)
        requires d == 65536;
    assert(5*cap == unit*(5*l*r)) by(nonlinear_arith) requires cap == unit*m, m == l*r;
}

pub open spec fn numerical_witness<X,Y,S,M,I,Z,Q,V>(witness: paired::Trial<X,Y,S,M,I,Z,Q,V>)
    -> paired::Trial<X,Y,S,M,I,Z,Q,V> {
    paired::Trial { row: mix::Row { allowance: 5, ..witness.row }, ..witness }
}

pub open spec fn numerical_family<X,Y,S,M,I,Z,Q,V>(
    witness: spec_fn(app::Policy<Z,Q,V>,Z)->paired::Trial<X,Y,S,M,I,Z,Q,V>,
) -> spec_fn(app::Policy<Z,Q,V>,Z)->paired::Trial<X,Y,S,M,I,Z,Q,V> {
    |policy: app::Policy<Z,Q,V>, z: Z| numerical_witness(witness(policy,z))
}

pub open spec fn original_coverage<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, fuel: nat, tape: Z,
    real_side: app::Original<L,X,M,Z,Q,V>, ideal_side: app::Original<R,Y,I,Z,Q,V>,
    real_limits: audited::Limits<X>, ideal_limits: audited::Limits<Y>,
    witness: paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    real_denominator: nat, ideal_denominator: nat,
) -> bool {
    let fixed = opt::on_tape(p,tape);
    let game = opt::game_on_tape::<D,_,_,_,_,_,_,_,_>(p,enrollment,roster,body,fuel,tape);
    let l = app::side(real_side,witness.real_cuts);
    let r = app::side(ideal_side,witness.ideal_cuts);
    let a = opt::counts(p,roster,l);
    let b = opt::counts(p,roster,r);
    let packet = hybrid::ballots::packet::<N,_>(roster,game.driver,game.initial,fuel,
        witness.packet_precision,witness.masses);
    let audit = audited::measured_at_limits(roster,real_side,ideal_side,witness,real_limits,ideal_limits);
    &&& app::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(fixed,enrollment,game,real_side,witness.real_cuts,true)
    &&& app::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(fixed,enrollment,game,ideal_side,witness.ideal_cuts,false)
    &&& witness.row.tape == tape
    &&& opt::recorded(witness.row.real,a) && opt::recorded(witness.row.ideal,b)
    &&& witness.row.real_scale * witness.row.real.total == real_denominator
    &&& witness.row.ideal_scale * witness.row.ideal.total == ideal_denominator
    &&& witness.packet_precision > 0
    &&& hybrid::ballots::qualified::<N,_>(roster,seq![],game.driver,game.initial,fuel,witness.masses)
    &&& five_terms(a,b,packet,audit)
}

pub proof fn qualified_numerical_trial<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, fuel: nat, tape: Z,
    real_side: app::Original<L,X,M,Z,Q,V>, ideal_side: app::Original<R,Y,I,Z,Q,V>,
    real_limits: audited::Limits<X>, ideal_limits: audited::Limits<Y>,
    witness: paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    real_denominator: nat, ideal_denominator: nat,
)
    requires original_coverage::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        p,enrollment,roster,body,fuel,tape,real_side,ideal_side,real_limits,ideal_limits,witness,
        real_denominator,ideal_denominator),
    ensures paired::native_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        p,enrollment,roster,body,fuel,tape,audited::at_limits(real_side,real_limits),
        audited::at_limits(ideal_side,ideal_limits),numerical_witness(witness),
        bound(real_denominator,ideal_denominator)),
{
    let fixed = opt::on_tape(p,tape);
    let game = opt::game_on_tape::<D,_,_,_,_,_,_,_,_>(p,enrollment,roster,body,fuel,tape);
    let a = opt::counts(p,roster,app::side(real_side,witness.real_cuts));
    let b = opt::counts(p,roster,app::side(ideal_side,witness.ideal_cuts));
    let packet = hybrid::ballots::packet::<N,_>(roster,game.driver,game.initial,fuel,
        witness.packet_precision,witness.masses);
    let audit = audited::measured_at_limits(roster,real_side,ideal_side,witness,real_limits,ideal_limits);
    let real_selected = audited::at_limits(real_side,real_limits);
    let ideal_selected = audited::at_limits(ideal_side,ideal_limits);
    audited::same_source_at_limits(real_side,real_limits);
    audited::same_source_at_limits(ideal_side,ideal_limits);
    assert(app::side(real_selected,witness.real_cuts) == app::side(real_side,witness.real_cuts));
    assert(app::side(ideal_selected,witness.ideal_cuts) == app::side(ideal_side,witness.ideal_cuts));
    assert(app::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(fixed,enrollment,game,real_selected,witness.real_cuts,true));
    assert(app::packet_qualified::<N,D,_,_,_,_,_,_,_,_,_,_,_>(fixed,enrollment,game,ideal_selected,witness.ideal_cuts,false));
    compact_fits(a,b,packet,audit);
}

pub proof fn five_on_tape<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, fuel: nat, tape: Z,
    real_side: app::Original<L,X,M,Z,Q,V>, ideal_side: app::Original<R,Y,I,Z,Q,V>,
    real_limits: audited::Limits<X>, ideal_limits: audited::Limits<Y>,
    witness: paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>,
    real_denominator: nat, ideal_denominator: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, host::lawful(p.policy,tape,allowed),
        audited::original_roots_checked(real_side,roster,tape,allowed,registry),
        audited::original_roots_checked(ideal_side,roster,tape,allowed,registry),
        audited::within_available(real_side,roster,real_limits),
        audited::within_available(ideal_side,roster,ideal_limits),
        original_coverage::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
            p,enrollment,roster,body,fuel,tape,real_side,ideal_side,real_limits,ideal_limits,witness,
            real_denominator,ideal_denominator),
    ensures mix::qualified(numerical_witness(witness).row,real_denominator,ideal_denominator,resolution()),
{
    qualified_numerical_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        p,enrollment,roster,body,fuel,tape,real_side,ideal_side,real_limits,ideal_limits,witness,
        real_denominator,ideal_denominator);
    audited::rooted_at_limits(real_side,roster,tape,allowed,registry,real_limits);
    audited::rooted_at_limits(ideal_side,roster,tape,allowed,registry,ideal_limits);
    paired::original_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        p,enrollment,roster,body,fuel,tape,audited::at_limits(real_side,real_limits),audited::at_limits(ideal_side,ideal_limits),
        numerical_witness(witness),allowed,registry,bound(real_denominator,ideal_denominator));
}

pub proof fn five_across_class<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z>(
    base: timed::Setup<P,B,C,G,K,Q,V,Z>, admitted: spec_fn(app::Policy<Z,Q,V>)->bool,
    enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster, body: native::Body<B,C,G,K,Q,V>, fuel: nat,
    tapes: f::Law<Z>, qualified_support: Set<Z>,
    real_side: spec_fn(Z)->app::Original<L,X,M,Z,Q,V>, ideal_side: spec_fn(Z)->app::Original<R,Y,I,Z,Q,V>,
    real_limits: spec_fn(Z)->audited::Limits<X>, ideal_limits: spec_fn(Z)->audited::Limits<Y>,
    witness: spec_fn(app::Policy<Z,Q,V>,Z)->paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>,
    real_denominator: nat, ideal_denominator: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        real_denominator > 0, ideal_denominator > 0,
        forall|i:int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> qualified_support.contains(tapes[i].0),
        forall|z:Z| #[trigger] qualified_support.contains(z) ==> ({
            &&& audited::original_roots_checked(real_side(z),roster,z,allowed,registry)
            &&& audited::original_roots_checked(ideal_side(z),roster,z,allowed,registry)
            &&& audited::within_available(real_side(z),roster,real_limits(z))
            &&& audited::within_available(ideal_side(z),roster,ideal_limits(z))
        }),
        forall|policy:app::Policy<Z,Q,V>,z:Z|
            admitted(policy) && host::lawful(policy,z,allowed) && qualified_support.contains(z) ==>
            original_coverage::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(app::on_policy(base,policy),
                enrollment,roster,body,fuel,z,real_side(z),ideal_side(z),real_limits(z),ideal_limits(z),
                #[trigger] witness(policy,z),real_denominator,ideal_denominator),
    ensures forall|policy:app::Policy<Z,Q,V>|
        admitted(policy) && app::lawful_on_support(policy,qualified_support,allowed) ==>
            #[trigger] paired::class_bound(tapes,numerical_family(witness),policy,
                bound(real_denominator,ideal_denominator)),
{
    let numeric = numerical_family(witness);
    let cap = bound(real_denominator,ideal_denominator);
    assert forall|policy:app::Policy<Z,Q,V>,z:Z|
        admitted(policy) && host::lawful(policy,z,allowed) && qualified_support.contains(z) implies
        paired::native_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(app::on_policy(base,policy),
            enrollment,roster,body,fuel,z,audited::at_limits(real_side(z),real_limits(z)),
            audited::at_limits(ideal_side(z),ideal_limits(z)),#[trigger] numeric(policy,z),cap) by {
        qualified_numerical_trial::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(app::on_policy(base,policy),
            enrollment,roster,body,fuel,z,real_side(z),ideal_side(z),real_limits(z),ideal_limits(z),
            witness(policy,z),real_denominator,ideal_denominator);
    }
    audited::across_class::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
        base,admitted,enrollment,roster,body,fuel,tapes,qualified_support,real_side,ideal_side,real_limits,ideal_limits,
        numeric,allowed,registry,cap);
}

pub open spec fn numerical_rate(x: mix::Rate) -> real {
    (x.ballots as real)/(x.total as real)
}

proof fn cast_product(a: int, b: int)
    ensures (a*b) as real == (a as real)*(b as real),
{
    assert((a*b) as real == (a as real)*(b as real)) by(nonlinear_arith);
}

proof fn original_ratios<Z>(row: mix::Row<Z>, left: nat, right: nat)
    requires mix::qualified(row,left,right,resolution()), row.allowance == 5,
    ensures numerical_rate(row.real)-numerical_rate(row.ideal) <= 5real/65536real,
        numerical_rate(row.ideal)-numerical_rate(row.real) <= 5real/65536real,
{
    let ix = row.real.ballots as int;
    let iy = row.ideal.ballots as int;
    let ia = row.real.total as int;
    let ib = row.ideal.total as int;
    let x = ix as real;
    let y = iy as real;
    let a = ia as real;
    let b = ib as real;
    let d = mix::signed(row.real.ballots,row.real.total,row.ideal.ballots,row.ideal.total);
    assert(d == ix*ib-iy*ia);
    cast_product(ix,ib);
    cast_product(iy,ia);
    assert(d as real == x*b-y*a);
    let lo = numerical_rate(row.real);
    let hi = numerical_rate(row.ideal);
    let whole = a*b;
    let gap = lo-hi;
    let cross = d as real;
    let ceiling = 5*(ia*ib);
    assert(65536int*d <= ceiling && -(65536int*d) <= ceiling) by(nonlinear_arith)
        requires 65536int*d <= (5 * row.real.total * row.ideal.total) as int,
            -65536int*d <= (5 * row.real.total * row.ideal.total) as int,
            ia == row.real.total as int, ib == row.ideal.total as int, ceiling == 5*(ia*ib);
    cast_product(ia,ib);
    cast_product(5,ia*ib);
    cast_product(65536,d);
    assert(65536real*cross <= 5real*whole && -(65536real*cross) <= 5real*whole);
    assert(whole*gap == cross) by(nonlinear_arith)
        requires a > 0real, b > 0real, lo == x/a, hi == y/b, whole == a*b, cross == x*b-y*a, gap == lo-hi;
    assert(whole > 0real) by(nonlinear_arith) requires a > 0real, b > 0real, whole == a*b;
    assert(gap <= 5real/65536real && -gap <= 5real/65536real) by(nonlinear_arith)
        requires whole > 0real, whole*gap == cross, 65536real*cross <= 5real*whole,
            -(65536real*cross) <= 5real*whole;
}

pub open spec fn round_keeps(keep: spec_fn(nat)->real, cut: nat, fuel: nat) -> bool {
    forall|i: nat| i < fuel ==> if i == cut {
            #[trigger] keep(i) >= 65535real/65536real
        } else {
            keep(i) == 1real
        }
}

pub open spec fn one_miss(keep: spec_fn(nat)->real, initial: real, cut: nat, fuel: nat) -> bool {
    cut <= fuel && round_keeps(keep,cut,fuel)
        && if cut == fuel { initial >= 65535real/65536real } else { initial == 1real }
}

proof fn one_miss_product(keep: spec_fn(nat)->real, cut: nat, start: nat, depth: nat, fuel: nat)
    requires round_keeps(keep,cut,fuel), start+depth <= fuel,
    ensures if start <= cut < start+depth {
        transfer::product(keep,start,depth) >= 65535real/65536real
    } else { transfer::product(keep,start,depth) == 1real },
    decreases depth,
{
    if depth > 0 {
        let next = (depth-1) as nat;
        one_miss_product(keep,cut,start+1,next,fuel);
        let p = transfer::product(keep,start,depth);
        let tail = transfer::product(keep,start+1,next);
        let k = keep(start);
        assert(p == k*tail);
        if start == cut {
            assert(tail == 1real && k >= 65535real/65536real);
            assert(p == k) by(nonlinear_arith) requires p == k*tail, tail == 1real;
        } else {
            assert(k == 1real);
            assert(p == tail) by(nonlinear_arith) requires p == k*tail, k == 1real;
        }
    }
}

proof fn one_miss_retained<L,R,V,A>(arm: transfer::Arm<L,R,V,A>, cut: nat, fuel: nat)
    requires one_miss(arm.keep,arm.initial_keep,cut,fuel),
    ensures transfer::arm_retained(arm,fuel) >= 65535real/65536real,
{
    one_miss_product(arm.keep,cut,0,fuel,fuel);
    let p = transfer::product(arm.keep,0,fuel);
    let k = arm.initial_keep;
    if cut == fuel {
        assert(k*p == k) by(nonlinear_arith) requires p == 1real;
    } else {
        assert(k*p == p) by(nonlinear_arith) requires k == 1real;
    }
}

pub type View<Q,V> = host::HostView<timed::Action<Q>,timed::Public<V>>;
pub type TransferArm<L,R,Q,V> = transfer::Arm<L,R,View<Q,V>,timed::Action<Q>>;

#[verifier::reject_recursive_types(L0)]
#[verifier::reject_recursive_types(R0)]
#[verifier::reject_recursive_types(L1)]
#[verifier::reject_recursive_types(R1)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
pub struct AttachedTransfer<L0,R0,L1,R1,Q,V> {
    pub real: TransferArm<L0,R0,Q,V>,
    pub ideal: TransferArm<L1,R1,Q,V>,
    pub real_cut: nat,
    pub ideal_cut: nat,
}

pub open spec fn transfer_coverage<L0,R0,L1,R1,Q,V,Z>(
    source: AttachedTransfer<L0,R0,L1,R1,Q,V>, policy: app::Policy<Z,Q,V>, tape: Z, fuel: nat,
    row: mix::Row<Z>,
) -> bool {
    &&& row.tape == tape
    &&& transfer::qualified(source.real,policy,tape,fuel)
    &&& transfer::qualified(source.ideal,policy,tape,fuel)
    &&& transfer::model(source.real,policy,tape,fuel) == numerical_rate(row.real)
    &&& transfer::model(source.ideal,policy,tape,fuel) == numerical_rate(row.ideal)
    &&& one_miss(source.real.keep,source.real.initial_keep,source.real_cut,fuel)
    &&& one_miss(source.ideal.keep,source.ideal.initial_keep,source.ideal_cut,fuel)
}

pub proof fn seven_from_original_row<L0,R0,L1,R1,Q,V,Z>(
    source: AttachedTransfer<L0,R0,L1,R1,Q,V>, policy: app::Policy<Z,Q,V>, tape: Z, fuel: nat,
    row: mix::Row<Z>, left: nat, right: nat,
)
    requires transfer_coverage(source,policy,tape,fuel,row),
        mix::qualified(row,left,right,resolution()), row.allowance == 5,
    ensures ({
        let a = transfer::deployment(source.real,policy,tape,fuel);
        let b = transfer::deployment(source.ideal,policy,tape,fuel);
        &&& a-b <= 7real/65536real
        &&& b-a <= 7real/65536real
    }),
{
    original_ratios(row,left,right);
    one_miss_retained(source.real,source.real_cut,fuel);
    one_miss_retained(source.ideal,source.ideal_cut,fuel);
    transfer::deployment_gap(source.real,source.ideal,policy,tape,fuel,5real/65536real);
}

pub open spec fn original_draw<Z>(tapes: f::Law<Z>, unit: real) -> transfer::Distribution<Z>
    decreases tapes.len(),
{
    if tapes.len() == 0 {
        seq![]
    } else {
        let (z,w) = tapes.last();
        original_draw(tapes.drop_last(),unit).push((z,(w as real)*unit))
    }
}

pub open spec fn original_tapes<Z>(tapes: f::Law<Z>) -> transfer::Distribution<Z> {
    original_draw(tapes,1real/(f::weight(tapes) as real))
}

proof fn scale_support<Z>(tapes: f::Law<Z>, unit: real)
    requires unit >= 0real,
    ensures transfer::positive(original_draw(tapes,unit)),
        transfer::expect(original_draw(tapes,unit),transfer::one()) == (f::weight(tapes) as real)*unit,
        original_draw(tapes,unit).len() == tapes.len(),
        forall|i: int| 0 <= i < tapes.len() ==> (#[trigger] original_draw(tapes,unit)[i])
            == (tapes[i].0,(tapes[i].1 as real)*unit),
    decreases tapes.len(),
{
    if tapes.len() > 0 {
        let prev = tapes.drop_last();
        scale_support(prev,unit);
        let (z,w) = tapes.last();
        let now = original_draw(tapes,unit);
        let before = original_draw(prev,unit);
        let n = f::weight(prev);
        let atom = (z,(w as real)*unit);
        assert(prev.len()+1 == tapes.len());
        assert(tapes[tapes.len()-1] == tapes.last());
        assert(before.push(atom).len() == before.len()+1);
        assert(before.push(atom).drop_last() =~= before);
        assert(before.push(atom).last() == atom);
        assert(f::weight(tapes) == n+w);
        assert(((n+w) as real)*unit == (n as real)*unit+(w as real)*unit) by(nonlinear_arith);
        assert forall|i: int| 0 <= i < tapes.len() implies (#[trigger] now[i])
            == (tapes[i].0,(tapes[i].1 as real)*unit) by {
            if i < prev.len() { assert(prev[i] == tapes[i]); }
        }
        assert forall|i: int| 0 <= i < now.len() implies (#[trigger] now[i]).1 >= 0real by {
            let weight = tapes[i].1 as real;
            assert(weight*unit >= 0real) by(nonlinear_arith) requires weight >= 0real, unit >= 0real;
        }
    } else {
        assert(f::weight(tapes) == 0);
        assert((0nat as real)*unit == 0real) by(nonlinear_arith);
    }
}

pub proof fn normalizes_original_tapes<Z>(tapes: f::Law<Z>)
    requires f::weight(tapes) > 0,
    ensures transfer::probability_law(original_tapes(tapes)),
        original_tapes(tapes).len() == tapes.len(),
        forall|i: int| 0 <= i < tapes.len() ==> (#[trigger] original_tapes(tapes)[i])
            == (tapes[i].0,(tapes[i].1 as real)*(1real/(f::weight(tapes) as real))),
{
    let size = f::weight(tapes) as real;
    let unit = 1real/size;
    assert(unit > 0real && size*unit == 1real) by(nonlinear_arith) requires size > 0real, unit == 1real/size;
    scale_support(tapes,unit);
}

pub proof fn seven_on_original_tapes<N:noise::Primitives,D:Hash,P:Primitives,L,R,X,Y,M,I,B,C,G,K,Q,V,Z,L0,R0,L1,R1>(
    p: timed::Setup<P,B,C,G,K,Q,V,Z>, enrollment: opt::Enrollment<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, fuel: nat, tapes: f::Law<Z>,
    real_side: spec_fn(Z)->app::Original<L,X,M,Z,Q,V>, ideal_side: spec_fn(Z)->app::Original<R,Y,I,Z,Q,V>,
    real_limits: spec_fn(Z)->audited::Limits<X>, ideal_limits: spec_fn(Z)->audited::Limits<Y>,
    witness: spec_fn(Z)->paired::Trial<X,Y,serial::Session<B,C,G,K,Q,V>,M,I,Z,Q,V>,
    sources: spec_fn(Z)->AttachedTransfer<L0,R0,L1,R1,Q,V>,
    allowed: soundness::SerialAuthority<Q,V>, registry: app::Registry<Q,V>,
    real_denominator: nat, ideal_denominator: nat,
)
    requires support::mass(hybrid::laws(roster)) > 0, f::weight(tapes) > 0,
        forall|i: int| 0 <= i < tapes.len() && (#[trigger] tapes[i]).1 > 0 ==> ({
            let tape = tapes[i].0;
            &&& host::lawful(p.policy,tape,allowed)
            &&& audited::original_roots_checked(real_side(tape),roster,tape,allowed,registry)
            &&& audited::original_roots_checked(ideal_side(tape),roster,tape,allowed,registry)
            &&& audited::within_available(real_side(tape),roster,real_limits(tape))
            &&& audited::within_available(ideal_side(tape),roster,ideal_limits(tape))
            &&& original_coverage::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
                p,enrollment,roster,body,fuel,tape,real_side(tape),ideal_side(tape),real_limits(tape),ideal_limits(tape),
                witness(tape),real_denominator,ideal_denominator)
            &&& transfer_coverage(sources(tape),p.policy,tape,fuel,numerical_witness(witness(tape)).row)
        }),
    ensures ({
        let law = original_tapes(tapes);
        let a = transfer::expect(law,|z: Z| transfer::deployment(sources(z).real,p.policy,z,fuel));
        let b = transfer::expect(law,|z: Z| transfer::deployment(sources(z).ideal,p.policy,z,fuel));
        &&& a-b <= 7real/65536real
        &&& b-a <= 7real/65536real
    }),
{
    normalizes_original_tapes(tapes);
    let law = original_tapes(tapes);
    let real_votes = |z: Z| transfer::deployment(sources(z).real,p.policy,z,fuel);
    let ideal_votes = |z: Z| transfer::deployment(sources(z).ideal,p.policy,z,fuel);
    let cap = |_: Z| 7real/65536real;
    let unit = 1real/(f::weight(tapes) as real);
    assert forall|i: int| 0 <= i < law.len() && (#[trigger] law[i]).1 > 0real implies
        0real <= cap(law[i].0) <= 1real
            && real_votes(law[i].0)-ideal_votes(law[i].0) <= cap(law[i].0)
            && ideal_votes(law[i].0)-real_votes(law[i].0) <= cap(law[i].0) by {
        let w = tapes[i].1 as real;
        assert(law[i] == (tapes[i].0,w*unit));
        assert(w != 0real) by(nonlinear_arith) requires w*unit > 0real;
        assert(tapes[i].1 > 0);
        let t = tapes[i].0;
        five_on_tape::<N,D,_,_,_,_,_,_,_,_,_,_,_,_,_,_>(
            p,enrollment,roster,body,fuel,t,real_side(t),ideal_side(t),real_limits(t),ideal_limits(t),witness(t),
            allowed,registry,real_denominator,ideal_denominator);
        seven_from_original_row(sources(t),p.policy,t,fuel,numerical_witness(witness(t)).row,
            real_denominator,ideal_denominator);
    }
    assert(transfer::on_support(law,|z: Z| {
        &&& 0real <= cap(z) <= 1real
        &&& real_votes(z)-ideal_votes(z) <= cap(z)
        &&& ideal_votes(z)-real_votes(z) <= cap(z)
    }));
    transfer::common_tape_average(law,real_votes,ideal_votes,cap);
    assert(transfer::expect(law,cap) == 7real/65536real) by {
        constant_cap(law,7real/65536real);
    }
}

proof fn constant_cap<Z>(law: transfer::Distribution<Z>, c: real)
    ensures transfer::expect(law,|_: Z| c) == c*transfer::expect(law,transfer::one()),
    decreases law.len(),
{
    if law.len() > 0 {
        let prev = law.drop_last();
        constant_cap(prev,c);
        let base = transfer::expect(prev,transfer::one());
        let w = law.last().1;
        assert(c*base+w*c == c*(base+w)) by(nonlinear_arith);
    }
}

} // verus!
