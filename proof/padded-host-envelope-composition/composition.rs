//! Compose two conditional host envelopes with the original stopped packet fee.
use crate::{adaptive_law as law, envelope as host, horizon, supported};
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub struct Counts {
    pub total: nat,
    pub deployment: nat,
    pub modeled: nat,
    pub retained: nat,
}

pub open spec fn covered(c: Counts) -> bool {
    &&& c.total > 0
    &&& c.deployment + c.retained <= c.modeled + c.total
    &&& c.modeled + c.retained <= c.deployment + c.total
}

pub struct Packet {
    pub real: nat,
    pub ideal: nat,
    pub roster: nat,
    pub precision: nat,
    pub fee: nat,
}

// Definition used by the original packet bound.
pub open spec fn distance(a: nat, b: nat) -> nat {
    if a >= b { (a-b) as nat } else { (b-a) as nat }
}

pub open spec fn middle(p: Packet) -> bool {
    &&& p.roster > 0
    &&& p.precision > 0
    &&& distance(p.precision * p.ideal, p.precision * p.real) <= p.fee
}

pub open spec fn compatible(real_arm: Counts, ideal: Counts, p: Packet) -> bool {
    &&& real_arm.modeled * p.roster == p.real * real_arm.total
    &&& ideal.modeled * p.roster == p.ideal * ideal.total
}

pub open spec fn score(real_arm: Counts, ideal: Counts) -> int {
    (real_arm.deployment as int) * (ideal.total as int) - (ideal.deployment as int) * (real_arm.total as int)
}

pub open spec fn charge(c: Counts) -> nat {
    (c.total - c.retained) as nat
}

pub open spec fn numer(real_arm: Counts, ideal: Counts, p: Packet) -> nat {
    real_arm.total * ideal.total * p.fee
        + (p.precision * p.roster) * (charge(real_arm) * ideal.total + charge(ideal) * real_arm.total)
}

proof fn rescale(roster: int, a: int, b: int, x: int, y: int, p: int, q: int)
    requires roster * x == a * p, roster * y == b * q,
    ensures roster * (x * b - y * a) == a * b * (p - q),
{
    assert(roster * (x * b - y * a) == (roster * x) * b - (roster * y) * a)
        by(nonlinear_arith);
    assert((a * p) * b - (b * q) * a == a * b * (p - q))
        by(nonlinear_arith);
}

proof fn signed_packet(d: nat, p: nat, q: nat, fee: nat)
    requires distance(d * p, d * q) <= fee,
    ensures (d as int) * ((p as int) - (q as int)) <= fee,
        (d as int) * ((q as int) - (p as int)) <= fee,
{
    assert((d as int) * ((p as int) - (q as int)) == (d * p) as int - (d * q) as int)
        by(nonlinear_arith);
    assert((d as int) * ((q as int) - (p as int)) == (d * q) as int - (d * p) as int)
        by(nonlinear_arith);
}

proof fn direction(left: Counts, right: Counts, m: nat, d: nat, x: nat, y: nat, fee: nat)
    requires covered(left), covered(right),
        left.modeled * m == x * left.total, right.modeled * m == y * right.total,
        (d as int) * ((x as int) - (y as int)) <= fee,
    ensures (d * m) as int * score(left, right)
        <= (left.total * right.total * fee + (d * m)
            * (charge(left) * right.total + charge(right) * left.total)) as int,
{
    let a = left.total as int;
    let b = right.total as int;
    let roster = m as int;
    let scale = d as int;
    let ml = left.modeled as int;
    let mr = right.modeled as int;
    let l = left.deployment as int;
    let r = right.deployment as int;
    let x = x as int;
    let y = y as int;
    let dx = l - ml;
    let dy = mr - r;
    let cx = charge(left) as int;
    let cy = charge(right) as int;
    let middle = scale * (x - y);
    let common = a * b;
    let factor = scale * roster;
    let raw = dx * b + dy * a;
    let budget = cx * b + cy * a;
    assert(left.retained <= left.total && right.retained <= right.total);
    lemma_mul_inequality(dx, cx, b);
    lemma_mul_inequality(dy, cy, a);
    assert(roster * ml == a * x && roster * mr == b * y) by(nonlinear_arith)
        requires ml * roster == x * a, mr * roster == y * b;
    rescale(roster, a, b, ml, mr, x, y);
    assert(a * b >= 0 && scale * roster >= 0) by(nonlinear_arith)
        requires a >= 0, b >= 0, scale >= 0, roster >= 0;
    lemma_mul_inequality(middle, fee as int, common);
    lemma_mul_inequality(raw, budget, factor);
    assert(l * b - r * a == ml * b - mr * a + raw)
        by(nonlinear_arith) requires dx == l - ml, dy == mr - r, raw == dx * b + dy * a;
    assert(factor * (l * b - r * a) == middle * common + raw * factor)
        by(nonlinear_arith) requires factor == scale * roster, middle == scale * (x - y),
            common == a * b, l * b - r * a == ml * b - mr * a + raw,
            roster * (ml * b - mr * a) == a * b * (x - y);
    assert((fee as int) * common + budget * factor == common * (fee as int) + factor * budget)
        by(nonlinear_arith);
}

pub proof fn combine(real_arm: Counts, ideal: Counts, p: Packet)
    requires covered(real_arm), covered(ideal), middle(p), compatible(real_arm, ideal, p),
    ensures (p.precision * p.roster) as int * score(real_arm, ideal) <= numer(real_arm, ideal, p),
        -(p.precision * p.roster) as int * score(real_arm, ideal) <= numer(real_arm, ideal, p),
{
    signed_packet(p.precision, p.ideal, p.real, p.fee);
    direction(real_arm, ideal, p.roster, p.precision, p.real, p.ideal, p.fee);
    direction(ideal, real_arm, p.roster, p.precision, p.ideal, p.real, p.fee);
    assert(score(ideal, real_arm) == -score(real_arm, ideal));
    assert(real_arm.total * ideal.total * p.fee == ideal.total * real_arm.total * p.fee)
        by(nonlinear_arith);
    assert(-(p.precision * p.roster) as int * score(real_arm, ideal)
        == (p.precision * p.roster) as int * score(ideal, real_arm))
        by(nonlinear_arith) requires score(ideal, real_arm) == -score(real_arm, ideal);
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Arm<S, M, C, A, H, E> {
    pub system: host::System<S, M, A, H, E>,
    pub starts: Seq<host::Setup<S, M, C>>,
    pub history: host::History<A, H, E>,
    pub width: nat,
    pub depth: nat,
    pub keep: spec_fn(nat) -> nat,
}

pub open spec fn counts<S, M, C, A, H, E>(arm: Arm<S, M, C, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>) -> Counts {
    let w = |s: host::Setup<S, M, C>| s.weight;
    let mass = law::sum(arm.starts, w);
    let out = |s: host::Setup<S, M, C>| host::votes(arm.system.left, policy, s.tape, test,
        s.left, arm.history, arm.width, arm.depth);
    let packet = |s: host::Setup<S, M, C>| host::votes(arm.system.right, policy, s.tape, test,
        s.right, arm.history, arm.width, arm.depth);
    Counts {
        total: mass * law::volume(arm.width, arm.depth),
        deployment: host::weighted(arm.starts, w, out),
        modeled: host::weighted(arm.starts, w, packet),
        retained: mass * horizon::product(arm.keep, arm.depth),
    }
}

pub open spec fn certified<S, M, C, A, H, E>(arm: Arm<S, M, C, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>) -> bool {
    &&& arm.width > 0
    &&& counts(arm, policy, test).total > 0
    &&& host::normalized(arm.system, arm.width)
    &&& supported::certificate(arm.system, arm.width, arm.keep, arm.history.len() + arm.depth)
    &&& forall|row: host::Setup<S, M, C>| #[trigger] arm.starts.contains(row) && row.weight > 0
        ==> host::lawful(policy, row.tape, arm.system.allowed)
            && (arm.system.support)(row.left, row.right, arm.history)
}

proof fn collect<S, M, C, A, H, E>(arm: Arm<S, M, C, A, H, E>,
    policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>)
    requires certified(arm, policy, test),
    ensures covered(counts(arm, policy, test)),
{
    supported::weighted_tapes(arm.system, policy, test, arm.starts, arm.history, arm.width, arm.keep, arm.depth);
}

pub proof fn application<L, R, M, N, C, A, H, E>(real_arm: Arm<L, M, C, A, H, E>,
    ideal: Arm<R, N, C, A, H, E>, policy: host::Policy<C, A, H>, test: host::Test<C, A, H, E>,
    packet: Packet)
    requires certified(real_arm, policy, test), certified(ideal, policy, test), middle(packet),
        compatible(counts(real_arm, policy, test), counts(ideal, policy, test), packet),
    ensures ({
        let a = counts(real_arm, policy, test);
        let b = counts(ideal, policy, test);
        &&& (packet.precision * packet.roster) as int * score(a, b) <= numer(a, b, packet)
        &&& -(packet.precision * packet.roster) as int * score(a, b) <= numer(a, b, packet)
    }),
{
    collect(real_arm, policy, test);
    collect(ideal, policy, test);
    combine(counts(real_arm, policy, test), counts(ideal, policy, test), packet);
}

pub proof fn different_masses()
    ensures ({
        let a = Counts { total: 10, deployment: 6, modeled: 5, retained: 9 };
        let b = Counts { total: 12, deployment: 2, modeled: 4, retained: 10 };
        let p = Packet { real: 3, ideal: 2, roster: 6, precision: 2, fee: 2 };
        &&& covered(a) && covered(b) && middle(p) && compatible(a, b, p)
        &&& score(a, b) == 52
        &&& numer(a, b, p) == 624
        &&& (p.precision * p.roster) as int * score(a, b) == numer(a, b, p)
    }),
{
    let a = Counts { total: 10, deployment: 6, modeled: 5, retained: 9 };
    let b = Counts { total: 12, deployment: 2, modeled: 4, retained: 10 };
    let p = Packet { real: 3, ideal: 2, roster: 6, precision: 2, fee: 2 };
    assert(covered(a) && covered(b));
    assert(middle(p));
    assert(compatible(a, b, p));
    assert(score(a, b) == 52);
    assert(numer(
        Counts { total: 10, deployment: 6, modeled: 5, retained: 9 },
        Counts { total: 12, deployment: 2, modeled: 4, retained: 10 },
        Packet { real: 3, ideal: 2, roster: 6, precision: 2, fee: 2 },
    ) == 624) by(compute);
    assert((p.precision * p.roster) as int * score(a, b) == numer(a, b, p));
}

}
