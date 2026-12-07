//! Exact finite law transfer for the two honest clamped X25519 draws.
use confined_boundary::{noise_encoding, public_key_sampling as sampling};
use vstd::arithmetic::mul::lemma_mul_inequality;
use vstd::prelude::*;

verus! {

pub open spec fn width() -> nat { sampling::alphabet() }
pub open spec fn offset() -> nat { sampling::offset() }
pub open spec fn half_offset() -> nat { (offset() - 1) as nat / 2 }
pub open spec fn classes() -> nat { width() + half_offset() }
pub open spec fn present() -> nat { (classes() - offset()) as nat }

// Canonical nonzero representative of the residue up to sign in the
// generator obtained by multiplying the RFC base point by eight.
pub open spec fn representative(index: nat) -> nat {
    if index <= half_offset() { width() + index }
    else { (width() + offset() - index) as nat }
}

proof fn dimensions()
    ensures offset() == 2 * half_offset() + 1, offset() + 1 < width(), width() > 0,
        sampling::order() == 2 * classes() + 1,
        present() + offset() == classes(),
        width() == present() + half_offset() + 1,
        classes() >= width(), present() > 0,
{
    sampling::constants();
}

pub proof fn clamped_representative(seed: Seq<u8>)
    requires noise_encoding::clamped(seed),
    ensures ({
        let index = sampling::index(seed);
        let r = representative(index);
        &&& index < width() && sampling::scalar(seed) == 8 * (width() + index)
        &&& offset() < r <= classes()
        &&& (r == width() + index || r + width() + index == sampling::order())
    }),
{
    sampling::encode_index(seed);
    dimensions();
}

pub proof fn exact_sign_quotient(i: nat, j: nat)
    requires i < width(), j < width(),
    ensures representative(i) == representative(j) <==> sampling::same_quotient(i, j),
{
    dimensions();
    sampling::classify(i, j);
}

pub open spec fn sum(lo: nat, n: nat, f: spec_fn(nat) -> nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        let prior = (n - 1) as nat;
        sum(lo, prior, f) + f(lo + prior)
    }
}

proof fn halves(lo: nat, a: nat, b: nat, f: spec_fn(nat) -> nat)
    ensures sum(lo, a + b, f) == sum(lo, a, f) + sum(lo + a, b, f),
    decreases b,
{
    if b > 0 { halves(lo, a, (b - 1) as nat, f); }
}

proof fn sum_ext(lo: nat, n: nat, f: spec_fn(nat) -> nat, g: spec_fn(nat) -> nat)
    requires forall|x: nat| lo <= x < lo + n ==> #[trigger] f(x) == g(x),
    ensures sum(lo, n, f) == sum(lo, n, g),
    decreases n,
{
    if n > 0 { sum_ext(lo, (n - 1) as nat, f, g); }
}

proof fn sum_le(lo: nat, n: nat, f: spec_fn(nat) -> nat, g: spec_fn(nat) -> nat)
    requires forall|x: nat| lo <= x < lo + n ==> #[trigger] f(x) <= g(x),
    ensures sum(lo, n, f) <= sum(lo, n, g),
    decreases n,
{
    if n > 0 { sum_le(lo, (n - 1) as nat, f, g); }
}

proof fn sum_combine(lo: nat, n: nat, a: spec_fn(nat) -> nat, b: spec_fn(nat) -> nat, c: spec_fn(nat) -> nat)
    requires forall|x: nat| lo <= x < lo + n ==> #[trigger] c(x) == a(x) + b(x),
    ensures sum(lo, n, c) == sum(lo, n, a) + sum(lo, n, b),
    decreases n,
{
    if n > 0 { sum_combine(lo, (n - 1) as nat, a, b, c); }
}

proof fn constant(lo: nat, n: nat, f: spec_fn(nat) -> nat, k: nat)
    requires forall|x: nat| lo <= x < lo + n ==> #[trigger] f(x) == k,
    ensures sum(lo, n, f) == n * k,
    decreases n,
{
    if n > 0 {
        let prior = (n - 1) as nat;
        constant(lo, prior, f, k);
        assert(n * k == prior * k + k) by(nonlinear_arith) requires n == prior + 1;
    } else {
        assert(n * k == 0) by(nonlinear_arith) requires n == 0;
    }
}

proof fn at_most(lo: nat, n: nat, f: spec_fn(nat) -> nat, cap: nat)
    requires forall|x: nat| lo <= x < lo + n ==> #[trigger] f(x) <= cap,
    ensures sum(lo, n, f) <= n * cap,
{
    let g = |_: nat| cap;
    sum_le(lo, n, f, g);
    constant(lo, n, g, cap);
}

proof fn translate(lo: nat, k: nat, delta: nat, f: spec_fn(nat) -> nat)
    ensures sum(lo, k, |i: nat| f(i + delta)) == sum(lo + delta, k, f),
    decreases k,
{
    if k > 0 { translate(lo, (k - 1) as nat, delta, f); }
}

proof fn reverse(lo: nat, k: nat, upper: nat, f: spec_fn(nat) -> nat)
    requires k > 0 ==> lo + k - 1 <= upper,
    ensures sum(lo, k, |i: nat| f((upper - i) as nat))
        == sum((upper + 1 - lo - k) as nat, k, f),
    decreases k,
{
    if k > 0 {
        let prior = (k - 1) as nat;
        reverse(lo, prior, upper, f);
        let first = (upper + 1 - lo - k) as nat;
        halves(first, 1, prior, f);
        assert(sum(first, 1, f) == f(first)) by { reveal_with_fuel(sum, 2); }
    }
}

pub open spec fn clamped(f: spec_fn(nat) -> nat) -> nat {
    sum(0, width(), |i: nat| f(representative(i)))
}
pub open spec fn uniform(f: spec_fn(nat) -> nat) -> nat { sum(1, classes(), f) }
pub open spec fn common(f: spec_fn(nat) -> nat) -> nat { sum(offset() + 1, present(), f) }

pub proof fn exact_mass_shape(f: spec_fn(nat) -> nat)
    ensures clamped(f) == common(f) + sum(width(), half_offset() + 1, f),
        uniform(f) == common(f) + sum(1, offset(), f),
{
    dimensions();
    let a = half_offset() + 1;
    let f_in = |i: nat| f(representative(i));
    halves(0, a, present(), f_in);
    let inc = |i: nat| f(i + width());
    sum_ext(0, a, f_in, inc);
    translate(0, a, width(), f);
    let dec = |i: nat| f((width() + offset() - i) as nat);
    sum_ext(a, present(), f_in, dec);
    reverse(a, present(), width() + offset(), f);
    halves(1, offset(), present(), f);
}

pub open spec fn bit(b: bool) -> nat { if b { 1 } else { 0 } }
pub open spec fn single_clamped(vote: spec_fn(nat) -> bool) -> nat { clamped(|a: nat| bit(vote(a))) }
pub open spec fn single_uniform(vote: spec_fn(nat) -> bool) -> nat { uniform(|a: nat| bit(vote(a))) }
pub open spec fn pair_clamped(vote: spec_fn(nat, nat) -> bool) -> nat {
    clamped(|a: nat| clamped(|b: nat| bit(vote(a, b))))
}
pub open spec fn pair_uniform(vote: spec_fn(nat, nat) -> bool) -> nat {
    uniform(|a: nat| uniform(|b: nat| bit(vote(a, b))))
}
pub open spec fn pair_missed() -> nat { (classes() * classes() - present() * present()) as nat }

proof fn missing_area(m: nat, p: nat, c: nat)
    requires m == p + c,
    ensures (m * m - p * p) as nat == p * c + c * m,
{
    assert((m * m - p * p) as int == (p * c + c * m) as int) by(nonlinear_arith)
        requires m == p + c;
}

pub proof fn single_tv(vote: spec_fn(nat) -> bool)
    ensures classes() * single_clamped(vote) <= width() * single_uniform(vote) + width() * offset(),
        width() * single_uniform(vote) <= classes() * single_clamped(vote) + width() * offset(),
{
    dimensions();
    let f = |a: nat| bit(vote(a));
    exact_mass_shape(f);
    let shared = common(f);
    let extra = sum(width(), half_offset() + 1, f);
    let missing = sum(1, offset(), f);
    at_most(offset() + 1, present(), f, 1);
    at_most(width(), half_offset() + 1, f, 1);
    at_most(1, offset(), f, 1);
    let n = width();
    let m = classes();
    let p = present();
    let c = offset();
    let d = half_offset() + 1;
    let w = (m - n) as nat;
    lemma_mul_inequality(shared as int, p as int, w as int);
    lemma_mul_inequality(extra as int, d as int, m as int);
    lemma_mul_inequality(missing as int, c as int, n as int);
    assert(m * (shared + extra) <= n * (shared + missing) + n * c) by(nonlinear_arith)
        requires w == m - n, p + c == m, p + d == n, shared * w <= p * w, extra * m <= d * m;
    assert(n * (shared + missing) <= m * (shared + extra) + n * c) by(nonlinear_arith)
        requires n <= m, missing * n <= c * n;
}

proof fn pair_one_direction(vote: spec_fn(nat, nat) -> bool)
    ensures width() * width() * pair_uniform(vote)
        <= classes() * classes() * pair_clamped(vote) + width() * width() * pair_missed(),
{
    dimensions();
    let n = width();
    let m = classes();
    let p = present();
    let c = offset();
    let left = |a: nat| clamped(|b: nat| bit(vote(a, b)));
    let right = |a: nat| uniform(|b: nat| bit(vote(a, b)));
    let core = |a: nat| common(|b: nat| bit(vote(a, b)));
    let missed = |a: nat| sum(1, c, |b: nat| bit(vote(a, b)));
    assert forall|a: nat| c + 1 <= a < c + 1 + p implies #[trigger] core(a) <= left(a) by {
        exact_mass_shape(|b: nat| bit(vote(a, b)));
    }
    sum_le(c + 1, p, core, left);
    exact_mass_shape(left);
    assert(common(core) <= pair_clamped(vote));
    assert forall|a: nat| c + 1 <= a < c + 1 + p implies #[trigger] right(a) == core(a) + missed(a) by {
        exact_mass_shape(|b: nat| bit(vote(a, b)));
    }
    sum_combine(c + 1, p, core, missed, right);
    assert forall|a: nat| c + 1 <= a < c + 1 + p implies #[trigger] missed(a) <= c by {
        at_most(1, c, |b: nat| bit(vote(a, b)), 1);
    }
    at_most(c + 1, p, missed, c);
    assert forall|a: nat| 1 <= a < 1 + c implies #[trigger] right(a) <= m by {
        at_most(1, m, |b: nat| bit(vote(a, b)), 1);
    }
    at_most(1, c, right, m);
    halves(1, c, p, right);
    missing_area(m, p, c);
    assert(pair_missed() == p * c + c * m);
    assert(pair_uniform(vote) <= common(core) + pair_missed());
    let cap = pair_missed();
    let clip = common(core);
    let u = pair_uniform(vote);
    let l = pair_clamped(vote);
    lemma_mul_inequality(u as int, (clip + cap) as int, (n*n) as int);
    assert(n*n*u <= m*m*l + n*n*cap) by(nonlinear_arith)
        requires n <= m, clip <= l, u * (n*n) <= (clip + cap) * (n*n);
}

proof fn complement(vote: spec_fn(nat, nat) -> bool, flip: spec_fn(nat, nat) -> bool)
    requires forall|a: nat, b: nat| #[trigger] flip(a,b) == !vote(a,b),
    ensures pair_clamped(vote) + pair_clamped(flip) == width() * width(),
        pair_uniform(vote) + pair_uniform(flip) == classes() * classes(),
{
    let chosen = |a: nat| clamped(|b: nat| bit(vote(a,b)));
    let opposed = |a: nat| clamped(|b: nat| bit(flip(a,b)));
    let all = |_: nat| 1nat;
    let n = width();
    let m = classes();
    assert forall|i: nat| 0 <= i < n implies
        #[trigger] chosen(representative(i)) + #[trigger] opposed(representative(i)) == n by {
        let a = representative(i);
        let f = |b: nat| bit(vote(a, b));
        let g = |b: nat| bit(flip(a, b));
        let first = |j: nat| f(representative(j));
        let second = |j: nat| g(representative(j));
        assert forall|j: nat| 0 <= j < n implies #[trigger] all(j) == first(j) + second(j) by {}
        sum_combine(0, n, first, second, all);
        constant(0, n, all, 1);
        assert(chosen(a) == clamped(f) && opposed(a) == clamped(g));
    }
    let cp = |i: nat| chosen(representative(i));
    let cn = |i: nat| opposed(representative(i));
    let ct = |_: nat| n;
    assert forall|i: nat| 0 <= i < n implies #[trigger] ct(i) == cp(i) + cn(i) by {
        assert(chosen(representative(i)) + opposed(representative(i)) == n);
    }
    sum_combine(0, n, cp, cn, ct);
    constant(0, n, ct, n);
    assert(pair_clamped(vote) == sum(0, n, cp) && pair_clamped(flip) == sum(0, n, cn));
    let up = |i: nat| uniform(|j: nat| bit(vote(i,j)));
    let un = |i: nat| uniform(|j: nat| bit(flip(i,j)));
    let ut = |_: nat| m;
    assert forall|i: nat| 1 <= i < 1 + m implies #[trigger] ut(i) == up(i) + un(i) by {
        let first = |j: nat| bit(vote(i, j));
        let second = |j: nat| bit(flip(i, j));
        assert forall|j: nat| 1 <= j < 1 + m implies #[trigger] all(j) == first(j) + second(j) by {}
        sum_combine(1, m, first, second, all);
        constant(1, m, all, 1);
    }
    sum_combine(1, m, up, un, ut);
    constant(1, m, ut, m);
    assert(pair_uniform(vote) == sum(1, m, up) && pair_uniform(flip) == sum(1, m, un));
}

pub proof fn pair_tv(vote: spec_fn(nat, nat) -> bool)
    ensures classes() * classes() * pair_clamped(vote)
        <= width() * width() * pair_uniform(vote) + width() * width() * pair_missed(),
        width() * width() * pair_uniform(vote)
        <= classes() * classes() * pair_clamped(vote) + width() * width() * pair_missed(),
{
    let other = |a: nat, b: nat| !vote(a, b);
    pair_one_direction(vote);
    pair_one_direction(other);
    complement(vote, other);
    let n = width() * width();
    let m = classes() * classes();
    let cp = pair_clamped(vote);
    let cn = pair_clamped(other);
    let up = pair_uniform(vote);
    let un = pair_uniform(other);
    let cap = pair_missed();
    assert(m * cp <= n * up + n * cap) by(nonlinear_arith)
        requires cp + cn == n, up + un == m, n * un <= m * cn + n * cap;
}

pub proof fn transfer_gap(related: spec_fn(nat, nat) -> bool, independent: spec_fn(nat, nat) -> bool)
    ensures ({
        let n = (width() * width()) as int;
        let m = (classes() * classes()) as int;
        let clamped_gap = pair_clamped(related) as int - pair_clamped(independent) as int;
        let uniform_gap = pair_uniform(related) as int - pair_uniform(independent) as int;
        &&& m * clamped_gap <= n * uniform_gap + n * 2 * pair_missed()
        &&& -m * clamped_gap <= -n * uniform_gap + n * 2 * pair_missed()
    }),
{
    pair_tv(related);
    pair_tv(independent);
    let n = (width() * width()) as int;
    let m = (classes() * classes()) as int;
    let a = pair_clamped(related) as int;
    let b = pair_clamped(independent) as int;
    let x = pair_uniform(related) as int;
    let y = pair_uniform(independent) as int;
    let cap = pair_missed() as int;
    assert(m * (a - b) <= n * (x - y) + n * 2 * cap) by(nonlinear_arith)
        requires m * a <= n * x + n * cap, n * y <= m * b + n * cap;
    assert(-m * (a - b) <= -n * (x - y) + n * 2 * cap) by(nonlinear_arith)
        requires m * b <= n * y + n * cap, n * x <= m * a + n * cap;
}

pub proof fn sharp_single()
    ensures single_clamped(|a: nat| a <= offset()) == 0, single_uniform(|a: nat| a <= offset()) == offset(),
{
    dimensions();
    let vote = |a: nat| a <= offset();
    let f = |a: nat| bit(vote(a));
    exact_mass_shape(f);
    constant(offset() + 1, present(), f, 0);
    constant(width(), half_offset() + 1, f, 0);
    constant(1, offset(), f, 1);
    assert(single_clamped(vote) == clamped(f) && single_uniform(vote) == uniform(f));
}

pub proof fn sharp_pair()
    ensures pair_clamped(|a: nat, b: nat| a <= offset() || b <= offset()) == 0,
        pair_uniform(|a: nat, b: nat| a <= offset() || b <= offset()) == pair_missed(),
{
    dimensions();
    let c = offset();
    let m = classes();
    let p = present();
    let vote = |i: nat, j: nat| i <= offset() || j <= offset();
    let a = |i: nat| clamped(|j: nat| bit(vote(i,j)));
    let b = |i: nat| uniform(|j: nat| bit(vote(i,j)));
    exact_mass_shape(a);
    assert forall|i: nat| c < i <= m implies #[trigger] a(i) == 0 by {
        let f = |j: nat| bit(vote(i,j));
        exact_mass_shape(f);
        constant(c + 1, p, f, 0);
        constant(width(), half_offset() + 1, f, 0);
    }
    constant(c + 1, p, a, 0);
    constant(width(), half_offset() + 1, a, 0);
    assert forall|i: nat| 1 <= i <= c implies #[trigger] b(i) == m by {
        constant(1, m, |j: nat| bit(vote(i,j)), 1);
    }
    assert forall|i: nat| c < i <= m implies #[trigger] b(i) == c by {
        let f = |j: nat| bit(vote(i,j));
        exact_mass_shape(f);
        constant(c + 1, p, f, 0);
        constant(1, c, f, 1);
    }
    halves(1, c, p, b);
    constant(1, c, b, m);
    constant(c + 1, p, b, c);
    assert(pair_clamped(vote) == clamped(a) && pair_uniform(vote) == uniform(b));
    missing_area(m, p, c);
    assert(pair_missed() == p * c + c * m);
}

} // verus!
