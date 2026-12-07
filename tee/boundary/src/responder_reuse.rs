//! Charge the first responder-key reuse in the adaptive receipt experiment.
use crate::{
    binding_experiment::{self as experiment, Kind, Trial},
    binding_game::{self as game, Replay},
    binding_monitor::Reason,
    challenge_sampling as finite,
    composition::Transport,
    effects::Hash,
    entropy_sampling as fill,
    nitro_client::{Authority, Initiator},
    public_key_sampling as keys,
    receipt_attempts::{ApprovalRecord, Attempt},
    receipt_experiment as app,
    transcript::{History, Schedule},
};
use vstd::prelude::*;

verus! {

pub type PublicKey = spec_fn(Seq<u8>) -> Seq<u8>;

pub struct Enrollment {
    pub raw: Seq<u8>,
    pub draws: Seq<nat>,
}

pub struct Row {
    pub raw: Seq<u8>,
    pub weight: nat,
    pub provisioned_twice: bool,
    pub distinct_draws: bool,
}

/// Only the first charged event contributes, even if the scheduler polls again.
pub open spec fn selected<T: Transport, A: Authority, N: Initiator, B>(
    t: Trial<T, B>, f: Schedule, n: nat,
) -> Option<ApprovalRecord> {
    let z = t.tape;
    match experiment::first::<T,A,N>(z.source, t.audits, z.public, f, Seq::empty(), n) {
        Some(hit) => match hit.kind {
            Kind::Signed(Reason::KeyReuse) => match app::actual(z.source, hit.at, hit.poll.lane) {
                Attempt::Established { report: _, context } => Some(context),
                Attempt::Stopped => None,
            },
            _ => None,
        },
        None => None,
    }
}

pub open spec fn enrolled<T: Transport, A: Authority, N: Initiator, B>(
    t: Trial<T, B>, f: Schedule, n: nat, public: PublicKey, extra: Seq<nat>, e: Enrollment,
) -> bool {
    &&& e.raw.len() == fill::size(extra)
    &&& match selected::<T,A,N,B>(t, f, n) {
        Some(c) => keys::epoch_draws(public, extra, e.raw, c, e.draws),
        None => true,
    }
}

pub open spec fn row<T: Transport, A: Authority, N: Initiator, B>(
    t: Trial<T,B>, e: Enrollment, f: Schedule, n: nat,
) -> Row {
    let c = selected::<T,A,N,B>(t, f, n);
    let same = c is Some && keys::reused_draw(c.unwrap(), e.draws);
    Row { raw: e.raw, weight: t.tape.weight, provisioned_twice: same,
        distinct_draws: c is Some && !same }
}

pub open spec fn rows<T: Transport, A: Authority, N: Initiator, B>(
    ts: Seq<Trial<T, B>>, es: Seq<Enrollment>, f: spec_fn(B) -> Schedule, n: nat,
) -> Seq<Row>
    decreases ts.len(),
{
    if ts.len() == 0 { Seq::empty() } else {
        let t = ts.last();
        let e = es.last();
        rows::<T,A,N,B>(ts.drop_last(), es.drop_last(), f, n)
            .push(row::<T,A,N,B>(t, e, f(t.tape.aux), n))
    }
}

pub open spec fn codes(extra: Seq<nat>) -> nat {
    keys::bounded_events(extra.len()) * finite::power(32, extra.len())
        * finite::power(256, fill::surplus(extra))
}

pub open spec fn code(public: PublicKey, extra: Seq<nat>, raw: Seq<u8>) -> nat {
    let (pair, bits, rest) = keys::raw_coordinates(public, extra, raw);
    (pair * finite::power(32, extra.len()) + bits)
        * finite::power(256, fill::surplus(extra)) + rest
}

proof fn digits(public: PublicKey, extra: Seq<nat>, raw: Seq<u8>)
    requires keys::standard_quotient(public), raw.len() == fill::size(extra),
        keys::collides(public, keys::sampled(extra, raw)),
    ensures ({
        let c = code(public, extra, raw);
        let bits = finite::power(32, extra.len());
        let rest = finite::power(256, fill::surplus(extra));
        &&& c < codes(extra)
        &&& keys::raw_coordinates(public, extra, raw) == ((c/rest)/bits, (c/rest)%bits, c%rest)
    }),
{
    keys::raw_bound(public, extra, raw);
    let (pair, b, r) = keys::raw_coordinates(public, extra, raw);
    let bits = finite::power(32, extra.len());
    let rest = finite::power(256, fill::surplus(extra));
    let limit = keys::bounded_events(extra.len());
    keys::pack(pair, limit, b, bits);
    keys::pack(pair * bits + b, limit * bits, r, rest);
}

pub open spec fn mass(rs: Seq<Row>, event: spec_fn(Row) -> bool) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 { 0 } else {
        mass(rs.drop_last(), event) + if event(rs.last()) { rs.last().weight } else { 0nat }
    }
}

pub open spec fn sampled_rows(public: PublicKey, extra: Seq<nat>, rs: Seq<Row>) -> bool {
    forall|i:int| 0 <= i < rs.len() && #[trigger] rs[i].distinct_draws ==>
        rs[i].raw.len() == fill::size(extra) && keys::collides(public, keys::sampled(extra, rs[i].raw))
}

proof fn subset_mass(rs: Seq<Row>, left: spec_fn(Row) -> bool, right: spec_fn(Row) -> bool)
    requires forall|i:int| 0 <= i < rs.len() && #[trigger] left(rs[i]) ==> right(rs[i]),
    ensures mass(rs, left) <= mass(rs, right),
    decreases rs.len(),
{
    if rs.len() > 0 {
        let prior = rs.drop_last();
        assert forall|i:int| 0 <= i < prior.len() && #[trigger] left(prior[i]) implies right(prior[i])
            by { assert(prior[i] == rs[i]); }
        assert(rs.last() == rs[rs.len() - 1]);
        subset_mass(prior, left, right);
    }
}

pub open spec fn at(public: PublicKey, extra: Seq<nat>, k: nat) -> spec_fn(Row) -> bool {
    |r:Row| r.distinct_draws && code(public, extra, r.raw) == k
}

pub open spec fn below(public: PublicKey, extra: Seq<nat>, k: nat) -> spec_fn(Row) -> bool {
    |r:Row| r.distinct_draws && code(public, extra, r.raw) < k
}

pub open spec fn device(raw: Seq<u8>) -> spec_fn(Row) -> bool {
    |r:Row| r.raw == raw
}

/// This marginal includes paths with different auxiliaries, receipts, and outcomes.
pub open spec fn capped(rs: Seq<Row>, cap: nat) -> bool {
    forall|raw:Seq<u8>| #[trigger] mass(rs, device(raw)) <= cap
}

/// Marginal of the input experiment before computing the monitor or the scheduler.
pub open spec fn raw_weight<T: Transport, B>(
    ts: Seq<Trial<T,B>>, es: Seq<Enrollment>, raw: Seq<u8>,
) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else {
        raw_weight(ts.drop_last(), es.drop_last(), raw)
            + if es.last().raw == raw { ts.last().tape.weight } else { 0nat }
    }
}

proof fn projection<T: Transport, A: Authority, N: Initiator, B>(
    ts: Seq<Trial<T,B>>, es: Seq<Enrollment>, f: spec_fn(B) -> Schedule, n: nat, raw: Seq<u8>,
)
    requires ts.len() == es.len(),
    ensures mass(rows::<T,A,N,B>(ts, es, f, n), device(raw)) == raw_weight(ts, es, raw),
    decreases ts.len(),
{
    if ts.len() > 0 {
        projection::<T,A,N,B>(ts.drop_last(), es.drop_last(), f, n, raw);
        assert(rows::<T,A,N,B>(ts, es, f, n).drop_last() =~=
            rows::<T,A,N,B>(ts.drop_last(), es.drop_last(), f, n));
    }
}

proof fn bucket(public: PublicKey, extra: Seq<nat>, rs: Seq<Row>, k: nat, cap: nat)
    requires keys::standard_quotient(public), sampled_rows(public, extra, rs), capped(rs, cap),
    ensures mass(rs, at(public, extra, k)) <= cap,
{
    let p = at(public, extra, k);
    if exists|i:int| 0 <= i < rs.len() && #[trigger] p(rs[i]) {
        let i = choose|i:int| 0 <= i < rs.len() && #[trigger] p(rs[i]);
        let raw = rs[i].raw;
        digits(public, extra, raw);
        assert forall|j:int| 0 <= j < rs.len() && #[trigger] p(rs[j]) implies device(raw)(rs[j]) by {
            digits(public, extra, rs[j].raw);
            keys::raw_injection(public, extra, rs[j].raw, raw);
        }
        subset_mass(rs, p, device(raw));
        assert(mass(rs, device(raw)) <= cap);
    } else {
        let arbitrary = Seq::<u8>::empty();
        subset_mass(rs, p, device(arbitrary));
        assert(mass(rs, device(arbitrary)) <= cap);
    }
}

proof fn next_bucket(public: PublicKey, extra: Seq<nat>, rs: Seq<Row>, k: nat)
    ensures mass(rs, below(public, extra, k+1)) ==
        mass(rs, below(public, extra, k)) + mass(rs, at(public, extra, k)),
    decreases rs.len(),
{
    if rs.len() > 0 { next_bucket(public, extra, rs.drop_last(), k); }
}

proof fn empty_range(public: PublicKey, extra: Seq<nat>, rs: Seq<Row>)
    ensures mass(rs, below(public, extra, 0)) == 0,
    decreases rs.len(),
{
    if rs.len() > 0 { empty_range(public, extra, rs.drop_last()); }
}

proof fn count(public: PublicKey, extra: Seq<nat>, rs: Seq<Row>, k: nat, cap: nat)
    requires keys::standard_quotient(public), sampled_rows(public, extra, rs), capped(rs, cap),
    ensures mass(rs, below(public, extra, k)) <= k * cap,
    decreases k,
{
    if k == 0 { empty_range(public, extra, rs); } else {
        let j = (k-1) as nat;
        count(public, extra, rs, j, cap);
        bucket(public, extra, rs, j, cap);
        next_bucket(public, extra, rs, j);
        assert(k * cap == j * cap + cap) by(nonlinear_arith) requires k == j+1;
    }
}

pub open spec fn repeated() -> spec_fn(Row) -> bool { |r:Row| r.provisioned_twice }
pub open spec fn distinct() -> spec_fn(Row) -> bool { |r:Row| r.distinct_draws }

proof fn first_charge<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    t: Trial<T,B>, e: Enrollment, sched: Schedule, n: nat, public: PublicKey, extra: Seq<nat>,
)
    requires keys::standard_quotient(public), enrolled::<T,A,N,B>(t, sched, n, public, extra, e),
        experiment::ready::<T,A,N,D>(t.tape.source, t.audits, sched, Seq::empty(), n),
    ensures ({
        let z = t.tape;
        let hit = experiment::first::<T,A,N>(z.source, t.audits, z.public, sched, Seq::empty(), n);
        let kind = hit.unwrap().kind;
        let r = row::<T,A,N,B>(t, e, sched, n);
        &&& (hit is Some && kind is Signed && kind->Signed_0 is KeyReuse) ==
            (r.distinct_draws || r.provisioned_twice)
        &&& !(r.distinct_draws && r.provisioned_twice)
        &&& (r.distinct_draws ==> r.raw.len() == fill::size(extra)
            && keys::collides(public, keys::sampled(extra, r.raw)))
    }),
{
    let z = t.tape;
    experiment::detect::<T,A,N,D>(z.source, t.audits, z.public, sched, Seq::empty(), n);
    if let Some(hit) = experiment::first::<T,A,N>(z.source, t.audits, z.public, sched, Seq::empty(), n) {
        if let Kind::Signed(Reason::KeyReuse) = hit.kind {
            assert(experiment::witnessed::<T,A,N>(z.source, t.audits, z.public, sched, hit));
            match app::actual(z.source, hit.at, hit.poll.lane) {
                Attempt::Established { report: _, context } => {
                    assert(selected::<T,A,N,B>(t, sched, n) == Some(context));
                    keys::monitored_reuse(public, extra, e.raw, context, e.draws);
                },
                Attempt::Stopped => { assert(false); },
            }
        }
    }
}

proof fn split<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    ts: Seq<Trial<T,B>>, es: Seq<Enrollment>, f: spec_fn(B) -> Schedule,
    o: spec_fn(B,History) -> bool, n: nat, public: PublicKey, extra: Seq<nat>,
)
    requires keys::standard_quotient(public), ts.len() == es.len(),
        forall|i:int| 0 <= i < ts.len() ==> #[trigger] experiment::ready::<T,A,N,D>(
            ts[i].tape.source, ts[i].audits, f(ts[i].tape.aux), Seq::empty(), n),
        forall|i:int| 0 <= i < ts.len() ==> #[trigger] enrolled::<T,A,N,B>(
            ts[i], f(ts[i].tape.aux), n, public, extra, es[i]),
    ensures ({
        let rs = rows::<T,A,N,B>(ts, es, f, n);
        &&& sampled_rows(public, extra, rs)
        &&& experiment::score::<T,A,N,D,B>(ts, f, o, n).reused ==
            mass(rs, repeated()) + mass(rs, distinct())
    }),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let prior = ts.drop_last();
        let logs = es.drop_last();
        assert forall|i:int| 0 <= i < prior.len() implies #[trigger] experiment::ready::<T,A,N,D>(
            prior[i].tape.source, prior[i].audits, f(prior[i].tape.aux), Seq::empty(), n)
            by { assert(prior[i] == ts[i]); }
        assert forall|i:int| 0 <= i < prior.len() implies #[trigger] enrolled::<T,A,N,B>(
            prior[i], f(prior[i].tape.aux), n, public, extra, logs[i])
            by { assert(prior[i] == ts[i] && logs[i] == es[i]); }
        split::<T,A,N,D,B>(prior, logs, f, o, n, public, extra);
        let t = ts.last();
        let e = es.last();
        assert(t == ts[ts.len()-1] && e == es[ts.len()-1]);
        let z = t.tape;
        let sched = f(z.aux);
        first_charge::<T,A,N,D,B>(t, e, sched, n, public, extra);
        let prev = rows::<T,A,N,B>(prior, logs, f, n);
        let rs = rows::<T,A,N,B>(ts, es, f, n);
        assert(rs.drop_last() =~= prev);
        assert(rs.last() == row::<T,A,N,B>(t, e, sched, n));
        assert forall|i:int| 0 <= i < rs.len() && #[trigger] rs[i].distinct_draws implies
            rs[i].raw.len() == fill::size(extra) && keys::collides(public, keys::sampled(extra, rs[i].raw))
            by { if i < prev.len() { assert(prev[i] == rs[i]); } else { assert(rs[i] == rs.last()); } }
    }
}

/// The source distinguishing gap uses the raw-device marginal after conditioning
/// on the public fill schedule. A distinct-draw collision is charged at most
/// once per unit of tape mass, however many histories share that device tape.
pub proof fn distinguishing_bound<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    ts: Seq<Trial<T,B>>, es: Seq<Enrollment>, replays: Seq<Replay>,
    f: spec_fn(B) -> Schedule, o: spec_fn(B,History) -> bool, n: nat,
    public: PublicKey, extra: Seq<nat>, cap: nat,
)
    requires keys::standard_quotient(public), ts.len() == es.len(), ts.len() == replays.len(),
        forall|i:int| 0 <= i < ts.len() ==> #[trigger] experiment::ready::<T,A,N,D>(
            ts[i].tape.source, ts[i].audits, f(ts[i].tape.aux), Seq::empty(), n),
        forall|i:int| 0 <= i < ts.len() ==> #[trigger] enrolled::<T,A,N,B>(
            ts[i], f(ts[i].tape.aux), n, public, extra, es[i]),
        forall|raw:Seq<u8>| #[trigger] raw_weight(ts, es, raw) <= cap,
    ensures ({
        let m = experiment::score::<T,A,N,D,B>(ts, f, o, n);
        let loss = game::profile::<T,A,N,B>(ts, replays, f, n);
        let rs = rows::<T,A,N,B>(ts, es, f, n);
        &&& m.reused == mass(rs, repeated()) + mass(rs, distinct())
        &&& mass(rs, distinct()) <= codes(extra) * cap
        &&& (extra.len() >= 2 && m.total > 0 && m.total == cap * finite::power(256, fill::size(extra))
            ==> 2 * mass(rs, distinct()) * keys::alphabet() * keys::alphabet()
                <= m.total * extra.len() * (extra.len()-1) * keys::aliases())
        &&& m.exceptional <= m.packet + m.uncovered + m.hardware + mass(rs, repeated())
            + codes(extra) * cap + loss.game + loss.unmatched
        &&& m.real <= m.ideal + m.exceptional && m.ideal <= m.real + m.exceptional
    }),
{
    game::coupled::<T,A,N,D,B>(ts, replays, f, o, n);
    split::<T,A,N,D,B>(ts, es, f, o, n, public, extra);
    let rs = rows::<T,A,N,B>(ts, es, f, n);
    let size = codes(extra);
    assert forall|i:int| 0 <= i < rs.len() && #[trigger] distinct()(rs[i])
        implies below(public, extra, size)(rs[i])
        by { digits(public, extra, rs[i].raw); }
    subset_mass(rs, distinct(), below(public, extra, size));
    assert forall|raw:Seq<u8>| #[trigger] mass(rs, device(raw)) <= cap by {
        projection::<T,A,N,B>(ts, es, f, n, raw);
    }
    count(public, extra, rs, size, cap);
    let m = experiment::score::<T,A,N,D,B>(ts, f, o, n);
    if extra.len() >= 2 && m.total > 0 && m.total == cap * finite::power(256, fill::size(extra)) {
        uniform_risk(extra, cap, m.total, mass(rs, distinct()));
    }
}

/// Two paths with different histories can contain exactly the same tape. Their
/// weights add in the device marginal even when one path has no charged event.
pub proof fn shared_tape(raw: Seq<u8>, a: nat, b: nat)
    ensures ({
        let rs = seq![
            Row { raw, weight: a, provisioned_twice: false, distinct_draws: true },
            Row { raw, weight: b, provisioned_twice: false, distinct_draws: false },
        ];
        mass(rs, device(raw)) == a + b && mass(rs, distinct()) == a
    }),
{
    let one = Row { raw, weight: a, provisioned_twice: false, distinct_draws: true };
    let two = Row { raw, weight: b, provisioned_twice: false, distinct_draws: false };
    let rs = seq![one, two];
    let prefix = seq![one];
    assert(rs.last() == two && prefix.last() == one);
    assert(rs.drop_last() =~= prefix && prefix.drop_last() =~= Seq::empty());
    reveal_with_fuel(mass, 3);
}

/// Under a uniform raw-device marginal, cancel both the five unused seed bits
/// per draw and every overshoot byte out of the normalized collision bound.
pub proof fn uniform_risk(extra: Seq<nat>, cap: nat, total: nat, charged: nat)
    requires extra.len() >= 2,
        total == cap * finite::power(256, fill::size(extra)), charged <= codes(extra) * cap,
    ensures 2 * charged * keys::alphabet() * keys::alphabet() <=
        total * extra.len() * (extra.len()-1) * keys::aliases(),
{
    keys::constants();
    keys::normalize_bound(extra.len());
    crate::entropy_clamping::denominator(extra);
    let q = extra.len();
    let a = keys::alphabet();
    let pairs = keys::bounded_events(q);
    let scalars = finite::power(a, q);
    let bits = finite::power(32, q);
    let rest = finite::power(256, fill::surplus(extra));
    let bytes = finite::power(256, fill::size(extra));
    let factor = bits * rest * cap;
    assert(total == scalars * factor) by(nonlinear_arith)
        requires total == cap * bytes, bytes == (rest * bits) * scalars,
            factor == bits * rest * cap;
    assert(codes(extra) * cap == pairs * factor) by(nonlinear_arith)
        requires codes(extra) == pairs * bits * rest, factor == bits * rest * cap;
    let base = 2 * pairs * a * a;
    let coefficient = q * (q-1) * keys::aliases();
    assert(base == coefficient * scalars);
    assert(2 * (pairs * factor) * a * a == total * coefficient) by(nonlinear_arith)
        requires base == 2 * pairs * a * a, base == coefficient * scalars,
            total == scalars * factor;
    vstd::arithmetic::mul::lemma_mul_inequality(charged as int,
        (pairs * factor) as int, (2 * a * a) as int);
    assert(2 * charged * a * a <= total * q * (q-1) * keys::aliases()) by(nonlinear_arith)
        requires charged * (2 * a * a) <= (pairs * factor) * (2 * a * a),
            2 * (pairs * factor) * a * a == total * coefficient,
            coefficient == q * (q-1) * keys::aliases();
}

/// All runs in a batch share the lengths returned by the device fills. Public
/// histories, the observer's auxiliary input and enrollment records can differ.
pub struct Batch<T: Transport, B> {
    pub trials: Seq<Trial<T,B>>,
    pub enrollments: Seq<Enrollment>,
    pub replays: Seq<Replay>,
    pub extra: Seq<nat>,
    pub cap: nat,
}

pub open spec fn uniform_batch<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    b: Batch<T,B>, f: spec_fn(B) -> Schedule, o: spec_fn(B,History) -> bool,
    n: nat, public: PublicKey,
) -> bool {
    &&& b.trials.len() == b.enrollments.len() && b.trials.len() == b.replays.len()
    &&& forall|i:int| 0 <= i < b.trials.len() ==> #[trigger] experiment::ready::<T,A,N,D>(
        b.trials[i].tape.source, b.trials[i].audits, f(b.trials[i].tape.aux), Seq::empty(), n)
    &&& forall|i:int| 0 <= i < b.trials.len() ==> #[trigger] enrolled::<T,A,N,B>(
        b.trials[i], f(b.trials[i].tape.aux), n, public, b.extra, b.enrollments[i])
    &&& forall|raw:Seq<u8>| #[trigger] raw_weight(b.trials, b.enrollments, raw) <= b.cap
    &&& experiment::score::<T,A,N,D,B>(b.trials, f, o, n).total
        == b.cap * finite::power(256, fill::size(b.extra))
}

/// The total trial weight times the number of ordered pairs of distinct draws.
/// The normalized bound sums this quantity over all public schedules.
pub struct ScheduleLoss {
    pub other: nat,
    pub ordered_pairs: nat,
}

pub open spec fn schedule_loss<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    b: Batch<T,B>, f: spec_fn(B) -> Schedule, o: spec_fn(B,History) -> bool, n: nat,
) -> ScheduleLoss {
    let m = experiment::score::<T,A,N,D,B>(b.trials, f, o, n);
    let replay = game::profile::<T,A,N,B>(b.trials, b.replays, f, n);
    let repeated_weight = mass(rows::<T,A,N,B>(b.trials, b.enrollments, f, n), repeated());
    let q = b.extra.len();
    ScheduleLoss {
        other: m.packet + m.uncovered + m.hardware + repeated_weight + replay.game + replay.unmatched,
        ordered_pairs: m.total * q * ((q-1) as nat),
    }
}

pub open spec fn scale() -> nat { 2 * keys::alphabet() * keys::alphabet() }

proof fn batch_bound<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    b: Batch<T,B>, f: spec_fn(B) -> Schedule, o: spec_fn(B,History) -> bool, n: nat, public: PublicKey,
)
    requires keys::standard_quotient(public), uniform_batch::<T,A,N,D,B>(b, f, o, n, public),
    ensures ({
        let m = experiment::score::<T,A,N,D,B>(b.trials, f, o, n);
        let loss = schedule_loss::<T,A,N,D,B>(b, f, o, n);
        &&& m.real <= m.ideal + m.exceptional && m.ideal <= m.real + m.exceptional
        &&& scale() * m.exceptional <= scale() * loss.other + keys::aliases() * loss.ordered_pairs
    }),
{
    distinguishing_bound::<T,A,N,D,B>(b.trials, b.enrollments, b.replays, f, o, n, public, b.extra, b.cap);
    let m = experiment::score::<T,A,N,D,B>(b.trials, f, o, n);
    let loss = schedule_loss::<T,A,N,D,B>(b, f, o, n);
    let c = codes(b.extra) * b.cap;
    let q = b.extra.len();
    let a = keys::alphabet();
    let s = scale();
    let k = keys::aliases();
    if q >= 2 {
        uniform_risk(b.extra, b.cap, m.total, c);
        assert(s * c <= k * loss.ordered_pairs) by(nonlinear_arith)
            requires 2 * c * a * a <= m.total * q * (q-1) * k,
                s == 2 * a * a, loss.ordered_pairs == m.total * q * (q-1);
    } else {
        assert(finite::pairs(0) == 0 && finite::pairs(1) == 0) by(compute);
        if q != 0 { assert(q == 1); }
        assert(finite::pairs(q) == 0);
        let remaining = finite::power(a, (q-2) as nat);
        assert(keys::bounded_events(q) == 0) by(nonlinear_arith)
            requires keys::bounded_events(q) == remaining * finite::pairs(q) * k, finite::pairs(q) == 0;
        let bits = finite::power(32, q);
        let rest = finite::power(256, fill::surplus(b.extra));
        assert(c == 0) by(nonlinear_arith) requires c == keys::bounded_events(q) * bits * rest * b.cap,
            keys::bounded_events(q) == 0;
    }
    vstd::arithmetic::mul::lemma_mul_inequality(m.exceptional as int, (loss.other+c) as int, s as int);
    assert(s * m.exceptional <= s * loss.other + k * loss.ordered_pairs) by(nonlinear_arith)
        requires m.exceptional * s <= (loss.other+c) * s, s * c <= k * loss.ordered_pairs;
}

pub open spec fn trials<T: Transport,B>(bs: Seq<Batch<T,B>>) -> Seq<Trial<T,B>>
    decreases bs.len(),
{
    if bs.len() == 0 { Seq::empty() } else { trials(bs.drop_last()) + bs.last().trials }
}

pub open spec fn combined_loss<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    bs: Seq<Batch<T,B>>, f: spec_fn(B) -> Schedule, o: spec_fn(B,History) -> bool, n: nat,
) -> ScheduleLoss decreases bs.len() {
    if bs.len() == 0 { ScheduleLoss { other: 0, ordered_pairs: 0 } } else {
        let old = combined_loss::<T,A,N,D,B>(bs.drop_last(), f, o, n);
        let last = schedule_loss::<T,A,N,D,B>(bs.last(), f, o, n);
        ScheduleLoss { other: old.other + last.other, ordered_pairs: old.ordered_pairs + last.ordered_pairs }
    }
}

proof fn append_scores<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    xs: Seq<Trial<T,B>>, ys: Seq<Trial<T,B>>, f: spec_fn(B) -> Schedule,
    o: spec_fn(B,History) -> bool, n: nat,
)
    ensures ({
        let x = experiment::score::<T,A,N,D,B>(xs, f, o, n);
        let y = experiment::score::<T,A,N,D,B>(ys, f, o, n);
        let all = experiment::score::<T,A,N,D,B>(xs+ys, f, o, n);
        &&& all.real == x.real + y.real && all.ideal == x.ideal + y.ideal
        &&& all.exceptional == x.exceptional + y.exceptional
    }),
    decreases ys.len(),
{
    if ys.len() == 0 { assert(xs+ys =~= xs); } else {
        assert((xs+ys).drop_last() =~= xs + ys.drop_last());
        assert((xs+ys).last() == ys.last());
        append_scores::<T,A,N,D,B>(xs, ys.drop_last(), f, o, n);
    }
}

/// The observer runs on the original concatenated source trials. Each public
/// schedule has its own uniform device marginal and its own draw count.
pub proof fn public_mixture<T: Transport, A: Authority, N: Initiator, D: Hash, B>(
    bs: Seq<Batch<T,B>>, f: spec_fn(B) -> Schedule, o: spec_fn(B,History) -> bool, n: nat, public: PublicKey,
)
    requires keys::standard_quotient(public),
        forall|i:int| 0 <= i < bs.len() ==> #[trigger] uniform_batch::<T,A,N,D,B>(bs[i], f, o, n, public),
    ensures ({
        let all = experiment::score::<T,A,N,D,B>(trials(bs), f, o, n);
        let loss = combined_loss::<T,A,N,D,B>(bs, f, o, n);
        &&& all.real <= all.ideal + all.exceptional && all.ideal <= all.real + all.exceptional
        &&& scale() * all.exceptional <= scale() * loss.other + keys::aliases() * loss.ordered_pairs
    }),
    decreases bs.len(),
{
    if bs.len() > 0 {
        let prior = bs.drop_last();
        let last = bs.last();
        assert forall|i:int| 0 <= i < prior.len() implies
            #[trigger] uniform_batch::<T,A,N,D,B>(prior[i], f, o, n, public)
            by { assert(prior[i] == bs[i]); }
        assert(last == bs[bs.len()-1]);
        public_mixture::<T,A,N,D,B>(prior, f, o, n, public);
        batch_bound::<T,A,N,D,B>(last, f, o, n, public);
        append_scores::<T,A,N,D,B>(trials(prior), last.trials, f, o, n);
        let x = experiment::score::<T,A,N,D,B>(trials(prior), f, o, n).exceptional;
        let y = experiment::score::<T,A,N,D,B>(last.trials, f, o, n).exceptional;
        let a = combined_loss::<T,A,N,D,B>(prior, f, o, n);
        let b = schedule_loss::<T,A,N,D,B>(last, f, o, n);
        let s = scale();
        let k = keys::aliases();
        assert(s * (x+y) <= s * (a.other+b.other) + k * (a.ordered_pairs+b.ordered_pairs))
            by(nonlinear_arith) requires s*x <= s*a.other + k*a.ordered_pairs,
                s*y <= s*b.other + k*b.ordered_pairs;
    }
}

}
