//! Qualify an original adaptive-host paired table from public timing mixtures.
use crate::{adaptive_law as law, envelope as host, horizon, mixture as midpoint, silent_stop as silent, supported, tape_law};
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
use vstd::prelude::*;

verus! {

pub struct Band {
    pub lower: nat,
    pub upper: nat,
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Local<L, R, A, H, E> {
    // The ideal threshold is fixed by public view and selected action.
    pub threshold: spec_fn(host::HostView<A, H>, A) -> nat,
    // The real count may still depend on the real arm state and full history.
    pub actual: spec_fn(L, host::History<A, H, E>, A) -> nat,
    pub left_component: spec_fn(L, host::History<A, H, E>, A, bool, nat) -> law::Ticket<L, host::Reply<H, E>>,
    pub marked: spec_fn(L, R, host::History<A, H, E>, A) -> Seq<bool>,
    pub right_component: spec_fn(R, host::History<A, H, E>, A, bool, nat) -> law::Ticket<R, host::Reply<H, E>>,
}

pub type Pairs<L,R,A,H,E> =
    spec_fn(L, R, host::History<A,H,E>, A) -> Seq<law::Pair<L,R,host::Reply<H,E>>>;

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(E)]
pub struct Original<L,R,A,H,E> {
    pub left: silent::Table<L,A,H,E>,
    pub right: silent::Table<R,A,H,E>,
    pub pair: Pairs<L,R,A,H,E>,
    pub support: supported::Support<L,R,host::Round<A,H,E>>,
    pub allowed: spec_fn(host::HostView<A,H>, A) -> bool,
}

pub open spec fn ticket<S,A,H,E>(row: law::Ticket<S,host::Reply<H,E>>, action:A)
    -> law::Ticket<S,host::Round<A,H,E>>
{
    (row.0, match row.1 {
        Some(reply) => Some(host::Round { action, reply }),
        None => None,
    })
}

pub open spec fn pairing<L,R,A,H,E>(rows: Seq<law::Pair<L,R,host::Reply<H,E>>>, action:A)
    -> Seq<law::Pair<L,R,host::Round<A,H,E>>>
{
    rows.map_values(|p: law::Pair<L,R,host::Reply<H,E>>| (ticket(p.0,action),ticket(p.1,action)))
}

pub open spec fn joint<L,R,C,A,H,E>(s: Original<L,R,A,H,E>,
    policy: host::Policy<C,A,H>, tape:C,
) -> law::Pairs<L,R,host::Round<A,H,E>>
{
    |x: L, y: R, h: host::History<A,H,E>| {
        let a = host::host_action(policy,tape,h).unwrap_or(arbitrary::<A>());
        pairing((s.pair)(x,y,h,a),a)
    }
}

pub open spec fn action_columns<L,R,A,H,E>(s: Original<L,R,A,H,E>,
    l:L, r:R, h:host::History<A,H,E>, a:A, n:nat,
) -> bool {
    law::columns((s.left)(l,h,a).map_values(|t| ticket(t,a)),
        (s.right)(r,h,a).map_values(|t| ticket(t,a)), pairing((s.pair)(l,r,h,a),a), n)
}

pub open spec fn columns<L,R,A,H,E>(s: Original<L,R,A,H,E>, n: nat) -> bool {
    forall|l:L, r:R, h:host::History<A,H,E>, a:A| #[trigger] action_columns(s,l,r,h,a,n)
}

proof fn sum_of_projection<A, B>(rows: Seq<A>, project: spec_fn(A) -> B, score: spec_fn(B) -> nat)
    ensures law::sum(rows.map_values(project), score) == law::sum(rows, |row: A| score(project(row))),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prev = rows.drop_last();
        let mapped = rows.map_values(project);
        sum_of_projection(prev, project, score);
        assert(mapped.drop_last() =~= prev.map_values(project));
        assert(mapped.last() == project(rows.last()));
    }
}

// Where both independently supplied tables use this exact index layout,
// column equality follows without trusting a precomputed marginal count.
pub proof fn ordered_action_columns<L,R,A,H,E>(s: Original<L,R,A,H,E>,
    l: L, r: R, h: host::History<A,H,E>, a: A, n: nat,
)
    requires (s.pair)(l,r,h,a).len() == n,
        (s.left)(l,h,a) == (s.pair)(l,r,h,a).map_values(|p: law::Pair<L,R,host::Reply<H,E>>| p.0),
        (s.right)(r,h,a) == (s.pair)(l,r,h,a).map_values(|p: law::Pair<L,R,host::Reply<H,E>>| p.1),
    ensures action_columns(s,l,r,h,a,n),
{
    let paired = pairing((s.pair)(l,r,h,a),a);
    let left = (s.left)(l,h,a).map_values(|t| ticket(t,a));
    let right = (s.right)(r,h,a).map_values(|t| ticket(t,a));
    let left_projection = |p: law::Pair<L,R,host::Round<A,H,E>>| p.0;
    let right_projection = |p: law::Pair<L,R,host::Round<A,H,E>>| p.1;
    assert(left =~= paired.map_values(left_projection));
    assert(right =~= paired.map_values(right_projection));
    assert forall|f: spec_fn(law::Ticket<L,host::Round<A,H,E>>) -> nat|
        #[trigger] law::sum(left, f) == law::sum(paired, |p: law::Pair<L,R,host::Round<A,H,E>>| f(p.0)) by {
        sum_of_projection(paired, left_projection, f);
        let composed = |p: law::Pair<L,R,host::Round<A,H,E>>| f(left_projection(p));
        let projected = |p: law::Pair<L,R,host::Round<A,H,E>>| f(p.0);
        assert(composed =~= projected);
        assert(law::sum(left, f) == law::sum(paired, composed));
    }
    assert forall|f: spec_fn(law::Ticket<R,host::Round<A,H,E>>) -> nat|
        #[trigger] law::sum(right, f) == law::sum(paired, |p: law::Pair<L,R,host::Round<A,H,E>>| f(p.1)) by {
        sum_of_projection(paired, right_projection, f);
        let composed = |p: law::Pair<L,R,host::Round<A,H,E>>| f(right_projection(p));
        let projected = |p: law::Pair<L,R,host::Round<A,H,E>>| f(p.1);
        assert(composed =~= projected);
        assert(law::sum(right, f) == law::sum(paired, composed));
    }
}

pub open spec fn exceptions(marked: Seq<bool>) -> nat {
    law::sum(marked, |b: bool| if b { 1nat } else { 0 })
}

pub open spec fn width(mass: nat, common: nat) -> nat {
    (2 * mass) * common
}

pub open spec fn real_fast(actual: nat, rank: nat) -> bool {
    rank < 2 * actual
}

pub open spec fn ideal_fast(threshold: nat, rank: nat) -> bool {
    rank < threshold
}

pub open spec fn first_cross(actual: nat, threshold: nat) -> nat {
    if 2 * actual <= threshold { 2 * actual } else { threshold }
}

pub open spec fn last_cross(actual: nat, threshold: nat) -> nat {
    if 2 * actual <= threshold { threshold } else { 2 * actual }
}

pub proof fn midpoint_crossing_width(actual: nat, band: Band, mass: nat)
    requires mass > 0, band.lower <= actual <= band.upper <= mass,
    ensures ({
        let threshold = band.lower + band.upper;
        first_cross(actual, threshold) <= last_cross(actual, threshold) <= 2 * mass
            && last_cross(actual, threshold) - first_cross(actual, threshold) <= band.upper - band.lower
    }),
{
    let test = midpoint::deadline(0);
    midpoint::midpoint_controls_every_test(mass, actual, band.lower, band.upper, 0, 1, test);
    assert(midpoint::midpoint_delta(mass, actual, band.lower, band.upper, 0, 1, test)
        == 2 * actual as int - band.lower as int - band.upper as int);
}

pub open spec fn component_pair<L,R,A,H,E>(local: Local<L,R,A,H,E>, x: L, y: R,
    h: host::History<A,H,E>, a: A, rank: nat, ticket: nat,
) -> law::Pair<L,R,host::Reply<H,E>> {
    let threshold = (local.threshold)(host::host_view(h), a);
    let actual = (local.actual)(x, h, a);
    ((local.left_component)(x, h, a, real_fast(actual, rank), ticket),
        (local.right_component)(y, h, a, ideal_fast(threshold, rank), ticket))
}

pub open spec fn component_agrees<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    x: L, y: R, h: host::History<A,H,E>, a: A, component: bool, ticket: nat,
) -> bool {
    let left = (local.left_component)(x, h, a, component, ticket);
    let right = (local.right_component)(y, h, a, component, ticket);
    &&& left.1.is_some() && left.1 == right.1
    &&& (s.support)(left.0, right.0, h.push(host::Round { action: a, reply: left.1.unwrap() }))
}

// This certificate presents the actual joint row at each enumerated rank and
// its component ticket. Same-component rows certify full reply equality and
// continuation support, including the actual projected successor identities.
pub open spec fn component_layout<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    x: L, y: R, h: host::History<A,H,E>, a: A, mass: nat, common: nat, extra: nat,
) -> bool {
    let threshold = (local.threshold)(host::host_view(h), a);
    let actual = (local.actual)(x, h, a);
    let rows = (s.pair)(x, y, h, a);
    let marked = (local.marked)(x, y, h, a);
    &&& rows.len() == width(mass, common) && marked.len() == rows.len()
    &&& exceptions(marked) <= extra
    &&& forall|i: int| 0 <= i < rows.len() ==> ({
        let rank = (i as nat) / common;
        let j = (i as nat) % common;
        let actual_fast = real_fast(actual, rank);
        &&& #[trigger] rows[i] == component_pair(local, x, y, h, a, rank, j)
        &&& !marked[i] && actual_fast == ideal_fast(threshold, rank)
            ==> component_agrees(s, local, x, y, h, a, actual_fast, j)
    })
}

pub open spec fn local_layout<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    x: L, y: R, h: host::History<A,H,E>, a: A, mass: nat, common: nat, cap: nat, extra: nat,
) -> bool {
    let threshold = (local.threshold)(host::host_view(h), a);
    let actual = (local.actual)(x, h, a);
    &&& actual <= mass && threshold <= 2 * mass
    &&& last_cross(actual, threshold) - first_cross(actual, threshold) <= cap
    &&& component_layout(s, local, x, y, h, a, mass, common, extra)
}

pub proof fn midpoint_local_layout<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    x: L, y: R, h: host::History<A,H,E>, a: A, mass: nat, common: nat, cap: nat, extra: nat, band: Band,
)
    requires mass > 0, band.lower <= (local.actual)(x,h,a) <= band.upper <= mass,
        (local.threshold)(host::host_view(h),a) == band.lower + band.upper,
        band.upper - band.lower <= cap, component_layout(s,local,x,y,h,a,mass,common,extra),
    ensures local_layout(s,local,x,y,h,a,mass,common,cap,extra),
{
    midpoint_crossing_width((local.actual)(x,h,a),band,mass);
}

pub open spec fn bad_positions(n: nat, first: nat, last: nat) -> nat {
    if n <= first { 0 } else if n < last { (n - first) as nat } else { (last - first) as nat }
}

proof fn outside_band_counts<L,R,T>(rows: Seq<law::Pair<L,R,T>>, marked: Seq<bool>,
    support: supported::Support<L,R,T>, history: Seq<T>, first: nat, last: nat,
)
    requires first <= last, marked.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() && !marked[i] && (i < first || last <= i)
            ==> supported::retain(support, history, #[trigger] rows[i]),
    ensures rows.len() <= supported::kept(support, history, rows)
        + bad_positions(rows.len(), first, last) + exceptions(marked),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prior = rows.drop_last();
        let prior_marked = marked.drop_last();
        let i = prior.len();
        assert forall|j: int| 0 <= j < prior.len() && !prior_marked[j] && (j < first || last <= j)
            implies supported::retain(support, history, #[trigger] prior[j]) by {
            assert(prior[j] == rows[j] && prior_marked[j] == marked[j]);
        }
        outside_band_counts(prior, prior_marked, support, history, first, last);
        assert(rows.last() == rows[i as int] && marked.last() == marked[i as int]);
        if first <= i < last {
            assert(bad_positions(rows.len(), first, last) == bad_positions(i, first, last) + 1);
        } else {
            assert(bad_positions(rows.len(), first, last) == bad_positions(i, first, last));
            if marked.last() {
                assert(exceptions(marked) == exceptions(prior_marked) + 1);
            } else {
                assert(supported::retain(support, history, rows.last()));
            }
        }
    }
}

proof fn rank_outside(index: nat, common: nat, first: nat, last: nat)
    requires common > 0, first <= last, index < first * common || last * common <= index,
    ensures index / common < first || last <= index / common,
        index % common < common,
{
    let i = index as int;
    let k = common as int;
    let rank = (index / common) as int;
    let ticket = (index % common) as int;
    lemma_fundamental_div_mod(i, k);
    lemma_mod_bound(i, k);
    if first <= index / common < last {
        let a = first as int;
        let b = last as int;
        assert(0 < k && a <= rank && rank + 1 <= b);
        assert(a * k <= k * rank && k * (rank + 1) <= b * k) by(nonlinear_arith)
            requires a <= rank, rank + 1 <= b, 0 < k;
        assert(k * rank <= i < k * (rank + 1)) by(nonlinear_arith)
            requires i == k * rank + ticket, 0 <= ticket < k;
        assert(first * common <= i < last * common);
    }
}

pub open spec fn keep(mass: nat, common: nat, cap: nat, extra: nat) -> nat {
    if cap * common + extra <= width(mass, common) { (width(mass, common) - cap * common - extra) as nat } else { 0 }
}

pub proof fn action_overlap<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    x: L, y: R, h: host::History<A,H,E>, a: A, mass: nat, common: nat, cap: nat, extra: nat,
)
    requires mass > 0, common > 0, cap <= 2 * mass, local_layout(s, local, x, y, h, a, mass, common, cap, extra),
    ensures supported::kept(s.support, h, pairing((s.pair)(x, y, h, a), a)) >= keep(mass, common, cap, extra),
{
    let threshold = (local.threshold)(host::host_view(h), a);
    let actual = (local.actual)(x, h, a);
    let first = first_cross(actual, threshold);
    let last = last_cross(actual, threshold);
    let start = first * common;
    let end = last * common;
    let original = (s.pair)(x, y, h, a);
    let rows = pairing(original, a);
    let marked = (local.marked)(x, y, h, a);
    assert(start <= end && end <= width(mass, common)) by(nonlinear_arith)
        requires first <= last <= 2 * mass, start == first * common, end == last * common,
            width(mass, common) == (2 * mass) * common;
    assert forall|i: int| 0 <= i < rows.len() && !marked[i] && (i < start || end <= i)
        implies supported::retain(s.support, h, #[trigger] rows[i]) by {
        rank_outside(i as nat, common, first, last);
        let j = (i as nat) % common;
        let r = (i as nat) / common;
        let component = real_fast(actual, r);
        assert(component == ideal_fast(threshold, r));
        let p = component_pair(local, x, y, h, a, r, j);
        assert(original[i] == p);
        assert(rows[i] == (ticket(p.0, a), ticket(p.1, a)));
        assert(component_agrees(s, local, x, y, h, a, component, j));
    }
    outside_band_counts(rows, marked, s.support, h, start, end);
    assert(end - start <= cap * common && cap * common <= width(mass, common)) by(nonlinear_arith)
        requires start == first * common, end == last * common, last - first <= cap,
            cap <= 2 * mass, width(mass, common) == (2 * mass) * common;
}

pub open spec fn original_layouts<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    mass: nat, common: nat, caps: spec_fn(nat) -> nat, extras: spec_fn(nat) -> nat, end: nat,
) -> bool {
    &&& forall|k: nat| 0 < k <= end ==> #[trigger] caps(k) <= 2 * mass
    &&& forall|x: L, y: R, h: host::History<A,H,E>, a: A| h.len() < end
        && (s.support)(x, y, h) && (s.allowed)(host::host_view(h), a)
        ==> ({
            let k = (end - h.len()) as nat;
            let recorded = #[trigger] local_layout(s, local, x, y, h, a, mass, common, caps((end - h.len()) as nat), extras((end - h.len()) as nat));
            keep(mass, common, caps(k), extras(k)) == 0 || recorded
        })
}

pub open spec fn midpoint_context<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    bands: spec_fn(host::HostView<A,H>, A) -> Band,
    x:L, y:R, h:host::History<A,H,E>, a:A, mass:nat, common:nat, cap:nat, extra:nat,
) -> bool {
    let view = host::host_view(h);
    let band = bands(view,a);
    &&& band.lower <= (local.actual)(x,h,a) <= band.upper <= mass
    &&& (local.threshold)(view,a) == band.lower + band.upper
    &&& band.upper - band.lower <= cap
    &&& component_layout(s,local,x,y,h,a,mass,common,extra)
}

pub proof fn midpoint_depth_layouts<L,R,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    bands: spec_fn(host::HostView<A,H>, A) -> Band,
    mass:nat, common:nat, caps:spec_fn(nat)->nat, extras:spec_fn(nat)->nat, end:nat,
)
    requires mass > 0,
        forall|k:nat| 0 < k <= end ==> #[trigger] caps(k) <= 2 * mass,
        forall|x:L, y:R, h:host::History<A,H,E>, a:A| h.len() < end
            && (s.support)(x,y,h) && (s.allowed)(host::host_view(h),a)
            ==> ({
                let k = (end-h.len()) as nat;
                let recorded = #[trigger] midpoint_context(s,local,bands,x,y,h,a,mass,common,
                    caps((end-h.len()) as nat),extras((end-h.len()) as nat));
                keep(mass,common,caps(k),extras(k)) == 0 || recorded
            }),
    ensures original_layouts(s,local,mass,common,caps,extras,end),
{
    assert forall|x:L, y:R, h:host::History<A,H,E>, a:A| h.len() < end
        && (s.support)(x,y,h) && (s.allowed)(host::host_view(h),a) implies ({
            let k = (end-h.len()) as nat;
            let recorded = #[trigger] local_layout(s,local,x,y,h,a,mass,common,
                caps((end-h.len()) as nat),extras((end-h.len()) as nat));
            keep(mass,common,caps(k),extras(k)) == 0 || recorded
        }) by {
        let k = (end-h.len()) as nat;
        if keep(mass,common,caps(k),extras(k)) > 0 {
            assert(midpoint_context(s,local,bands,x,y,h,a,mass,common,caps(k),extras(k)));
            midpoint_local_layout(s,local,x,y,h,a,mass,common,caps(k),extras(k),bands(host::host_view(h),a));
        }
    }
}

proof fn exact_action_columns<L,R,C,A,H,E>(s: Original<L,R,A,H,E>,
    policy: host::Policy<C,A,H>, tape:C, x:L, y:R, h:host::History<A,H,E>, a:A, n:nat,
)
    requires columns(s,n), a == host::host_action(policy,tape,h).unwrap_or(arbitrary::<A>()),
    ensures law::columns(silent::world(s.left,policy,tape)(x,h), silent::world(s.right,policy,tape)(y,h),
        joint(s,policy,tape)(x,y,h),n),
{
    let left = (s.left)(x,h,a).map_values(|t| ticket(t,a));
    let right = (s.right)(y,h,a).map_values(|t| ticket(t,a));
    assert(left =~= silent::world(s.left,policy,tape)(x,h));
    assert(right =~= silent::world(s.right,policy,tape)(y,h));
    assert(action_columns(s,x,y,h,a,n));
}

pub open spec fn original_votes<S,C,A,H,E>(table: silent::Table<S,A,H,E>,
    policy: host::Policy<C,A,H>, tape:C, test:host::Test<C,A,H,E>,
    missing: law::Missing<S,host::Round<A,H,E>>, state:S,h:host::History<A,H,E>,n:nat,depth:nat,
) -> nat {
    tape_law::tally(n,depth,|words| tape_law::run(silent::world(table,policy,tape),state,h,
        host::stop(policy,tape),|v| test(tape,v),missing,words))
}

// A fixed common adaptive policy runs the actual optional law in each arm.
// The official terminal ballots for absent responses remain independent.
pub proof fn adaptive_terminal_gap<L,R,C,A,H,E>(s: Original<L,R,A,H,E>, local: Local<L,R,A,H,E>,
    policy: host::Policy<C,A,H>, tape: C, test: host::Test<C,A,H,E>,
    left_missing: law::Missing<L,host::Round<A,H,E>>, right_missing: law::Missing<R,host::Round<A,H,E>>,
    x: L, y: R, h: host::History<A,H,E>, mass: nat, common: nat,
    caps: spec_fn(nat) -> nat, extras: spec_fn(nat) -> nat, depth: nat,
)
    requires mass > 0, common > 0, columns(s,width(mass,common)),
        original_layouts(s, local, mass, common, caps, extras, h.len() + depth),
        host::lawful(policy, tape, s.allowed), (s.support)(x, y, h),
    ensures ({
        let n = width(mass, common);
        let left_count = original_votes(s.left, policy, tape, test, left_missing, x, h, n, depth);
        let ideal = original_votes(s.right, policy, tape, test, right_missing, y, h, n, depth);
        let saved = horizon::product(|k: nat| keep(mass, common, caps(k), extras(k)), depth);
        let volume = law::volume(n, depth);
        &&& left_count + saved <= ideal + volume && ideal + saved <= left_count + volume
    }),
{
    let n = width(mass, common);
    let left = silent::world(s.left,policy,tape);
    let right = silent::world(s.right,policy,tape);
    let p = joint(s,policy,tape);
    let stop = host::stop(policy,tape);
    let vote = |v:host::History<A,H,E>| test(tape,v);
    let saved = |k:nat| keep(mass,common,caps(k),extras(k));
    let end = h.len() + depth;
    assert(n > 0) by(nonlinear_arith) requires n == (2 * mass) * common, mass > 0, common > 0;
    assert forall|l:L,r:R,v:host::History<A,H,E>| #[trigger] law::columns(left(l,v),right(r,v),p(l,r,v),n) by {
        exact_action_columns(s,policy,tape,l,r,v,host::host_action(policy,tape,v).unwrap_or(arbitrary::<A>()),n);
    }
    assert forall|l:L,r:R,v:host::History<A,H,E>| #[trigger] p(l,r,v).len()==n by {
        assert(law::columns(left(l,v),right(r,v),p(l,r,v),n));
    }
    assert forall|l:L,v:host::History<A,H,E>| #[trigger] left(l,v).len()==n by {
        assert(law::columns(left(l,v),right(y,v),p(l,y,v),n));
    }
    assert forall|r:R,v:host::History<A,H,E>| #[trigger] right(r,v).len()==n by {
        assert(law::columns(left(x,v),right(r,v),p(x,r,v),n));
    }
    assert forall|l:L,r:R,v:host::History<A,H,E>| (s.support)(l,r,v) && !stop(v) && v.len()<end
        implies #[trigger] supported::kept(s.support,v,p(l,r,v)) >= saved((end-v.len()) as nat) by {
        let a = host::host_action(policy,tape,v).unwrap();
        let k = (end-v.len()) as nat;
        if saved(k) > 0 {
            assert((s.allowed)(host::host_view(v),a));
            assert(local_layout(s,local,l,r,v,a,mass,common,caps(k),extras(k)));
            action_overlap(s,local,l,r,v,a,mass,common,caps(k),extras(k));
        }
    }
    tape_law::independent(left,x,h,stop,vote,left_missing,n,depth);
    tape_law::independent(right,y,h,stop,vote,right_missing,n,depth);
    law::stopped(left,right,p,x,y,stop,vote,left_missing,right_missing,h,n,depth);
    supported::bounded_charge(p,s.support,x,y,h,stop,n,saved,depth,end);
}

}
