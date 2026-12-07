//! Lift executable marginal checks to the original weighted replies.
use crate::{audit, branch, credits, envelope as env, histogram, weights as w};
use vstd::prelude::*;

verus! {

proof fn mapped<X, Y>(rows: w::Weighted<X>, decode: spec_fn(X) -> Y, score: spec_fn(Y) -> nat)
    ensures
        w::mass(histogram::project(rows, decode)) == w::mass(rows),
        w::score(histogram::project(rows, decode), score) == w::score(rows, |x: X| score(decode(x))),
    decreases rows.len(),
{
    let out = histogram::project(rows, decode);
    if rows.len() > 0 {
        let prior = rows.drop_last();
        mapped(prior, decode, score);
        assert(out.drop_last() =~= histogram::project(prior, decode));
        assert(out.last() == (decode(rows.last().0), rows.last().1));
    }
}

pub proof fn decoded_marginals<L, R>(
    left: audit::Entries, right: audit::Entries, joint: audit::PairEntries,
    dl: spec_fn(usize) -> L, dr: spec_fn(usize) -> R,
)
    requires w::laws_match(audit::as_weights(left), audit::as_weights(right), audit::joint_weights(joint)),
    ensures w::laws_match(
        histogram::project(audit::as_weights(left), dl),
        histogram::project(audit::as_weights(right), dr),
        histogram::project(audit::joint_weights(joint), |p: (usize, usize)| (dl(p.0), dr(p.1))),
    ),
{
    let lk = audit::as_weights(left);
    let rk = audit::as_weights(right);
    let jk = audit::joint_weights(joint);
    let decode_joint = |p: (usize, usize)| (dl(p.0), dr(p.1));
    let l = histogram::project(lk, dl);
    let r = histogram::project(rk, dr);
    let j = histogram::project(jk, decode_joint);
    assert forall|test: spec_fn(L) -> nat| #[trigger] w::score(l, test) * w::mass(j)
        == w::score(j, |p: (L, R)| test(p.0)) * w::mass(l) by {
        let key_test = |x: usize| test(dl(x));
        let joint_test = |p: (L, R)| test(p.0);
        mapped(lk, dl, test);
        mapped(jk, decode_joint, joint_test);
        assert((|p: (usize, usize)| key_test(p.0)) =~=
            (|p: (usize, usize)| joint_test(decode_joint(p))));
        assert(w::score(lk, key_test) * w::mass(jk) ==
            w::score(jk, |p: (usize, usize)| key_test(p.0)) * w::mass(lk));
        assert(w::score(j, joint_test) == w::score(jk, |p: (usize, usize)| key_test(p.0)));
        assert(w::score(l, test) == w::score(lk, key_test));
    }
    assert forall|test: spec_fn(R) -> nat| #[trigger] w::score(r, test) * w::mass(j)
        == w::score(j, |p: (L, R)| test(p.1)) * w::mass(r) by {
        let key_test = |x: usize| test(dr(x));
        let joint_test = |p: (L, R)| test(p.1);
        mapped(rk, dr, test);
        mapped(jk, decode_joint, joint_test);
        assert((|p: (usize, usize)| key_test(p.1)) =~=
            (|p: (usize, usize)| joint_test(decode_joint(p))));
        assert(w::score(rk, key_test) * w::mass(jk) ==
            w::score(jk, |p: (usize, usize)| key_test(p.1)) * w::mass(rk));
        assert(w::score(j, joint_test) == w::score(jk, |p: (usize, usize)| key_test(p.1)));
        assert(w::score(r, test) == w::score(rk, key_test));
    }
}

pub struct Encoding<L, R, H, E> {
    pub left: audit::Entries,
    pub right: audit::Entries,
    pub joint: audit::PairEntries,
    pub decode_left: spec_fn(usize) -> env::Row<L, H, E>,
    pub decode_right: spec_fn(usize) -> env::Row<R, H, E>,
}

pub open spec fn audited<L, R, A, H, E>(
    source: w::Laws<L, R, A, H, E>, encoding: Encoding<L, R, H, E>,
    l: L, r: R, h: w::History<A, H, E>, a: A, width: nat,
) -> bool {
    let lk = audit::as_weights(encoding.left);
    let rk = audit::as_weights(encoding.right);
    let jk = audit::joint_weights(encoding.joint);
    let dl = encoding.decode_left;
    let dr = encoding.decode_right;
    &&& w::laws_match(lk, rk, jk)
    &&& (source.left)(l, h, a) == histogram::project(lk, dl)
    &&& (source.right)(r, h, a) == histogram::project(rk, dr)
    &&& (source.pair)(l, r, h, a) ==
        histogram::project(jk, |p: (usize, usize)| (dl(p.0), dr(p.1)))
    &&& (source.left_scale)(l, h, a) * w::mass(lk) == width
    &&& (source.right_scale)(r, h, a) * w::mass(rk) == width
    &&& (source.pair_scale)(l, r, h, a) * w::mass(jk) == width
}

proof fn original_columns<L, R, A, H, E>(
    source: w::Laws<L, R, A, H, E>, encoding: Encoding<L, R, H, E>,
    l: L, r: R, h: w::History<A, H, E>, a: A, width: nat,
)
    requires audited(source, encoding, l, r, h, a, width),
    ensures w::ready(source, l, r, h, a, width),
{
    let dl = encoding.decode_left;
    let dr = encoding.decode_right;
    decoded_marginals(encoding.left, encoding.right, encoding.joint, dl, dr);
    mapped(audit::as_weights(encoding.left), dl, |_: env::Row<L, H, E>| 0nat);
    mapped(audit::as_weights(encoding.right), dr, |_: env::Row<R, H, E>| 0nat);
    mapped(audit::joint_weights(encoding.joint), |p: (usize, usize)| (dl(p.0), dr(p.1)),
        |_: env::Pair<L, R, H, E>| 0nat);
}

pub type Encodings<L, R, A, H, E> =
    spec_fn(L, R, w::History<A, H, E>, A) -> Encoding<L, R, H, E>;

pub proof fn certificate<L, R, A, H, E>(
    source: w::Laws<L, R, A, H, E>, encodings: Encodings<L, R, A, H, E>,
    reserve: credits::Reserve<L, R, A, H, E>, counts: credits::Evidence<L, R, A, H, E>,
    width: nat, end: nat,
)
    requires width > 0, branch::fits(reserve, width, end),
        forall|l: L, r: R, h: w::History<A, H, E>, a: A|
            #[trigger] audited(source, encodings(l, r, h, a), l, r, h, a, width),
        forall|l: L, r: R, h: w::History<A, H, E>, a: A, d: nat|
            d > 0 && h.len() + d == end && (source.support)(l, r, h) && (source.allowed)(env::host_view(h), a)
                ==> #[trigger] credits::counted(source, reserve, counts, l, r, h, a, d),
    ensures env::normalized(w::system(source), width),
        branch::certificate(w::system(source), reserve, width, end),
{
    assert forall|l: L, r: R, h: w::History<A, H, E>, a: A|
        #[trigger] w::ready(source, l, r, h, a, width) by {
        original_columns(source, encodings(l, r, h, a), l, r, h, a, width);
    }
    credits::validated(source, reserve, counts, width, end);
}

} // verus!
