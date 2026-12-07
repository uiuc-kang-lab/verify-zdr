//! Identify the exact Related and Independent counts of the original split.
use crate::{extract, sum_tools as sums, variation as law, weighted as lift};
use roster::{experiment as e, finite as f, first, probability::Population,
    reduction as k, split_law as split};
use vstd::prelude::*;

verus! {

pub struct Encoding {
    pub public: spec_fn(nat) -> e::Point,
    pub shared_bytes: spec_fn(nat, nat) -> k::Bytes,
}

pub open spec fn original_shared(p: Population, a: nat, b: nat) -> k::Bytes {
    let secrets = e::Secrets { a: (p.exponent)(a), b: (p.exponent)(b) };
    (p.group.encode)(p.group.shared(secrets))
}

// The same interpretation is used on both original and comparison classes.
// Instantiating these selectors on the whole uniform support is an external
// byte/curve and complete-tester qualification.
pub open spec fn factors(p: Population, e: Encoding) -> bool {
    &&& p.samples == law::width()
    &&& forall|a: nat| a < p.samples ==>
        #[trigger] (p.group.public)((p.exponent)(a)) == (e.public)(law::representative(a))
    &&& forall|a: nat, b: nat| a < p.samples && b < p.samples ==>
        #[trigger] original_shared(p, a, b) == (e.shared_bytes)(law::representative(a), law::representative(b))
}

pub open spec fn branch(related: bool) -> extract::Branch {
    if related { extract::Branch::Related } else { extract::Branch::Independent }
}

pub open spec fn vote(p: Population, v: first::Vote, r: extract::Reference, e: Encoding,
    context: nat, reference: nat, related: bool,
) -> lift::Vote
{
    |a: nat, b: nat| {
        let names = ((e.public)(a), (e.public)(b));
        let bytes = if related { (e.shared_bytes)(a, b) } else { (p.group.encode)((r.point)(reference)) };
        let prk = extract::extract(p, bytes);
        v(context, names, k::expand(k::keyed(p.h, prk)))
    }
}

pub open spec fn reference_rows(p: Population, v: first::Vote, r: extract::Reference, e: Encoding,
    context: nat,
) -> spec_fn(nat) -> lift::Counts
{
    |reference: nat| lift::one(vote(p, v, r, e, context, reference, true),
        vote(p, v, r, e, context, reference, false))
}

pub open spec fn context_rows(p: Population, v: first::Vote, r: extract::Reference, e: Encoding)
    -> spec_fn(nat) -> lift::Counts
{
    |context: nat| lift::scale(lift::total(r.size, reference_rows(p, v, r, e, context)),
        (p.weight)(context) * k::space(1))
}

pub open spec fn counts(p: Population, v: first::Vote, r: extract::Reference, e: Encoding) -> lift::Counts {
    lift::total(p.contexts, context_rows(p, v, r, e))
}

proof fn context_transfer(p: Population, v: first::Vote, r: extract::Reference, e: Encoding, i: nat)
    ensures lift::preserves_gap(context_rows(p, v, r, e)(i)),
        context_rows(p, v, r, e)(i).mass == ((p.weight)(i) * k::space(1)) * r.size,
{
    let a = |j: nat| vote(p, v, r, e, i, j, true);
    let b = |j: nat| vote(p, v, r, e, i, j, false);
    let one = |_: nat| 1nat;
    assert(lift::weighted_cell(one, a, b) =~= reference_rows(p, v, r, e, i));
    lift::weighted_transfer(r.size, one, a, b);
    split::constant(r.size, 1);
    crate::weighted::scale_transfer(lift::total(r.size, reference_rows(p, v, r, e, i)),
        (p.weight)(i) * k::space(1));
}

pub proof fn weighted_contexts(p: Population, v: first::Vote, r: extract::Reference, e: Encoding)
    ensures lift::preserves_gap(counts(p, v, r, e)),
        counts(p, v, r, e).mass == (k::space(1) * r.size) * f::sum(p.contexts, p.weight),
{
    let cells = context_rows(p, v, r, e);
    let factor = k::space(1) * r.size;
    let weights = p.weight;
    let mass = |i: nat| cells(i).mass;
    let goal = |i: nat| factor * weights(i);
    assert forall|i: nat| i < p.contexts implies lift::preserves_gap(#[trigger] cells(i)) by {
        context_transfer(p, v, r, e, i);
    }
    assert forall|i: nat| i < p.contexts implies #[trigger] mass(i) == goal(i) by {
        context_transfer(p, v, r, e, i);
        let w = weights(i);
        let deck = k::space(1);
        let ref_size = r.size;
        assert((w * deck) * ref_size == (deck * ref_size) * w) by(nonlinear_arith);
    }
    lift::sum_transfer(p.contexts, cells);
    sums::equal(p.contexts, mass, goal);
    split::scale(p.contexts, factor, weights);
}

proof fn reached_leaf(p: Population, v: first::Vote, r: extract::Reference, e: Encoding,
    context: nat, reference: nat, deck: nat, related: bool, a: nat, b: nat,
)
    requires factors(p, e), a < p.samples, b < p.samples,
    ensures extract::leaf(p, v, r, branch(related), context, b * p.samples + a, deck, reference)
        == (p.weight)(context) * law::bit(vote(p, v, r, e, context, reference, related)(
            law::representative(a), law::representative(b))),
{
    p.independent(a, b);
    let q = p.setup(b * p.samples + a);
    let names = q.public().names;
    assert(names.0 == (e.public)(law::representative(a)) && names.1 == (e.public)(law::representative(b)));
    if related {
        assert((p.group.encode)(p.group.shared(q.keys)) == original_shared(p, a, b));
        assert((p.group.encode)(p.group.shared(q.keys)) ==
            (e.shared_bytes)(law::representative(a), law::representative(b)));
    }
}

proof fn clamped_sum(eval: spec_fn(nat) -> nat)
    ensures law::clamped(eval)
        == f::sum(law::width(), |i: nat| eval(law::representative(i))),
{
    let score = |i: nat| eval(law::representative(i));
    let n = law::width();
    sums::same_sum(n, 0, score);
    assert((|i: nat| score(0 + i)) =~= score);
}

proof fn reshape_clamped(eval: lift::Vote)
    ensures law::pair_clamped(eval) ==
        f::sum(law::width(), |a: nat| f::sum(law::width(),
            |b: nat| law::bit(eval(law::representative(a), law::representative(b))))),
{
    let n = law::width();
    let outer = |a: nat| law::clamped(|b: nat| law::bit(eval(a,b)));
    let left = |a: nat| outer(law::representative(a));
    let right = |a: nat| f::sum(n, |b: nat| law::bit(eval(law::representative(a), law::representative(b))));
    clamped_sum(outer);
    assert(law::pair_clamped(eval) == f::sum(n, left));
    assert forall|a: nat| a < n implies #[trigger] left(a) == right(a) by {
        let x = law::representative(a);
        let inner = |b: nat| law::bit(eval(x,b));
        clamped_sum(inner);
        assert(left(a) == law::clamped(inner));
        assert((|j: nat| inner(law::representative(j))) =~=
            (|j: nat| law::bit(eval(law::representative(a), law::representative(j)))));
    }
    sums::equal(n, left, right);
}

proof fn exact_pair(p: Population, v: first::Vote, r: extract::Reference, e: Encoding,
    i: nat, j: nat, related: bool,
)
    requires factors(p, e),
    ensures f::sum(p.samples * p.samples, |u: nat| extract::leaf(p, v, r, branch(related), i, u, 0, j))
        == (p.weight)(i) * law::pair_clamped(vote(p, v, r, e, i, j, related)),
{
    let n = p.samples;
    let w = (p.weight)(i);
    let leaf = |u: nat| extract::leaf(p, v, r, branch(related), i, u, 0, j);
    let eval = vote(p, v, r, e, i, j, related);
    let table = |a: nat, b: nat| law::bit(eval(law::representative(a), law::representative(b)));
    let unweighted = |b: nat| f::sum(n, |a: nat| table(a,b));
    let expected = |b: nat| w * unweighted(b);
    let actual = |b: nat| f::sum(n, |a: nat| leaf(b*n+a));
    sums::grid(n, n, leaf);
    assert forall|b: nat| b < n implies #[trigger] actual(b) == expected(b) by {
        let row = |a: nat| leaf(b*n+a);
        let scores = |a: nat| table(a,b);
        let cost = |a: nat| w * scores(a);
        assert forall|a: nat| a < n implies #[trigger] row(a) == cost(a) by {
            reached_leaf(p, v, r, e, i, j, 0, related, a, b);
        }
        sums::equal(n, row, cost);
        split::scale(n, w, scores);
    }
    sums::equal(n, actual, expected);
    split::scale(n, w, unweighted);
    sums::transpose(n, n, table);
    reshape_clamped(eval);
    let transposed = |a: nat| f::sum(n, |b: nat| table(a,b));
    let representation = |a: nat| f::sum(n, |b: nat|
        law::bit(eval(law::representative(a), law::representative(b))));
    assert forall|a: nat| a < n implies #[trigger] transposed(a) == representation(a) by {
        assert((|b: nat| table(a,b)) =~= (|b: nat| law::bit(eval(
            law::representative(a), law::representative(b)))));
    }
    sums::equal(n, transposed, representation);
    assert(f::sum(n, unweighted) == law::pair_clamped(eval));
}

proof fn exact_context(p: Population, v: first::Vote, r: extract::Reference, e: Encoding,
    i: nat, related: bool,
)
    requires factors(p, e),
    ensures extract::top(p, v, r, branch(related), i) == ({
        let row = context_rows(p, v, r, e)(i);
        if related { row.clamped_related } else { row.clamped_independent }
    }),
{
    let n = p.samples * p.samples;
    let deck = k::space(1);
    let w = (p.weight)(i);
    let k = r.size;
    let leaf = |u: nat, j: nat| extract::leaf(p, v, r, branch(related), i, u, 0, j);
    let columns = |u: nat| f::sum(k, |j: nat| leaf(u,j));
    let layers = |u: nat| extract::layer(p, v, r, branch(related), i, u);
    let lifted_layers = |u: nat| deck * columns(u);
    assert forall|u: nat| u < n implies #[trigger] layers(u) == lifted_layers(u) by {
        let next = |t: nat| extract::cell(p, v, r, branch(related), i, u, t);
        let constant = |_: nat| columns(u);
        assert forall|t: nat| t < deck implies #[trigger] next(t) == constant(t) by {
            let orig = |j: nat| extract::leaf(p, v, r, branch(related), i, u, t, j);
            let canon = |j: nat| leaf(u,j);
            sums::equal(k, orig, canon);
        }
        sums::equal(deck, next, constant);
        split::constant(deck, columns(u));
    }
    sums::equal(n, layers, lifted_layers);
    split::scale(n, deck, columns);
    sums::transpose(n, k, leaf);
    let inner = |j: nat| f::sum(n, |u: nat| leaf(u,j));
    let projected = |j: nat| law::pair_clamped(vote(p, v, r, e, i, j, related));
    let weighted = |j: nat| w * projected(j);
    assert forall|j: nat| j < k implies #[trigger] inner(j) == weighted(j) by {
        exact_pair(p, v, r, e, i, j, related);
        assert((|u: nat| leaf(u,j)) =~=
            (|u: nat| extract::leaf(p, v, r, branch(related), i, u, 0, j)));
    }
    sums::equal(k, inner, weighted);
    split::scale(k, w, projected);
    let row = reference_rows(p, v, r, e, i);
    if related {
        sums::equal(k, |j: nat| row(j).clamped_related, projected);
    } else {
        sums::equal(k, |j: nat| row(j).clamped_independent, projected);
    }
    let hits = f::sum(k, projected);
    assert(deck * (w * hits) == (w * deck) * hits) by(nonlinear_arith);
}

pub proof fn original_transfer(p: Population, v: first::Vote, r: extract::Reference, e: Encoding)
    requires factors(p, e),
    ensures ({
        let a = counts(p, v, r, e);
        &&& lift::preserves_gap(a)
        &&& a.clamped_related == extract::count(p, v, r, extract::Branch::Related)
        &&& a.clamped_independent == extract::count(p, v, r, extract::Branch::Independent)
        &&& a.mass == (k::space(1) * r.size) * f::sum(p.contexts, p.weight)
    }),
{
    let cell = context_rows(p, v, r, e);
    let related = |i: nat| extract::top(p, v, r, extract::Branch::Related, i);
    let independent = |i: nat| extract::top(p, v, r, extract::Branch::Independent, i);
    let a = |i: nat| cell(i).clamped_related;
    let b = |i: nat| cell(i).clamped_independent;
    assert forall|i: nat| i < p.contexts implies #[trigger] related(i) == a(i) by {
        exact_context(p, v, r, e, i, true);
    }
    assert forall|i: nat| i < p.contexts implies #[trigger] independent(i) == b(i) by {
        exact_context(p, v, r, e, i, false);
    }
    sums::equal(p.contexts, related, a);
    sums::equal(p.contexts, independent, b);
    weighted_contexts(p, v, r, e);
}

} // verus!
