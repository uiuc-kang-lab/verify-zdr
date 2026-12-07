//! The pool effect of one uniform residual draw and the resulting campaign law.
use crate::budget;
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_mod_bound,
};
use vstd::prelude::*;
use vstd::set::{lemma_set_insert_len, lemma_set_remove_len};
use vstd::set_lib::{lemma_int_range, lemma_set_disjoint_lens};

verus! {

pub open spec fn selected<T>(pool: Seq<T>, at: int) -> T {
    pool[at]
}

pub open spec fn remaining<T>(pool: Seq<T>, at: int) -> Seq<T> {
    pool.update(at, pool.last()).drop_last()
}

pub open spec fn original_index(length: nat, at: int, kept: int) -> int {
    if kept == at { length as int - 1 } else { kept }
}

pub open spec fn kept_index(length: nat, at: int, old: int) -> int {
    if old == length as int - 1 { at } else { old }
}

pub proof fn index_bijection<T>(pool: Seq<T>)
    requires pool.no_duplicates(),
    ensures ({
        let indices = Set::<int>::range(0, pool.len() as int);
        &&& indices.len() == pool.len() && pool.to_set().len() == pool.len()
        &&& forall|i: int| #[trigger] indices.contains(i) <==> 0 <= i < pool.len()
        &&& forall|i: int| indices.contains(i) ==> #[trigger] pool.to_set().contains(selected(pool, i))
        &&& forall|i: int, j: int| indices.contains(i) && indices.contains(j) && i != j
            ==> #[trigger] selected(pool, i) != #[trigger] selected(pool, j)
        &&& forall|x: T| #[trigger] pool.to_set().contains(x) ==> exists|i: int|
            indices.contains(i) && selected(pool, i) == x
    }),
{
    let indices = Set::<int>::range(0, pool.len() as int);
    lemma_int_range(0, pool.len() as int);
    pool.unique_seq_to_set();
    pool.to_set_ensures();
    assert forall|x: T| #[trigger] pool.to_set().contains(x) implies exists|i: int|
        indices.contains(i) && selected(pool, i) == x by {
        let i = choose|i: int| 0 <= i < pool.len() && pool[i] == x;
        assert(indices.contains(i));
        assert(selected(pool, i) == x);
    }
}

pub proof fn swap_truncate<T>(pool: Seq<T>, at: int)
    requires pool.no_duplicates(), 0 <= at < pool.len(),
    ensures ({
        let rest = remaining(pool, at);
        &&& rest.len() + 1 == pool.len()
        &&& rest.no_duplicates()
        &&& rest.to_set() =~= pool.to_set().remove(selected(pool, at))
        &&& forall|i: int| 0 <= i < rest.len() ==> ({
            let old = #[trigger] original_index(pool.len(), at, i);
            &&& 0 <= old < pool.len() && old != at
            &&& kept_index(pool.len(), at, old) == i
            &&& rest[i] == pool[old]
        })
        &&& forall|old: int| 0 <= old < pool.len() && old != at ==> ({
            let i = #[trigger] kept_index(pool.len(), at, old);
            &&& 0 <= i < rest.len()
            &&& original_index(pool.len(), at, i) == old
            &&& rest[i] == pool[old]
        })
    }),
{
    let rest = remaining(pool, at);
    let last = pool.len() as int - 1;
    assert forall|i: int| 0 <= i < rest.len() implies ({
        let old = #[trigger] original_index(pool.len(), at, i);
        &&& 0 <= old < pool.len() && old != at
        &&& kept_index(pool.len(), at, old) == i
        &&& rest[i] == pool[old]
    }) by {
        assert(pool.last() == pool[last]);
    }
    assert forall|old: int| 0 <= old < pool.len() && old != at implies ({
        let i = #[trigger] kept_index(pool.len(), at, old);
        &&& 0 <= i < rest.len()
        &&& original_index(pool.len(), at, i) == old
        &&& rest[i] == pool[old]
    }) by {
        assert(pool.last() == pool[last]);
    }
    assert forall|i: int, j: int| 0 <= i < rest.len() && 0 <= j < rest.len() && i != j
        implies #[trigger] rest[i] != #[trigger] rest[j] by {
        let oi = original_index(pool.len(), at, i);
        let oj = original_index(pool.len(), at, j);
        assert(oi != oj);
    }
    pool.to_set_ensures();
    rest.to_set_ensures();
    assert forall|x: T| #[trigger] rest.to_set().contains(x)
        == pool.to_set().remove(selected(pool, at)).contains(x) by {
        if rest.to_set().contains(x) {
            let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
            let old = original_index(pool.len(), at, i);
            assert(rest[i] == pool[old]);
            assert(old != at);
            assert(pool[old] != pool[at]);
        }
        if pool.to_set().remove(selected(pool, at)).contains(x) {
            let old = choose|i: int| 0 <= i < pool.len() && pool[i] == x;
            let i = kept_index(pool.len(), at, old);
            assert(old != at);
            assert(rest[i] == pool[old]);
        }
    }
}

pub open spec fn from_sparse(swaps: Map<int, int>, index: int) -> int {
    if swaps.dom().contains(index) { swaps[index] } else { index }
}

pub open spec fn sparse_pool(swaps: Map<int, int>, length: nat) -> Seq<int> {
    Seq::new(length, |i: int| from_sparse(swaps, i))
}

// Corresponds to popping rank, then popping last and assigning it at rank.
pub open spec fn sparse_update(swaps: Map<int, int>, length: nat, at: int) -> Map<int, int> {
    let last = length as int - 1;
    let after_pop = swaps.remove(at);
    if at == last { after_pop } else { after_pop.remove(last).insert(at, from_sparse(swaps, last)) }
}

pub proof fn sparse_step(swaps: Map<int, int>, length: nat, at: int)
    requires 0 <= at < length,
    ensures selected(sparse_pool(swaps, length), at) == from_sparse(swaps, at),
        sparse_pool(sparse_update(swaps, length, at), (length - 1) as nat)
            =~= remaining(sparse_pool(swaps, length), at),
{
    let old = sparse_pool(swaps, length);
    let updated = sparse_update(swaps, length, at);
    let new = sparse_pool(updated, (length - 1) as nat);
    let rest = remaining(old, at);
    let last = length as int - 1;
    assert forall|j: int| 0 <= j < new.len() implies #[trigger] new[j] == rest[j] by {
        assert(new[j] == from_sparse(updated, j));
        if j == at {
            assert(at != last);
            assert(from_sparse(updated, j) == from_sparse(swaps, last));
        } else {
            assert(j != last);
            assert(from_sparse(updated, j) == from_sparse(swaps, j));
        }
    }
}

pub proof fn initial_sparse_pool(length: nat)
    ensures sparse_pool(Map::<int, int>::empty(), length).no_duplicates(),
        forall|i: int| 0 <= i < length ==> #[trigger] sparse_pool(Map::<int, int>::empty(), length)[i] == i,
{}

pub open spec fn passing<T>(pool: Seq<T>, test: spec_fn(T) -> bool) -> nat {
    pool.to_set().filter(test).len()
}

pub open spec fn passing_indices<T>(pool: Seq<T>, test: spec_fn(T) -> bool) -> Set<int> {
    Set::<int>::range(0, pool.len() as int).filter(|i: int| test(selected(pool, i)))
}

pub proof fn passing_index_count<T>(pool: Seq<T>, test: spec_fn(T) -> bool)
    requires pool.no_duplicates(),
    ensures passing_indices(pool, test).len() == passing(pool, test),
        passing(pool, test) <= pool.len(),
    decreases pool.len(),
{
    pool.unique_seq_to_set();
    pool.to_set().lemma_len_filter(test);
    if pool.len() == 0 {
        assert(passing_indices(pool, test) =~= Set::<int>::empty());
        pool.to_set_ensures();
        assert(pool.to_set().filter(test) =~= Set::<T>::empty());
    } else {
        let prev = pool.drop_last();
        let i = (pool.len() - 1) as int;
        let x = pool[i];
        passing_index_count(prev, test);
        lemma_int_range(0, pool.len() as int);
        lemma_int_range(0, prev.len() as int);
        let young = passing_indices(prev, test);
        let idx = if test(x) { young.insert(i) } else { young };
        assert forall|j: int| #[trigger] passing_indices(pool, test).contains(j) == idx.contains(j) by {
            if 0 <= j < i {
                assert(selected(pool, j) == selected(prev, j));
            }
        }
        assert(passing_indices(pool, test) =~= idx);
        let good = prev.to_set().filter(test);
        let all_good = if test(x) { good.insert(x) } else { good };
        prev.to_set_ensures();
        pool.to_set_ensures();
        assert forall|a: T| #[trigger] pool.to_set().filter(test).contains(a) == all_good.contains(a) by {
            if pool.to_set().filter(test).contains(a) {
                let j = choose|j: int| 0 <= j < pool.len() && pool[j] == a;
                if j < i {
                    assert(prev[j] == a);
                } else {
                    assert(a == x);
                }
            }
            if prev.to_set().contains(a) {
                let j = choose|j: int| 0 <= j < prev.len() && prev[j] == a;
                assert(pool[j] == a);
            }
        }
        assert(pool.to_set().filter(test) =~= all_good);
        if test(x) {
            assert(!young.contains(i));
            assert(!good.contains(x)) by {
                if good.contains(x) {
                    let j = choose|j: int| 0 <= j < prev.len() && prev[j] == x;
                    assert(pool[j] == pool[i]);
                }
            }
            lemma_set_insert_len(young, i);
            lemma_set_insert_len(good, x);
        }
    }
}

pub proof fn passing_after_draw<T>(pool: Seq<T>, at: int, test: spec_fn(T) -> bool)
    requires pool.no_duplicates(), 0 <= at < pool.len(),
    ensures passing(pool, test) == passing(remaining(pool, at), test)
        + if test(selected(pool, at)) { 1nat } else { 0 },
{
    swap_truncate(pool, at);
    pool.to_set_ensures();
    let winner = selected(pool, at);
    let good = pool.to_set().filter(test);
    let rest_good = remaining(pool, at).to_set().filter(test);
    assert(rest_good =~= good.remove(winner));
    assert(good.contains(winner) == test(winner));
    lemma_set_remove_len(good, winner);
}

// None is an out-of-range index or a failing draw. Prefix elements are
// original pool indices only at the first draw; subsequent indices are
// interpreted against the actual reduced pool.
pub open spec fn pass_prefix<T>(pool: Seq<T>, draws: Seq<int>, test: spec_fn(T) -> bool)
    -> Option<Seq<T>>
    decreases draws.len(),
{
    if draws.len() == 0 {
        Some(pool)
    } else {
        let at = draws.first();
        if 0 <= at < pool.len() && test(selected(pool, at)) {
            pass_prefix(remaining(pool, at), draws.drop_first(), test)
        } else {
            None
        }
    }
}

pub proof fn remaining_after_prefix<T>(pool: Seq<T>, draws: Seq<int>, test: spec_fn(T) -> bool)
    requires pool.no_duplicates(), pass_prefix(pool, draws, test).is_some(),
    ensures ({
        let rest = pass_prefix(pool, draws, test).unwrap();
        &&& rest.no_duplicates()
        &&& rest.len() + draws.len() == pool.len()
        &&& passing(rest, test) + draws.len() == passing(pool, test)
        &&& passing_indices(rest, test).len() == passing(rest, test)
    }),
    decreases draws.len(),
{
    if draws.len() > 0 {
        let at = draws.first();
        swap_truncate(pool, at);
        passing_after_draw(pool, at, test);
        remaining_after_prefix(remaining(pool, at), draws.drop_first(), test);
    } else {
        passing_index_count(pool, test);
    }
}

pub proof fn exact_conditional_counts<T>(pool: Seq<T>, draws: Seq<int>, test: spec_fn(T) -> bool)
    requires pool.no_duplicates(), draws.len() < pool.len(), pass_prefix(pool, draws, test).is_some(),
    ensures ({
        let rest = pass_prefix(pool, draws, test).unwrap();
        &&& Set::<int>::range(0, rest.len() as int).len() == budget::remaining(pool.len(), draws.len())
        &&& Set::<int>::range(0, rest.len() as int).len() > 0
        &&& passing_indices(rest, test).len() == budget::remaining(passing(pool, test), draws.len())
    }),
{
    remaining_after_prefix(pool, draws, test);
    let rest = pass_prefix(pool, draws, test).unwrap();
    lemma_int_range(0, rest.len() as int);
}

pub struct PrefixMass {
    pub indices: Seq<int>,
    // Mass in a common finite campaign law for each allowed next index
    // at this particular prefix. It can differ between prefixes.
    pub index_mass: nat,
}

pub open spec fn finite_sum<T>(rows: Seq<T>, f: spec_fn(T) -> nat) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 { 0 } else { finite_sum(rows.drop_last(), f) + f(rows.last()) }
}

pub open spec fn prefix_mass<T>(pool: Seq<T>, rows: Seq<PrefixMass>, test: spec_fn(T) -> bool) -> nat {
    finite_sum(rows, |row: PrefixMass| {
        let rest = pass_prefix(pool, row.indices, test).unwrap();
        row.index_mass * Set::<int>::range(0, rest.len() as int).len()
    })
}

pub open spec fn continued_mass<T>(pool: Seq<T>, rows: Seq<PrefixMass>, test: spec_fn(T) -> bool) -> nat {
    finite_sum(rows, |row: PrefixMass| {
        let rest = pass_prefix(pool, row.indices, test).unwrap();
        row.index_mass * passing_indices(rest, test).len()
    })
}

pub open spec fn surviving_paths<T>(pool: Seq<T>, rows: Seq<PrefixMass>, test: spec_fn(T) -> bool, depth: nat)
    -> bool
{
    forall|j: int| 0 <= j < rows.len() ==> {
        let row = #[trigger] rows[j];
        row.indices.len() == depth && pass_prefix(pool, row.indices, test).is_some()
    }
}

pub proof fn uniform_step_mass<T>(pool: Seq<T>, rows: Seq<PrefixMass>, test: spec_fn(T) -> bool, depth: nat)
    requires pool.no_duplicates(), depth < pool.len(), surviving_paths(pool, rows, test, depth),
    ensures continued_mass(pool, rows, test) * budget::remaining(pool.len(), depth)
        == prefix_mass(pool, rows, test) * budget::remaining(passing(pool, test), depth),
    decreases rows.len(),
{
    let all = budget::remaining(pool.len(), depth);
    let good = budget::remaining(passing(pool, test), depth);
    if rows.len() > 0 {
        let prev = rows.drop_last();
        let row = rows.last();
        assert forall|j: int| 0 <= j < prev.len() implies ({
            let r = #[trigger] prev[j];
            r.indices.len() == depth && pass_prefix(pool, r.indices, test).is_some()
        }) by { assert(prev[j] == rows[j]); }
        uniform_step_mass(pool, prev, test, depth);
        assert(row == rows[rows.len() - 1]);
        exact_conditional_counts(pool, row.indices, test);
        let before = prefix_mass(pool, prev, test);
        let after = continued_mass(pool, prev, test);
        let new_before = prefix_mass(pool, rows, test);
        let new_after = continued_mass(pool, rows, test);
        assert(new_before == before + row.index_mass * all);
        assert(new_after == after + row.index_mass * good);
        assert(new_after * all == new_before * good) by(nonlinear_arith)
            requires after * all == before * good, new_before == before + row.index_mass * all,
                new_after == after + row.index_mass * good;
    } else {
        assert(prefix_mass(pool, rows, test) == 0 && continued_mass(pool, rows, test) == 0);
        assert(0nat * all == 0nat * good) by(nonlinear_arith);
    }
}

// The original campaign supplies its exact passing-prefix marginal at each
// step. The two equalities express conditioning on the same original law:
// every surviving prefix supplies equal completion mass per remaining index.
pub open spec fn uniform_campaign<T>(pool: Seq<T>, test: spec_fn(T) -> bool, draws: nat,
    pass: spec_fn(nat) -> nat, paths: spec_fn(nat) -> Seq<PrefixMass>,
) -> bool {
    forall|i: nat| i < draws ==> ({
        let rows = #[trigger] paths(i);
        &&& surviving_paths(pool, rows, test, i)
        &&& pass(i) == prefix_mass(pool, rows, test)
        &&& pass(i + 1) == continued_mass(pool, rows, test)
    })
}

pub proof fn campaign_false_approval<T>(pool: Seq<T>, test: spec_fn(T) -> bool, draws: nat,
    pass: spec_fn(nat) -> nat, paths: spec_fn(nat) -> Seq<PrefixMass>, accepted: nat,
)
    requires pool.no_duplicates(), draws <= pool.len(), pass(0) > 0, accepted <= pass(draws),
        uniform_campaign(pool, test, draws, pass, paths),
    ensures budget::falling(pool.len(), draws) > 0,
        pass(draws) * budget::falling(pool.len(), draws) == pass(0) * budget::falling(passing(pool, test), draws),
        accepted * budget::falling(pool.len(), draws) <= pass(0) * budget::falling(passing(pool, test), draws),
{
    let k = passing(pool, test);
    let m = pool.len();
    passing_index_count(pool, test);
    assert forall|i: nat| i < draws implies #[trigger] pass(i + 1) * budget::remaining(m, i)
        == pass(i) * budget::remaining(k, i) by {
        uniform_step_mass(pool, paths(i), test, i);
    }
    budget::without_replacement_prefixes(pass, k, m, draws);
    budget::finite_population_false_approval(pass, k, m, draws, accepted);
}

pub open spec fn word_space(width: nat) -> nat {
    budget::power(256, width)
}

pub open spec fn cutoff(space: nat, modulus: nat) -> nat {
    (space / modulus) * modulus
}

pub open spec fn rank_word(space: nat, modulus: nat, word: int) -> Option<int> {
    if 0 <= word < cutoff(space, modulus) { Some(word % modulus as int) } else { None }
}

pub open spec fn encoded_words(space: nat, modulus: nat, rank: int) -> Seq<int> {
    Seq::new(space / modulus, |j: int| j * modulus as int + rank)
}

pub open spec fn word_preimage(space: nat, modulus: nat, rank: int) -> Set<int> {
    Set::<int>::range(0, space as int).filter(|word: int| rank_word(space, modulus, word) == Some(rank))
}

pub proof fn word_partition(space: nat, modulus: nat)
    requires 0 < modulus <= space,
    ensures 0 < space / modulus, 0 < cutoff(space, modulus) <= space,
        cutoff(space, modulus) == space - space % modulus,
        space - cutoff(space, modulus) < modulus,
        Set::<int>::range(cutoff(space, modulus) as int, space as int).len() == space - cutoff(space, modulus),
        forall|word: int| 0 <= word < space ==> #[trigger] rank_word(space, modulus, word).is_none()
            == Set::<int>::range(cutoff(space, modulus) as int, space as int).contains(word),
{
    let m = modulus as int;
    let l = space as int;
    let d = l / m;
    let stop = cutoff(space, modulus) as int;
    lemma_fundamental_div_mod(l, m);
    lemma_mod_bound(l, m);
    lemma_div_is_ordered(m, l, m);
    assert(m / m == 1) by { lemma_fundamental_div_mod_converse(m, m, 1, 0); }
    assert(stop == d * m);
    assert(l == d * m + l % m) by(nonlinear_arith) requires l == m * d + l % m;
    assert(stop > 0) by(nonlinear_arith) requires d > 0, m > 0, stop == d * m;
    lemma_int_range(stop, l);
}

proof fn encodes_rank(space: nat, modulus: nat, rank: int, j: int)
    requires 0 < modulus <= space, 0 <= rank < modulus, 0 <= j < space / modulus,
    ensures ({
        let word = encoded_words(space, modulus, rank)[j];
        &&& 0 <= word < cutoff(space, modulus)
        &&& rank_word(space, modulus, word) == Some(rank)
        &&& word / modulus as int == j
    }),
{
    let m = modulus as int;
    let d = (space / modulus) as int;
    let word = encoded_words(space, modulus, rank)[j];
    let stop = cutoff(space, modulus) as int;
    assert(word == j * m + rank);
    assert(0 <= word < stop) by(nonlinear_arith)
        requires 0 <= j < d, 0 <= rank < m, m > 0, word == j * m + rank, stop == d * m;
    lemma_fundamental_div_mod_converse(word, m, j, rank);
}

proof fn decodes_rank(space: nat, modulus: nat, rank: int, word: int)
    requires 0 < modulus <= space, 0 <= word < space, rank_word(space, modulus, word) == Some(rank),
    ensures 0 <= word / (modulus as int) < (space / modulus) as int,
        encoded_words(space, modulus, rank)[word / modulus as int] == word,
{
    let m = modulus as int;
    let d = (space / modulus) as int;
    let j = word / m;
    let stop = cutoff(space, modulus) as int;
    lemma_fundamental_div_mod(word, m);
    lemma_mod_bound(word, m);
    lemma_div_is_ordered(0, word, m);
    lemma_fundamental_div_mod_converse(0, m, 0, 0);
    assert(word == j * m + rank) by(nonlinear_arith)
        requires word == m * j + word % m, rank == word % m;
    assert(j < d) by(nonlinear_arith)
        requires word < stop, stop == d * m, word == j * m + rank, rank >= 0, m > 0;
}

pub proof fn equal_rank_preimages(space: nat, modulus: nat, rank: int)
    requires 0 < modulus <= space, 0 <= rank < modulus,
    ensures word_preimage(space, modulus, rank).len() == space / modulus,
        encoded_words(space, modulus, rank).no_duplicates(),
        encoded_words(space, modulus, rank).to_set() =~= word_preimage(space, modulus, rank),
{
    let xs = encoded_words(space, modulus, rank);
    let words = word_preimage(space, modulus, rank);
    word_partition(space, modulus);
    lemma_int_range(0, space as int);
    assert forall|i: int, j: int| 0 <= i < xs.len() && 0 <= j < xs.len() && i != j
        implies #[trigger] xs[i] != #[trigger] xs[j] by {
        encodes_rank(space, modulus, rank, i);
        encodes_rank(space, modulus, rank, j);
    }
    xs.unique_seq_to_set();
    xs.to_set_ensures();
    assert forall|word: int| #[trigger] words.contains(word) == xs.to_set().contains(word) by {
        if words.contains(word) {
            decodes_rank(space, modulus, rank, word);
            let j = word / modulus as int;
            assert(xs[j] == word);
        }
        if xs.to_set().contains(word) {
            let j = choose|j: int| 0 <= j < xs.len() && xs[j] == word;
            encodes_rank(space, modulus, rank, j);
        }
    }
    assert(xs.to_set() =~= words);
}

pub open spec fn unit_preimage<T>(space: nat, pool: Seq<T>, unit: T) -> Set<int> {
    Set::<int>::range(0, space as int).filter(|word: int| {
        match rank_word(space, pool.len(), word) {
            Some(rank) => selected(pool, rank) == unit,
            None => false,
        }
    })
}

pub proof fn equal_unit_preimages<T>(space: nat, pool: Seq<T>, unit: T)
    requires pool.no_duplicates(), 0 < pool.len() <= space, pool.to_set().contains(unit),
    ensures unit_preimage(space, pool, unit).len() == space / pool.len(),
{
    let m = pool.len();
    index_bijection(pool);
    lemma_int_range(0, m as int);
    let rank = choose|i: int| 0 <= i < m && selected(pool, i) == unit;
    equal_rank_preimages(space, m, rank);
    assert forall|word: int| #[trigger] unit_preimage(space, pool, unit).contains(word)
        == word_preimage(space, m, rank).contains(word) by {
        if let Some(i) = rank_word(space, m, word) {
            lemma_mod_bound(word, m as int);
            if selected(pool, i) == unit {
                assert(i == rank);
            }
        }
    }
    assert(unit_preimage(space, pool, unit) =~= word_preimage(space, m, rank));
}

pub open spec fn word_subset(space: nat, modulus: nat, ranks: Set<int>) -> Set<int> {
    Set::<int>::range(0, space as int).filter(|word: int| match rank_word(space, modulus, word) {
        Some(rank) => ranks.contains(rank),
        None => false,
    })
}

pub proof fn rank_subset_mass(space: nat, modulus: nat, ranks: Set<int>)
    requires 0 < modulus <= space,
        forall|r: int| #[trigger] ranks.contains(r) ==> 0 <= r < modulus,
    ensures word_subset(space, modulus, ranks).len() == ranks.len() * (space / modulus),
    decreases ranks.len(),
{
    let words = word_subset(space, modulus, ranks);
    let d = space / modulus;
    if ranks.len() == 0 {
        ranks.lemma_len0_is_empty();
        assert(words =~= Set::<int>::empty());
        assert(0nat * d == 0) by(nonlinear_arith);
    } else {
        let rank = ranks.choose();
        let prev = ranks.remove(rank);
        assert(ranks.contains(rank));
        lemma_set_remove_len(ranks, rank);
        rank_subset_mass(space, modulus, prev);
        equal_rank_preimages(space, modulus, rank);
        let one = word_preimage(space, modulus, rank);
        let others = word_subset(space, modulus, prev);
        assert(one.disjoint(others));
        assert(words =~= one + others);
        lemma_set_disjoint_lens(one, others);
        assert(ranks.len() * d == d + prev.len() * d) by(nonlinear_arith)
            requires ranks.len() == prev.len() + 1;
    }
}

pub proof fn decoded_passing_word_count<T>(space: nat, pool: Seq<T>, test: spec_fn(T) -> bool)
    requires pool.no_duplicates(), 0 < pool.len() <= space,
    ensures word_subset(space, pool.len(), passing_indices(pool, test)).len()
            == passing(pool, test) * (space / pool.len()),
        word_subset(space, pool.len(), passing_indices(pool, test)).len() * pool.len()
            == passing(pool, test) * cutoff(space, pool.len()),
        word_subset(space, pool.len(), passing_indices(pool, test)).len() * pool.len()
            <= passing(pool, test) * space,
{
    let m = pool.len();
    lemma_int_range(0, m as int);
    passing_index_count(pool, test);
    rank_subset_mass(space, m, passing_indices(pool, test));
    abort_can_only_reduce_pass_probability(space, m, passing(pool, test));
}

pub proof fn singleton_draw()
    ensures rank_word(1, 1, 0) == Some(0), cutoff(1, 1) == 1,
{
    word_partition(1, 1);
}

pub proof fn abort_can_only_reduce_pass_probability(space: nat, modulus: nat, passing_ranks: nat)
    requires 0 < modulus <= space, passing_ranks <= modulus,
    ensures (passing_ranks * (space / modulus)) * modulus <= passing_ranks * space,
        (passing_ranks * (space / modulus)) * modulus == passing_ranks * cutoff(space, modulus),
{
    word_partition(space, modulus);
    let d = space / modulus;
    let stop = cutoff(space, modulus);
    assert((passing_ranks * d) * modulus == passing_ranks * stop && passing_ranks * stop <= passing_ranks * space)
        by(nonlinear_arith) requires stop == d * modulus, stop <= space;
}

// In the campaign's common finite law, each fresh word has the same
// conditional mass at its fixed depth. Aborted words do not continue.
pub open spec fn uniform_word_steps(pass: spec_fn(nat) -> nat, width: spec_fn(nat) -> nat,
    m: nat, k: nat, draws: nat,
) -> bool {
    forall|i: nat| i < draws ==> ({
        let total = budget::remaining(m, i);
        let good = budget::remaining(k, i);
        let space = word_space(#[trigger] width(i));
        &&& total <= space
        &&& #[trigger] pass(i + 1) * space == pass(i) * (good * (space / total))
    })
}

pub proof fn word_campaign_false_approval(pass: spec_fn(nat) -> nat, width: spec_fn(nat) -> nat,
    m: nat, k: nat, draws: nat, accepted: nat,
)
    requires k <= m, draws <= m, pass(0) > 0, accepted <= pass(draws),
        uniform_word_steps(pass, width, m, k, draws),
    ensures budget::falling(m, draws) > 0,
        accepted * budget::falling(m, draws) <= pass(0) * budget::falling(k, draws),
{
    assert forall|i: nat| i < draws implies #[trigger] pass(i + 1) * budget::remaining(m, i)
        <= pass(i) * budget::remaining(k, i) by {
        let total = budget::remaining(m, i);
        let good = budget::remaining(k, i);
        let space = word_space(width(i));
        let passed_words = good * (space / total);
        let before = pass(i);
        let after = pass(i + 1);
        abort_can_only_reduce_pass_probability(space, total, good);
        assert(after * total <= before * good) by(nonlinear_arith)
            requires after * space == before * passed_words,
                passed_words * total <= good * space, space > 0;
    }
    budget::finite_population_false_approval(pass, k, m, draws, accepted);
}

}
