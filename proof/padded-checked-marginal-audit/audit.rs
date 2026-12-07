//! Check a complete finite V2 marginal in linear passes over weights and outcomes.
use crate::{histogram, weights as w};
use vstd::prelude::*;

verus! {

pub type Entries = Seq<(usize, u64)>;

pub open spec fn as_weights(rows: Entries) -> w::Weighted<usize> {
    rows.map_values(|row: (usize, u64)| (row.0, row.1 as nat))
}

pub open spec fn dense(count: usize) -> Seq<usize> {
    Seq::new(count as nat, |i| i as usize)
}

pub open spec fn represents(rows: Entries, bins: Seq<u64>, total: u64) -> bool {
    &&& total as nat == w::mass(as_weights(rows))
    &&& histogram::covers(dense(bins.len() as usize), as_weights(rows))
    &&& forall|i: int| 0 <= i < bins.len() ==>
        #[trigger] bins[i] as nat == histogram::weight_at(as_weights(rows), i as usize)
}

proof fn dense_contains(count: usize, key: usize)
    requires key < count,
    ensures dense(count).contains(key),
{
    assert(dense(count)[key as int] == key);
}

proof fn empty(population: Entries, bins: Seq<u64>)
    requires population.len() == 0, bins.len() <= usize::MAX,
        forall|i: int| 0 <= i < bins.len() ==> #[trigger] bins[i] == 0,
    ensures represents(population, bins, 0),
{
    let keys = dense(bins.len() as usize);
    assert(keys.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < keys.len() && 0 <= j < keys.len() && i != j
            implies keys[i] != keys[j] by {
            assert(keys[i] == i as usize && keys[j] == j as usize);
        }
    }
}

proof fn added(rows: Entries, before: Seq<u64>, total: u64, key: usize, quantity: u64,
    after: Seq<u64>, next_total: u64)
    requires represents(rows, before, total), before.len() <= usize::MAX,
        after.len() == before.len(), key < before.len(), after == before.update(key as int, after[key as int]),
        after[key as int] as nat == before[key as int] as nat + quantity as nat,
        next_total as nat == total as nat + quantity as nat,
    ensures represents(rows.push((key, quantity)), after, next_total),
{
    let old = as_weights(rows);
    let new = as_weights(rows.push((key, quantity)));
    assert(new =~= old.push((key, quantity as nat)));
    assert(new.len() > 0 && new.last() == (key, quantity as nat));
    assert(new.drop_last() =~= old);
    assert(w::mass(new) == w::mass(old) + quantity as nat);
    let keys = dense(after.len() as usize);
    dense_contains(after.len() as usize, key);
    assert(histogram::covers(keys, new)) by {
        assert forall|i: int| 0 <= i < new.len() implies keys.contains((#[trigger] new[i]).0) by {
            if i < old.len() { assert(new[i] == old[i]); }
            else { assert(new[i] == (key, quantity as nat)); }
        }
    }
    assert forall|i: int| 0 <= i < after.len() implies
        #[trigger] after[i] as nat == histogram::weight_at(new, i as usize) by {
        let x = i as usize;
        let f = |y: usize| if y == x { 1nat } else { 0nat };
        assert(w::score(new, f) == w::score(old, f) + (quantity as nat) * f(key));
        if i == key as int {
            assert(f(key) == 1);
            assert((quantity as nat) * f(key) == quantity as nat) by(nonlinear_arith)
                requires f(key) == 1;
        } else {
            assert(after[i] == before[i]);
            assert(f(key) == 0);
            assert((quantity as nat) * f(key) == 0) by(nonlinear_arith)
                requires f(key) == 0;
        }
    }
}

pub fn accumulate(rows: &[(usize, u64)], bins: &mut [u64]) -> (answer: Option<u64>)
    requires forall|i: int| 0 <= i < old(bins)@.len() ==> #[trigger] old(bins)@[i] == 0,
    ensures final(bins)@.len() == old(bins)@.len(),
        answer matches Some(sum) ==> represents(rows@, final(bins)@, sum),
{
    let mut total = 0u64;
    let mut i = 0;
    let size = bins.len();
    proof {
        assert(bins@.len() == size);
        assert(rows@.take(0).len() == 0);
        empty(rows@.take(0), bins@);
    }
    while i < rows.len()
        invariant 0 <= i <= rows@.len(), bins@.len() == old(bins)@.len(), bins@.len() == size,
            represents(rows@.take(i as int), bins@, total),
        decreases rows@.len() - i,
    {
        let (key, qty) = rows[i];
        if key >= size { return None; }
        if qty > u64::MAX - total || qty > u64::MAX - bins[key] { return None; }
        let ghost previous = bins@;
        let ghost last_total = total;
        let count = bins[key] + qty;
        bins[key] = count;
        total += qty;
        proof {
            added(rows@.take(i as int), previous, last_total, key, qty, bins@, total);
            assert(rows@.take(i as int + 1) =~= rows@.take(i as int).push((key, qty)));
        }
        i += 1;
    }
    assert(rows@.take(i as int) =~= rows@);
    Some(total)
}

fn product(a: u64, b: u64) -> (out: u128)
    ensures out as nat == (a as nat) * (b as nat),
{
    assert((a as nat) * (b as nat) <= u128::MAX) by(nonlinear_arith)
        requires 0 <= a <= u64::MAX, 0 <= b <= u64::MAX,
            u64::MAX as nat * u64::MAX as nat <= u128::MAX;
    (a as u128) * (b as u128)
}

// The two workspaces have one zeroed counter per complete outcome encoding.
pub fn matched(l: &[(usize, u64)], r: &[(usize, u64)], left: &mut [u64], right: &mut [u64])
    -> (certified: bool)
    requires old(left)@.len() == old(right)@.len(),
        forall|i: int| 0 <= i < old(left)@.len() ==> #[trigger] old(left)@[i] == 0,
        forall|i: int| 0 <= i < old(right)@.len() ==> #[trigger] old(right)@[i] == 0,
    ensures certified ==> w::mass(as_weights(l@)) > 0 && w::mass(as_weights(r@)) > 0
        && histogram::checked(dense(old(left)@.len() as usize), as_weights(l@), as_weights(r@)),
{
    let Some(a) = accumulate(l, left) else { return false; };
    let Some(b) = accumulate(r, right) else { return false; };
    if a == 0 || b == 0 { return false; }
    let mut i = 0;
    while i < left.len()
        invariant 0 <= i <= left@.len(), left@.len() == right@.len(),
            left@.len() == old(left)@.len(), represents(l@, left@, a), represents(r@, right@, b),
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j]) as nat * (b as nat) ==
                right@[j] as nat * (a as nat),
        decreases left@.len() - i,
    {
        if product(left[i], b) != product(right[i], a) { return false; }
        i += 1;
    }
    proof {
        let keys = dense(left@.len() as usize);
        assert forall|j: int| 0 <= j < keys.len() implies
            histogram::weight_at(as_weights(l@), #[trigger] keys[j]) * w::mass(as_weights(r@)) ==
            histogram::weight_at(as_weights(r@), keys[j]) * w::mass(as_weights(l@)) by {
            assert(keys[j] == j as usize);
            assert(left@[j] as nat * (b as nat) == right@[j] as nat * (a as nat));
        }
    }
    true
}

pub type PairEntries = Seq<((usize, usize), u64)>;

pub open spec fn joint_weights(rows: PairEntries) -> w::Weighted<(usize, usize)> {
    rows.map_values(|row: ((usize, usize), u64)| (row.0, row.1 as nat))
}

pub open spec fn left_rows(rows: PairEntries) -> Entries {
    rows.map_values(|row: ((usize, usize), u64)| (row.0.0, row.1))
}

pub open spec fn right_rows(rows: PairEntries) -> Entries {
    rows.map_values(|row: ((usize, usize), u64)| (row.0.1, row.1))
}

fn project_both(pair: &[((usize, usize), u64)]) -> (out: (Vec<(usize, u64)>, Vec<(usize, u64)>))
    ensures out.0@ == left_rows(pair@), out.1@ == right_rows(pair@),
{
    let mut l = Vec::new();
    let mut r = Vec::new();
    let mut i = 0;
    while i < pair.len()
        invariant 0 <= i <= pair@.len(), l@ == left_rows(pair@.take(i as int)),
            r@ == right_rows(pair@.take(i as int)),
        decreases pair@.len() - i,
    {
        let (keys, n) = pair[i];
        l.push((keys.0, n));
        r.push((keys.1, n));
        proof {
            let before = pair@.take(i as int);
            let after = pair@.take(i as int + 1);
            assert(after.drop_last() =~= before);
            assert(after.last() == pair@[i as int]);
            assert(left_rows(after).drop_last() =~= left_rows(before));
            assert(left_rows(after).last() == (keys.0, n));
            assert(right_rows(after).drop_last() =~= right_rows(before));
            assert(right_rows(after).last() == (keys.1, n));
        }
        i += 1;
    }
    assert(pair@.take(i as int) =~= pair@);
    (l, r)
}

pub fn matched_pair(
    l: &[(usize, u64)], r: &[(usize, u64)], pair: &[((usize, usize), u64)],
    left_original: &mut [u64], left_joint: &mut [u64],
    right_original: &mut [u64], right_joint: &mut [u64],
) -> (certified: bool)
    requires old(left_original)@.len() == old(left_joint)@.len(),
        old(right_original)@.len() == old(right_joint)@.len(),
        forall|i: int| 0 <= i < old(left_original)@.len() ==> #[trigger] old(left_original)@[i] == 0,
        forall|i: int| 0 <= i < old(left_joint)@.len() ==> #[trigger] old(left_joint)@[i] == 0,
        forall|i: int| 0 <= i < old(right_original)@.len() ==> #[trigger] old(right_original)@[i] == 0,
        forall|i: int| 0 <= i < old(right_joint)@.len() ==> #[trigger] old(right_joint)@[i] == 0,
    ensures certified ==> w::mass(as_weights(l@)) > 0 && w::mass(as_weights(r@)) > 0
        && w::laws_match(as_weights(l@), as_weights(r@), joint_weights(pair@)),
{
    let (left, right) = project_both(pair);
    let ghost kl = dense(left_original@.len() as usize);
    let ghost kr = dense(right_original@.len() as usize);
    if !matched(l, left.as_slice(), left_original, left_joint) { return false; }
    if !matched(r, right.as_slice(), right_original, right_joint) { return false; }
    proof {
        let joint = joint_weights(pair@);
        let lp = |p: (usize, usize)| p.0;
        let rp = |p: (usize, usize)| p.1;
        assert(as_weights(left@) =~= histogram::project(joint, lp)) by {
            assert forall|i: int| 0 <= i < joint.len() implies
                as_weights(left@)[i] == histogram::project(joint, lp)[i] by {
                assert(pair@[i].0.0 == left@[i].0 && pair@[i].1 == left@[i].1);
            }
        }
        assert(as_weights(right@) =~= histogram::project(joint, rp)) by {
            assert forall|i: int| 0 <= i < joint.len() implies
                as_weights(right@)[i] == histogram::project(joint, rp)[i] by {
                assert(pair@[i].0.1 == right@[i].0 && pair@[i].1 == right@[i].1);
            }
        }
        histogram::checked_pair(kl, kr, as_weights(l@), as_weights(r@), joint);
    }
    true
}

}
