// Relate the actual signing-call ordinals to a CryptoVerif replication budget.
use vstd::prelude::*;
use vstd::set_lib::{lemma_len_subset, lemma_len_union};
use crate::{advantage, binding_game as game, nitro_client::{Authority, Initiator}, probe};

verus! {

pub struct LeafSlot {
    pub key: Seq<u8>,
    pub sign_at: Seq<int>,
}

pub open spec fn indexed(calls: Seq<game::Call>, slots: Seq<LeafSlot>, per_leaf: nat) -> bool {
    &&& forall|i: int| 0 <= i < slots.len() ==> (#[trigger] slots[i]).sign_at.len() <= per_leaf
    &&& forall|k: int| 0 <= k < calls.len() ==> match #[trigger] calls[k] {
        game::Call::Sign(key, message) if advantage::tagged(message) =>
            exists|i: int, j: int| 0 <= i < slots.len() && 0 <= j < slots[i].sign_at.len()
                && slots[i].key == key && (#[trigger] slots[i].sign_at[j]) == k,
        _ => true,
    }
}

spec fn cell(calls: Seq<game::Call>, k: int) -> Set<Seq<u8>> {
    if 0 <= k < calls.len() {
        match calls[k] {
            game::Call::Sign(_, m) => set![m],
            _ => Set::empty(),
        }
    } else { Set::empty() }
}

spec fn row(calls: Seq<game::Call>, ids: Seq<int>) -> Set<Seq<u8>>
    decreases ids.len(),
{
    if ids.len() == 0 { Set::empty() }
    else { row(calls, ids.drop_last()).union(cell(calls, ids.last())) }
}

spec fn book(calls: Seq<game::Call>, slots: Seq<LeafSlot>) -> Set<Seq<u8>>
    decreases slots.len(),
{
    if slots.len() == 0 { Set::empty() }
    else { book(calls, slots.drop_last()).union(row(calls, slots.last().sign_at)) }
}

proof fn row_bound(calls: Seq<game::Call>, ids: Seq<int>)
    ensures row(calls, ids).len() <= ids.len(),
    decreases ids.len(),
{
    if ids.len() > 0 {
        row_bound(calls, ids.drop_last());
        lemma_len_union(row(calls, ids.drop_last()), cell(calls, ids.last()));
    }
}

proof fn book_bound(calls: Seq<game::Call>, slots: Seq<LeafSlot>, per_leaf: nat)
    requires forall|i: int| 0 <= i < slots.len() ==> (#[trigger] slots[i]).sign_at.len() <= per_leaf,
    ensures book(calls, slots).len() <= slots.len() * per_leaf,
    decreases slots.len(),
{
    if slots.len() > 0 {
        let tail = slots.drop_last();
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).sign_at.len() <= per_leaf by {
            assert(tail[i] == slots[i]);
        }
        book_bound(calls, tail, per_leaf);
        row_bound(calls, slots.last().sign_at);
        lemma_len_union(book(calls, tail), row(calls, slots.last().sign_at));
        assert(tail.len()*per_leaf + per_leaf == slots.len()*per_leaf) by(nonlinear_arith)
            requires tail.len()+1 == slots.len();
    }
}

proof fn row_contains(calls: Seq<game::Call>, ids: Seq<int>, j: int, m: Seq<u8>)
    requires 0 <= j < ids.len(), cell(calls, ids[j]).contains(m),
    ensures row(calls, ids).contains(m),
    decreases ids.len(),
{
    if j+1 < ids.len() {
        assert(ids.drop_last()[j] == ids[j]);
        row_contains(calls, ids.drop_last(), j, m);
    }
}

proof fn book_contains(calls: Seq<game::Call>, slots: Seq<LeafSlot>, i: int, m: Seq<u8>)
    requires 0 <= i < slots.len(), row(calls, slots[i].sign_at).contains(m),
    ensures book(calls, slots).contains(m),
    decreases slots.len(),
{
    if i+1 < slots.len() {
        assert(slots.drop_last()[i] == slots[i]);
        book_contains(calls, slots.drop_last(), i, m);
    }
}

proof fn original_sign(calls: Seq<game::Call>, m: Seq<u8>) -> (k: int)
    requires advantage::inventory(calls).contains(m),
    ensures 0 <= k < calls.len(), advantage::tagged(m),
        match calls[k] {game::Call::Sign(_, input) => input == m, _ => false},
    decreases calls.len(),
{
    if advantage::inventory(calls.drop_last()).contains(m) {
        let k = original_sign(calls.drop_last(), m);
        assert(calls[k] == calls.drop_last()[k]);
        k
    } else { calls.len()-1 }
}

pub proof fn replication_capacity(calls: Seq<game::Call>, slots: Seq<LeafSlot>, leaves: nat, per_leaf: nat)
    requires slots.len() <= leaves, indexed(calls, slots, per_leaf),
    ensures advantage::inventory(calls).len() <= leaves * per_leaf,
{
    assert forall|m: Seq<u8>| advantage::inventory(calls).contains(m) implies book(calls, slots).contains(m) by {
        let k = original_sign(calls, m);
        let (i,j) = choose|i: int, j: int| 0 <= i < slots.len() && 0 <= j < slots[i].sign_at.len()
            && slots[i].key == calls[k]->Sign_0 && (#[trigger] slots[i].sign_at[j]) == k;
        row_contains(calls, slots[i].sign_at, j, m);
        book_contains(calls, slots, i, m);
    }
    lemma_len_subset(advantage::inventory(calls),book(calls, slots));
    book_bound(calls, slots, per_leaf);
    vstd::arithmetic::mul::lemma_mul_inequality(slots.len() as int, leaves as int, per_leaf as int);
}

// Substitute this identity directly into single_game_floor for a realized
// bounded game. Only reached verification/enrollment and hash disagreement
// allowances remain when every positive-weight trajectory has a slot witness.
pub proof fn slot_residual<N: Initiator>(p: advantage::Execution, slots: Seq<LeafSlot>,
    leaves: nat, per_leaf: nat, uncovered: nat)
    requires slots.len() <= leaves, indexed(p.calls, slots, per_leaf),
    ensures advantage::residual::<N>(p, leaves * per_leaf, uncovered)
        == (advantage::spare(p).len() > uncovered || advantage::hash_miss::<N>(p)),
{
    replication_capacity(p.calls, slots, leaves, per_leaf);
}

pub proof fn approval_capacity<A: Authority,N: Initiator>(p: advantage::Execution, slots: Seq<LeafSlot>,
    leaves: nat, per_leaf: nat, uncovered: nat)
    requires slots.len() <= leaves, indexed(p.calls, slots, per_leaf),
        probe::associated::<A,N>(p.rows, p.pair, p.calls),
        !game::lost(p.calls, p.verify, p.hash), !advantage::hash_miss::<N>(p),
        advantage::spare(p).len() <= uncovered,
    ensures probe::nonces(p.rows).len() <= leaves * per_leaf + uncovered,
{
    advantage::quota_or_alarm::<A,N>(p);
    replication_capacity(p.calls, slots, leaves, per_leaf);
}
}
