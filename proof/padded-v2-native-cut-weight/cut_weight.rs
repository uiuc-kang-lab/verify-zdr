//! Attribute exact original conditional occurrence mass to checked cut identities.
use crate::adaptive_law as law;
use vstd::arithmetic::mul::{
    lemma_mul_inequality, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
};
use vstd::prelude::*;

verus! {

#[verifier::reject_recursive_types(C)]
pub struct Atom<C> {
    pub weight: nat,
    pub certificate: Option<C>,
}

#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(C)]
pub struct Occurrence<R, C> {
    pub row_index: nat,
    pub atom_index: nat,
    pub row: R,
    pub weight: nat,
    pub certificate: Option<C>,
}

pub type Rows<R> = Seq<(R, nat)>;
pub type Kernel<R, C> = spec_fn(R) -> Seq<Atom<C>>;

pub open spec fn row_occurrences<R, C>(row: (R, nat), i: nat, atoms: Seq<Atom<C>>)
    -> Seq<Occurrence<R, C>>
{
    Seq::new(atoms.len(), |j: int| Occurrence {
        row_index: i,
        atom_index: j as nat,
        row: row.0,
        weight: row.1 * atoms[j].weight,
        certificate: atoms[j].certificate,
    })
}

pub open spec fn occurrences<R, C>(rows: Rows<R>, kernel: Kernel<R, C>) -> Seq<Occurrence<R, C>>
    decreases rows.len(),
{
    if rows.len() == 0 {
        seq![]
    } else {
        let row = rows.last();
        occurrences(rows.drop_last(), kernel)
            + row_occurrences(row, (rows.len() - 1) as nat, kernel(row.0))
    }
}

pub proof fn original_occurrence_at<R, C>(rows: Rows<R>, kernel: Kernel<R, C>, i: int, j: int)
    requires 0 <= i < rows.len(), 0 <= j < kernel(rows[i].0).len(),
    ensures ({
        let prefix = occurrences(rows.take(i), kernel);
        let all = occurrences(rows, kernel);
        let at = prefix.len() + j;
        &&& 0 <= at < all.len()
        &&& all[at] == (Occurrence {
            row_index: i as nat,
            atom_index: j as nat,
            row: rows[i].0,
            weight: rows[i].1 * kernel(rows[i].0)[j].weight,
            certificate: kernel(rows[i].0)[j].certificate,
        })
    }),
    decreases rows.len(),
{
    let before = rows.drop_last();
    let prefix = occurrences(rows.take(i), kernel);
    let at = prefix.len() + j;
    let all = occurrences(rows, kernel);
    if i < before.len() {
        assert(before[i] == rows[i]);
        assert(before.take(i) =~= rows.take(i));
        original_occurrence_at(before, kernel, i, j);
        assert(all[at] == occurrences(before, kernel)[at]);
    } else {
        assert(i == rows.len() - 1);
        assert(before =~= rows.take(i));
        assert(rows.last() == rows[i]);
        assert(all[at] == row_occurrences(rows[i], i as nat, kernel(rows[i].0))[j]);
    }
}

pub open spec fn mass<R, C>(xs: Seq<Occurrence<R, C>>) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| x.weight)
}

pub open spec fn roster_mass<R>(rows: Rows<R>) -> nat {
    law::sum(rows, |r: (R, nat)| r.1)
}

pub open spec fn balanced<R, C>(rows: Rows<R>, kernel: Kernel<R, C>, copies: nat) -> bool {
    forall|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).1 > 0 ==>
        law::sum(kernel(rows[i].0), |a: Atom<C>| a.weight) == copies
}

pub enum Status { Absent, TypedOnly, NativeReplayed }

pub open spec fn status<C>(id: Option<C>, replayed: Set<C>) -> Status {
    match id {
        None => Status::Absent,
        Some(id) => if replayed.contains(id) { Status::NativeReplayed } else { Status::TypedOnly },
    }
}

pub open spec fn bucket<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>, kind: Status) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| if status(x.certificate, replayed) == kind { x.weight } else { 0 })
}

pub open spec fn cut_mass<R, C>(xs: Seq<Occurrence<R, C>>, id: C) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| if x.certificate == Some(id) { x.weight } else { 0 })
}

pub open spec fn residual<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>) -> nat {
    bucket(xs, replayed, Status::Absent) + bucket(xs, replayed, Status::TypedOnly)
}

pub open spec fn actual_cost<R, C>(xs: Seq<Occurrence<R, C>>, loss: spec_fn(Occurrence<R, C>) -> nat) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| x.weight * loss(x))
}

pub open spec fn native_term<R, C>(x: Occurrence<R, C>, replayed: Set<C>, cap: spec_fn(C) -> nat) -> nat {
    match x.certificate {
        Some(id) => if replayed.contains(id) { x.weight * cap(id) } else { 0 },
        None => 0,
    }
}

pub open spec fn native_cost<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>, cap: spec_fn(C) -> nat) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| native_term(x, replayed, cap))
}

proof fn add_replayed_identity<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>,
    cap: spec_fn(C) -> nat, id: C,
)
    requires !replayed.contains(id),
    ensures native_cost(xs, replayed.insert(id), cap)
        == native_cost(xs, replayed, cap) + cap(id) * cut_mass(xs, id),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prev = xs.drop_last();
        let x = xs.last();
        add_replayed_identity(prev, replayed, cap, id);
        let added = replayed.insert(id);
        assert(native_cost(xs, added, cap) == native_cost(prev, added, cap) + native_term(x, added, cap));
        assert(native_cost(xs, replayed, cap) == native_cost(prev, replayed, cap) + native_term(x, replayed, cap));
        if x.certificate == Some(id) {
            assert(cut_mass(xs, id) == cut_mass(prev, id) + x.weight);
            assert(native_term(x, added, cap) == x.weight * cap(id));
            assert(native_term(x, replayed, cap) == 0);
            lemma_mul_is_commutative(x.weight as int, cap(id) as int);
            lemma_mul_is_distributive_add(cap(id) as int, cut_mass(prev, id) as int, x.weight as int);
            assert(cap(id) * cut_mass(xs, id) == cap(id) * cut_mass(prev, id) + x.weight * cap(id));
        } else {
            assert(cut_mass(xs, id) == cut_mass(prev, id));
            if let Some(old) = x.certificate {
                assert(old != id);
                assert(added.contains(old) == replayed.contains(old));
            }
            assert(native_term(x, added, cap) == native_term(x, replayed, cap));
        }
        assert(native_cost(prev, added, cap)
            == native_cost(prev, replayed, cap) + cap(id) * cut_mass(prev, id));
        assert(native_cost(xs, added, cap) == native_cost(xs, replayed, cap) + cap(id) * cut_mass(xs, id));
    } else {
        assert(cut_mass(xs, id) == 0);
        assert(native_cost(xs, replayed.insert(id), cap) == 0);
        assert(native_cost(xs, replayed, cap) == 0);
    }
}

proof fn no_replayed_identity<R, C>(xs: Seq<Occurrence<R, C>>, cap: spec_fn(C) -> nat)
    ensures native_cost(xs, Set::<C>::empty(), cap) == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        no_replayed_identity(xs.drop_last(), cap);
    }
}

pub proof fn grouped_native_cost<R, C>(xs: Seq<Occurrence<R, C>>, ids: Seq<C>, cap: spec_fn(C) -> nat)
    requires ids.no_duplicates(),
    ensures native_cost(xs, ids.to_set(), cap) == law::sum(ids, |id: C| cap(id) * cut_mass(xs, id)),
    decreases ids.len(),
{
    if ids.len() > 0 {
        let prev = ids.drop_last();
        let id = ids.last();
        assert(prev.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < prev.len() && 0 <= j < prev.len() && i != j
                implies #[trigger] prev[i] != #[trigger] prev[j] by {
                assert(0 <= i < ids.len() && 0 <= j < ids.len());
                assert(prev[i] == ids[i] && prev[j] == ids[j]);
            }
        }
        assert(!prev.contains(id)) by {
            if prev.contains(id) {
                let i = choose|i: int| 0 <= i < prev.len() && prev[i] == id;
                assert(prev[i] == ids[i] && id == ids[ids.len() - 1]);
            }
        }
        assert forall|x: C| #[trigger] ids.to_set().contains(x) == prev.to_set().insert(id).contains(x) by {
            if ids.contains(x) {
                let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
                if i < prev.len() {
                    assert(prev[i] == x);
                } else {
                    assert(i == ids.len() - 1 && id == x);
                }
            }
            if prev.contains(x) {
                let i = choose|i: int| 0 <= i < prev.len() && prev[i] == x;
                assert(ids[i] == x);
            }
            if x == id {
                assert(ids[ids.len() - 1] == x);
            }
        }
        assert(ids.to_set() =~= prev.to_set().insert(id));
        grouped_native_cost(xs, prev, cap);
        add_replayed_identity(xs, prev.to_set(), cap, id);
    } else {
        assert(ids.to_set() =~= Set::<C>::empty());
        no_replayed_identity(xs, cap);
    }
}

pub open spec fn valid_costs<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>, precision: nat,
    loss: spec_fn(Occurrence<R, C>) -> nat, cap: spec_fn(C) -> nat,
) -> bool {
    forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).weight > 0 ==> ({
        let x = xs[i];
        // Native match is a premise on this occurrence and its original local cut.
        if let Some(id) = x.certificate {
            if replayed.contains(id) { loss(x) <= cap(id) && cap(id) <= precision }
            else { loss(x) <= precision }
        } else {
            loss(x) <= precision
        }
    })
}

proof fn sum_concat<T>(l: Seq<T>, r: Seq<T>, n: spec_fn(T) -> nat)
    ensures law::sum(l + r, n) == law::sum(l, n) + law::sum(r, n),
    decreases r.len(),
{
    if r.len() == 0 {
        assert(l + r =~= l);
    } else {
        assert((l + r).drop_last() =~= l + r.drop_last());
        assert((l + r).last() == r.last());
        sum_concat(l, r.drop_last(), n);
    }
}

proof fn row_product<R, C>(row: (R, nat), pos: nat, atoms: Seq<Atom<C>>)
    ensures mass(row_occurrences(row, pos, atoms)) == row.1 * law::sum(atoms, |a: Atom<C>| a.weight),
    decreases atoms.len(),
{
    let xs = row_occurrences(row, pos, atoms);
    let weight = |a: Atom<C>| a.weight;
    if atoms.len() > 0 {
        let prev = atoms.drop_last();
        row_product(row, pos, prev);
        assert(xs.drop_last() =~= row_occurrences(row, pos, prev));
        assert(xs.last().weight == row.1 * atoms.last().weight);
        assert(mass(xs) == mass(xs.drop_last()) + xs.last().weight);
        assert(mass(xs.drop_last()) == row.1 * law::sum(prev, weight));
        assert(law::sum(atoms, weight) == law::sum(prev, weight) + atoms.last().weight);
        lemma_mul_is_distributive_add(row.1 as int, law::sum(prev, weight) as int, atoms.last().weight as int);
    } else {
        assert(xs.len() == 0);
        assert(mass(xs) == 0);
        assert(law::sum(atoms, weight) == 0);
    }
}

pub proof fn original_denominator<R, C>(rows: Rows<R>, kernel: Kernel<R, C>, copies: nat, precision: nat)
    requires balanced(rows, kernel, copies),
    ensures mass(occurrences(rows, kernel)) == roster_mass(rows) * copies,
        copies > 0 && roster_mass(rows) > 0 && precision > 0 ==>
            precision * mass(occurrences(rows, kernel)) > 0,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prev = rows.drop_last();
        let row = rows.last();
        let atoms = kernel(row.0);
        let pos = (rows.len() - 1) as nat;
        assert forall|i: int| 0 <= i < prev.len() && (#[trigger] prev[i]).1 > 0 implies
            law::sum(kernel(prev[i].0), |a: Atom<C>| a.weight) == copies by {
            assert(prev[i] == rows[i]);
        }
        original_denominator(prev, kernel, copies, precision);
        row_product(row, pos, atoms);
        sum_concat(occurrences(prev, kernel), row_occurrences(row, pos, atoms), |x: Occurrence<R, C>| x.weight);
        assert(row == rows[pos as int]);
        if row.1 == 0 {
            assert(row.1 * law::sum(atoms, |a: Atom<C>| a.weight) == row.1 * copies);
        } else {
            assert(law::sum(atoms, |a: Atom<C>| a.weight) == copies);
        }
        lemma_mul_is_commutative(roster_mass(prev) as int, copies as int);
        lemma_mul_is_commutative(row.1 as int, copies as int);
        lemma_mul_is_distributive_add(copies as int, roster_mass(prev) as int, row.1 as int);
        lemma_mul_is_commutative(copies as int, roster_mass(rows) as int);
    }
    if copies > 0 && roster_mass(rows) > 0 && precision > 0 {
        assert(roster_mass(rows) * copies > 0) by(nonlinear_arith)
            requires roster_mass(rows) > 0, copies > 0;
        assert(precision * mass(occurrences(rows, kernel)) > 0) by(nonlinear_arith)
            requires mass(occurrences(rows, kernel)) > 0, precision > 0;
    }
}

pub proof fn partition<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>)
    ensures mass(xs) == residual(xs, replayed) + bucket(xs, replayed, Status::NativeReplayed),
    decreases xs.len(),
{
    if xs.len() > 0 {
        partition(xs.drop_last(), replayed);
        match status(xs.last().certificate, replayed) {
            Status::Absent => (),
            Status::TypedOnly => (),
            Status::NativeReplayed => (),
        }
    }
}

proof fn weighted_term(weight: nat, actual: nat, bound: nat)
    requires weight > 0 ==> actual <= bound,
    ensures weight * actual <= weight * bound,
{
    if weight > 0 {
        lemma_mul_inequality(actual as int, bound as int, weight as int);
        lemma_mul_is_commutative(actual as int, weight as int);
        lemma_mul_is_commutative(bound as int, weight as int);
    }
}

pub proof fn price<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>, precision: nat,
    loss: spec_fn(Occurrence<R, C>) -> nat, cap: spec_fn(C) -> nat,
)
    requires valid_costs(xs, replayed, precision, loss, cap),
    ensures actual_cost(xs, loss) <= native_cost(xs, replayed, cap) + precision * residual(xs, replayed),
        native_cost(xs, replayed, cap) + precision * residual(xs, replayed) <= precision * mass(xs),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prev = xs.drop_last();
        let x = xs.last();
        assert forall|i: int| 0 <= i < prev.len() && (#[trigger] prev[i]).weight > 0 implies ({
            let r = prev[i];
            match r.certificate {
                Some(id) => if replayed.contains(id) { loss(r) <= cap(id) && cap(id) <= precision }
                    else { loss(r) <= precision },
                None => loss(r) <= precision,
            }
        }) by { assert(prev[i] == xs[i]); }
        price(prev, replayed, precision, loss, cap);
        assert(x == xs[xs.len() - 1]);
        let charged = match x.certificate {
            Some(id) => if replayed.contains(id) { cap(id) } else { precision },
            None => precision,
        };
        weighted_term(x.weight, loss(x), charged);
        weighted_term(x.weight, charged, precision);
        lemma_mul_is_commutative(x.weight as int, precision as int);
        lemma_mul_is_distributive_add(precision as int, mass(prev) as int, x.weight as int);
        if status(x.certificate,replayed) != Status::NativeReplayed {
            assert(charged == precision);
            assert(residual(xs, replayed) == residual(prev, replayed) + x.weight);
            lemma_mul_is_distributive_add(precision as int, residual(prev, replayed) as int, x.weight as int);
        }
    }
}

pub open spec fn actual_at<R, C>(xs: Seq<Occurrence<R, C>>, id: C, loss: spec_fn(Occurrence<R, C>) -> nat) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| if x.certificate == Some(id) { x.weight * loss(x) } else { 0 })
}

pub proof fn matched_cut_upper<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>, precision: nat,
    loss: spec_fn(Occurrence<R, C>) -> nat, cap: spec_fn(C) -> nat, id: C,
)
    requires replayed.contains(id), valid_costs(xs, replayed, precision, loss, cap),
    ensures actual_at(xs, id, loss) <= cap(id) * cut_mass(xs, id),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prev = xs.drop_last();
        let x = xs.last();
        assert forall|i: int| 0 <= i < prev.len() && (#[trigger] prev[i]).weight > 0 implies ({
            let r = prev[i];
            match r.certificate {
                Some(id) => if replayed.contains(id) { loss(r) <= cap(id) && cap(id) <= precision }
                    else { loss(r) <= precision },
                None => loss(r) <= precision,
            }
        }) by { assert(prev[i] == xs[i]); }
        matched_cut_upper(prev, replayed, precision, loss, cap, id);
        assert(x == xs[xs.len() - 1]);
        if x.certificate == Some(id) {
            weighted_term(x.weight, loss(x), cap(id));
            lemma_mul_is_commutative(x.weight as int, cap(id) as int);
            lemma_mul_is_distributive_add(cap(id) as int, cut_mass(prev, id) as int, x.weight as int);
        }
    }
}

pub proof fn normalized_upper<R, C>(rows: Rows<R>, kernel: Kernel<R, C>, copies: nat, precision: nat,
    replayed: Set<C>, loss: spec_fn(Occurrence<R, C>) -> nat, cap: spec_fn(C) -> nat,
)
    requires balanced(rows, kernel, copies), copies > 0, precision > 0, roster_mass(rows) > 0,
        valid_costs(occurrences(rows, kernel), replayed, precision, loss, cap),
    ensures ({
        let xs = occurrences(rows, kernel);
        let upper = native_cost(xs,replayed,cap) + precision * residual(xs,replayed);
        let denominator = precision * (roster_mass(rows) * copies);
        &&& denominator > 0 && denominator == precision * mass(xs)
        &&& mass(xs) == residual(xs,replayed) + bucket(xs,replayed,Status::NativeReplayed)
        &&& actual_cost(xs,loss) <= upper && upper <= denominator
    }),
{
    let xs = occurrences(rows, kernel);
    original_denominator(rows, kernel, copies, precision);
    partition(xs, replayed);
    price(xs, replayed, precision, loss, cap);
}

pub open spec fn label_known<R, C>(x: Occurrence<R, C>, replayed: Set<C>, labels: spec_fn(C) -> bool) -> bool {
    match x.certificate {
        Some(id) => replayed.contains(id) && labels(id),
        None => false,
    }
}

pub open spec fn known_event_mass<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>,
    labels: spec_fn(C) -> bool,
) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| if label_known(x, replayed, labels) { x.weight } else { 0 })
}

pub open spec fn event_mass<R, C>(xs: Seq<Occurrence<R, C>>, event: spec_fn(Occurrence<R, C>) -> bool) -> nat {
    law::sum(xs, |x: Occurrence<R, C>| if event(x) { x.weight } else { 0 })
}

pub open spec fn labels_match<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>,
    labels: spec_fn(C) -> bool, event: spec_fn(Occurrence<R, C>) -> bool,
) -> bool {
    forall|i: int, id: C| 0 <= i < xs.len() && (#[trigger] xs[i]).weight > 0
        && #[trigger] replayed.contains(id) && xs[i].certificate == Some(id) ==> event(xs[i]) == labels(id)
}

pub proof fn event_bounds<R, C>(xs: Seq<Occurrence<R, C>>, replayed: Set<C>,
    labels: spec_fn(C) -> bool, event: spec_fn(Occurrence<R, C>) -> bool,
)
    requires labels_match(xs, replayed, labels, event),
    ensures known_event_mass(xs, replayed, labels) <= event_mass(xs, event),
        event_mass(xs, event) <= known_event_mass(xs, replayed, labels) + residual(xs, replayed),
        known_event_mass(xs, replayed, labels) + residual(xs, replayed) <= mass(xs),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let prev = xs.drop_last();
        let x = xs.last();
        assert forall|i: int, id: C| 0 <= i < prev.len() && (#[trigger] prev[i]).weight > 0
            && #[trigger] replayed.contains(id) && prev[i].certificate == Some(id) implies
            event(prev[i]) == labels(id) by { assert(prev[i] == xs[i]); }
        event_bounds(prev, replayed, labels, event);
        assert(x == xs[xs.len() - 1]);
        if status(x.certificate, replayed) == Status::NativeReplayed {
            let id = x.certificate.unwrap();
            assert(replayed.contains(id));
            assert(x.weight > 0 ==> event(x) == labels(id));
            assert(event_mass(xs, event) - event_mass(prev, event)
                == known_event_mass(xs, replayed, labels) - known_event_mass(prev, replayed, labels));
        } else {
            assert(!label_known(x, replayed, labels));
            assert(residual(xs, replayed) == residual(prev, replayed) + x.weight);
        }
    }
}

pub proof fn original_event_bounds<R, C>(rows: Rows<R>, kernel: Kernel<R, C>, copies: nat,
    replayed: Set<C>, labels: spec_fn(C) -> bool, event: spec_fn(Occurrence<R, C>) -> bool,
)
    requires balanced(rows, kernel, copies), copies > 0, roster_mass(rows) > 0,
        labels_match(occurrences(rows, kernel), replayed, labels, event),
    ensures ({
        let xs = occurrences(rows, kernel);
        let denominator = roster_mass(rows) * copies;
        &&& denominator > 0 && denominator == mass(xs)
        &&& known_event_mass(xs, replayed, labels) <= event_mass(xs, event)
        &&& event_mass(xs, event) <= known_event_mass(xs, replayed, labels) + residual(xs, replayed)
        &&& known_event_mass(xs, replayed, labels) + residual(xs, replayed) <= denominator
    }),
{
    original_denominator(rows, kernel, copies, 1);
    event_bounds(occurrences(rows, kernel), replayed, labels, event);
}

pub struct TapeRate {
    pub weight: nat,
    pub denominator: nat,
    pub multiplier: nat,
    pub lower: nat,
    pub actual: nat,
    pub upper: nat,
}

pub open spec fn scaled(r: TapeRate, amount: nat) -> nat {
    (r.weight * r.multiplier) * amount
}

pub open spec fn valid_rate(r: TapeRate, common: nat) -> bool {
    r.weight > 0 ==> (r.denominator > 0 && r.multiplier * r.denominator == common
        && r.lower <= r.actual <= r.upper <= r.denominator)
}

pub proof fn exact_rescaling(r: TapeRate, common: nat, amount: nat)
    requires valid_rate(r, common),
    ensures r.denominator * scaled(r, amount) == common * (r.weight * amount),
{
    assert(r.denominator * ((r.weight * r.multiplier) * amount)
        == common * (r.weight * amount)) by(nonlinear_arith)
        requires r.weight == 0 || r.multiplier * r.denominator == common;
}

pub proof fn mix_tape_rates(tapes: Seq<TapeRate>, common: nat)
    requires common > 0, forall|i: int| 0 <= i < tapes.len() ==> valid_rate(#[trigger] tapes[i], common),
    ensures ({
        let lower = law::sum(tapes, |r: TapeRate| scaled(r, r.lower));
        let actual = law::sum(tapes, |r: TapeRate| scaled(r, r.actual));
        let upper = law::sum(tapes, |r: TapeRate| scaled(r, r.upper));
        let weight = law::sum(tapes, |r: TapeRate| r.weight);
        &&& lower <= actual <= upper <= common * weight
        &&& weight > 0 ==> common * weight > 0
    }),
    decreases tapes.len(),
{
    let weight = |r: TapeRate| r.weight;
    if tapes.len() > 0 {
        let prev = tapes.drop_last();
        let r = tapes.last();
        assert forall|i: int| 0 <= i < prev.len() implies valid_rate(#[trigger] prev[i], common) by {
            assert(prev[i] == tapes[i]);
        }
        mix_tape_rates(prev, common);
        assert(r == tapes[tapes.len() - 1]);
        let scale = r.weight * r.multiplier;
        assert(scale > 0 ==> r.lower <= r.actual <= r.upper <= r.denominator) by {
            if r.weight == 0 {
                assert(scale == 0) by(nonlinear_arith)
                    requires r.weight == 0, scale == r.weight * r.multiplier;
            }
        }
        weighted_term(scale, r.lower, r.actual);
        weighted_term(scale, r.actual, r.upper);
        weighted_term(scale, r.upper, r.denominator);
        assert((r.weight * r.multiplier) * r.denominator == common * r.weight) by(nonlinear_arith)
            requires r.weight == 0 || r.multiplier * r.denominator == common;
        lemma_mul_is_distributive_add(common as int, law::sum(prev, weight) as int, r.weight as int);
    }
    if law::sum(tapes, weight) > 0 {
        assert(common * law::sum(tapes, weight) > 0) by(nonlinear_arith)
            requires common > 0, law::sum(tapes, weight) > 0;
    }
}

}
