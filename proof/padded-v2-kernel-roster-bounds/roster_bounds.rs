//! Lower execution-kernel class probabilities on an immutable weighted roster.
use crate::{graph, partial, transfer as law};
use vstd::prelude::*;

verus! {

pub struct Occurrence<I,S> {
    pub id: I,
    pub outcome: S,
    pub weight: nat,
}

pub type Population<I,S> = Seq<Occurrence<I,S>>;
pub type Registry<I,C> = Map<I,C>;
pub type Classifier<S,C> = spec_fn(S)->C;
pub type Select<I,S> = spec_fn(Occurrence<I,S>)->bool;
pub type Assignment<I,S,C> = spec_fn(Occurrence<I,S>)->Option<C>;

pub open spec fn unique_ids<I,S>(rows: Population<I,S>) -> bool {
    forall|i: int, j: int| 0 <= i < j < rows.len()
        ==> (#[trigger] rows[i]).id != (#[trigger] rows[j]).id
}

pub open spec fn classified<I,S,C>(rows: Population<I,S>, labels: Registry<I,C>, truth: Classifier<S,C>) -> bool {
    &&& unique_ids(rows)
    &&& (forall|i: I| #[trigger] labels.dom().contains(i)
        ==> exists|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).id == i)
    &&& (forall|j: int| 0 <= j < rows.len() && labels.dom().contains((#[trigger] rows[j]).id)
        ==> labels[rows[j].id] == truth(rows[j].outcome))
}

pub open spec fn count<I,S>(rows: Population<I,S>, f: Select<I,S>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        let x = rows.last();
        count(rows.drop_last(),f) + if f(x) { x.weight } else { 0 }
    }
}

pub open spec fn all<I,S>() -> Select<I,S> { |_: Occurrence<I,S>| true }

pub open spec fn denominator<I,S>(rows: Population<I,S>) -> nat {
    count(rows,all())
}

pub open spec fn true_assignment<I,S,C>(truth: Classifier<S,C>) -> Assignment<I,S,C> {
    |x: Occurrence<I,S>| Some(truth(x.outcome))
}

pub open spec fn label_assignment<I,S,C>(labels: Registry<I,C>) -> Assignment<I,S,C> {
    |x: Occurrence<I,S>| if labels.dom().contains(x.id) { Some(labels[x.id]) } else { None }
}

pub open spec fn assigned_class<I,S,C>(assign: Assignment<I,S,C>, key: C) -> Select<I,S> {
    |x: Occurrence<I,S>| assign(x) == Some(key)
}

pub open spec fn true_class<I,S,C>(truth: Classifier<S,C>, key: C) -> Select<I,S> {
    assigned_class(true_assignment(truth),key)
}

pub open spec fn labeled_class<I,S,C>(labels: Registry<I,C>, key: C) -> Select<I,S> {
    assigned_class(label_assignment(labels),key)
}

pub open spec fn certified_count<I,S,C>(rows: Population<I,S>, labels: Registry<I,C>, key: C) -> nat {
    count(rows,labeled_class(labels,key))
}

pub open spec fn original_count<I,S,C>(rows: Population<I,S>, truth: Classifier<S,C>, key: C) -> nat {
    count(rows,true_class(truth,key))
}

pub open spec fn certified_probability<I,S,C>(rows: Population<I,S>, labels: Registry<I,C>, key: C) -> real {
    (certified_count(rows,labels,key) as real)/(denominator(rows) as real)
}

pub open spec fn draw<I,S>(rows: Population<I,S>, unit: real) -> law::Distribution<Occurrence<I,S>>
    decreases rows.len(),
{
    if rows.len() == 0 {
        seq![]
    } else {
        let x = rows.last();
        draw(rows.drop_last(),unit).push((x,(x.weight as real)*unit))
    }
}

pub open spec fn original_law<I,S>(rows: Population<I,S>) -> law::Distribution<Occurrence<I,S>> {
    draw(rows,1real/(denominator(rows) as real))
}

pub open spec fn probability<I,S,C>(rows: Population<I,S>, truth: Classifier<S,C>, key: C) -> real {
    law::expect(original_law(rows),law::vote(true_class(truth,key)))
}

proof fn count_order<I,S>(rows: Population<I,S>, f: Select<I,S>, g: Select<I,S>)
    requires forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).weight > 0 && f(rows[j]) ==> g(rows[j]),
    ensures count(rows,f) <= count(rows,g),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert(prefix.len()+1 == rows.len());
        assert forall|j: int| 0 <= j < prefix.len() && (#[trigger] prefix[j]).weight > 0 && f(prefix[j])
            implies g(prefix[j]) by {
            assert(prefix[j] == rows[j]);
        }
        count_order(prefix,f,g);
        assert(rows[rows.len()-1] == rows.last());
    }
}

proof fn count_disjoint<I,S>(rows: Population<I,S>, f: Select<I,S>, g: Select<I,S>)
    requires forall|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]) ==> !g(rows[j]),
    ensures count(rows, |x: Occurrence<I,S>| f(x) || g(x)) == count(rows,f)+count(rows,g),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        assert(prefix.len()+1 == rows.len());
        assert forall|j: int| 0 <= j < prefix.len() && f(#[trigger] prefix[j]) implies !g(prefix[j]) by {
            assert(prefix[j] == rows[j]);
        }
        count_disjoint(prefix,f,g);
        assert(rows[rows.len()-1] == rows.last());
    }
}

proof fn draw_length<I,S>(rows: Population<I,S>, scale: real)
    ensures draw(rows,scale).len() == rows.len(),
        forall|j: int| 0 <= j < rows.len()
            ==> #[trigger] draw(rows,scale)[j] == (rows[j],(rows[j].weight as real)*scale),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        draw_length(prefix,scale);
        assert(prefix.len()+1 == rows.len());
        assert(rows[rows.len()-1] == rows.last());
        assert forall|j: int| 0 <= j < rows.len()
            implies #[trigger] draw(rows,scale)[j] == (rows[j],(rows[j].weight as real)*scale) by {
            if j < prefix.len() { assert(prefix[j] == rows[j]); }
        }
    }
}

pub proof fn exact_probability<I,S>(rows: Population<I,S>, unit: real, test: Select<I,S>)
    ensures law::expect(draw(rows,unit),law::vote(test)) == (count(rows,test) as real)*unit,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prev = rows.drop_last();
        let x = rows.last();
        let a = count(prev,test);
        let b = if test(x) { x.weight } else { 0nat };
        exact_probability(prev,unit,test);
        let atom = (x,(x.weight as real)*unit);
        let prefix = draw(prev,unit);
        assert(prefix.push(atom).len() == prefix.len()+1);
        assert(prefix.push(atom).drop_last() =~= prefix);
        assert(prefix.push(atom).last() == atom);
        assert(atom.1*law::vote(test)(x) == (b as real)*unit);
        assert(((a+b) as real)*unit == (a as real)*unit+(b as real)*unit) by (nonlinear_arith);
        assert(count(rows,test) == a+b);
        assert(law::expect(draw(rows,unit),law::vote(test))
            == law::expect(prefix,law::vote(test))+atom.1*law::vote(test)(x));
    } else {
        assert((0nat as real)*unit == 0real) by (nonlinear_arith);
    }
}

pub proof fn draw_normalized<I,S>(rows: Population<I,S>)
    requires denominator(rows) > 0,
    ensures law::probability_law(original_law(rows)),
{
    let size = denominator(rows) as real;
    let unit = 1real/size;
    let distribution = original_law(rows);
    assert(unit >= 0real && size*unit == 1real) by (nonlinear_arith)
        requires size > 0real, unit == 1real/size;
    draw_length(rows,unit);
    assert forall|j: int| 0 <= j < distribution.len()
        implies (#[trigger] distribution[j]).1 >= 0real by {
        let w = rows[j].weight as real;
        assert(w*unit >= 0real) by (nonlinear_arith) requires w >= 0real, unit >= 0real;
    }
    assert(law::vote(all::<I,S>()) =~= law::one::<Occurrence<I,S>>());
    exact_probability(rows,unit,all());
}

pub proof fn one_class<I,S,C>(rows: Population<I,S>, labels: Registry<I,C>, truth: Classifier<S,C>, key: C)
    requires classified(rows,labels,truth), denominator(rows) > 0,
    ensures
        certified_count(rows,labels,key) <= original_count(rows,truth,key) <= denominator(rows),
        probability(rows,truth,key) == (original_count(rows,truth,key) as real)/(denominator(rows) as real),
        0real <= certified_probability(rows,labels,key) <= probability(rows,truth,key) <= 1real,
{
    let f = labeled_class(labels,key);
    let g = true_class(truth,key);
    assert forall|j: int| 0 <= j < rows.len() && f(#[trigger] rows[j]) implies g(rows[j]) by {
        assert(labels[rows[j].id] == truth(rows[j].outcome));
    }
    count_order(rows,f,g);
    count_order(rows,g,all());
    let n = denominator(rows) as real;
    let l = certified_count(rows,labels,key) as real;
    let a = original_count(rows,truth,key) as real;
    let unit = 1real/n;
    exact_probability(rows,unit,g);
    assert(a*unit == a/n && 0real <= l/n <= a/n <= 1real) by (nonlinear_arith)
        requires 0real <= l <= a <= n, n > 0real, unit == 1real/n;
}

pub proof fn simultaneous_classes<I,S,C>(
    rows: Population<I,S>, labels: Registry<I,C>, truth: Classifier<S,C>,
)
    requires classified(rows,labels,truth), denominator(rows) > 0,
    ensures
        law::probability_law(original_law(rows)),
        forall|key: C| 0real <= #[trigger] certified_probability(rows,labels,key) <= probability(rows,truth,key),
{
    draw_normalized(rows);
    assert forall|key: C| 0real <= #[trigger] certified_probability(rows,labels,key)
        <= probability(rows,truth,key) by {
        one_class(rows,labels,truth,key);
    }
}

pub open spec fn sum_assigned<I,S,C>(rows: Population<I,S>, assign: Assignment<I,S,C>, keys: Seq<C>) -> nat
    decreases keys.len(),
{
    if keys.len() == 0 {
        0
    } else {
        sum_assigned(rows,assign,keys.drop_last()) + count(rows,assigned_class(assign,keys.last()))
    }
}

pub open spec fn assigned_in<I,S,C>(assign: Assignment<I,S,C>, keys: Seq<C>) -> Select<I,S> {
    |x: Occurrence<I,S>| assign(x) matches Some(key) && keys.contains(key)
}

proof fn distinct_partition<I,S,C>(rows: Population<I,S>, assign: Assignment<I,S,C>, keys: Seq<C>)
    requires keys.no_duplicates(),
    ensures sum_assigned(rows,assign,keys) == count(rows,assigned_in(assign,keys)) <= denominator(rows),
    decreases keys.len(),
{
    if keys.len() == 0 {
        assert(assigned_in(assign,keys) =~= |_: Occurrence<I,S>| false);
        count_empty(rows);
    } else {
        let prefix = keys.drop_last();
        let key = keys.last();
        assert(prefix.len()+1 == keys.len());
        assert(keys =~= prefix.push(key));
        assert(prefix.no_duplicates());
        assert(!prefix.contains(key));
        distinct_partition(rows,assign,prefix);
        let f = assigned_in(assign,prefix);
        let g = assigned_class(assign,key);
        assert(assigned_in(assign,keys) =~= (|x: Occurrence<I,S>| f(x) || g(x))) by {
            assert forall|x: Occurrence<I,S>| assigned_in(assign,keys)(x)
                == ((#[trigger] f(x)) || g(x)) by {
                if let Some(k) = assign(x) {
                    assert(keys.contains(k) == (prefix.contains(k) || k == key));
                }
            }
        }
        count_disjoint(rows,f,g);
    }
    count_order(rows,assigned_in(assign,keys),all());
}

pub open spec fn sum_claim_counts<I,S,C>(rows: Population<I,S>, labels: Registry<I,C>, keys: Seq<C>) -> nat {
    sum_assigned(rows,label_assignment(labels),keys)
}

pub open spec fn covers_classes<I,S,C>(rows: Population<I,S>, truth: Classifier<S,C>, keys: Seq<C>) -> bool {
    keys.no_duplicates()
        && (forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).weight > 0
            ==> keys.contains(truth(rows[j].outcome)))
}

pub proof fn disjoint_claims<I,S,C>(rows: Population<I,S>, labels: Registry<I,C>, keys: Seq<C>)
    requires keys.no_duplicates(),
    ensures sum_claim_counts(rows,labels,keys) == count(rows,assigned_in(label_assignment(labels),keys))
        <= denominator(rows),
{
    distinct_partition(rows,label_assignment(labels),keys);
}

pub proof fn complete_class_partition<I,S,C>(rows: Population<I,S>, truth: Classifier<S,C>, keys: Seq<C>)
    requires covers_classes(rows,truth,keys),
    ensures sum_assigned(rows,true_assignment(truth),keys) == denominator(rows),
{
    let assign = true_assignment(truth);
    let selected = assigned_in(assign,keys);
    distinct_partition(rows,assign,keys);
    assert forall|j: int| 0 <= j < rows.len() && (#[trigger] rows[j]).weight > 0
        implies selected(rows[j]) by {
        assert(keys.contains(truth(rows[j].outcome)));
    }
    count_order(rows,all(),selected);
}

proof fn count_empty<I,S>(rows: Population<I,S>)
    ensures count(rows,|_: Occurrence<I,S>| false) == 0,
    decreases rows.len(),
{
    if rows.len() > 0 {
        count_empty(rows.drop_last());
    }
}

pub proof fn attach_class_pair<I,J,S,T,C,L,R,V>(
    left: Population<I,S>, left_labels: Registry<I,C>, left_truth: Classifier<S,C>,
    right: Population<J,T>, right_labels: Registry<J,C>, right_truth: Classifier<T,C>,
    key: C, bin: partial::Bin<L,R,V>,
)
    requires
        classified(left,left_labels,left_truth), classified(right,right_labels,right_truth),
        denominator(left) > 0, denominator(right) > 0,
        bin.actual_left == probability(left,left_truth,key),
        bin.actual_right == probability(right,right_truth,key),
        0real <= bin.lower_left <= certified_probability(left,left_labels,key),
        0real <= bin.lower_right <= certified_probability(right,right_labels,key),
        partial::lower_overlap(bin) > 0real ==> law::agreed(partial::matched(bin)),
    ensures partial::bounded_bin(bin),
{
    one_class(left,left_labels,left_truth,key);
    one_class(right,right_labels,right_truth,key);
}

pub open spec fn class_weights<I,S,C,R>(
    rows: Population<I,S>, truth: Classifier<S,C>, keys: Seq<C>, weights: law::Distribution<R>,
) -> bool {
    weights.len() == keys.len()
        && (forall|j: int| 0 <= j < keys.len() ==> (#[trigger] weights[j]).1 == probability(rows,truth,keys[j]))
}

proof fn probability_sum<I,S,C,R>(
    rows: Population<I,S>, labels: Registry<I,C>, truth: Classifier<S,C>, keys: Seq<C>,
    weights: law::Distribution<R>,
)
    requires classified(rows,labels,truth), denominator(rows) > 0, class_weights(rows,truth,keys,weights),
    ensures law::positive(weights),
        law::expect(weights,law::one())
            == (sum_assigned(rows,true_assignment(truth),keys) as real)/(denominator(rows) as real),
    decreases keys.len(),
{
    let denom = denominator(rows) as real;
    if keys.len() > 0 {
        let ks = keys.drop_last();
        let ws = weights.drop_last();
        assert(ks.len()+1 == keys.len() && ws.len()+1 == weights.len());
        assert forall|j: int| 0 <= j < ks.len()
            implies (#[trigger] ws[j]).1 == probability(rows,truth,ks[j]) by {
            assert(ws[j] == weights[j] && ks[j] == keys[j]);
        }
        probability_sum(rows,labels,truth,ks,ws);
        let key = keys.last();
        let mass = weights.last().1;
        assert(weights.last() == weights[weights.len()-1] && key == keys[keys.len()-1]);
        one_class(rows,labels,truth,key);
        assert(mass == probability(rows,truth,key));
        assert forall|j: int| 0 <= j < weights.len() implies (#[trigger] weights[j]).1 >= 0real by {
            if j < ws.len() { assert(ws[j] == weights[j]); }
        }
        let a = sum_assigned(rows,true_assignment(truth),ks);
        let b = original_count(rows,truth,key);
        assert(sum_assigned(rows,true_assignment(truth),keys) == a+b);
        assert((a as real)/denom+(b as real)/denom == ((a+b) as real)/denom) by (nonlinear_arith)
            requires denom > 0real;
    } else {
        assert((0nat as real)/denom == 0real) by (nonlinear_arith) requires denom > 0real;
    }
}

pub proof fn normalized_class_law<I,S,C,R>(
    rows: Population<I,S>, labels: Registry<I,C>, truth: Classifier<S,C>, keys: Seq<C>,
    weights: law::Distribution<R>,
)
    requires classified(rows,labels,truth), denominator(rows) > 0, covers_classes(rows,truth,keys),
        class_weights(rows,truth,keys,weights),
    ensures law::probability_law(weights),
{
    complete_class_partition(rows,truth,keys);
    probability_sum(rows,labels,truth,keys,weights);
    let n = denominator(rows) as real;
    assert(n/n == 1real) by (nonlinear_arith) requires n > 0real;
}

proof fn gather_index<B,S>(rows: Seq<B>, f: spec_fn(B)->(S,real))
    ensures partial::gather(rows,f).len() == rows.len(),
        forall|j: int| 0 <= j < rows.len() ==> #[trigger] partial::gather(rows,f)[j] == f(rows[j]),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let prefix = rows.drop_last();
        gather_index(prefix,f);
        assert(prefix.len()+1 == rows.len());
        assert forall|j: int| 0 <= j < rows.len()
            implies #[trigger] partial::gather(rows,f)[j] == f(rows[j]) by {
            if j < prefix.len() { assert(prefix[j] == rows[j]); }
            else { assert(rows[j] == rows.last()); }
        }
    }
}

pub proof fn attach_population_pair<I,J,S,T,C,L,R,V>(
    left: Population<I,S>, left_labels: Registry<I,C>, left_truth: Classifier<S,C>,
    right: Population<J,T>, right_labels: Registry<J,C>, right_truth: Classifier<T,C>,
    keys: Seq<C>, bins: partial::Bins<L,R,V>,
)
    requires
        classified(left,left_labels,left_truth), classified(right,right_labels,right_truth),
        denominator(left) > 0, denominator(right) > 0, keys.len() == bins.len(),
        covers_classes(left,left_truth,keys), covers_classes(right,right_truth,keys),
        forall|j: int| 0 <= j < bins.len() ==> ({
            let bin = #[trigger] bins[j];
            &&& bin.actual_left == probability(left,left_truth,keys[j])
            &&& bin.actual_right == probability(right,right_truth,keys[j])
            &&& 0real <= bin.lower_left <= certified_probability(left,left_labels,keys[j])
            &&& 0real <= bin.lower_right <= certified_probability(right,right_labels,keys[j])
            &&& (partial::lower_overlap(bin) > 0real ==> law::agreed(partial::matched(bin)))
        }),
    ensures
        law::probability_law(partial::actual_left(bins)),
        law::probability_law(partial::actual_right(bins)),
        law::columns(partial::joint(bins),partial::actual_left(bins),partial::actual_right(bins)),
        graph::credited(partial::joint(bins),partial::common(bins)),
{
    let l = partial::actual_left(bins);
    let r = partial::actual_right(bins);
    gather_index(bins,|b: partial::Bin<L,R,V>| (b.left,b.actual_left));
    gather_index(bins,|b: partial::Bin<L,R,V>| (b.right,b.actual_right));
    assert(class_weights(left,left_truth,keys,l)) by {
        assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] l[j]).1 == probability(left,left_truth,keys[j]) by {
            assert(l[j].1 == bins[j].actual_left);
        }
    }
    assert(class_weights(right,right_truth,keys,r)) by {
        assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] r[j]).1 == probability(right,right_truth,keys[j]) by {
            assert(r[j].1 == bins[j].actual_right);
        }
    }
    normalized_class_law(left,left_labels,left_truth,keys,l);
    normalized_class_law(right,right_labels,right_truth,keys,r);
    assert forall|j: int| 0 <= j < bins.len() implies partial::bounded_bin(#[trigger] bins[j]) by {
        attach_class_pair(left,left_labels,left_truth,right,right_labels,right_truth,keys[j],bins[j]);
    }
    partial::exact_coupling(bins);
}

} // verus!
