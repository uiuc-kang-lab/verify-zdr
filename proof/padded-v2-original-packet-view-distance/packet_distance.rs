//! Exact terminal-journal distance of the original singleton packet middle.
use crate::{adaptive_law as law, direct_receive as direct, distance, host_composition as combined,
    hybrid as h, machine as m, native_scored as native, packet_views as views,
    prepending_terminal as terminal, serial_timing as serial, substitution as sub, tester};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use roster::{continuation, finite, noise, probability::Population, product::rows, split_law, support, workers as w};
use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_inequality_converse};
use vstd::prelude::*;

verus! {

pub type View<V> = spec_fn(nat)->V;

pub open spec fn covered<V>(pop: Population, values: View<V>, keys: Seq<V>) -> bool {
    keys.no_duplicates()
        && forall|i: nat| i < rows::size(pop) && rows::weight(pop,i) > 0
            ==> keys.contains(#[trigger] values(i))
}

pub open spec fn group<V>(pop: Population, values: View<V>, key: V) -> nat {
    rows::sum(pop,|j: nat| w::value(values(j) == key))
}

pub open spec fn histogram<V>(pop: Population, left: View<V>, right: View<V>, keys: Seq<V>)
    -> Seq<distance::Bin<V>> {
    keys.map_values(|key: V| distance::Bin { view: key, left: group(pop,left,key), right: group(pop,right,key) })
}

proof fn indexed<X>(xs: Seq<X>, value: spec_fn(X)->nat)
    ensures law::sum(xs,value) == finite::sum(xs.len(),|i: nat| value(xs[i as int])),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        let a = |i: nat| value(xs[i as int]);
        let b = |i: nat| value(p[i as int]);
        assert(p.len()+1 == xs.len());
        assert forall|i: nat| i < p.len() implies #[trigger] a(i) == b(i) by {
            assert(xs[i as int] == p[i as int]);
        }
        split_law::ext(p.len(),a,b);
        indexed(p,value);
        assert(xs.last() == xs[p.len() as int]);
    }
}

proof fn unique_hit<V>(keys: Seq<V>, query: V, test: distance::Test<V>, weight: nat)
    requires keys.no_duplicates(),
    ensures law::sum(keys,|v: V| if v == query && test(v) { weight } else { 0nat })
        == if keys.contains(query) && test(query) { weight } else { 0nat },
    decreases keys.len(),
{
    if keys.len() > 0 {
        let p = keys.drop_last();
        let last = keys.last();
        assert(keys =~= p.push(last));
        assert(p.no_duplicates() && !p.contains(last));
        unique_hit(p,query,test,weight);
        assert(keys.contains(query) == (p.contains(query) || query == last));
    }
}

pub proof fn grouped_test<V>(pop: Population, projection: View<V>, keys: Seq<V>, test: distance::Test<V>)
    requires covered(pop,projection,keys),
    ensures law::sum(keys,|v: V| if test(v) { group(pop,projection,v) } else { 0nat })
        == rows::sum(pop,|j: nat| w::value(test(projection(j)))),
{
    let count = |v: V| if test(v) { group(pop,projection,v) } else { 0nat };
    let matrix = |i: nat, j: nat| if keys[i as int] == projection(j) && test(keys[i as int]) {
        rows::weight(pop,j)
    } else { 0nat };
    let m = keys.len();
    let n = rows::size(pop);
    let rows_first = |i: nat| finite::sum(n,|j: nat| matrix(i,j));
    let classes_first = |j: nat| finite::sum(m,|i: nat| matrix(i,j));
    indexed(keys,count);
    assert forall|i: nat| i < m implies #[trigger] rows_first(i) == count(keys[i as int]) by {
        let key = keys[i as int];
        if test(key) {
            let atom = |j: nat| w::value(projection(j) == key);
            let before = rows::terms(pop,atom);
            let after = |j: nat| matrix(i,j);
            assert forall|j: nat| j < n implies #[trigger] before(j) == after(j) by {
                let weight = rows::weight(pop,j);
                assert(before(j) == weight*atom(j));
                if projection(j) == key {
                    assert(after(j) == weight && atom(j) == 1);
                    assert(weight*1nat == weight) by (nonlinear_arith);
                } else {
                    assert(after(j) == 0 && atom(j) == 0);
                    assert(weight*0nat == 0) by (nonlinear_arith);
                }
            }
            split_law::ext(n,before,after);
        } else {
            let g = |j: nat| matrix(i,j);
            assert(g =~= (|_: nat| 0nat));
            split_law::constant(n,0);
        }
    }
    split_law::ext(m,rows_first,|i: nat| count(keys[i as int]));
    let votes = |j: nat| w::value(test(projection(j)));
    let terms = rows::terms(pop,votes);
    assert forall|j: nat| j < n implies #[trigger] classes_first(j) == terms(j) by {
        let s = projection(j);
        let k = rows::weight(pop,j);
        let mask = |key: V| if key == s && test(key) { k } else { 0nat };
        indexed(keys,mask);
        unique_hit(keys,s,test,k);
        assert((|i: nat| matrix(i,j)) =~= (|i: nat| mask(keys[i as int])));
        assert(law::sum(keys,mask) == if keys.contains(s) && test(s) { k } else { 0nat });
        assert(classes_first(j) == law::sum(keys,mask));
        assert(terms(j) == k*votes(j));
        if k > 0 {
            assert(keys.contains(s));
            if test(s) {
                assert(votes(j) == 1);
                assert(k*1nat == k) by (nonlinear_arith);
            } else {
                assert(votes(j) == 0);
                assert(k*0nat == 0) by (nonlinear_arith);
            }
        } else {
            assert(k*votes(j) == 0) by (nonlinear_arith) requires k == 0;
        }
    }
    split_law::ext(n,classes_first,terms);
    continuation::transpose_rows(m,n,matrix);
}

proof fn histogram_sums<V>(pop: Population, left: View<V>, right: View<V>, keys: Seq<V>,
    test: distance::Test<V>)
    ensures ({
        let bins = histogram(pop,left,right,keys);
        &&& distance::left_total(bins) == law::sum(keys,|key: V| group(pop,left,key))
        &&& distance::right_total(bins) == law::sum(keys,|key: V| group(pop,right,key))
        &&& distance::left_yes(bins,test) == law::sum(keys,|key: V| if test(key) { group(pop,left,key) } else { 0nat })
        &&& distance::right_yes(bins,test) == law::sum(keys,|key: V| if test(key) { group(pop,right,key) } else { 0nat })
    }),
    decreases keys.len(),
{
    let bins = histogram(pop,left,right,keys);
    if keys.len() > 0 {
        let p = keys.drop_last();
        let k = keys.last();
        histogram_sums(pop,left,right,p,test);
        assert(bins.drop_last() =~= histogram(pop,left,right,p));
        assert(bins.last() == (distance::Bin { view: k, left: group(pop,left,k), right: group(pop,right,k) }));
    }
}

pub proof fn histogram_test<V>(pop: Population, left: View<V>, right: View<V>, keys: Seq<V>, test: distance::Test<V>)
    requires covered(pop,left,keys), covered(pop,right,keys),
    ensures ({
        let bins = histogram(pop,left,right,keys);
        &&& distance::distinct(bins)
        &&& distance::left_total(bins) == support::worker_mass(pop)
        &&& distance::right_total(bins) == support::worker_mass(pop)
        &&& distance::left_yes(bins,test) == rows::sum(pop,|j: nat| w::value(test(left(j))))
        &&& distance::right_yes(bins,test) == rows::sum(pop,|j: nat| w::value(test(right(j))))
    }),
{
    let bins = histogram(pop,left,right,keys);
    assert forall|i: int, j: int| 0 <= i < j < bins.len()
        implies (#[trigger] bins[i]).view != (#[trigger] bins[j]).view by {
        assert(bins[i].view == keys[i] && bins[j].view == keys[j]);
    }
    histogram_sums(pop,left,right,keys,test);
    grouped_test(pop,left,keys,test);
    grouped_test(pop,right,keys,test);
    let all = |_: V| true;
    grouped_test(pop,left,keys,all);
    grouped_test(pop,right,keys,all);
    assert((|key: V| if all(key) { group(pop,left,key) } else { 0nat }) =~=
        (|key: V| group(pop,left,key)));
    assert((|key: V| if all(key) { group(pop,right,key) } else { 0nat }) =~=
        (|key: V| group(pop,right,key)));
    assert((|j: nat| w::value(all(left(j)))) =~= (|_: nat| 1nat));
    assert((|j: nat| w::value(all(right(j)))) =~= (|_: nat| 1nat));
    support::constant_row(pop,1);
    assert(rows::sum(pop,|_: nat| 1nat) == support::worker_mass(pop));
    assert(distance::distinct(bins));
    assert(distance::left_total(bins) == support::worker_mass(pop));
    assert(distance::right_total(bins) == support::worker_mass(pop));
    assert(distance::left_yes(bins,test) == rows::sum(pop,|j: nat| w::value(test(left(j)))));
    assert(distance::right_yes(bins,test) == rows::sum(pop,|j: nat| w::value(test(right(j)))));
}

pub open spec fn units<V>(bins: Seq<distance::Bin<V>>) -> nat {
    law::sum(bins,|b: distance::Bin<V>| distance::positive((b.left as int)-(b.right as int)))
}

proof fn common_mass_scale<V>(bins: Seq<distance::Bin<V>>, n: nat)
    ensures distance::positive_mass(bins,n,n) == n*units(bins),
    decreases bins.len(),
{
    if bins.len() > 0 {
        let p = bins.drop_last();
        common_mass_scale(p,n);
        let b = bins.last();
        let x = b.left as int;
        let y = b.right as int;
        let z = n as int;
        let d = distance::positive(x-y);
        let k = units(p);
        let delta = distance::signed_at(b,n,n);
        assert(delta == x*z-y*z);
        assert(delta == z*(x-y)) by (nonlinear_arith) requires delta == x*z-y*z;
        assert(distance::positive(z*(x-y)) == n*d) by (nonlinear_arith)
            requires 0 <= z, z == n as int, d == (if x-y > 0 { (x-y) as nat } else { 0nat });
        assert(n*(k+d) == n*k+n*d) by (nonlinear_arith);
    } else {
        assert(n*0nat == 0) by (nonlinear_arith);
    }
}

pub proof fn same_denominator<V>(bins: Seq<distance::Bin<V>>, n: nat, test: distance::Test<V>)
    requires distance::distinct(bins), n > 0, distance::left_total(bins) == n, distance::right_total(bins) == n,
    ensures
        distance::numerator(bins) == n*units(bins),
        distance::left_yes(bins,test) <= distance::right_yes(bins,test)+units(bins),
        distance::right_yes(bins,test) <= distance::left_yes(bins,test)+units(bins),
        ({
            let f = distance::best(bins);
            let g = distance::invert(f);
            &&& distance::left_yes(bins,f) == distance::right_yes(bins,f)+units(bins)
            &&& distance::right_yes(bins,g) == distance::left_yes(bins,g)+units(bins)
        }),
{
    distance::exact_total_variation(bins);
    distance::bound_test(bins,test);
    common_mass_scale(bins,n);
    let a = distance::left_yes(bins,test) as int;
    let b = distance::right_yes(bins,test) as int;
    let c = units(bins) as int;
    let m = n as int;
    assert(distance::score(bins,test) == (a-b)*m && -distance::score(bins,test) == (b-a)*m)
        by (nonlinear_arith) requires distance::score(bins,test) == a*m-b*m;
    assert(distance::numerator(bins) as int == m*c);
    assert(m*c == c*m) by (nonlinear_arith);
    assert(m > 0 && (a-b)*m <= c*m && (b-a)*m <= c*m);
    lemma_mul_inequality_converse(a-b,c,m);
    lemma_mul_inequality_converse(b-a,c,m);
    let f = distance::best(bins);
    let g = distance::invert(f);
    let x = distance::left_yes(bins,f) as int;
    let y = distance::right_yes(bins,f) as int;
    let u = distance::left_yes(bins,g) as int;
    let v = distance::right_yes(bins,g) as int;
    assert((x-y)*m == m*c && (v-u)*m == m*c) by (nonlinear_arith)
        requires distance::score(bins,f) == x*m-y*m, -distance::score(bins,g) == v*m-u*m,
            distance::score(bins,f) == m*c, -distance::score(bins,g) == m*c;
    assert(x-y == c && v-u == c) by (nonlinear_arith)
        requires m > 0, (x-y)*m == m*c && (v-u)*m == m*c;
}

#[verifier::reject_recursive_types(P)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(C)]
#[verifier::reject_recursive_types(G)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(V)]
#[verifier::reject_recursive_types(Z)]
pub struct Fixed<P:Primitives,B,C,G,K,Q,V,Z> {
    pub setup: sub::Setup<P,B,C,G,K,Q,V,Z>,
    pub boundary: serial::Source<Q,V>,
    pub returns: direct::Source<Q,V>,
    pub stops: terminal::Source<Q,V>,
    pub worker: tester::Worker,
    pub body: native::Body<B,C,G,K,Q,V>,
    pub epoch: nat,
    pub address: nat,
    pub fuel: nat,
}

pub open spec fn baseline<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, bit: bool,
) -> View<views::Journal<Q,V>> {
    |row: nat| views::focused_view::<N,D,_,_,_,_,_,_,_,_>(
        fixed.setup,fixed.boundary,fixed.returns,fixed.stops,fixed.worker,fixed.body,
        fixed.epoch,fixed.address,fixed.fuel,row,bit)
}

pub open spec fn covered_packet<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, keys: Seq<views::Journal<Q,V>>,
) -> bool {
    let pop = fixed.worker.start.law;
    &&& covered(pop,baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,true),keys)
    &&& covered(pop,baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,false),keys)
}

pub open spec fn packet_histogram<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, keys: Seq<views::Journal<Q,V>>,
) -> Seq<distance::Bin<views::Journal<Q,V>>> {
    histogram(fixed.worker.start.law,baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,true),
        baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,false),keys)
}

pub open spec fn on_tape<Z,Q,V>(test: sub::Test<Z,Q,V>, tape: Z) -> distance::Test<views::Journal<Q,V>> {
    |journal: views::Journal<Q,V>| test(tape,journal)
}

pub open spec fn as_retest<Z,Q,V>(test: distance::Test<views::Journal<Q,V>>) -> sub::Test<Z,Q,V> {
    |_: Z, journal: views::Journal<Q,V>| test(journal)
}

pub open spec fn packet<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, test: sub::Test<Z,Q,V>, precision: nat, fee_units: nat,
) -> combined::Packet {
    let roster = seq![fixed.worker];
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(fixed.setup,test),
        fixed.boundary,fixed.returns,fixed.stops,roster,fixed.body,
        fixed.epoch,fixed.address,fixed.fuel);
    combined::Packet {
        real: h::score::<N,_>(roster,seq![],game.driver,game.initial,game.fuel,true),
        ideal: h::score::<N,_>(roster,seq![],game.driver,game.initial,game.fuel,false),
        roster: support::mass(h::laws(roster)),
        precision,
        fee: precision*fee_units,
    }
}

proof fn exact_weighted_sum(pop: Population, a: spec_fn(nat)->nat, b: spec_fn(nat)->nat)
    requires forall|j:nat| j < rows::size(pop) ==> #[trigger] a(j) == b(j),
    ensures rows::sum(pop,a) == rows::sum(pop,b),
{
    let p = rows::terms(pop,a);
    let q = rows::terms(pop,b);
    assert forall|j:nat| j<rows::size(pop) implies #[trigger] p(j) == q(j) by {
        assert(a(j) == b(j));
    }
    split_law::ext(rows::size(pop),p,q);
}

pub proof fn singleton_score<N:noise::Primitives,S>(worker:tester::Worker, driver:m::Driver<S>,
    init:S, fuel:nat, bit:bool)
    ensures h::score::<N,_>(seq![worker],seq![],driver,init,fuel,bit)
        == rows::sum(worker.start.law,|j:nat|
            h::point::<N,_>(seq![],worker,seq![],driver,init,fuel,seq![],j,true,bit)),
{
    hide(m::run);
    hide(h::vote);
    hide(tester::channel);
    let singleton = seq![worker];
    let laws = h::laws(singleton);
    let original = |u:w::Rows| h::vote(h::channels::<N>(singleton,u,bit)+seq![],driver,init,fuel);
    let point = |j:nat| h::point::<N,_>(seq![],worker,seq![],driver,init,fuel,seq![],j,true,bit);
    reveal_with_fuel(h::laws,2);
    assert(laws =~= seq![h::carrier(worker)]);
    assert(laws.drop_last() =~= seq![]);
    w::unfold(laws,original);
    assert(w::integrate(laws,original)==w::fold(h::carrier(worker),original)(seq![]));
    assert((|j:nat| original(seq![j])) =~= point) by {
        assert forall|j:nat| #[trigger] point(j) == original(seq![j]) by {
            assert(seq![j].drop_last() =~= seq![]);
            assert(singleton.drop_last() =~= seq![]);
            assert(h::channels::<N>(singleton,seq![j],bit)
                == h::channels::<N>(singleton.drop_last(),seq![j].drop_last(),bit)
                    .push(tester::channel::<N>(worker,j,bit))) by { reveal(h::channels); }
            assert(h::channels::<N>(seq![],seq![],bit) =~= seq![]) by { reveal(h::channels); }
            assert(h::channels::<N>(singleton,seq![j],bit) =~= seq![tester::channel::<N>(worker,j,bit)]);
            assert(h::channels::<N>(singleton,seq![j],bit)+seq![] =~= seq![tester::channel::<N>(worker,j,bit)]);
        }
    }
}

proof fn original_arm_atom<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, test: sub::Test<Z,Q,V>, bit: bool, j: nat,
)
    ensures ({
        let worker = fixed.worker;
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(fixed.setup,test),
            fixed.boundary,fixed.returns,fixed.stops,seq![worker],fixed.body,
            fixed.epoch,fixed.address,fixed.fuel);
        let value = on_tape(test,fixed.setup.native.tape);
        h::point::<N,_>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j,true,bit)
        == w::value(value(baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,bit)(j)))
    }),
{
    hide(m::run);
    hide(terminal::experiment);
    hide(h::point);
    hide(views::focused_view);
    let worker = fixed.worker;
    let journal = views::focused_view::<N,D,_,_,_,_,_,_,_,_>(fixed.setup,fixed.boundary,fixed.returns,
        fixed.stops,worker,fixed.body,fixed.epoch,fixed.address,fixed.fuel,j,bit);
    assert(baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,bit)(j) == journal);
    assert(on_tape(test,fixed.setup.native.tape)(journal) == test(fixed.setup.native.tape,journal));
    views::original_ballot::<N,D,_,_,_,_,_,_,_,_>(fixed.setup,test,fixed.boundary,fixed.returns,
        fixed.stops,worker,fixed.body,fixed.epoch,fixed.address,fixed.fuel,j,bit);
}

proof fn original_arm_count<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, test: sub::Test<Z,Q,V>, bit: bool,
)
    ensures ({
        let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(fixed.setup,test),
            fixed.boundary,fixed.returns,fixed.stops,seq![fixed.worker],fixed.body,
            fixed.epoch,fixed.address,fixed.fuel);
        let value = on_tape(test,fixed.setup.native.tape);
        h::score::<N,_>(seq![fixed.worker],seq![],game.driver,game.initial,game.fuel,bit)
            == rows::sum(fixed.worker.start.law,
                |j:nat| w::value(value(baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,bit)(j))))
    }),
{
    hide(m::run);
    hide(terminal::experiment);
    hide(h::point);
    hide(h::score);
    hide(views::focused_view);
    hide(baseline);
    hide(on_tape);
    let worker = fixed.worker;
    let pop = worker.start.law;
    let v = on_tape(test,fixed.setup.native.tape);
    let game = terminal::experiment::<D,_,_,_,_,_,_,_,_>(sub::retest(fixed.setup,test),
        fixed.boundary,fixed.returns,fixed.stops,seq![worker],fixed.body,fixed.epoch,fixed.address,fixed.fuel);
    let point = |j:nat| h::point::<N,_>(seq![],worker,seq![],game.driver,game.initial,game.fuel,seq![],j,true,bit);
    let read = |j:nat| w::value(v(baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,bit)(j)));
    singleton_score::<N,_>(worker,game.driver,game.initial,game.fuel,bit);
    assert(h::score::<N,_>(seq![worker],seq![],game.driver,game.initial,game.fuel,bit) == rows::sum(pop,point));
    assert forall|j:nat| j<rows::size(pop) implies #[trigger] point(j) == read(j) by {
        original_arm_atom::<N,D,_,_,_,_,_,_,_,_>(fixed,test,bit,j);
        assert(point(j) == read(j));
    }
    exact_weighted_sum(pop,point,read);
    assert(rows::sum(pop,point) == rows::sum(pop,read));
}

proof fn original_packet_counts<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, test: sub::Test<Z,Q,V>, precision: nat, fee_units: nat,
    keys: Seq<views::Journal<Q,V>>,
)
    requires covered_packet::<N,D,_,_,_,_,_,_,_,_>(fixed,keys),
    ensures ({
        let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
        let vote = on_tape(test,fixed.setup.native.tape);
        let pkt = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,fee_units);
        let n = support::worker_mass(fixed.worker.start.law);
        &&& distance::distinct(bins)
        &&& distance::left_total(bins) == n && distance::right_total(bins) == n
        &&& pkt.real == distance::left_yes(bins,vote)
        &&& pkt.ideal == distance::right_yes(bins,vote)
        &&& pkt.roster == n
        &&& pkt.precision == precision && pkt.fee == precision*fee_units
    }),
{
    hide(m::run);
    hide(h::point);
    hide(h::score);
    hide(views::focused_view);
    hide(terminal::experiment);
    let pop = fixed.worker.start.law;
    let left = baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,true);
    let right = baseline::<N,D,_,_,_,_,_,_,_,_>(fixed,false);
    let v = on_tape(test,fixed.setup.native.tape);
    let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
    let pkt = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,fee_units);
    let left_value = |j:nat| w::value(v(left(j)));
    let right_value = |j:nat| w::value(v(right(j)));
    histogram_test(pop,left,right,keys,v);
    assert(distance::left_yes(bins,v) == rows::sum(pop,left_value));
    assert(distance::right_yes(bins,v) == rows::sum(pop,right_value));
    let worker = fixed.worker;
    let roster = seq![worker];
    original_arm_count::<N,D,_,_,_,_,_,_,_,_>(fixed,test,true);
    original_arm_count::<N,D,_,_,_,_,_,_,_,_>(fixed,test,false);
    assert(pkt.real == rows::sum(pop,left_value));
    assert(pkt.ideal == rows::sum(pop,right_value));
    reveal_with_fuel(h::laws,2);
    let laws = h::laws(roster);
    assert(laws =~= seq![h::carrier(worker)]);
    assert(laws.last() == h::carrier(worker) && laws.last().law == pop);
    let before = laws.drop_last();
    assert(before =~= seq![]);
    assert(support::mass(before) == 1) by { reveal(support::mass); }
    assert(support::mass(laws) == support::mass(before) * support::worker_mass(pop)) by {
        reveal(support::mass);
    }
    assert(1nat * support::worker_mass(pop) == support::worker_mass(pop)) by (nonlinear_arith);
}

pub proof fn original_middle<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, keys: Seq<views::Journal<Q,V>>, test: sub::Test<Z,Q,V>, precision: nat,
)
    requires covered_packet::<N,D,_,_,_,_,_,_,_,_>(fixed,keys), precision > 0,
        support::worker_mass(fixed.worker.start.law)>0,
    ensures ({
        let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
        let d = units(bins);
        let value = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,d);
        let n = support::worker_mass(fixed.worker.start.law);
        &&& combined::middle(value)
        &&& value.roster == n && value.fee == precision*d
        &&& value.real <= value.ideal+d && value.ideal <= value.real+d
    }),
{
    let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
    let d = units(bins);
    let n = support::worker_mass(fixed.worker.start.law);
    original_packet_counts::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,d,keys);
    same_denominator(bins,n,on_tape(test,fixed.setup.native.tape));
    let value = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,d);
    let a = value.real as int;
    let b = value.ideal as int;
    let p = precision as int;
    lemma_mul_inequality(a-b,d as int,p);
    lemma_mul_inequality(b-a,d as int,p);
    assert(p*a-p*b <= p*(d as int) && p*b-p*a <= p*(d as int)) by (nonlinear_arith)
        requires (a-b)*p <= (d as int)*p, (b-a)*p <= (d as int)*p;
}

pub open spec fn uniformly_middle<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, keys: Seq<views::Journal<Q,V>>, test: sub::Test<Z,Q,V>, precision: nat,
) -> bool {
    let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
    let d = units(bins);
    let value = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,test,precision,d);
    &&& combined::middle(value)
    &&& value.roster == support::worker_mass(fixed.worker.start.law) && value.fee == precision*d
    &&& value.real <= value.ideal+d && value.ideal <= value.real+d
}

pub proof fn sharp_original_middle<N:noise::Primitives,D:Hash,P:Primitives,B,C,G,K,Q,V,Z>(
    fixed: Fixed<P,B,C,G,K,Q,V,Z>, keys: Seq<views::Journal<Q,V>>, precision: nat,
)
    requires covered_packet::<N,D,_,_,_,_,_,_,_,_>(fixed,keys), precision > 0,
        support::worker_mass(fixed.worker.start.law)>0,
    ensures ({
        let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
        let d = units(bins);
        let real_wins = as_retest::<Z,Q,V>(distance::best(bins));
        let ideal_wins = as_retest::<Z,Q,V>(distance::invert(distance::best(bins)));
        let a = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,real_wins,precision,d);
        let b = packet::<N,D,_,_,_,_,_,_,_,_>(fixed,ideal_wins,precision,d);
        &&& (forall|test: sub::Test<Z,Q,V>| #[trigger]
            uniformly_middle::<N,D,_,_,_,_,_,_,_,_>(fixed,keys,test,precision))
        &&& a.real == a.ideal+d
        &&& b.ideal == b.real+d
    }),
{
    assert forall|test: sub::Test<Z,Q,V>| #[trigger]
        uniformly_middle::<N,D,_,_,_,_,_,_,_,_>(fixed,keys,test,precision) by {
        original_middle::<N,D,_,_,_,_,_,_,_,_>(fixed,keys,test,precision);
    }
    let bins = packet_histogram::<N,D,_,_,_,_,_,_,_,_>(fixed,keys);
    let d = units(bins);
    let n = support::worker_mass(fixed.worker.start.law);
    let f = distance::best(bins);
    let g = distance::invert(f);
    let choose_real = as_retest::<Z,Q,V>(f);
    let choose_ideal = as_retest::<Z,Q,V>(g);
    let tape = fixed.setup.native.tape;
    assert(on_tape(choose_real,tape) =~= f);
    assert(on_tape(choose_ideal,tape) =~= g);
    original_packet_counts::<N,D,_,_,_,_,_,_,_,_>(fixed,choose_real,precision,d,keys);
    original_packet_counts::<N,D,_,_,_,_,_,_,_,_>(fixed,choose_ideal,precision,d,keys);
    same_denominator(bins,n,f);
}

} // verus!
