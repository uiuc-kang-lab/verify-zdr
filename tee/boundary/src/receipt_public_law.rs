//! Public-oracle postprocessing for independent finite receipt experiments.
use crate::{
    binding_experiment::{self as binding, Audits, Kind, Trial}, composition::Transport,
    effects::Hash, finite_oracle::{self as dist, Law}, nitro_client::{Authority, Initiator},
    receipt_attempts::{first, first_bound, origin, stable_origin},
    receipt_experiment::{self as app, Source},
    receipt_schedule::{self as sim, Public, Shape},
    transcript::{self, History, Lane, Schedule},
};
use vstd::prelude::*;

verus! {

/// The first digest demand may occur many polls after the lane was announced.
/// Both lookup times have the same history prefix preceding the first lane poll.
pub proof fn digest_origin(p: Public, h: History, lane: Lane)
    ensures ({
        let d = sim::first_digest(p,h,lane);
        &&& first(h,lane) <= d <= h.len()
        &&& origin(h.take(d as int),lane) == origin(h,lane)
    }),
    decreases h.len(),
{
    if h.len() > 0 {
        let prev = h.drop_last();
        let step = h.last();
        assert(prev.push(step) =~= h);
        digest_origin(p,prev,lane);
        first_bound(prev,lane);
        let old = sim::first_digest(p,prev,lane);
        if old < prev.len() || (step.poll.lane == lane
            && sim::load(sim::announced(p,prev,lane),prev,step.poll).hashes()) {
            stable_origin(prev,step,lane);
            assert(h.take(old as int) =~= prev.take(old as int));
        } else {
            first_bound(h,lane);
            assert(h.take(h.len() as int) =~= h);
        }
    } else {
        assert(h.take(0) =~= h);
    }
}

/// Interpret the source as a *real* oracle. Announcements export only the
/// allowed cut/phase and outgoing ciphertext. Responses export ciphertext of
/// the same attempt. The cached simulator determines when either is requested.
pub open spec fn project<T: Transport>(source: Source<T>) -> Public {
    Public {
        announce: |h:History,l:Lane| {
            let x = source(h,l).input();
            Shape {leak:x.leak, request:x.request}
        },
        response: |h:History,l:Lane| app::actual(source,h,l).input().received,
    }
}

pub proof fn same_snapshot<T: Transport>(source: Source<T>, h: History, l: Lane)
    ensures sim::snapshot(project(source),h,l) == app::actual(source,h,l).input(),
{
    digest_origin(project(source),h,l);
}

proof fn history<T: Transport,D: Hash>(source: Source<T>, f: Schedule, h: History, n: nat,
    digest: spec_fn(Seq<u8>)->[u8;32])
    requires app::admissible::<T,D>(source,f,h,n,digest),
    ensures transcript::run(app::real_stream(source),f,h,n)
        == transcript::run(sim::reference::<D>(project(source)),f,h,n),
    decreases n,
{
    if n > 0 {
        if let Some(poll) = f(h) {
            same_snapshot(source,h,poll.lane);
            app::matched_poll::<T,D>(source,project(source),h,poll,digest);
            let step = transcript::next(h,poll,app::actual(source,h,poll.lane).writes());
            history::<T,D>(source,f,h.push(step),(n-1) as nat,digest);
        }
    }
}

pub proof fn reconstruction<T: Transport,D: Hash>(source: Source<T>, f: Schedule, n: nat,
    digest: spec_fn(Seq<u8>)->[u8;32])
    requires app::admissible::<T,D>(source,f,Seq::empty(),n,digest),
    ensures transcript::run(app::real_stream(source),f,Seq::empty(),n)
        == sim::run::<D>(project(source),f,sim::empty(),n).view,
{
    history::<T,D>(source,f,Seq::empty(),n,digest);
    sim::cached_budget::<D>(project(source),f,n);
}

/// The first-event signing reduction tests packet alignment before selecting
/// an attestation query. The derived real-public oracle never takes that arm.
pub proof fn first_event<T: Transport,A: Authority,N: Initiator>(source: Source<T>, audits: Audits,
    f: Schedule, h: History, n: nat)
    ensures match binding::first::<T,A,N>(source,audits,project(source),f,h,n) {
        Some(hit) => hit.kind !is Packet,
        None => true,
    },
    decreases n,
{
    if n>0 {
        if let Some(poll)=f(h) {
            same_snapshot(source,h,poll.lane);
            let step=transcript::next(h,poll,app::actual(source,h,poll.lane).writes());
            first_event::<T,A,N>(source,audits,f,h.push(step),(n-1) as nat);
        }
    }
}

pub open spec fn projected_trials<T: Transport,A>(xs: Seq<Trial<T,A>>) -> Seq<Trial<T,A>>
    decreases xs.len(),
{
    if xs.len()==0 {Seq::empty()} else {
        let row=xs.last();
        let tape=row.tape;
        projected_trials(xs.drop_last()).push(Trial {
            tape:app::Tape {source:tape.source,public:project(tape.source),aux:tape.aux,weight:tape.weight},
            audits:row.audits,
        })
    }
}

/// Attestation classifications are computed as usual on the real source path.
/// No supplied matching assumption is needed to eliminate the packet term.
pub proof fn packet_mass_zero<T: Transport,A: Authority,N: Initiator,D: Hash,B>(xs: Seq<Trial<T,B>>,
    sched: spec_fn(B)->Schedule, observe: spec_fn(B,History)->bool, n: nat)
    ensures binding::score::<T,A,N,D,B>(projected_trials(xs),sched,observe,n).packet==0,
    decreases xs.len(),
{
    if xs.len()>0 {
        let prior=xs.drop_last();
        let row=xs.last();
        packet_mass_zero::<T,A,N,D,B>(prior,sched,observe,n);
        assert(projected_trials(xs).drop_last() =~= projected_trials(prior));
        first_event::<T,A,N>(row.tape.source,row.audits,sched(row.tape.aux),Seq::empty(),n);
    }
}

pub type Real<T,A> = (A,Source<T>);
pub type Input<A> = (A,Public);
pub open spec fn public_law<T: Transport,A>(xs: Law<Real<T,A>>) -> Law<Input<A>>
    decreases xs.len(),
{
    if xs.len()==0 { Seq::empty() } else {
        let ((a,source),w) = xs.last();
        public_law(xs.drop_last()).push(((a,project(source)),w))
    }
}

pub open spec fn public_test<D: Hash,A>(sched: spec_fn(A)->Schedule,
    observe: spec_fn(A,History)->bool, n: nat) -> spec_fn(Input<A>)->nat {
    |p:Input<A>| if observe(p.0,sim::run::<D>(p.1,sched(p.0),sim::empty(),n).view) {1nat} else {0nat}
}

pub open spec fn source_test<T: Transport,A>(sched: spec_fn(A)->Schedule,
    observe: spec_fn(A,History)->bool, n: nat) -> spec_fn(Real<T,A>)->nat {
    |s:Real<T,A>| if observe(s.0,transcript::run(app::real_stream(s.1),sched(s.0),Seq::empty(),n)) {1nat} else {0nat}
}

/// This equality uses only reached report validity on positive-weight atoms.
pub proof fn pushforward<T: Transport,D: Hash,A>(xs: Law<Real<T,A>>,
    sched: spec_fn(A)->Schedule, observe: spec_fn(A,History)->bool, n: nat,
    digest: spec_fn(Seq<u8>)->[u8;32])
    requires forall|i:int| 0 <= i < xs.len() && xs[i].1 > 0 ==>
        #[trigger] app::admissible::<T,D>(xs[i].0.1,sched(xs[i].0.0),Seq::empty(),n,digest),
    ensures dist::weight(public_law(xs)) == dist::weight(xs),
        dist::expectation(xs,source_test(sched,observe,n))
            == dist::expectation(public_law(xs),public_test::<D,A>(sched,observe,n)),
    decreases xs.len(),
{
    if xs.len()>0 {
        let last = xs.last();
        let prev = xs.drop_last();
        assert forall|i:int| 0 <= i < prev.len() && prev[i].1 > 0 implies
            #[trigger] app::admissible::<T,D>(prev[i].0.1,sched(prev[i].0.0),Seq::empty(),n,digest)
            by { assert(prev[i]==xs[i]); }
        pushforward::<T,D,A>(prev,sched,observe,n,digest);
        assert(public_law(xs).drop_last() =~= public_law(prev));
        if last.1 > 0 {
            assert(last==xs[xs.len()-1]);
            reconstruction::<T,D>(last.0.1,sched(last.0.0),n,digest);
        }
    }
}

pub open spec fn support<X>(xs: Law<X>) -> Set<X> decreases xs.len() {
    if xs.len()==0 {Set::empty()} else {support(xs.drop_last()).insert(xs.last().0)}
}

pub open spec fn atom<X>(xs: Law<X>, x: X) -> nat { dist::expectation(xs,dist::atom(x)) }

/// Positive part of the difference of the two atom weights, cross-multiplied
/// by the totals so nonuniform finite tables can have different denominators.
pub open spec fn excess<X>(xs: Law<X>, ys: Law<X>, x: X) -> nat {
    let left = atom(xs,x)*dist::weight(ys);
    let right = atom(ys,x)*dist::weight(xs);
    if left > right {(left-right) as nat} else {0nat}
}

pub open spec fn excess_sum<X>(xs: Law<X>, ys: Law<X>, scan: Law<X>) -> nat
    decreases scan.len(),
{
    if scan.len()==0 {0} else {
        let prev=scan.drop_last();
        let x=scan.last().0;
        excess_sum(xs,ys,prev) + if support(prev).contains(x) {0nat} else {excess(xs,ys,x)}
    }
}

pub open spec fn restricted<X>(xs: Law<X>, keys: Set<X>, pass: spec_fn(X)->bool) -> nat
    decreases xs.len(),
{
    if xs.len()==0 {0} else {
        let (x,w)=xs.last();
        restricted(xs.drop_last(),keys,pass) + if keys.contains(x) && pass(x) {w} else {0nat}
    }
}

proof fn insert_atom<X>(xs: Law<X>, keys: Set<X>, x: X, pass: spec_fn(X)->bool)
    requires !keys.contains(x),
    ensures restricted(xs,keys.insert(x),pass) == restricted(xs,keys,pass)
        + if pass(x) {atom(xs,x)} else {0nat},
    decreases xs.len(),
{
    if xs.len()>0 {insert_atom(xs.drop_last(),keys,x,pass);}
}

pub open spec fn indicator<X>(p: spec_fn(X)->bool) -> spec_fn(X)->nat {
    |x:X| if p(x) {1nat} else {0nat}
}

proof fn restricted_mass<X>(xs: Law<X>, keys: Set<X>, pass: spec_fn(X)->bool)
    ensures restricted(xs,keys,pass) <= dist::expectation(xs,indicator(pass)),
        support(xs).subset_of(keys) ==> restricted(xs,keys,pass)==dist::expectation(xs,indicator(pass)),
        keys.is_empty() ==> restricted(xs,keys,pass)==0,
    decreases xs.len(),
{
    if xs.len()>0 {
        let prev=xs.drop_last();
        if support(xs).subset_of(keys) {
            assert(support(prev).subset_of(keys));
        }
        restricted_mass(prev,keys,pass);
    }
}

proof fn distribute(a:nat,b:nat,c:nat)
    ensures (a+b)*c == a*c+b*c,
{ assert((a+b)*c==a*c+b*c) by(nonlinear_arith); }

proof fn restricted_gap<X>(xs: Law<X>, ys: Law<X>, scan: Law<X>, pass: spec_fn(X)->bool)
    ensures restricted(xs,support(scan),pass)*dist::weight(ys)
        <= restricted(ys,support(scan),pass)*dist::weight(xs) + excess_sum(xs,ys,scan),
    decreases scan.len(),
{
    let full=support(scan);
    let wx=dist::weight(xs);
    let wy=dist::weight(ys);
    let left=restricted(xs,full,pass);
    let right=restricted(ys,full,pass);
    let charge=excess_sum(xs,ys,scan);
    if scan.len()==0 {
        assert(full.is_empty());
        restricted_mass(xs,full,pass);
        restricted_mass(ys,full,pass);
        assert(left==0 && right==0 && charge==0);
        assert(left*wy==0 && right*wx==0) by(nonlinear_arith) requires left==0, right==0;
        assert(left*wy<=right*wx+charge);
    } else {
        let prev=scan.drop_last();
        let keys=support(prev);
        let x=scan.last().0;
        let a=restricted(xs,keys,pass);
        let b=restricted(ys,keys,pass);
        let earlier=excess_sum(xs,ys,prev);
        restricted_gap(xs,ys,prev,pass);
        assert(a*wy <= b*wx + earlier);
        assert(full==keys.insert(x));
        if keys.contains(x) {
            assert(full =~= keys);
            assert(left==a && right==b && charge==earlier);
            assert(left*wy<=right*wx+charge);
        } else {
            insert_atom(xs,keys,x,pass);
            insert_atom(ys,keys,x,pass);
            assert(charge==earlier+excess(xs,ys,x));
            if pass(x) {
                let u=atom(xs,x);
                let v=atom(ys,x);
                assert(u*wy <= v*wx+excess(xs,ys,x));
                assert(left==a+u && right==b+v);
                distribute(a,u,wy);
                distribute(b,v,wx);
                assert(left*wy==a*wy+u*wy && right*wx==b*wx+v*wx);
                assert(left*wy<=right*wx+charge);
            } else {
                assert(left==a && right==b);
                assert(left*wy<=right*wx+charge);
            }
        }
    }
}

/// Independent finite public laws. Duplicate rows contribute to an atom's
/// total mass and each distinct atom contributes at most once to the bound.
pub proof fn test_gap<X>(xs: Law<X>, ys: Law<X>, pass: spec_fn(X)->bool)
    ensures dist::expectation(xs,indicator(pass))*dist::weight(ys)
        <= dist::expectation(ys,indicator(pass))*dist::weight(xs) + excess_sum(xs,ys,xs),
{
    restricted_gap(xs,ys,xs,pass);
    restricted_mass(xs,support(xs),pass);
    restricted_mass(ys,support(xs),pass);
    vstd::arithmetic::mul::lemma_mul_inequality(
        restricted(ys,support(xs),pass) as int,dist::expectation(ys,indicator(pass)) as int,
        dist::weight(xs) as int);
}

/// For positive weights, divide by their product to obtain probability bounds.
/// The two laws may have unrelated supports, weights, sizes and enumerations.
pub proof fn independent_experiments<T: Transport,D: Hash,A>(xs: Law<Real<T,A>>, ideal: Law<Input<A>>,
    sched: spec_fn(A)->Schedule, observe: spec_fn(A,History)->bool, n: nat,
    digest: spec_fn(Seq<u8>)->[u8;32])
    requires forall|i:int| 0 <= i < xs.len() && xs[i].1 > 0 ==>
        #[trigger] app::admissible::<T,D>(xs[i].0.1,sched(xs[i].0.0),Seq::empty(),n,digest),
    ensures ({
        let projected=public_law(xs);
        let source_wins=dist::expectation(xs,source_test(sched,observe,n));
        let public_wins=dist::expectation(ideal,public_test::<D,A>(sched,observe,n));
        &&& source_wins*dist::weight(ideal) <= public_wins*dist::weight(xs)+excess_sum(projected,ideal,projected)
        &&& public_wins*dist::weight(xs) <= source_wins*dist::weight(ideal)+excess_sum(ideal,projected,ideal)
    }),
{
    let projected=public_law(xs);
    let test=public_test::<D,A>(sched,observe,n);
    let pass=|p:Input<A>| test(p)==1;
    assert(indicator(pass) =~= test);
    pushforward::<T,D,A>(xs,sched,observe,n,digest);
    test_gap(projected,ideal,pass);
    test_gap(ideal,projected,pass);
}


proof fn no_excess<X>(xs: Law<X>, ys: Law<X>, scan: Law<X>)
    requires forall|x:X| #[trigger] atom(xs,x)*dist::weight(ys) <= atom(ys,x)*dist::weight(xs),
    ensures excess_sum(xs,ys,scan)==0,
    decreases scan.len(),
{
    if scan.len()>0 {
        no_excess(xs,ys,scan.drop_last());
        let x=scan.last().0;
        assert(atom(xs,x)*dist::weight(ys) <= atom(ys,x)*dist::weight(xs));
    }
}

/// Matching normalized public atom weights suffice for exact test equality.
pub proof fn matching_public_marginals<T: Transport,D: Hash,A>(xs: Law<Real<T,A>>, ideal: Law<Input<A>>,
    sched: spec_fn(A)->Schedule, observe: spec_fn(A,History)->bool, n: nat,
    digest: spec_fn(Seq<u8>)->[u8;32])
    requires forall|i:int| 0 <= i < xs.len() && xs[i].1 > 0 ==>
        #[trigger] app::admissible::<T,D>(xs[i].0.1,sched(xs[i].0.0),Seq::empty(),n,digest),
        forall|p:Input<A>| #[trigger] atom(public_law(xs),p)*dist::weight(ideal)
            == #[trigger] atom(ideal,p)*dist::weight(xs),
    ensures dist::expectation(xs,source_test(sched,observe,n))*dist::weight(ideal)
        == dist::expectation(ideal,public_test::<D,A>(sched,observe,n))*dist::weight(xs),
{
    let projected=public_law(xs);
    pushforward::<T,D,A>(xs,sched,observe,n,digest);
    no_excess(projected,ideal,projected);
    no_excess(ideal,projected,ideal);
    independent_experiments::<T,D,A>(xs,ideal,sched,observe,n,digest);
}

/// Different row counts and totals, a duplicate excess atom and a zero weight.
pub proof fn overlapping_tables()
    ensures ({
        let a = seq![(0u8,2nat),(1u8,1nat),(0u8,2nat),(2u8,0nat)];
        let b = seq![(1u8,1nat),(0u8,1nat)];
        &&& dist::weight(a)==5 && dist::weight(b)==2
        &&& excess_sum(a,b,a)==3 && excess_sum(b,a,b)==3
    }),
{
    let a = seq![(0u8,2nat),(1u8,1nat),(0u8,2nat),(2u8,0nat)];
    let b = seq![(1u8,1nat),(0u8,1nat)];
    let a1=seq![(0u8,2nat)];
    let a2=a1.push((1u8,1nat));
    let a3=a2.push((0u8,2nat));
    let b1=seq![(1u8,1nat)];
    assert(a1.drop_last() =~= Seq::empty());
    assert(b1.drop_last() =~= Seq::empty());
    assert(a2.drop_last() =~= a1);
    assert(a3.drop_last() =~= a2);
    assert(a.drop_last() =~= a3);
    assert(b.drop_last() =~= b1);
    assert(dist::weight(a)==5 && dist::weight(b)==2) by {reveal_with_fuel(dist::weight,5);}
    assert(atom(a,0)==4 && atom(a,1)==1 && atom(a,2)==0 && atom(b,0)==1 && atom(b,1)==1 && atom(b,2)==0) by {
        reveal_with_fuel(dist::expectation,5);
    }
    assert(support(a1).contains(0u8) && support(a2).contains(0u8) && !support(a3).contains(2u8)) by {
        reveal_with_fuel(support,5);
    }
    assert(excess_sum(a,b,a)==3 && excess_sum(b,a,b)==3) by {
        reveal_with_fuel(excess_sum,5);
        reveal_with_fuel(support,5);
    }
}

}
