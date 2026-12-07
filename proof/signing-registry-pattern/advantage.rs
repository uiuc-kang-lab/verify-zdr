use vstd::prelude::*;
use crate::{issuance_law as tv, issuer_overlap as overlap};
use crate::{binding_experiment as experiment, composition::Transport, effects::Hash,
    finite_oracle as dist, nitro_client::{Authority,Initiator}, receipt_owner_advantage as owner,
    receipt_public_law as cmp, receipt_registry_law as raw, receipt_registry_law::Observation,
    signing_pattern as shape, signing_pattern::Operation, transcript::{History,Schedule}};

verus! {

pub open spec fn projected<K>(rows:dist::Law<Seq<Observation<K>>>)->dist::Law<Seq<Operation>>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (trace,w)=rows.last();
        projected(rows.drop_last()).push((shape::pattern(trace),w))
    }
}
pub open spec fn alarm()->spec_fn(Seq<Operation>)->bool { |t:Seq<Operation>| shape::replay(t).missing }

pub proof fn projection<K>(rows:dist::Law<Seq<Observation<K>>>)
    ensures dist::weight(projected(rows))==dist::weight(rows),
        dist::expectation(projected(rows),cmp::indicator(alarm()))
            ==dist::expectation(rows,cmp::indicator(raw::loses::<K>())),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (t,w)=rows.last();
        projection(rows.drop_last());shape::preserves_missing(t);
        assert(projected(rows).drop_last() =~= projected(rows.drop_last()));
        assert(projected(rows).last()==(shape::pattern(t),w));
    }
}

// The two independently sampled registry laws can even use different key types.
// Only the difference seen on ordered equality patterns enters this inequality.
pub proof fn transfer<K,J>(source:dist::Law<Seq<Observation<K>>>,game:dist::Law<Seq<Observation<J>>>)
    ensures ({
        let a=projected(source);let b=projected(game);
        dist::expectation(source,cmp::indicator(raw::loses::<K>()))*dist::weight(game)
            <=dist::expectation(game,cmp::indicator(raw::loses::<J>()))*dist::weight(source)
                +cmp::excess_sum(a,b,a)
    }),
{
    projection(source);projection(game);cmp::test_gap(projected(source),projected(game),alarm());
}
proof fn scale(a:nat,b:nat,c:nat,w:nat)
    requires a<=b+c, ensures a*w<=b*w+c*w,
{
    vstd::arithmetic::mul::lemma_mul_inequality(a as int,(b+c) as int,w as int);
    assert((b+c)*w==b*w+c*w) by(nonlinear_arith);
}

pub proof fn application<T:Transport,A:Authority,N:Initiator,D:Hash,K,J,B>(
    ts:Seq<experiment::Trial<T,B>>,records:Seq<owner::Audit<K,A>>,game:dist::Law<Seq<Observation<J>>>,
    sched:spec_fn(B)->Schedule,observe:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==records.len(),forall|i:int| 0<=i<ts.len() ==>
        #[trigger] owner::admissible::<T,A,N,D,K,B>(ts[i],records[i],sched(ts[i].tape.aux),n),
    ensures ({
        let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
        let c=owner::tally::<T,A,N,K,B>(ts,records,sched,n);
        let a=projected(raw::trace_law(ts,records));let b=projected(game);let v=dist::weight(game);
        let limit=c.other()*v+dist::expectation(game,cmp::indicator(raw::loses::<J>()))*m.total
            +cmp::excess_sum(a,b,a);
        &&& m.exceptional*v<=limit
        &&& m.real*v<=m.ideal*v+limit && m.ideal*v<=m.real*v+limit
    }),
{
    owner::adaptive_owner_bound::<T,A,N,D,K,B>(ts,records,sched,observe,n);
    raw::law_projection::<T,A,N,D,K,B>(ts,records,sched,observe,n);
    transfer(raw::trace_law(ts,records),game);
    let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
    let c=owner::tally::<T,A,N,K,B>(ts,records,sched,n);
    scale(m.exceptional,c.other(),c.registry_runs,dist::weight(game));
    scale(m.real,m.ideal,m.exceptional,dist::weight(game));
    scale(m.ideal,m.real,m.exceptional,dist::weight(game));
}

proof fn same_projection<K>(xs:dist::Law<Seq<Observation<K>>>)
    ensures projected(xs)==overlap::project(xs,|t:Seq<Observation<K>>| shape::pattern(t)),
        overlap::project(xs,|t:Seq<Observation<K>>|t)==xs,
    decreases xs.len(),
{
    if xs.len()>0 {
        same_projection(xs.drop_last());
        assert(xs.drop_last().push(xs.last()) =~= xs);
    }
}

// The discarded distinguishing power is itself an exact nonnegative mass.
pub proof fn contraction<K>(a:dist::Law<Seq<Observation<K>>>,b:dist::Law<Seq<Observation<K>>>)
    ensures ({
        let left=projected(a);let right=projected(b);
        cmp::excess_sum(left,right,left)<=cmp::excess_sum(a,b,a)
    }),
{
    let fold=|t:Seq<Observation<K>>| shape::pattern(t);
    let identity=|t:Seq<Observation<K>>|t;
    same_projection(a);same_projection(b);
    tv::refinement(a,b,fold,identity,fold);
    tv::covered_mass(a,b);tv::covered_mass(projected(a),projected(b));
}

// One-sided lower counts can be sufficient even when only part of the source
// population has been certified. A sample observed once is not a mass bound.
pub proof fn partial_application<T:Transport,A:Authority,N:Initiator,D:Hash,K,J,B>(
    ts:Seq<experiment::Trial<T,B>>,records:Seq<owner::Audit<K,A>>,game:dist::Law<Seq<Observation<J>>>,
    known:dist::Law<Seq<Operation>>,sched:spec_fn(B)->Schedule,observe:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==records.len(),forall|i:int| 0<=i<ts.len() ==>
        #[trigger] owner::admissible::<T,A,N,D,K,B>(ts[i],records[i],sched(ts[i].tape.aux),n),
        overlap::covered(projected(raw::trace_law(ts,records)),known),
    ensures ({
        let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
        let c=owner::tally::<T,A,N,K,B>(ts,records,sched,n);
        let b=projected(game); let v=dist::weight(game);
        let credit=dist::weight(overlap::certificate(known,b,m.total,known));
        let rhs=c.other()*v+dist::expectation(game,cmp::indicator(raw::loses::<J>()))*m.total+m.total*v;
        &&& credit<=m.total*v && m.exceptional*v+credit<=rhs
        &&& m.real*v+credit<=m.ideal*v+rhs && m.ideal*v+credit<=m.real*v+rhs
    }),
{
    application::<T,A,N,D,K,J,B>(ts,records,game,sched,observe,n);
    raw::law_projection::<T,A,N,D,K,B>(ts,records,sched,observe,n);
    let src=raw::trace_law(ts,records);projection(src);projection(game);
    overlap::partial_coverage(projected(src),projected(game),known,alarm());
}

pub open spec fn checked<K>(key:K,raw:Seq<u8>,sig:Seq<u8>)->Seq<Observation<K>> {
    seq![Observation::Enroll(key),Observation::Verify(key,raw,sig,true)]
}

proof fn first_two<X>(x:X,y:X)
    ensures shape::label(seq![x,y],0)==0, shape::label(seq![x,y],1)==(if x==y {0int} else {1int}),
{
    let ts=seq![x,y];
    assert(ts.contains(x) && ts.contains(y));
    ts.index_of_first_ensures(x);ts.index_of_first_ensures(y);
    if ts.index_of_first(x).unwrap()>0 {assert(ts[0]!=x);}
    if x!=y && ts.index_of_first(y).unwrap()==0 {assert(ts[0]==y);}
}
proof fn checked_pattern<K>(k:K,m:Seq<u8>,s:Seq<u8>)
    ensures shape::pattern(checked(k,m,s))==seq![Operation::Enroll(0),
        Operation::Verify(0,1,m.len(),s.len(),true)],
{
    let t=checked(k,m,s);
    assert(shape::keys(t) =~= seq![k,k]);
    assert(shape::inputs(t) =~= seq![None,Some(m)]);
    first_two(k,k); first_two(None,Some(m));
    assert(shape::pattern(t) =~= seq![Operation::Enroll(0),Operation::Verify(0,1,m.len(),s.len(),true)]);
}

// A pinned root and a different game root give disjoint raw transcripts.
// The comparison still admits identical patterns, including with a real alarm.
pub proof fn distinct_roots<K>(pin:K,fresh:K,m:Seq<u8>,q:Seq<u8>,s:Seq<u8>,t:Seq<u8>)
    requires pin!=fresh,m.len()==q.len(),s.len()==t.len(),
    ensures ({
        let x=checked(pin,m,s);let y=checked(fresh,q,t);
        let a=seq![(x,1nat)];let b=seq![(y,1nat)];
        &&& x!=y && cmp::excess_sum(a,b,a)==1
        &&& cmp::excess_sum(projected(a),projected(b),projected(a))==0
        &&& raw::monitored(x).missing && raw::monitored(y).missing
    }),
{
    let x=checked(pin,m,s);let y=checked(fresh,q,t);
    let a=seq![(x,1nat)];let b=seq![(y,1nat)];
    assert(x[0]!=y[0]);
    checked_pattern(pin,m,s);checked_pattern(fresh,q,t);
    assert(a.drop_last() =~= Seq::empty());assert(b.drop_last() =~= Seq::empty());
    let u=projected(a);let v=projected(b);
    reveal_with_fuel(projected,2);
    assert(u =~= seq![(shape::pattern(x),1nat)]);
    assert(v =~= seq![(shape::pattern(y),1nat)]);
    assert(u =~= v);
    assert(u.drop_last() =~= Seq::empty());
    reveal_with_fuel(dist::weight,2);reveal_with_fuel(dist::expectation,2);reveal_with_fuel(cmp::excess_sum,2);
    assert(x.drop_last() =~= seq![Observation::Enroll(pin)]);assert(y.drop_last() =~= seq![Observation::Enroll(fresh)]);
    reveal_with_fuel(raw::monitored,3);
    assert(x.drop_last().drop_last() =~= Seq::empty());
    assert(y.drop_last().drop_last() =~= Seq::empty());
    assert(raw::monitored(x).missing && raw::monitored(y).missing);
    assert(a.last()==(x,1nat) && b.last()==(y,1nat));
    assert(dist::weight(a)==1 && dist::weight(b)==1);
    assert(cmp::atom(a,x)==1 && cmp::atom(b,x)==0);
    assert(!cmp::support(a.drop_last()).contains(x));
    assert(cmp::excess_sum(a,b,a)==1);
    assert(u.last()==(shape::pattern(x),1nat));
    assert(cmp::excess_sum(u,v,u)==0);
}
}
