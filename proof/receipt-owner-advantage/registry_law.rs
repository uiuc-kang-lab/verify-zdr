use vstd::prelude::*;
use crate::{attestation_acceptance as att, binding_experiment as experiment, composition::Transport,
    effects::Hash, finite_oracle as finite, nitro_client::{Authority,Initiator},
    offer_signing_history as signing, receipt_owner_advantage as owner,
    receipt_owner_signing as ledger, receipt_public_law as compare,
    signing_registry as registry, transcript::{History,Schedule}};

verus! {

// The view keeps the actual normalized signer and all signed bytes. At a
// Verify it also keeps the external signature and the actual primitive result.
pub enum Observation<K> {
    Enroll(K), Sign(K,Seq<u8>), Verify(K,Seq<u8>,Seq<u8>,bool),
}
pub open spec fn view<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,event:registry::Event<K>)->Observation<K> {
    match event {
        registry::Event::Enroll(k)=>Observation::Enroll(k),
        registry::Event::Sign(k,raw)=>Observation::Sign(k,raw),
        registry::Event::Verify(c)=>Observation::Verify(id(c.key),c.message,c.signature,signing::checked(p,c)),
    }
}
pub open spec fn observations<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,es:Seq<registry::Event<K>>)->Seq<Observation<K>> {
    es.map(|_:int,e:registry::Event<K>| view(p,id,e))
}
pub open spec fn monitored<K>(trace:Seq<Observation<K>>)->registry::Tables<K> decreases trace.len(),
{
    if trace.len()==0 { registry::Tables{monitored:Set::empty(),history:Set::empty(),missing:false} }
    else {
        let t=monitored(trace.drop_last());
        match trace.last() {
            Observation::Enroll(k)=>registry::Tables{monitored:t.monitored.insert(k),..t},
            Observation::Sign(k,m)=>registry::Tables{history:t.history.insert((k,m)),..t},
            Observation::Verify(k,m,_,ok)=>registry::Tables{
                missing:t.missing || (ok && t.monitored.contains(k) && !t.history.contains((k,m))),..t},
        }
    }
}
pub proof fn monitor_projection<K,P:att::Primitives>(p:&P,id:spec_fn(Seq<u8>)->K,es:Seq<registry::Event<K>>)
    ensures monitored(observations(p,id,es))==registry::run(p,id,es),
    decreases es.len(),
{
    if es.len()>0 {
        let trace=observations(p,id,es);
        monitor_projection(p,id,es.drop_last());
        assert(trace.drop_last() =~= observations(p,id,es.drop_last()));
        assert(trace.last()==view(p,id,es.last()));
        match es.last() {registry::Event::Enroll(_)=>{},registry::Event::Sign(_,_)=>{},registry::Event::Verify(_)=>{}}
    }
}
pub open spec fn loses<K>()->spec_fn(Seq<Observation<K>>)->bool { |trace:Seq<Observation<K>>| monitored(trace).missing }
pub open spec fn trace_law<T:Transport,A:Authority,K,B>(ts:Seq<experiment::Trial<T,B>>,records:Seq<owner::Audit<K,A>>)
    ->finite::Law<Seq<Observation<K>>> decreases ts.len(),
{
    if ts.len()==0 {Seq::empty()} else {
        let r=records.last();let es=ledger::events(r.rows);
        trace_law(ts.drop_last(),records.drop_last()).push((observations(&r.authority,r.identity,es),ts.last().tape.weight))
    }
}
pub proof fn law_projection<T:Transport,A:Authority,N:Initiator,D:Hash,K,B>(ts:Seq<experiment::Trial<T,B>>,
    records:Seq<owner::Audit<K,A>>,sched:spec_fn(B)->Schedule,observe:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==records.len(),
    ensures ({let law=trace_law(ts,records);
        &&& finite::weight(law)==experiment::score::<T,A,N,D,B>(ts,sched,observe,n).total
        &&& finite::expectation(law,compare::indicator(loses::<K>()))==owner::tally::<T,A,N,K,B>(ts,records,sched,n).registry_runs
    }),
    decreases ts.len(),
{
    if ts.len()>0 {
        let r=records.last();let t=ts.last();let past=trace_law(ts.drop_last(),records.drop_last());
        let es=ledger::events(r.rows);let trace=observations(&r.authority,r.identity,es);
        let d=trace_law(ts,records);
        law_projection::<T,A,N,D,K,B>(ts.drop_last(),records.drop_last(),sched,observe,n);
        monitor_projection(&r.authority,r.identity,es);
        assert(d.drop_last() =~= past);assert(d.last()==(trace,t.tape.weight));
        if r.missing() {assert(compare::indicator(loses::<K>())(trace)==1);}
        else {assert(compare::indicator(loses::<K>())(trace)==0);}
    }
}

/// The comparison law is independent of the source trial list. The distance
/// term accounts for differing weights, order, support, and transcript laws.
pub proof fn independent_registry_bound<T:Transport,A:Authority,N:Initiator,D:Hash,K,B>(
    ts:Seq<experiment::Trial<T,B>>,records:Seq<owner::Audit<K,A>>,external:finite::Law<Seq<Observation<K>>>,
    sched:spec_fn(B)->Schedule,observe:spec_fn(B,History)->bool,n:nat)
    requires ts.len()==records.len(),forall|i:int| 0<=i<ts.len() ==>
        #[trigger] owner::admissible::<T,A,N,D,K,B>(ts[i],records[i],sched(ts[i].tape.aux),n),
    ensures ({let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
        let c=owner::tally::<T,A,N,K,B>(ts,records,sched,n);
        let law=trace_law(ts,records);let w=finite::weight(external);
        let signed=finite::expectation(external,compare::indicator(loses::<K>()));
        let delta=compare::excess_sum(law,external,law);
        &&& m.exceptional*w<=c.other()*w+signed*m.total+delta
        &&& m.real*w<=m.ideal*w+c.other()*w+signed*m.total+delta
        &&& m.ideal*w<=m.real*w+c.other()*w+signed*m.total+delta
    }),
{
    owner::adaptive_owner_bound::<T,A,N,D,K,B>(ts,records,sched,observe,n);
    law_projection::<T,A,N,D,K,B>(ts,records,sched,observe,n);
    let m=experiment::score::<T,A,N,D,B>(ts,sched,observe,n);
    let c=owner::tally::<T,A,N,K,B>(ts,records,sched,n);
    let law=trace_law(ts,records);let w=finite::weight(external);
    compare::test_gap(law,external,loses::<K>());
    scale(m.exceptional,c.other(),c.registry_runs,w);
    scale(m.real,m.ideal,m.exceptional,w);
    scale(m.ideal,m.real,m.exceptional,w);
}
proof fn scale(s:nat,a:nat,b:nat,w:nat)
    requires s<=a+b,ensures s*w<=a*w+b*w,
{
    vstd::arithmetic::mul::lemma_mul_inequality(s as int,(a+b) as int,w as int);
    assert((a+b)*w==a*w+b*w) by(nonlinear_arith);
}

pub open spec fn replay_traces<K>(key:K,raw:Seq<u8>,sig:Seq<u8>)->(Seq<Observation<K>>,Seq<Observation<K>>) {
    let begin=seq![Observation::Enroll(key)];
    let issue=Observation::Sign(key,raw);
    let check=Observation::Verify(key,raw,sig,true);
    (begin.push(issue).push(check).push(check),begin.push(check).push(issue).push(check))
}

// Duplicate weighted traces and repeated checks exercise the per-run unit of
// accounting. The later signature cannot retroactively account for a check.
pub proof fn weighted_replays<K>(key:K,raw:Seq<u8>,sig:Seq<u8>)
    ensures ({let (good,late)=replay_traces(key,raw,sig);
        let source=seq![(late,2nat),(late,3nat),(good,5nat)];
        let other=seq![(good,19nat),(late,1nat)];
        &&& !monitored(good).missing && monitored(late).missing
        &&& finite::weight(source)==10 && finite::weight(other)==20
        &&& finite::expectation(source,compare::indicator(loses::<K>()))==5
        &&& finite::expectation(other,compare::indicator(loses::<K>()))==1
    }),
{
    let begin=seq![Observation::Enroll(key)];
    let issue=Observation::Sign(key,raw);let check=Observation::Verify(key,raw,sig,true);
    let (good,late)=replay_traces(key,raw,sig);
    assert(begin.drop_last() =~= Seq::empty());
    assert(begin.push(issue).drop_last() =~= begin);
    assert(begin.push(check).drop_last() =~= begin);
    assert(begin.push(issue).push(check).drop_last() =~= begin.push(issue));
    assert(begin.push(check).push(issue).drop_last() =~= begin.push(check));
    assert(good.drop_last() =~= begin.push(issue).push(check));
    assert(late.drop_last() =~= begin.push(check).push(issue));
    reveal_with_fuel(monitored,5);
    assert(!monitored(good).missing && monitored(late).missing);
    reveal_with_fuel(finite::weight,4);
    reveal_with_fuel(finite::expectation,4);
}

}
