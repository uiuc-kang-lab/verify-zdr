use vstd::prelude::*;
use crate::{attestation_path as path, client_cose_signature as signed,
    offer_query_budget as budget, offer_verifier_queries as source};
verus! {

pub struct Run<P> {
    pub primitives:P, pub root:Seq<u8>, pub wire:Seq<u8>, pub log:Seq<source::Query>, pub ok:bool, pub cut:nat,
}
pub struct Submitted {pub attempt:nat,pub query:source::Query}

pub open spec fn local(events:Seq<Submitted>, attempt:nat)->Seq<source::Query>
    decreases events.len(),
{
    if events.len()==0 {Seq::empty()} else {
        let before=local(events.drop_last(),attempt);
        if events.last().attempt==attempt {before.push(events.last().query)} else {before}
    }
}
pub open spec fn charged(events:Seq<Submitted>)->Seq<budget::Dispatch> {
    events.map(|_:int,e:Submitted| budget::Dispatch{attempt:e.attempt,report:e.query.cose,message:e.query.check.message})
}
pub open spec fn count_kind(log:Seq<source::Query>,report:bool)->nat
    decreases log.len(),
{
    if log.len()==0 {0} else {count_kind(log.drop_last(),report) + if log.last().cose==report {1nat} else {0nat}}
}
proof fn kind_partition(log:Seq<source::Query>,nc:int)
    requires 0<=nc<=log.len(), forall|i:int| 0<=i<log.len() ==> #[trigger] log[i].cose==(i>=nc),
    ensures count_kind(log,false)==nc, count_kind(log,true)==log.len()-nc,
    decreases log.len(),
{
    if log.len()>0 {
        let prefix=log.drop_last();
        let n=if nc<log.len() {nc} else {nc-1};
        assert forall|i:int| 0<=i<prefix.len() implies #[trigger] prefix[i].cose==(i>=n) by {
            assert(prefix[i]==log[i]);
        }
        kind_partition(prefix,n);
        assert(log.last().cose==(log.len() as int-1>=nc));
    }
}
pub proof fn source_budget<P:path::Primitives>(r:&Run<P>)
    requires source::attempt(&r.primitives,r.root,r.wire,r.log,r.ok), r.cut<=r.log.len(),
    ensures count_kind(r.log.take(r.cut as int),false)<=16,
        count_kind(r.log.take(r.cut as int),true)<=1,
        forall|i:int| 0<=i<r.cut ==> #[trigger] r.log[i].check.message.len()<=if r.log[i].cose {16297int} else {1024int},
{
    source::prefix_cost(&r.primitives,r.root,r.wire,r.log,r.ok,r.cut as int);
    let (nc,ns)=choose|nc:int,ns:int| #[trigger] source::cut_counts(r.log,r.cut as int,nc,ns);
    let prefix=r.log.take(r.cut as int);
    assert forall|i:int| 0<=i<prefix.len() implies #[trigger] prefix[i].cose==(i>=nc) by { assert(prefix[i]==r.log[i]); }
    kind_partition(prefix,nc);
    if r.log.len()>0 {
        let (e,v,ps)=choose|e:crate::attestation_parser::Envelope,v:crate::attestation_document::ParsedClaims,ps:Seq<path::Profile>|
            #[trigger] source::identified(&r.primitives,r.root,r.wire,r.log,r.ok,e,v,ps);
        let cs=source::certs(v);
        let cert_checks=source::edges(&r.primitives,cs,ps);
        assert forall|i:int| 0<=i<r.cut implies #[trigger] r.log[i].check.message.len()<=
            if r.log[i].cose {16297int} else {1024int} by {
            if i<cert_checks.len() {
                assert(r.log[i]==cert_checks[i]);
                assert(path::certificate_profile(cs[i+1],ps[i+1]));
                budget::certificate_limit(cs[i+1],ps[i+1]);
            } else {
                assert(r.log[i]==source::final_query(&r.primitives,e,v,ps));
                signed::canonical(e.protected@,e.payload@);
                budget::report_limit(r.wire,e);
            }
        }
    }
}
proof fn charges(events:Seq<Submitted>,id:nat,report:bool)
    ensures budget::per_attempt(charged(events),id,report)==count_kind(local(events,id),report),
    decreases events.len(),
{
    if events.len()>0 {
        let old=events.drop_last();
        charges(old,id,report);
        assert(charged(events).drop_last() =~= charged(old));
        if events.last().attempt==id {
            assert(local(events,id).drop_last() =~= local(old,id));
        }
    }
}
proof fn represented(events:Seq<Submitted>,j:int)
    requires 0<=j<events.len(),
    ensures local(events,events[j].attempt).contains(events[j].query),
    decreases events.len(),
{
    if j<events.len()-1 {
        let old=events.drop_last();
        represented(old,j);
        assert(old[j]==events[j]);
        let rows=local(old,events[j].attempt);
        let i=choose|i:int| 0<=i<rows.len() && #[trigger] rows[i]==events[j].query;
        assert(local(events,events[j].attempt)[i]==events[j].query);
    } else {assert(local(events,events[j].attempt).last()==events[j].query);}
}

// The embedding retains the full source arguments and return value for each
// submission. The cost projection drops those fields only after matching them.
pub proof fn interleaved_source_budget<P:path::Primitives>(runs:Seq<Run<P>>, es:Seq<Submitted>)
    requires
        forall|i:int| 0<=i<runs.len() ==> #[trigger] source::attempt(&runs[i].primitives,runs[i].root,runs[i].wire,runs[i].log,runs[i].ok)
            && runs[i].cut<=runs[i].log.len() && local(es,i as nat)==runs[i].log.take(runs[i].cut as int),
        forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].attempt<runs.len(),
    ensures es.len()<=17*runs.len(), budget::volume(charged(es))<=32681*runs.len(),
        forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].query.check.message.len()<=16297,
{
    let billed=charged(es);
    assert forall|id:nat| id<runs.len() implies #[trigger] budget::per_attempt(billed,id,false)<=16 &&
        budget::per_attempt(billed,id,true)<=1 by {
        assert(source::attempt(&runs[id as int].primitives,runs[id as int].root,runs[id as int].wire,runs[id as int].log,runs[id as int].ok));
        source_budget(&runs[id as int]);
        charges(es,id,false);
        charges(es,id,true);
    }
    assert forall|j:int| 0<=j<billed.len() implies #[trigger] billed[j].attempt<runs.len() &&
        billed[j].message.len()<=if billed[j].report {16297int} else {1024int} by {
        let id=es[j].attempt;
        let r=&runs[id as int];
        assert(id<runs.len());
        assert(source::attempt(&r.primitives,r.root,r.wire,r.log,r.ok));
        source_budget(r);
        represented(es,j);
        let rows=local(es,id);
        let i=choose|i:int| 0<=i<rows.len() && #[trigger] rows[i]==es[j].query;
        assert(r.log[i]==es[j].query);
    }
    assert forall|id:nat| id<runs.len() implies #[trigger] budget::per_attempt(billed,id,true)<=1 by {
        assert(budget::per_attempt(billed,id,false)<=16);
    }
    budget::query_budget(billed,runs.len());
    assert forall|j:int| 0<=j<es.len() implies #[trigger] es[j].query.check.message.len()<=16297 by {
        assert(billed[j].message.len()<=16297);
    }
}
}
