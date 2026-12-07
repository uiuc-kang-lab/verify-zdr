use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_document as doc, attestation_parser as cose,
    attestation_path as path, client_cose_signature as signed, offer_signing_history as history};

verus! {
pub struct Query {
    pub cose: bool,
    pub check: history::Check,
    pub digest: [u8;48],
    pub answer: bool,
}

pub open spec fn query<P:path::Primitives>(p:&P, cose:bool, check:history::Check)->Query {
    let digest=P::sha384(check.message);
    Query{cose,check,digest,answer:p.signature_valid(check.key,digest,check.signature)}
}

// The slice recorded here is the slice passed to the actual hash, even for a
// primitive whose SHA specification has collisions.
pub fn hash_input<P:path::Primitives>(p:&P, bytes:&[u8], raw:&mut Ghost<Seq<u8>>)->(out:Option<[u8;48]>)
    ensures final(raw)@==bytes@, out matches Some(d) ==> d==P::sha384(final(raw)@),
{
    proof { *raw=Ghost(bytes@); }
    p.hash384(bytes)
}

pub open spec fn edge(parent:Seq<u8>, pp:path::Profile, child:Seq<u8>, cp:path::Profile)->history::Check {
    history::Check{key:path::point_bytes(parent,pp),message:path::tbs_bytes(child,cp),signature:cp.signature@}
}
pub open spec fn edges<P:path::Primitives>(p:&P, certs:Seq<Seq<u8>>, ps:Seq<path::Profile>)->Seq<Query> {
    Seq::new((if ps.len()==0 {0nat} else {(ps.len()-1) as nat}), |i:int| query(p,false,edge(certs[i],ps[i],certs[i+1],ps[i+1])))
}
pub open spec fn profiled(certs:Seq<Seq<u8>>, ps:Seq<path::Profile>)->bool {
    ps.len()<=certs.len() && forall|j:int| 0<=j<ps.len() ==> path::certificate_profile(#[trigger] certs[j],ps[j])
}
pub open spec fn prefix<T>(small:Seq<T>, big:Seq<T>)->bool {
    small.len()<=big.len() && forall|i:int| 0<=i<small.len() ==> #[trigger] small[i]==big[i]
}

pub proof fn add_profile<P:path::Primitives>(p:&P, certs:Seq<Seq<u8>>, ps:Seq<path::Profile>, cp:path::Profile)
    requires profiled(certs,ps), ps.len()<certs.len(), path::certificate_profile(certs[ps.len() as int],cp),
    ensures profiled(certs,ps.push(cp)),
        ps.len()==0 ==> edges(p,certs,ps.push(cp)).len()==0,
        ps.len()>0 ==> edges(p,certs,ps.push(cp))==edges(p,certs,ps).push(query(p,false,
            edge(certs[ps.len() as int-1],ps.last(),certs[ps.len() as int],cp))),
{
    assert forall|j:int| 0<=j<ps.push(cp).len() implies
        path::certificate_profile(#[trigger] certs[j],ps.push(cp)[j]) by {
        if j<ps.len() {assert(ps.push(cp)[j]==ps[j]);}
    }
    if ps.len()>0 {
        assert(edges(p,certs,ps.push(cp)) =~= edges(p,certs,ps).push(query(p,false,
            edge(certs[ps.len() as int-1],ps.last(),certs[ps.len() as int],cp))));
    }
}

pub open spec fn path_certs(chain:Seq<&[u8]>,leaf:Seq<u8>)->Seq<Seq<u8>> {
    chain.map(|_:int,b:&[u8]| b@).push(leaf)
}
pub open spec fn certs(v:doc::ParsedClaims)->Seq<Seq<u8>> {
    path_certs(v.cabundle@,v.certificate@)
}
pub open spec fn cose_check(key:Seq<u8>,protected:Seq<u8>,payload:Seq<u8>,signature:Seq<u8>)->history::Check {
    history::Check{key,message:doc::signing_bytes(protected,payload),signature}
}
pub open spec fn final_query<P:path::Primitives>(p:&P,e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)->Query {
    query(p,true,cose_check(path::point_bytes(v.certificate@,ps.last()),e.protected@,e.payload@,e.signature@))
}

pub open spec fn actual<P:path::Primitives>(p:&P,q:Query)->bool {
    &&& crate::p384_signature::valid(q.check.signature)
    &&& q.digest==P::sha384(q.check.message)
    &&& q.answer==p.signature_valid(q.check.key,q.digest,q.check.signature)
}
pub open spec fn actual_rows<P:path::Primitives>(p:&P,log:Seq<Query>)->bool {
    forall|i:int| 0<=i<log.len() ==> #[trigger] actual(p,log[i])
}
pub proof fn returned<P:path::Primitives>(p:&P,log:Seq<Query>,row:Query)
    requires actual_rows(p,log),actual(p,row),
    ensures actual_rows(p,log.push(row)),
{
    assert forall|i:int| 0<=i<log.push(row).len() implies #[trigger] actual(p,log.push(row)[i]) by {
        if i<log.len() {assert(log.push(row)[i]==log[i]);}
    }
}

pub open spec fn all_yes(log:Seq<Query>)->bool {
    forall|i:int| 0<=i<log.len() ==> #[trigger] log[i].answer
}
pub open spec fn passed_before_last(log:Seq<Query>)->bool {
    forall|i:int| 0<=i<log.len()-1 ==> #[trigger] log[i].answer
}
pub proof fn last_answer(before:Seq<Query>,after:Seq<Query>,row:Query,ok:bool)
    requires all_yes(before), after==before || after==before.push(row),
        ok ==> after==before.push(row) && row.answer,
    ensures passed_before_last(after), ok ==> all_yes(after),
{
    assert forall|i:int| 0<=i<after.len()-1 implies #[trigger] after[i].answer by {
        assert(before[i]==after[i]);
    }
    if ok {
        assert forall|i:int| 0<=i<after.len() implies #[trigger] after[i].answer by {
            if i<before.len() {assert(before[i]==after[i]);}
        }
    }
}

// Each nonempty observation has one envelope, one parsing of its payload and
// the profiles actually reached by this execution. The last call may fail.
pub open spec fn identified<P:path::Primitives>(p:&P,root:Seq<u8>,wire:Seq<u8>,log:Seq<Query>,ok:bool,
        e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)->bool {
    let cs=certs(v);
    let links=edges(p,cs,ps);
    let complete=links.push(final_query(p,e,v,ps));
    &&& cose::original_fields(wire,e) && att::parsed(e.payload@,v)
    &&& 1<=v.cabundle.len()<=16 && cs[0]==root && profiled(cs,ps)
    &&& prefix(log,links) || (ps.len()==cs.len() && log==complete)
    &&& ok ==> ps.len()==cs.len() && log==complete
}
pub open spec fn attempt<P:path::Primitives>(p:&P,root:Seq<u8>,wire:Seq<u8>,log:Seq<Query>,ok:bool)->bool {
    &&& actual_rows(p,log) && passed_before_last(log) && (ok ==> all_yes(log))
    &&& (!ok && log.len()==0) || exists|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        #[trigger] identified(p,root,wire,log,ok,e,v,ps)
}

pub open spec fn cut_counts(log:Seq<Query>,cut:int,nc:int,ns:int)->bool {
    &&& 0<=nc<=16 && 0<=ns<=1 && nc+ns==cut && cut<=17
    &&& forall|i:int| 0<=i<cut ==> #[trigger] log[i].cose==(i>=nc)
    &&& ns==1 ==> nc>=1
}

// State the cost and exact site order at every cut, even before a rejection.
pub proof fn prefix_cost<P:path::Primitives>(p:&P,root:Seq<u8>,wire:Seq<u8>,log:Seq<Query>,ok:bool,cut:int)
    requires attempt(p,root,wire,log,ok), 0<=cut<=log.len(),
    ensures exists|nc:int,ns:int| #[trigger] cut_counts(log,cut,nc,ns),
{
    if log.len()==0 {
        assert(cut_counts(log,cut,0,0));
    } else {
        let (e,v,ps)=choose|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
            identified(p,root,wire,log,ok,e,v,ps);
        let links=edges(p,certs(v),ps);
        let nc=if cut<=links.len(){cut}else{links.len() as int};
        let ns=cut-nc;
        assert forall|i:int| 0<=i<cut implies #[trigger] log[i].cose==(i>=nc) by {
            if i<links.len() {assert(log[i]==links[i]);} else {assert(log[i]==final_query(p,e,v,ps));}
        }
        assert(nc<=16);
        assert(ns<=1);
        assert(ns==1 ==> nc>=1);
        assert(cut_counts(log,cut,nc,ns));
    }
}

// This is the registry decision for the actual returned Boolean and exact preimage.
pub proof fn registry_step<K,P:att::Primitives>(p:&P,root:Seq<u8>,wire:Seq<u8>,log:Seq<Query>,ok:bool,
        i:int,id:spec_fn(Seq<u8>)->K,t:crate::signing_registry::Tables<K>)
    requires attempt(p,root,wire,log,ok), 0<=i<log.len(),
    ensures ({
        let row=log[i];
        crate::signing_registry::step(p,id,t,crate::signing_registry::Event::Verify(row.check)).missing
            ==(t.missing || (row.answer && t.monitored.contains(id(row.check.key))
                && !t.history.contains((id(row.check.key),row.check.message))))
    }),
{
    assert(actual(p,log[i]));
}

pub proof fn successful_history<P:att::Primitives>(p:&P,root:Seq<u8>,wire:Seq<u8>,log:Seq<Query>,
        e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)
    requires identified(p,root,wire,log,true,e,v,ps),
    ensures log.map(|_:int,q:Query| q.check)==history::calls(certs(v),ps,e),
        log.len()==v.cabundle.len()+1, 2<=log.len()<=17,
{
    signed::canonical(e.protected@,e.payload@);
    assert(log.map(|_:int,q:Query| q.check) =~= history::calls(certs(v),ps,e));
}
}
