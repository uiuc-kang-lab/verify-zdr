use vstd::prelude::*;
use crate::{attestation_parser as cose, client_cose_signature as signed, offer_signing_history as h};

verus! {
// Each report row retains the original envelope of an issuance and its epoch.
// Other signing oracles must also appear in a complete record of this key.
pub enum Input<'a,E> {
    Report(E, Seq<u8>, cose::Envelope<'a>),
    Certificate(Seq<u8>),
    Other(Seq<u8>),
}
pub struct Row<'a,K,E> {pub signer:K, pub input:Input<'a,E>}

pub open spec fn message<'a,E>(input:Input<'a,E>)->Seq<u8> {
    match input {
        Input::Report(_,_,e)=>signed::message(e.protected@,e.payload@),
        Input::Certificate(m) | Input::Other(m)=>m,
    }
}
pub open spec fn project<'a,K,E>(rows:Seq<Row<'a,K,E>>)->Seq<h::Entry<K>> {
    rows.map(|_:int,r:Row<'a,K,E>| h::Entry{signer:r.signer,message:message(r.input)})
}
pub open spec fn well_formed<'a,E>(input:Input<'a,E>)->bool {
    match input {
        Input::Report(_,bytes,e)=>cose::original_fields(bytes,e),
        Input::Certificate(m)=>m.len()>0 && m[0]==0x30u8,
        Input::Other(_)=>true,
    }
}

// In the admitted length range the canonical Sig_structure size is strictly
// increasing in payload size, including both CBOR header-width transitions.
pub proof fn same_signed_fields(p:Seq<u8>,a:Seq<u8>,q:Seq<u8>,b:Seq<u8>)
    requires p.len()==4, q.len()==4, a.len()<=16384, b.len()<=16384,
        signed::message(p,a)==signed::message(q,b),
    ensures a==b, p==q,
{
    signed::canonical(p,a);signed::canonical(q,b);
    assert(a.len()==b.len());
    let x=signed::message(p,a);
    let y=signed::message(q,b);
    assert(x.subrange(13,17) =~= p);
    assert(y.subrange(13,17) =~= q);
    assert(x.skip(x.len() as int-a.len() as int) =~= a);
    assert(y.skip(y.len() as int-b.len() as int) =~= b);
}

pub open spec fn explains<'a,E>(input:Input<'a,E>,approved:cose::Envelope)->bool {
    match input {
        Input::Report(_,bytes,e)=>cose::original_fields(bytes,e)
            && e.protected@==approved.protected@ && e.payload@==approved.payload@,
        Input::Certificate(_)=>false,
        Input::Other(m)=>m==signed::message(approved.protected@,approved.payload@),
    }
}

// Applies to the recorded leaf check of the approved-offer chain. Every
// earlier matching query is classified, including legal repeated signings.
pub proof fn recorded_report<'a,K,E>(rows:Seq<Row<'a,K,E>>,cut:int,identity:spec_fn(Seq<u8>)->K,
    leaf:h::Check,wire:Seq<u8>,e:cose::Envelope)
    requires 0<=cut<=rows.len(), cose::original_fields(wire.skip(176),e),
        leaf.message==signed::message(e.protected@,e.payload@),leaf.signature==e.signature@,
        h::recorded(project(rows),cut,identity,leaf),
        forall|j:int| 0<=j<cut ==> well_formed(#[trigger] rows[j].input),
    ensures exists|j:int| 0<=j<cut && #[trigger] rows[j].signer==identity(leaf.key) && explains(rows[j].input,e),
        forall|j:int| 0<=j<cut && #[trigger] rows[j].signer==identity(leaf.key)
            && message(rows[j].input)==leaf.message ==> explains(rows[j].input,e),
{
    signed::canonical(e.protected@,e.payload@);
    assert(leaf.message[0]==0x84u8);
    assert forall|j:int| 0<=j<cut && #[trigger] rows[j].signer==identity(leaf.key)
        && message(rows[j].input)==leaf.message implies explains(rows[j].input,e) by {
        assert(well_formed(rows[j].input));
        match rows[j].input {
            Input::Report(_,_,original)=>same_signed_fields(original.protected@,original.payload@,e.protected@,e.payload@),
            _=>{},
        }
    }
    let j=choose|j:int| 0<=j<cut && #[trigger] project(rows)[j].signer==identity(leaf.key)
        && project(rows)[j].message==leaf.message;
    assert(project(rows)[j]==h::Entry{signer:rows[j].signer,message:message(rows[j].input)});
    assert(explains(rows[j].input,e));
}

pub open spec fn linked<'a,K,E>(rows:Seq<Row<'a,K,E>>, cut:int, id:spec_fn(Seq<u8>)->K,
    trusted:Set<K>, p:&impl crate::attestation_acceptance::Primitives,
    checks:Seq<h::Check>,e:cose::Envelope)->bool {
    ||| exists|i:int| #[trigger] h::first_break(p,trusted,project(rows),cut,id,checks,i)
    ||| exists|j:int| 0<=j<cut && #[trigger] rows[j].signer==id(checks.last().key) && explains(rows[j].input,e)
}

pub proof fn approved_report<'a,K,E,P:crate::attestation_acceptance::Primitives,N:crate::nitro_client::Initiator>(
    a:&crate::offer_qualification::AtTime<P>, r:&crate::offer_qualification::Receipt, wire:Seq<u8>,
    pcrs:[[u8;48];3], deployment:[[u8;32];4], rows:Seq<Row<'a,K,E>>, cut:int,
    id:spec_fn(Seq<u8>)->K, trusted:Set<K>)
    requires crate::offer_qualification::witness::<P,N>(a,r,wire,pcrs,deployment), 0<=cut<=rows.len(),
        forall|j:int| 0<=j<cut ==> well_formed(#[trigger] rows[j].input),
    ensures exists|e:cose::Envelope,v:crate::attestation_document::ParsedClaims,ps:Seq<crate::attestation_path::Profile>|
        #[trigger] h::offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,trusted,project(rows),cut,id,e,v,ps)
        && ({
            let checks=h::calls(v.cabundle@.map(|_:int,b:&[u8]| b@).push(v.certificate@),ps,e);
            trusted.contains(id(checks[0].key)) ==> linked(rows,cut,id,trusted,&a.primitives,checks,e)
        }),
{
    let log=project(rows);
    h::approved_offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,trusted,log,cut,id);
    let (e,v,ps)=choose|e:cose::Envelope,v:crate::attestation_document::ParsedClaims,ps:Seq<crate::attestation_path::Profile>|
        #[trigger] h::offer_origin::<K,P,N>(a,r,wire,pcrs,deployment,trusted,log,cut,id,e,v,ps);
    let checks=h::calls(v.cabundle@.map(|_:int,b:&[u8]| b@).push(v.certificate@),ps,e);
    if trusted.contains(id(checks[0].key)) {
        assert(h::anchored(&a.primitives,trusted,log,cut,id,checks));
        if h::prefix_logged(log,cut,id,checks,checks.len() as int) {
            let k=checks.len() as int-1;
            assert(h::recorded(log,cut,id,checks[k]));
            recorded_report(rows,cut,id,checks[k],wire,e);
        }
        assert(linked(rows,cut,id,trusted,&a.primitives,checks,e));
    }
}
}
