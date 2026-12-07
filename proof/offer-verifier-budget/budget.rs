use vstd::prelude::*;
use crate::{attestation_der as der, attestation_parser as cose, attestation_path as path,
    client_cose_signature as signed};
verus! {

// Definite-length CBOR may be nonminimal. Its actual width still bounds the
// minimal width used when the same payload goes into the signing structure.
proof fn header_space(bytes:Seq<u8>,at:int,major:int,value:int,next:int)
    requires cose::header(bytes,at,major,value,next),
    ensures next-at >= if value<24 { 1int } else if value<256 { 2int } else { 3int },
{
    if next-at==2 && value>=256 {
        assert(cose::width(bytes[at] as int%32)==1);
        reveal_with_fuel(cose::be,2);
    }
}
pub proof fn report_limit(wire:Seq<u8>,e:cose::Envelope)
    requires cose::original_fields(wire,e),
    ensures signed::message(e.protected@,e.payload@).len()+87<=wire.len(),
        signed::message(e.protected@,e.payload@).len()<=16297,
{
    let l=e.layout@;
    let n=e.payload@.len() as int;
    header_space(wire,l.payload_head as int,2,n,l.payload_start as int);
    header_space(wire,l.signature_head as int,2,96,l.signature_start as int);
    signed::canonical(e.protected@,e.payload@);
}
pub proof fn certificate_limit(bytes:Seq<u8>,p:path::Profile)
    requires path::certificate_profile(bytes,p),
    ensures path::tbs_bytes(bytes,p).len()<=der::MAX_CERTIFICATE, der::MAX_CERTIFICATE==1024,
{
    reveal(path::certificate_profile);
}

pub struct Dispatch {pub attempt:nat, pub report:bool, pub message:Seq<u8>}
pub open spec fn count(es:Seq<Dispatch>,pred:spec_fn(Dispatch)->bool)->nat
    decreases es.len(),
{
    if es.len()==0 {0} else {count(es.drop_last(),pred)+ if pred(es.last()) {1nat} else {0nat}}
}
pub open spec fn volume(es:Seq<Dispatch>)->nat
    decreases es.len(),
{
    if es.len()==0 {0} else {volume(es.drop_last())+es.last().message.len()}
}
pub open spec fn per_attempt(es:Seq<Dispatch>,id:nat,report:bool)->nat {
    count(es,|d:Dispatch| d.attempt==id && d.report==report)
}
pub open spec fn through(es:Seq<Dispatch>,started:nat,report:bool)->nat {
    count(es,|d:Dispatch| d.attempt<started && d.report==report)
}
proof fn partition(es:Seq<Dispatch>,id:nat,report:bool)
    ensures through(es,id+1,report)==through(es,id,report)+per_attempt(es,id,report),
    decreases es.len(),
{
    if es.len()>0 {partition(es.drop_last(),id,report);}
}
proof fn attempts(es:Seq<Dispatch>,started:nat,report:bool,limit:nat)
    requires forall|i:nat| i<started ==> #[trigger] per_attempt(es,i,report)<=limit,
    ensures through(es,started,report)<=started*limit,
    decreases started,
{
    if started>0 {
        let last=(started-1) as nat;
        attempts(es,last,report,limit);
        partition(es,last,report);
        assert(started*limit==last*limit+limit) by(nonlinear_arith) requires started==last+1;
    } else {
        empty_class(es,report);
    }
}
proof fn empty_class(es:Seq<Dispatch>,report:bool)
    ensures through(es,0,report)==0, decreases es.len(),
{
    if es.len()>0 {empty_class(es.drop_last(),report);}
}
proof fn inputs(es:Seq<Dispatch>,started:nat)
    requires forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].attempt<started
            && es[j].message.len()<=if es[j].report {16297int} else {1024int},
    ensures es.len()==through(es,started,true)+through(es,started,false),
        volume(es)<=16297*through(es,started,true)+1024*through(es,started,false),
    decreases es.len(),
{
    if es.len()>0 {inputs(es.drop_last(),started);}
}

// An attempt is counted on entry. It may still be in flight, reject before its
// first check or accept. Other attempts may run between any two dispatches.
pub proof fn query_budget(es:Seq<Dispatch>,started:nat)
    requires forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].attempt<started
            && es[j].message.len()<=if es[j].report {16297int} else {1024int},
        forall|i:nat| i<started ==> #[trigger] per_attempt(es,i,false)<=16,
        forall|i:nat| i<started ==> #[trigger] per_attempt(es,i,true)<=1,
    ensures es.len()<=17*started, volume(es)<=32681*started,
        forall|j:int| 0<=j<es.len() ==> #[trigger] es[j].message.len()<=16297,
{
    attempts(es,started,false,16);
    attempts(es,started,true,1);
    inputs(es,started);
    assert forall|j:int| 0<=j<es.len() implies #[trigger] es[j].message.len()<=16297 by {
        assert(es[j].attempt<started);
        assert(es[j].message.len()<=if es[j].report {16297int} else {1024int});
    }
}
}
