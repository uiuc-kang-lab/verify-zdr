// Public byte conditions necessary for the production Nitro authority to return claims.
use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_parser as cose,
    attestation_document as doc, nitro_client as nitro, p384_signature as sig, client};

verus! {
pub open spec fn has_document(payload:Seq<u8>)->bool {
    exists|first:int, entries:Seq<doc::Entry>| doc::document(payload,first,entries)
}

pub open spec fn possible(bytes:Seq<u8>)->bool {
    exists|l:cose::Layout| #[trigger] cose::valid_layout(bytes,l)
        && has_document(bytes.subrange(l.payload_start as int,l.signature_head as int))
        && sig::valid(bytes.skip(bytes.len() as int-96))
}

pub proof fn necessary<A:nitro::Authority>(bytes:Seq<u8>,c:client::Claims)
    requires nitro::authenticated::<A>(bytes,c),
    ensures possible(bytes),
{
    let (a,t,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),bytes,t,&out) && nitro::maps(&out,c);
    let (e,v)=choose|e:cose::Envelope,v:doc::ParsedClaims|
        #[trigger] cose::original_fields(bytes,e) && #[trigger] att::parsed(e.payload@,v)
        && sig::valid(e.signature@);
    assert(has_document(e.payload@));
    assert(cose::valid_layout(bytes,e.layout@));
    assert(e.signature@ == bytes.skip(bytes.len() as int-96));
}

// Every accepted layout selects the same original payload, including when the
// envelope has an optional tag or a non-minimal definite length encoding.
proof fn same_payload(b:Seq<u8>,x:cose::Layout,y:cose::Layout)
    requires cose::valid_layout(b,x), cose::valid_layout(b,y),
    ensures x.payload_start==y.payload_start, x.signature_head==y.signature_head,
{
    assert(x.array==y.array);
    assert(x.protected_head==y.protected_head);
    assert(x.protected_start==y.protected_start);
    assert(x.payload_head==y.payload_head);
}

// On complete evidence this classifier needs no authority, clock, key or digest.
pub fn check(bytes:&[u8])->(ok:bool)
    ensures ok==possible(bytes@),
{
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return false};
    proof {
        if possible(bytes@) {
            let l=choose|l:cose::Layout| #[trigger] cose::valid_layout(bytes@,l)
                && has_document(bytes@.subrange(l.payload_start as int,l.signature_head as int))
                && sig::valid(bytes@.skip(bytes@.len() as int-96));
            same_payload(bytes@,e.layout@,l);
        }
    }
    if doc::parse(e.payload).is_none() {return false;}
    crate::p384_signature::valid_representation(e.signature)
}
}

verus! {
pub open spec fn carries(bytes:Seq<u8>,data:[u8;32])->bool {
    exists|l:cose::Layout| #[trigger] cose::valid_layout(bytes,l)
        && doc::report_field(bytes.subrange(l.payload_start as int,l.signature_head as int),data)
}

pub proof fn claims_report<A:nitro::Authority>(bytes:Seq<u8>,c:client::Claims)
    requires nitro::authenticated::<A>(bytes,c),
    ensures carries(bytes,c.binding),
{
    let (a,t,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),bytes,t,&out) && nitro::maps(&out,c);
    let (e,v)=choose|e:cose::Envelope,v:doc::ParsedClaims|
        #[trigger] cose::original_fields(bytes,e) && #[trigger] att::parsed(e.payload@,v)
        && out.report_data()==v.report_data;
    assert(doc::report_field(e.payload@,c.binding));
    assert(cose::valid_layout(bytes,e.layout@));
}

pub fn public_report(bytes:&[u8])->(out:Option<[u8;32]>)
    ensures forall|b:[u8;32]| #[trigger] carries(bytes@,b) == (out==Some(b)),
{
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return None};
    let result=doc::public_report(e.payload);
    proof {
        assert forall|b:[u8;32]| #[trigger] carries(bytes@,b) implies result==Some(b) by {
            let l=choose|l:cose::Layout| #[trigger] cose::valid_layout(bytes@,l)
                && doc::report_field(bytes@.subrange(l.payload_start as int,l.signature_head as int),b);
            same_payload(bytes@,e.layout@,l);
        }
        if let Some(b)=result {
            assert(doc::report_field(e.payload@,b));
            assert(cose::valid_layout(bytes@,e.layout@));
            assert(carries(bytes@,b));
        }
    }
    result
}
}

verus! {
// The same public digest functions and original offer slices as client::approve.
pub fn binding_matches<P:client::Primitives>(wire:&[u8],nonce:&[u8;32])->(ok:bool)
    ensures ok==(crate::offer::valid(wire@) && carries(wire@.skip(176),
        client::wire_binding::<P>(wire@,nonce))),
{
    let o=match crate::offer::decode(wire) {Some(o)=>o,None=>return false};
    let deployment=P::sha256(&crate::preimage::deployment(&o.deployment));
    let expected=P::sha256(&crate::preimage::binding(nonce,&o.key,&deployment));
    proof {
        assert(crate::preimage::deployment_input(&o.deployment) =~=
            crate::preimage::DEPLOYMENT@ + wire@.subrange(36,164));
        assert(expected==client::wire_binding::<P>(wire@,nonce));
        assert(o.evidence@ == wire@.skip(176));
    }
    let field=public_report(o.evidence);
    proof {
        assert(carries(o.evidence@,expected) == (field==Some(expected)));
    }
    let data=match field {Some(b)=>b,None=>return false};
    let ok=crate::same_digest(&data,&expected);
    proof {
        assert(ok==(data@==expected@));
        if ok { assert(data =~= expected); }
        assert(ok==(field==Some(expected)));
    }
    ok
}
}

verus! {
pub open spec fn encoded_pcrs(bytes:Seq<u8>,p:[[u8;48];3])->bool {
    exists|l:cose::Layout| #[trigger] cose::valid_layout(bytes,l)
        && doc::pcr_fields(bytes.subrange(l.payload_start as int,l.signature_head as int),p)
}

pub proof fn claims_measurement<A:nitro::Authority>(bytes:Seq<u8>,c:client::Claims)->(p:[[u8;48];3])
    requires nitro::authenticated::<A>(bytes,c),
    ensures encoded_pcrs(bytes,p),c.measurement@==A::sha256(att::measurement_bytes(p))@,
        c.platform@==b"aws-nitro-enclaves-v1"@,!c.debug,c.tcb is AwsManaged,
{
    let (a,t,out)=choose|a:A,t:u64,out:att::Accepted|
        #[trigger] att::authenticated(&a,A::trust_root(),bytes,t,&out) && nitro::maps(&out,c);
    let (e,v)=choose|e:cose::Envelope,v:doc::ParsedClaims|
        #[trigger] cose::original_fields(bytes,e) && #[trigger] att::parsed(e.payload@,v)
        && out.measurement()==A::sha256(att::measurement_bytes(v.pcrs));
    assert(doc::pcr_fields(e.payload@,v.pcrs));
    assert(cose::valid_layout(bytes,e.layout@));
    v.pcrs
}

pub fn public_pcrs(bytes:&[u8])->(out:Option<[[u8;48];3]>)
    ensures forall|p:[[u8;48];3]| #[trigger] encoded_pcrs(bytes@,p) == (out==Some(p)),
{
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return None};
    let result=doc::public_pcrs(e.payload);
    proof {
        assert forall|p:[[u8;48];3]| #[trigger] encoded_pcrs(bytes@,p) implies result==Some(p) by {
            let l=choose|l:cose::Layout| #[trigger] cose::valid_layout(bytes@,l)
                && doc::pcr_fields(bytes@.subrange(l.payload_start as int,l.signature_head as int),p);
            same_payload(bytes@,e.layout@,l);
        }
        if let Some(p)=result {
            assert(doc::pcr_fields(e.payload@,p));
            assert(cose::valid_layout(bytes@,e.layout@));
            assert(encoded_pcrs(bytes@,p));
        }
    }
    result
}

// A checker for the policy decision on a decoded offer. Every authenticated
// candidate on these public bytes must give the same policy outcome.
pub fn policy_matches<A:nitro::Authority,N:nitro::Initiator>(a:&A,wire:&[u8],nonce:&[u8;32],
    expected:crate::policy::Policy)->(ok:bool)
    requires crate::offer::valid(wire@),
    ensures !client::policy_outcome::<nitro::Attested<A,N>>(wire@,expected,nonce,!ok),
{
    let offer=match crate::offer::decode(wire) {Some(o)=>o,None=>return false};
    let fields=public_pcrs(offer.evidence);
    let report=public_report(offer.evidence);
    let dep=N::sha256(&crate::preimage::deployment(&offer.deployment));
    let binding=N::sha256(&crate::preimage::binding(nonce,&offer.key,&dep));
    proof {
        assert(crate::preimage::deployment_input(&offer.deployment) =~=
            crate::preimage::DEPLOYMENT@ + wire@.subrange(36,164));
        assert(binding==client::wire_binding::<nitro::Attested<A,N>>(wire@,nonce));
        assert(offer.evidence@ == wire@.skip(176));
        assert forall|c:client::Claims| #[trigger] nitro::authenticated::<A>(wire@.skip(176),c) implies
            fields is Some && report==Some(c.binding)
            && c.measurement@==A::sha256(att::measurement_bytes(fields->Some_0))@
            && c.platform@==b"aws-nitro-enclaves-v1"@ && !c.debug && c.tcb is AwsManaged by {
            let p=claims_measurement::<A>(wire@.skip(176),c);
            assert(fields==Some(p));
            claims_report::<A>(wire@.skip(176),c);
        }
    }
    let p=match fields {Some(p)=>p,None=>return false};
    let data=match report {Some(b)=>b,None=>return false};
    let digest=a.hash256(&att::measurement_preimage(&p));
    let verdict=crate::policy::check(expected,&offer.deployment,crate::policy::Evidence {
        platform:b"aws-nitro-enclaves-v1",measurement:&digest,debug:false,application_enclave:false,
        tcb:crate::policy::Tcb::AwsManaged,binding:&data},&binding);
    proof {
        client::deployment_agreement(wire@,offer,expected);
    }
    verdict.is_ok()
}
}
