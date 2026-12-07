use vstd::prelude::*;
use crate::{attestation_acceptance as att, attestation_document as doc, attestation_parser as cose,
    attestation_path as path, client, nitro_client::{self, Authority, Attested, Initiator},
    offer_qualification as qual, offer_verifier_queries as source, policy, preimage};

verus! {
// The parser, path verification, signed message and accepted outputs are tied to
// the same e, v and ps at the return that constructs this Accepted value.
pub open spec fn same_document<P:att::Primitives>(p:&P,root:Seq<u8>,evidence:Seq<u8>,now:u64,
        log:Seq<source::Query>,out:&att::Accepted,e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)->bool {
    &&& source::identified(p,root,evidence,log,true,e,v,ps)
    &&& att::fresh(v.timestamp,now)
    &&& path::certified(p,root,v.certificate@,v.cabundle@.map(|_:int,b:&[u8]|b@),now,path::point_bytes(v.certificate@,ps.last()))
    &&& out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data
}
pub open spec fn returned<P:att::Primitives>(p:&P,root:Seq<u8>,evidence:Seq<u8>,now:u64,
        log:Seq<source::Query>,out:&att::Accepted)->bool {
    source::attempt(p,root,evidence,log,true) &&
        (exists|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
            #[trigger] same_document(p,root,evidence,now,log,out,e,v,ps))
}
pub open spec fn from_claims<P:att::Primitives>(p:&P,root:Seq<u8>,evidence:Seq<u8>,now:u64,
        log:Seq<source::Query>,claims:client::Claims)->bool {
    exists|out:att::Accepted| #[trigger] returned(p,root,evidence,now,log,&out) && nitro_client::maps(&out,claims)
}

pub open spec fn occurrence<A:Authority,N:Initiator>(a:&A,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],
        approval:client::Approval,now:u64,log:Seq<source::Query>,
        e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>)->bool {
    let evidence=wire.skip(176);
    &&& client::approval_matches::<Attested<A,N>>(expected,wire,nonce,approval)
    &&& a.clock_result(now) && source::attempt(a,A::trust_root(),evidence,log,true)
    &&& source::identified(a,A::trust_root(),evidence,log,true,e,v,ps)
    &&& exists|out:att::Accepted| #[trigger] same_document(a,A::trust_root(),evidence,now,log,&out,e,v,ps)
            && nitro_client::maps(&out,approval.claims)
    &&& v.report_data==approval.binding && approval.claims.binding==v.report_data
    &&& v.report_data==N::digest(preimage::binding_input(nonce,&approval.key,
            &N::digest(preimage::deployment_input(&approval.deployment))))
    &&& approval.claims.measurement@==A::sha256(att::measurement_bytes(v.pcrs))@
    &&& expected.measurement@==approval.claims.measurement@
}
pub open spec fn approved<A:Authority,N:Initiator>(a:&A,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],
        approval:client::Approval,now:u64,log:Seq<source::Query>)->bool {
    exists|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        #[trigger] occurrence::<A,N>(a,expected,wire,nonce,approval,now,log,e,v,ps)
}
pub proof fn bind_approval<A:Authority,N:Initiator>(a:&A,expected:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],
        approval:client::Approval,now:u64,log:Seq<source::Query>)
    requires client::approval_matches::<Attested<A,N>>(expected,wire,nonce,approval),
        a.clock_result(now), from_claims(a,A::trust_root(),wire.skip(176),now,log,approval.claims),
    ensures approved::<A,N>(a,expected,wire,nonce,approval,now,log),
{
    let input=wire.skip(176);
    let out=choose|out:att::Accepted| #[trigger] returned(a,A::trust_root(),input,now,log,&out)
        && nitro_client::maps(&out,approval.claims);
    let (e,v,ps)=choose|e:cose::Envelope,v:doc::ParsedClaims,ps:Seq<path::Profile>|
        same_document(a,A::trust_root(),input,now,log,&out,e,v,ps);
    assert(source::identified(a,A::trust_root(),input,log,true,e,v,ps));
    assert(exists|out:att::Accepted| #[trigger] same_document(a,A::trust_root(),input,now,log,&out,e,v,ps)
        && nitro_client::maps(&out,approval.claims));
    assert(approval.claims.binding@ == v.report_data@);
    assert(approval.claims.binding =~= v.report_data);
    assert(approval.binding =~= v.report_data);
    assert(v.report_data==N::digest(preimage::binding_input(nonce,&approval.key,
        &N::digest(preimage::deployment_input(&approval.deployment)))));
    assert(approval.claims.measurement@==A::sha256(att::measurement_bytes(v.pcrs))@);
    assert(expected.measurement@==approval.claims.measurement@);
    assert(occurrence::<A,N>(a,expected,wire,nonce,approval,now,log,e,v,ps));
}
pub open spec fn qualified<P:att::Primitives,N:Initiator>(a:&qual::AtTime<P>,r:&qual::Receipt,wire:Seq<u8>,
        pcrs:&[[u8;48];3],deployment:&[[u8;32];4],log:Seq<source::Query>)->bool {
    let measurement=P::sha256(att::measurement_bytes(*pcrs));
    let expected=policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&measurement,deployment};
    exists|approval:client::Approval| #[trigger] approved::<qual::AtTime<P>,N>(a,expected,wire,&r.challenge,
        approval,r.verification_time,log) && r.verification_time==a.instant && approval.key==r.responder_key
        && approval.deployment@==deployment@ && approval.max_request==r.max_request_bytes && approval.max_response==r.max_response_bytes
}
}
