use vstd::prelude::*;
use crate::{attestation_acceptance as att,attestation_document as doc,attestation_parser as cose,
    attestation_path as der,offer_qualification as qual,preimage,nitro_client::Initiator};
verus! {
pub open spec fn chain(v:doc::ParsedClaims)->Seq<Seq<u8>> {
    v.cabundle@.map(|_:int,b:&[u8]|b@)
}
pub open spec fn fixed_path<P:der::Primitives>(p:&P,root:Seq<u8>,leaf:Seq<u8>,cs:Seq<Seq<u8>>,
    low:u64,high:u64,key:Seq<u8>)->bool {
    low<=high && exists|ps:Seq<der::Profile>,lp:der::Profile|
        der::chain_profiles(p,root,cs,low,ps)
        && (forall|j:int|0<=j<cs.len() ==> der::current(#[trigger]ps[j],high))
        && der::certificate_profile(leaf,lp) && der::current(lp,low) && der::current(lp,high)
        && der::leaf(lp) && der::link(p,cs.last(),ps.last(),leaf,lp) && key==der::point_bytes(leaf,lp)
}
pub proof fn path_at<P:der::Primitives>(p:&P,root:Seq<u8>,leaf:Seq<u8>,cs:Seq<Seq<u8>>,
    low:u64,t:u64,high:u64,key:Seq<u8>)
    requires low<=t<=high,fixed_path(p,root,leaf,cs,low,high,key),
    ensures der::certified(p,root,leaf,cs,t,key),0<cs.len() && cs[0]==root,
{
    let (ps,lp)=choose|ps:Seq<der::Profile>,lp:der::Profile|der::chain_profiles(p,root,cs,low,ps)
        && (forall|j:int|0<=j<cs.len() ==> der::current(#[trigger]ps[j],high))
        && der::certificate_profile(leaf,lp) && der::current(lp,low) && der::current(lp,high)
        && der::leaf(lp) && der::link(p,cs.last(),ps.last(),leaf,lp) && key==der::point_bytes(leaf,lp);
    assert forall|j:int|0<=j<cs.len() implies der::certificate_profile(#[trigger]cs[j],ps[j])
        && der::current(ps[j],t) && der::ca(ps[j],cs.len() as int-j-1) by {
        assert(der::current(ps[j],low) && der::current(ps[j],high));
    }
    assert(der::chain_profiles(p,root,cs,t,ps));
    assert(der::chain_profiles(p,root,cs,t,ps) && der::certificate_profile(leaf,lp)
        && der::current(lp,t) && der::leaf(lp) && der::link(p,cs.last(),ps.last(),leaf,lp) && key==der::point_bytes(leaf,lp));
}
pub proof fn fresh_at(timestamp:u64,low:u64,t:u64,high:u64)
    requires low<=t<=high,att::fresh(timestamp,low),att::fresh(timestamp,high),
    ensures att::fresh(timestamp,t),
{}
pub open spec fn fixed<P:att::Primitives>(p:&P,root:Seq<u8>,bytes:Seq<u8>,low:u64,high:u64,out:&att::Accepted)->bool {
    exists|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(bytes,e) && att::parsed(e.payload@,v)
        && att::fresh(v.timestamp,low) && att::fresh(v.timestamp,high)
        && fixed_path(p,root,v.certificate@,chain(v),low,high,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && p.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data
}
pub proof fn authenticated_at<P:att::Primitives>(p:&P,root:Seq<u8>,bytes:Seq<u8>,low:u64,t:u64,high:u64,out:&att::Accepted)
    requires low<=t<=high,fixed(p,root,bytes,low,high,out),
    ensures att::authenticated(p,root,bytes,t,out),
{
    let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(bytes,e) && att::parsed(e.payload@,v)
        && att::fresh(v.timestamp,low) && att::fresh(v.timestamp,high)
        && fixed_path(p,root,v.certificate@,chain(v),low,high,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && p.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data;
    fresh_at(v.timestamp,low,t,high);
    path_at(p,root,v.certificate@,chain(v),low,t,high,key);
    assert(cose::original_fields(bytes,e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
        && der::certified(p,root,v.certificate@,chain(v),t,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && p.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data);
}
pub open spec fn ordered(samples:Seq<u64>)->bool {
    forall|i:int|0<=i && i+1<samples.len() ==> #[trigger] samples[i] <= samples[i+1]
}
proof fn ordered_read(samples:Seq<u64>,i:int,j:int)
    requires ordered(samples),0<=i<=j<samples.len(),ensures samples[i]<=samples[j],decreases j-i,
{
    if i<j {ordered_read(samples,i,j-1);assert(samples[j-1]<=samples[j]);}
}
// The three readings are from a single sequence of seconds on a common clock with monotone readings.
pub proof fn bracketed_read<P:att::Primitives>(p:&P,root:Seq<u8>,bytes:Seq<u8>,samples:Seq<u64>,
    before:int,native:int,after:int,out:&att::Accepted)
    requires 0<=before<=native<=after<samples.len(),ordered(samples),
        fixed(p,root,bytes,samples[before],samples[after],out),
    ensures att::authenticated(p,root,bytes,samples[native],out),
{
    ordered_read(samples,before,native);ordered_read(samples,native,after);
    authenticated_at(p,root,bytes,samples[before],samples[native],samples[after],out);
}
// #324's clock wrapper delegates all cryptographic predicates to its unchanged inner authority.
pub proof fn retimed_path<P:att::Primitives>(a:&qual::AtTime<P>,b:&qual::AtTime<P>,leaf:Seq<u8>,
    cs:Seq<Seq<u8>>,t:u64,key:Seq<u8>)
    requires a.primitives==b.primitives,der::certified(a,qual::AWS@,leaf,cs,t,key),
    ensures der::certified(b,qual::AWS@,leaf,cs,t,key),
{
    let (ps,lp)=choose|ps:Seq<der::Profile>,lp:der::Profile|der::chain_profiles(a,qual::AWS@,cs,t,ps)
        && der::certificate_profile(leaf,lp) && der::current(lp,t) && der::leaf(lp)
        && der::link(a,cs.last(),ps.last(),leaf,lp) && key==der::point_bytes(leaf,lp);
    assert forall|j:int|1<=j<cs.len() implies der::link(b,cs[j-1],ps[j-1],#[trigger]cs[j],ps[j]) by {
        assert(der::link(a,cs[j-1],ps[j-1],cs[j],ps[j]));
    }
    assert(der::chain_profiles(b,qual::AWS@,cs,t,ps) && der::certificate_profile(leaf,lp)
        && der::current(lp,t) && der::leaf(lp) && der::link(b,cs.last(),ps.last(),leaf,lp) && key==der::point_bytes(leaf,lp));
}
// The receipt argument selects the existing #324 predicate's exact key, challenge and second.
// The returned typed fields must equal the application measurement and binding at that call.
pub proof fn qualified_at<P:att::Primitives,N:Initiator>(p:&qual::AtTime<P>,r:&qual::Receipt,wire:Seq<u8>,
    low:u64,high:u64,pcrs:[[u8;48];3],deployment:[[u8;32];4],out:&att::Accepted)
    requires low<=r.verification_time<=high,
        fixed(p,qual::AWS@,wire.skip(176),low,high,out),
        out.measurement()==P::sha256(att::measurement_bytes(pcrs)),
        out.report_data()==N::digest(preimage::binding_input(&r.challenge,&r.responder_key,
            &N::digest(preimage::deployment_input(&deployment)))),
    ensures qual::witness::<P,N>(&qual::AtTime{primitives:p.primitives,instant:r.verification_time},r,wire,pcrs,deployment),
{
    let t=r.verification_time;let bytes=wire.skip(176);
    authenticated_at(p,qual::AWS@,bytes,low,t,high,out);
    let (e,v,key)=choose|e:cose::Envelope,v:doc::ParsedClaims,key:Seq<u8>|
        cose::original_fields(bytes,e) && att::parsed(e.payload@,v) && att::fresh(v.timestamp,t)
        && der::certified(p,qual::AWS@,v.certificate@,chain(v),t,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && p.primitives.signature_valid(key,P::sha384(doc::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==P::sha256(att::measurement_bytes(v.pcrs)) && out.report_data()==v.report_data;
    assert(der::certified(p,qual::AWS@,v.certificate@,chain(v),t,key));
    assert(chain(v).len()>0 && chain(v)[0]==qual::AWS@);
    qual::pcr_injective(v.pcrs,pcrs);
    let native_time=qual::AtTime{primitives:p.primitives,instant:t};
    retimed_path(p,&native_time,v.certificate@,chain(v),t,key);
    assert(qual::witness::<P,N>(&native_time,r,wire,pcrs,deployment));
}
}
