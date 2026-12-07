//! Checked orchestration from original evidence bytes to the Nitro profile.
//!
//! DER/CBOR parsing, freshness, restricted certificate paths, signature-input
//! construction and output mapping are executable verified code. Cryptographic
//! arithmetic remains a separately named primitive contract; this is not a
//! proof of OpenSSL point decoding or SHA/ECDSA implementations.
use vstd::prelude::*;
use crate::{attestation_parser as cose,attestation_document as document,attestation_path as path,policy};

verus! {
pub trait Primitives:path::Primitives {
    spec fn sha256(bytes:Seq<u8>)->[u8;32];
    fn hash256(&self,bytes:&[u8])->(digest:[u8;32])
        ensures digest==Self::sha256(bytes@);
}

pub open spec fn domain()->Seq<u8> {b"confined-nitro/pcr012/v1\0"@}
pub open spec fn measurement_bytes(pcrs:[[u8;48];3])->Seq<u8> {
    domain()+pcrs@[0]@+pcrs@[1]@+pcrs@[2]@
}
pub fn measurement_preimage(pcrs:&[[u8;48];3])->(out:[u8;169])
    ensures out@==measurement_bytes(*pcrs),
{
    let mut out=[0u8;169];
    let domain=b"confined-nitro/pcr012/v1\0";
    let mut i=0usize;
    while i<25
        invariant i<=25,forall|j:int| 0<=j<i ==> out@[j]==domain@[j],
        decreases 25-i,
    {out[i]=domain[i];i+=1;}
    let mut k=0usize;
    while k<3
        invariant k<=3, out@.subrange(0,25)==domain@,
            forall|p:int,j:int| 0<=p<k && 0<=j<48 ==> out@[25+p*48+j]==pcrs@[p]@[j],
        decreases 3-k,
    {
        let mut j=0usize;
        while j<48
            invariant k<3,j<=48,out@.subrange(0,25)==domain@,
                forall|p:int,n:int| 0<=p<k && 0<=n<48 ==> out@[25+p*48+n]==pcrs@[p]@[n],
                forall|n:int| 0<=n<j ==> out@[25+k*48+n]==pcrs@[k as int]@[n],
            decreases 48-j,
        {out[25+k*48+j]=pcrs[k][j];j+=1;}
        k+=1;
    }
    proof {assert(out@ =~= measurement_bytes(*pcrs));}
    out
}

#[derive(Debug,PartialEq,Eq)]
pub enum Rejection {Envelope,Document,Freshness,Path(path::Rejection),SigningBytes,Hash,Signature}
fn signing_digest<P:Primitives>(p:&P,protected:&[u8],payload:&[u8])->(result:Result<[u8;48],Rejection>)
    ensures match result {Ok(d)=>d==P::sha384(document::signing_bytes(protected@,payload@)),Err(_)=>true},
{
    let signed=match document::signature_structure(protected,payload) {Some(b)=>b,None=>return Err(Rejection::SigningBytes)};
    let digest=match p.hash384(&signed) {Some(d)=>d,None=>return Err(Rejection::Hash)};
    Ok(digest)
}
fn authenticate_signature<P:Primitives>(p:&P,point:&[u8],protected:&[u8],payload:&[u8],signature:&[u8])
    ->(result:Result<(),Rejection>)
    requires signature@.len()==96,
    ensures result is Ok ==> crate::p384_signature::valid(signature@) && p.signature_valid(point@,P::sha384(document::signing_bytes(protected@,payload@)),signature@),
{
    let digest=match signing_digest(p,protected,payload) {Ok(d)=>d,Err(e)=>return Err(e)};
    if !crate::p384_signature::verify(p,point,&digest,signature) {return Err(Rejection::Signature);}
    Ok(())
}
fn measurement_digest<P:Primitives>(p:&P,pcrs:&[[u8;48];3])->(out:[u8;32])
    ensures out==P::sha256(measurement_bytes(*pcrs)),
{p.hash256(&measurement_preimage(pcrs))}

/// Only checked verification can construct this value. Its borrowed policy
/// view supplies the fixed Nitro metadata, avoiding caller-selected labels.
pub struct Accepted {measurement:[u8;32],report_data:[u8;32]}
fn accepted(measurement:[u8;32],report_data:&[u8;32])->(out:Accepted)
    ensures out.measurement()==measurement,out.report_data()==*report_data,
{Accepted{measurement,report_data:*report_data}}
impl Accepted {
    pub closed spec fn measurement(&self)->[u8;32] {self.measurement}
    pub closed spec fn report_data(&self)->[u8;32] {self.report_data}
    pub fn evidence(&self)->(out:policy::Evidence<'_>)
        ensures out.platform@==b"aws-nitro-enclaves-v1"@,
            out.measurement@==self.measurement()@,
            !out.debug && !out.application_enclave && out.tcb is AwsManaged,
            out.binding@==self.report_data()@,
    {policy::Evidence{platform:b"aws-nitro-enclaves-v1",measurement:&self.measurement,
        debug:false,application_enclave:false,tcb:policy::Tcb::AwsManaged,binding:&self.report_data}}
}

pub open spec fn parsed(payload:Seq<u8>,v:document::ParsedClaims)->bool {
    exists|d:document::Document,c:document::Claims|
        document::document(payload,d.first as int,d.entries@) && c.valid(payload)
        && document::claims_match(d.entries@,c) && document::materialized(payload,c,v)
}
pub open spec fn fresh(timestamp:u64,now:u64)->bool {
    timestamp>0 && now as int*1000<=u64::MAX
        && timestamp as int<=now as int*1000+30000 && now as int*1000<=timestamp as int+300000
}
/// Accepted bytes have one witness that simultaneously identifies the original
/// envelope, parsed claims, clock, path inputs, exact signature input and final
/// output. No premise says that attacker-provided claims are authenticated.
pub open spec fn authenticated<P:Primitives>(p:&P,root:Seq<u8>,bytes:Seq<u8>,now:u64,out:&Accepted)->bool {
    exists|e:cose::Envelope,v:document::ParsedClaims,key:Seq<u8>|
        cose::original_fields(bytes,e) && parsed(e.payload@,v) && fresh(v.timestamp,now)
        && path::certified(p,root,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,key)
        && crate::p384_signature::point_encoding(key) && crate::p384_signature::valid(e.signature@)
        && p.signature_valid(key,P::sha384(document::signing_bytes(e.protected@,e.payload@)),e.signature@)
        && out.measurement()==P::sha256(measurement_bytes(v.pcrs)) && out.report_data()==v.report_data
}

pub fn verify<P:Primitives>(p:&P,root:&[u8],bytes:&[u8],now:u64)->(result:Result<Accepted,Rejection>)
    ensures match result {Ok(out)=>authenticated(p,root@,bytes@,now,&out),Err(_)=>true},
{
    let e=match cose::decode(bytes) {Some(e)=>e,None=>return Err(Rejection::Envelope)};
    let v=match document::parse(e.payload) {Some(v)=>v,None=>return Err(Rejection::Document)};
    if !cose::fresh_timestamp(v.timestamp,now) {return Err(Rejection::Freshness);}
    proof {assert(fresh(v.timestamp,now));}
    let key=match path::verify(p,root,v.certificate,&v.cabundle,now) {Ok(key)=>key,Err(e)=>return Err(Rejection::Path(e))};
    if let Err(error)=authenticate_signature(p,key.point(),e.protected,e.payload,e.signature) {return Err(error);}
    let measurement=measurement_digest(p,&v.pcrs);
    let out=accepted(measurement,&v.report_data);
    proof {
        assert(parsed(e.payload@,v));
        assert(cose::original_fields(bytes@,e) && parsed(e.payload@,v) && fresh(v.timestamp,now)
            && path::certified(p,root@,v.certificate@,v.cabundle@.map(|i:int,b:&[u8]| b@),now,key.bytes())
            && crate::p384_signature::point_encoding(key.bytes()) && crate::p384_signature::valid(e.signature@)
            && p.signature_valid(key.bytes(),P::sha384(document::signing_bytes(e.protected@,e.payload@)),e.signature@)
            && out.measurement()==P::sha256(measurement_bytes(v.pcrs)) && out.report_data()==v.report_data);
    }
    Ok(out)
}
}
