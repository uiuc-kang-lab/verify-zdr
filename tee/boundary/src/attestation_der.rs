//! Checked framing and leaf profile of the exact X.509 bytes used by Nitro.
//!
//! Names, validity and path constraints are checked in attestation_path.
//! Public-key mathematics remains a primitive. This module proves the inspected DER
//! boundaries, EC/P-384 algorithm identifiers, and keyUsage bit interpretation.
use vstd::prelude::*;
use crate::attestation_document::equal;

verus! {
pub const MAX_CERTIFICATE:usize=1024;
#[derive(Clone,Copy,Debug)]
pub struct Tlv {pub start:usize,pub content:usize,pub end:usize}
impl Tlv {
    pub open spec fn valid(self,bytes:Seq<u8>)->bool {
        self.start<self.content<=self.end<=bytes.len()
    }
    pub fn contents<'a>(&self,bytes:&'a [u8])->(out:&'a [u8])
        requires self.valid(bytes@),
        ensures out@==bytes@.subrange(self.content as int,self.end as int),
    {&bytes[self.content..self.end]}
}
/// Minimal definite DER lengths for the bounded certificate profile. A
/// one-byte tag is required by each caller; high-tag-number forms never alias.
pub open spec fn tlv(bytes:Seq<u8>,at:int,tag:u8,t:Tlv)->bool {
    &&& bytes.len()<=MAX_CERTIFICATE
    &&& t.start==at && t.valid(bytes)
    &&& at+1<bytes.len() && bytes[at]==tag
    &&& if bytes[at+1]<128 {
        t.content==at+2 && t.end==t.content+bytes[at+1]
    } else if bytes[at+1]==129 {
        at+2<bytes.len() && bytes[at+2]>=128
        && t.content==at+3 && t.end==t.content+bytes[at+2]
    } else {
        bytes[at+1]==130 && at+3<bytes.len() && bytes[at+2]>0
        && t.content==at+4 && t.end==t.content+bytes[at+2] as int*256+bytes[at+3]
    }
}
pub fn read(bytes:&[u8],at:usize,tag:u8)->(result:Option<Tlv>)
    requires at<=bytes@.len(),
    ensures match result {Some(t)=>tlv(bytes@,at as int,tag,t),None=>true},
        forall|t:Tlv| #[trigger] tlv(bytes@,at as int,tag,t) ==> result==Some(t),
{
    if bytes.len()>MAX_CERTIFICATE || bytes.len()-at<2 || bytes[at]!=tag {return None;}
    let first=bytes[at+1];
    let (content,len)=if first<128 {(at+2,first as usize)}
        else if first==129 {
            if bytes.len()-at<3 || bytes[at+2]<128 {return None;}
            (at+3,bytes[at+2] as usize)
        } else if first==130 {
            if bytes.len()-at<4 || bytes[at+2]==0 {return None;}
            (at+4,bytes[at+2] as usize*256+bytes[at+3] as usize)
        } else {return None;};
    if len>bytes.len()-content {return None;}
    Some(Tlv{start:at,content,end:content+len})
}
#[derive(Clone,Copy,Debug)]
pub struct Certificate {pub outer:Tlv,pub tbs:Tlv,pub algorithm:Tlv,pub signature:Tlv}
pub open spec fn certificate(bytes:Seq<u8>,c:Certificate)->bool {
    &&& tlv(bytes,0,48,c.outer) && c.outer.end==bytes.len()
    &&& tlv(bytes,c.outer.content as int,48,c.tbs)
    &&& tlv(bytes,c.tbs.end as int,48,c.algorithm)
    &&& tlv(bytes,c.algorithm.end as int,3,c.signature)
    &&& c.signature.end==c.outer.end && c.signature.content<c.signature.end
    &&& bytes[c.signature.content as int]==0
}
#[verifier::opaque]
pub open spec fn certificate_encoding(bytes:Seq<u8>)->bool {
    exists|c:Certificate| certificate(bytes,c)
}
pub fn decode(bytes:&[u8])->(result:Option<Certificate>)
    ensures match result {Some(c)=>certificate(bytes@,c) && certificate_encoding(bytes@),None=>true},
        forall|c:Certificate| #[trigger] certificate(bytes@,c) ==> result==Some(c),
{
    let outer=match read(bytes,0,48) {Some(t)=>t,None=>return None};
    if outer.end!=bytes.len() {return None;}
    let tbs=match read(bytes,outer.content,48) {Some(t)=>t,None=>return None};
    let algorithm=match read(bytes,tbs.end,48) {Some(t)=>t,None=>return None};
    let signature=match read(bytes,algorithm.end,3) {Some(t)=>t,None=>return None};
    if signature.end!=outer.end || signature.content==signature.end || bytes[signature.content]!=0 {return None;}
    let out=Certificate{outer,tbs,algorithm,signature};
    proof {reveal(certificate_encoding);assert(certificate(bytes@,out));}
    Some(out)
}
#[derive(Clone,Copy,Debug)]
pub struct Fields {pub version:Tlv,pub serial:Tlv,pub algorithm:Tlv,pub issuer:Tlv,pub validity:Tlv,pub subject:Tlv,pub spki:Tlv,pub extensions:Tlv}
pub open spec fn fields(bytes:Seq<u8>,c:Certificate,f:Fields)->bool {
    &&& certificate(bytes,c)
    &&& tlv(bytes,c.tbs.content as int,160,f.version)
    &&& bytes.subrange(f.version.content as int,f.version.end as int)==seq![2u8,1u8,2u8]
    &&& tlv(bytes,f.version.end as int,2,f.serial)
    &&& tlv(bytes,f.serial.end as int,48,f.algorithm)
    &&& bytes.subrange(f.algorithm.start as int,f.algorithm.end as int)
        ==bytes.subrange(c.algorithm.start as int,c.algorithm.end as int)
    &&& tlv(bytes,f.algorithm.end as int,48,f.issuer)
    &&& tlv(bytes,f.issuer.end as int,48,f.validity)
    &&& tlv(bytes,f.validity.end as int,48,f.subject)
    &&& tlv(bytes,f.subject.end as int,48,f.spki)
    &&& tlv(bytes,f.spki.end as int,163,f.extensions)
    &&& f.extensions.end==c.tbs.end
}
/// Supported leafs are v3, with extensions and no issuer/subjectUniqueID.
/// AWS's acceptance fixture must confirm this explicit profile on real NSM.
pub fn read_fields(bytes:&[u8],c:&Certificate)->(result:Option<Fields>)
    requires certificate(bytes@,*c),
    ensures match result {Some(f)=>fields(bytes@,*c,f),None=>true},
        forall|f:Fields| #[trigger] fields(bytes@,*c,f) ==> result==Some(f),
{
    let version=match read(bytes,c.tbs.content,160) {Some(t)=>t,None=>return None};
    if !equal(version.contents(bytes),&[2u8,1u8,2u8]) {return None;}
    let serial=match read(bytes,version.end,2) {Some(t)=>t,None=>return None};
    let algorithm=match read(bytes,serial.end,48) {Some(t)=>t,None=>return None};
    if !equal(&bytes[algorithm.start..algorithm.end],&bytes[c.algorithm.start..c.algorithm.end]) {return None;}
    let issuer=match read(bytes,algorithm.end,48) {Some(t)=>t,None=>return None};
    let validity=match read(bytes,issuer.end,48) {Some(t)=>t,None=>return None};
    let subject=match read(bytes,validity.end,48) {Some(t)=>t,None=>return None};
    let spki=match read(bytes,subject.end,48) {Some(t)=>t,None=>return None};
    let extensions=match read(bytes,spki.end,163) {Some(t)=>t,None=>return None};
    if extensions.end!=c.tbs.end {return None;}
    Some(Fields{version,serial,algorithm,issuer,validity,subject,spki,extensions})
}
pub open spec fn ec_p384()->Seq<u8> {seq![6u8,7u8,42u8,134u8,72u8,206u8,61u8,2u8,1u8,6u8,5u8,43u8,129u8,4u8,0u8,34u8]}
pub open spec fn p384(bytes:Seq<u8>,spki:Tlv)->bool {
    exists|a:Tlv,k:Tlv| tlv(bytes,spki.content as int,48,a)
        && bytes.subrange(a.content as int,a.end as int)==ec_p384()
        && tlv(bytes,a.end as int,3,k) && k.end==spki.end
        && ((k.end==k.content+98 && bytes[k.content as int]==0 && bytes[k.content as int+1]==4)
            || (k.end==k.content+50 && bytes[k.content as int]==0
                && (bytes[k.content as int+1]==2 || bytes[k.content as int+1]==3)))
}
pub fn p384_key(bytes:&[u8],spki:&Tlv)->(ok:bool)
    requires spki.valid(bytes@),
    ensures ok==p384(bytes@,*spki),
{
    let a=match read(bytes,spki.content,48) {Some(t)=>t,None=>return false};
    if !equal(a.contents(bytes),&[6u8,7u8,42u8,134u8,72u8,206u8,61u8,2u8,1u8,6u8,5u8,43u8,129u8,4u8,0u8,34u8]) {return false;}
    let k=match read(bytes,a.end,3) {Some(t)=>t,None=>return false};
    if k.end!=spki.end {return false;}
    if k.end-k.content==98 {bytes[k.content]==0 && bytes[k.content+1]==4}
    else if k.end-k.content==50 {bytes[k.content]==0 && (bytes[k.content+1]==2 || bytes[k.content+1]==3)}
    else {false}
}
#[derive(Clone,Copy,Debug)]
pub struct Extension {pub outer:Tlv,pub oid:Tlv,pub value:Tlv,pub critical:bool}
pub open spec fn extension(bytes:Seq<u8>,at:int,e:Extension)->bool {
    &&& tlv(bytes,at,48,e.outer)
    &&& tlv(bytes,e.outer.content as int,6,e.oid)
    &&& (if e.critical {bytes.subrange(e.oid.end as int,e.oid.end as int+3)==seq![1u8,1u8,255u8]
        && tlv(bytes,e.oid.end as int+3,4,e.value)} else {tlv(bytes,e.oid.end as int,4,e.value)})
    &&& e.value.end==e.outer.end
}
pub fn read_extension(bytes:&[u8],at:usize)->(result:Option<Extension>)
    requires at<=bytes@.len(),
    ensures match result {Some(e)=>extension(bytes@,at as int,e),None=>true},
        forall|e:Extension| #[trigger] extension(bytes@,at as int,e) ==> result==Some(e),
{
    let outer=match read(bytes,at,48) {Some(t)=>t,None=>return None};
    let oid=match read(bytes,outer.content,6) {Some(t)=>t,None=>return None};
    let critical=oid.end<bytes.len() && bytes[oid.end]==1;
    let at=if critical {
        if bytes.len()-oid.end<3 || bytes[oid.end+1]!=1 || bytes[oid.end+2]!=255 {return None;}
        oid.end+3
    } else {oid.end};
    let value=match read(bytes,at,4) {Some(t)=>t,None=>return None};
    if value.end!=outer.end {return None;}
    proof {if critical {assert(bytes@.subrange(oid.end as int,oid.end as int+3) =~= seq![1u8,1u8,255u8]);}}
    Some(Extension{outer,oid,value,critical})
}
pub open spec fn usage_oid(bytes:Seq<u8>,e:Extension)->bool {
    bytes.subrange(e.oid.content as int,e.oid.end as int)==seq![85u8,29u8,15u8]
}
/// A keyUsage BIT STRING with digitalSignature, without keyCertSign/cRLSign.
/// Other usage bits retain their meaning; attestation_path applies its explicit
/// restricted extension constraints. Exactly one keyUsage is mandatory.
pub open spec fn bit(n:u8)->int {
    if n==0 {1} else if n==1 {2} else if n==2 {4} else if n==3 {8}
    else if n==4 {16} else if n==5 {32} else if n==6 {64} else {128}
}
pub open spec fn signing_usage(bytes:Seq<u8>,v:Tlv)->bool {
    exists|b:Tlv| tlv(bytes,v.content as int,3,b) && b.end==v.end
        && (b.end-b.content==2 || b.end-b.content==3)
        && bytes[b.content as int+1] as int/128==1
        && bytes[b.content as int+1] as int%8<2
        && (if b.end-b.content==2 {bytes[b.content as int]<=7
            && bytes[b.content as int+1] as int % (2*bit(bytes[b.content as int]))==bit(bytes[b.content as int])}
            else {bytes[b.content as int]==7 && bytes[b.content as int+2]==128})
}
fn valid_usage(bytes:&[u8],v:&Tlv)->(ok:bool)
    requires v.valid(bytes@),
    ensures ok==signing_usage(bytes@,*v),
{
    let b=match read(bytes,v.content,3) {Some(t)=>t,None=>return false};
    if b.end!=v.end || (b.end-b.content!=2 && b.end-b.content!=3) {return false;}
    let bits=bytes[b.content+1];
    let unused=bytes[b.content];
    if bits/128!=1 || bits%8>=2 {return false;}
    if b.end-b.content==3 {return unused==7 && bytes[b.content+2]==128;}
    if unused>7 {return false;}
    let mask=if unused==0 {1u16} else if unused==1 {2} else if unused==2 {4}
        else if unused==3 {8} else if unused==4 {16} else if unused==5 {32}
        else if unused==6 {64} else {128};
    bits as u16 % (2*mask)==mask
}
pub open spec fn usage_list(bytes:Seq<u8>,at:int,end:int,found:bool)->bool
    decreases end-at,
{
    if at==end {found} else {
        at<end && exists|e:Extension| extension(bytes,at,e) && e.outer.end<=end
            && if usage_oid(bytes,e) {!found && signing_usage(bytes,e.value)
                && usage_list(bytes,e.outer.end as int,end,true)}
            else {usage_list(bytes,e.outer.end as int,end,found)}
    }
}
fn scan_usage(bytes:&[u8],at:usize,end:usize,found:bool)->(ok:bool)
    requires at<=end<=bytes@.len(),
    ensures ok==usage_list(bytes@,at as int,end as int,found),
    decreases end-at,
{
    if at==end {return found;}
    let e=match read_extension(bytes,at) {Some(e)=>e,None=>return false};
    if e.outer.end>end {return false;}
    let is_usage=equal(e.oid.contents(bytes),&[85u8,29u8,15u8]);
    if is_usage {
        if found || !valid_usage(bytes,&e.value) {return false;}
        scan_usage(bytes,e.outer.end,end,true)
    } else {scan_usage(bytes,e.outer.end,end,found)}
}
pub open spec fn key_usage(bytes:Seq<u8>,ext:Tlv)->bool {
    exists|s:Tlv| tlv(bytes,ext.content as int,48,s) && s.end==ext.end
        && usage_list(bytes,s.content as int,s.end as int,false)
}
pub fn leaf_usage(bytes:&[u8],ext:&Tlv)->(ok:bool)
    requires ext.valid(bytes@),
    ensures ok==key_usage(bytes@,*ext),
{
    let s=match read(bytes,ext.content,48) {Some(t)=>t,None=>return false};
    if s.end!=ext.end {return false;}
    scan_usage(bytes,s.content,s.end,false)
}
pub open spec fn leaf_profile(bytes:Seq<u8>)->bool {
    exists|c:Certificate,f:Fields| certificate(bytes,c) && fields(bytes,c,f)
        && p384(bytes,f.spki) && key_usage(bytes,f.extensions)
}
pub fn signing_leaf(bytes:&[u8])->(ok:bool)
    ensures ok==leaf_profile(bytes@),
{
    let c=match decode(bytes) {Some(c)=>c,None=>return false};
    let f=match read_fields(bytes,&c) {Some(f)=>f,None=>return false};
    p384_key(bytes,&f.spki) && leaf_usage(bytes,&f.extensions)
}
}
