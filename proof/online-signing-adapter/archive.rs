// Host fixture for the historical public certificate and COSE bytes.
use confined_boundary::{attestation_acceptance as accept,attestation_path as path,
    attestation_parser as cose,attestation_document as document,online_signing_adapter::{Normalizer,Port,RawOracle},
    p384_signature};
use openssl::{bn::{BigNum,BigNumContext},ec::{EcGroup,EcKey,EcPoint,PointConversionForm},
    ecdsa::EcdsaSig,hash::MessageDigest,nid::Nid,x509::X509};
use path::Primitives;
use sha2::{Digest,Sha256};
use serde_json::json;
use vstd::prelude::Ghost;

struct NativeVerifier;
// ORIGINAL_NATIVE_HASH_AND_SIGNATURE

struct Keys;
impl Normalizer for Keys {
    fn normalize(&self, point:&[u8])->Vec<u8> {
        let group=EcGroup::from_curve_name(Nid::SECP384R1).unwrap();
        let mut ctx=BigNumContext::new().unwrap();
        let Ok(decoded)=EcPoint::from_bytes(&group,point,&mut ctx) else {return Vec::new()};
        if decoded.is_infinity(&group) || !decoded.is_on_curve(&group,&mut ctx).unwrap_or(false) {
            return Vec::new();
        }
        decoded.to_bytes(&group,PointConversionForm::COMPRESSED,&mut ctx).unwrap_or_default()
    }
}
type PublicRequest=(Vec<u8>,Vec<u8>,Vec<u8>);
#[derive(Default)]
struct Channel {
    pending:Option<PublicRequest>, completed:Vec<(PublicRequest,bool)>,
    // A supplied test oracle can disagree with native arithmetic at this public call ordinal.
    refuse:Option<usize>,
}
impl RawOracle for Channel {
    fn send_check_raw(&mut self,key:&[u8],raw:&[u8],sig:&[u8]) {
        assert!(self.pending.is_none());
        self.pending=Some((key.to_vec(),raw.to_vec(),sig.to_vec()));
    }
    fn receive_check_raw(&mut self)->bool {
        let q=self.pending.take().unwrap();
        let answer=self.refuse!=Some(self.completed.len()) &&
            NativeVerifier.verify_signature(&q.0,&NativeVerifier.hash384(&q.1).unwrap(),&q.2);
        self.completed.push((q,answer));
        answer
    }
}
fn port(refuse:Option<usize>)->Port<Keys,Channel> {
    Port::new(Keys,Channel{refuse,..Channel::default()})
}
fn descriptor((req,b):&(PublicRequest,bool))->serde_json::Value {
    json!({"key":format!("{:x}",Sha256::digest(&req.0)), "message":format!("{:x}",Sha256::digest(&req.1)),
        "signature":format!("{:x}",Sha256::digest(&req.2)), "bytes":req.1.len(),"answer":b})
}

fn main() {
    let wire=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let root=std::fs::read(std::env::args().nth(2).unwrap()).unwrap();
    let env=cose::decode(&wire).unwrap();
    let chain=vec![&wire[1583..2116],&wire[2119..2826],&wire[2829..3621],&wire[3624..4268]];
    let leaf=&wire[932..1570];
    let now=1680004560;
    let mut log=Ghost::assume_new();
    let mut ps=Ghost::assume_new();
    let mut real=port(None);
    let before=path::verify(&NativeVerifier,&root,leaf,&chain,now).unwrap();
    let after=path::verify_online(&NativeVerifier,&root,leaf,&chain,now,&mut log,&mut ps,&mut real).unwrap();
    assert_eq!(before.point(),after.point());
    let raw=document::signature_structure(env.protected,env.payload).unwrap();
    let digest=NativeVerifier.hash384(&raw).unwrap();
    assert!(p384_signature::verify(&NativeVerifier,before.point(),&digest,env.signature));
    accept::authenticate_signature_online(&NativeVerifier,after.point(),env.protected,env.payload,env.signature,&mut log,&mut real).unwrap();
    assert_eq!(real.oracle.completed.len(),5);
    let mut certs=chain.clone();certs.push(leaf);
    for (i,(row,b)) in real.oracle.completed.iter().enumerate() {
        assert!(*b);
        let der=X509::from_der(certs[i]).unwrap();
        let public=der.public_key().unwrap();let ec=public.ec_key().unwrap();let mut cx=BigNumContext::new().unwrap();
        assert_eq!(row.0,ec.public_key().to_bytes(ec.group(),PointConversionForm::COMPRESSED,&mut cx).unwrap());
    }
    assert_eq!(real.oracle.completed[4].0.1,raw);
    assert_eq!(real.oracle.completed[4].0.2,env.signature);

    let mut rejected=port(Some(1));
    assert!(path::verify_online(&NativeVerifier,&root,leaf,&chain,now,&mut Ghost::assume_new(),&mut Ghost::assume_new(),&mut rejected).is_err());
    assert_eq!(rejected.oracle.completed.len(),2);
    assert!(rejected.oracle.completed[0].1 && !rejected.oracle.completed[1].1);
    let mut invalid=env.signature.to_vec();invalid[95]^=1;
    assert!(!p384_signature::verify(&NativeVerifier,before.point(),&digest,&invalid));
    assert!(accept::authenticate_signature_online(&NativeVerifier,after.point(),env.protected,env.payload,&invalid,&mut log,&mut real).is_err());
    assert_eq!(real.oracle.completed.len(),6);assert!(!real.oracle.completed[5].1);
    let mut stopped=port(None);
    assert!(!p384_signature::dispatch_online(&mut stopped,before.point(),&raw,&[0u8;96],Ghost::assume_new()));
    assert!(stopped.oracle.completed.is_empty() && stopped.oracle.pending.is_none());
    assert!(accept::verify_online(&NativeVerifier,&root,&wire,now,&mut Ghost::assume_new(),&mut stopped).is_err());
    assert!(stopped.oracle.completed.is_empty());
    // Inspect the local transport after submission, before an external reply exists.
    stopped.send(before.point(),&raw,env.signature,Ghost::assume_new());
    let pending=stopped.oracle.pending.as_ref().unwrap();
    assert_eq!(pending.0,real.oracle.completed[4].0.0);
    assert_eq!(pending.1,raw);assert_eq!(pending.2,env.signature);
    assert!(stopped.oracle.completed.is_empty());
    println!("{}",json!({"archive_calls":real.oracle.completed[..5].iter().map(descriptor).collect::<Vec<_>>(),
        "forced_second_certificate_answers":[true,false],"changed_cose_answer":real.oracle.completed[5].1,
        "scalar_filter_submissions":0,"service_profile_submissions":0,"pending_before_reply":true}));
}
