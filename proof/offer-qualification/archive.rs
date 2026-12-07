// These modules are compiled from the original paths so NativeVerifier's DER
// include, host crypto implementation and the public-offer configuration are exact.
// ORIGINAL_MODULES
use confined_boundary::{attestation_acceptance as att,attestation_document as doc,attestation_parser as cose,
    attestation_path as path,nitro_client::Authority};
use path::Primitives;
use selected_verifier::NativeVerifier;
use serde_cbor::Value;
use sha2::{Sha256,Digest};
use std::collections::BTreeMap;
fn bytes<'a>(v:&'a Value)->&'a [u8] {let Value::Bytes(b)=v else{panic!("expected bytes")};b}
fn hex(b:&[u8])->String{b.iter().map(|x|format!("{x:02x}")).collect()}
fn main(){
    let b=std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let t=1680004560u64;
    let signed=cose::decode(&b).unwrap();
    let d=serde_cbor::from_slice::<BTreeMap<Value,Value>>(signed.payload).unwrap();
    let leaf=bytes(&d[&Value::Text("certificate".into())]);
    let Value::Array(bundle)=&d[&Value::Text("cabundle".into())] else{panic!("cabundle")};
    let chain:Vec<&[u8]>=bundle.iter().map(bytes).collect();
    let timestamp=u64::try_from(match d[&Value::Text("timestamp".into())]{Value::Integer(x)=>x,_=>panic!("timestamp")}).unwrap();
    let root=NativeVerifier.root();
    let at=confined_boundary::offer_qualification::AtTime{primitives:NativeVerifier,instant:t};
    let ordinary=approval::AtTime::new(t);
    assert_eq!(at.root(),ordinary.root());assert_eq!(ordinary.root(),root);
    assert_eq!(at.now(),ordinary.now());assert_eq!(ordinary.now(),Some(t));
    assert_eq!(chain[0],root);
    let key=path::verify(&ordinary,ordinary.root(),leaf,&chain,ordinary.now().unwrap()).unwrap();
    let preimage=doc::signature_structure(signed.protected,signed.payload).unwrap();
    let digest=ordinary.hash384(&preimage).unwrap();
    assert!(ordinary.verify_signature(key.point(),&digest,signed.signature));
    let rejected=match att::verify(&ordinary,ordinary.root(),&b,ordinary.now().unwrap()){Err(e)=>format!("{e:?}"),Ok(_)=>panic!("unexpected service acceptance")};
    assert_eq!(rejected,"Document");
    let seconds_after_expiry=t+86400;
    assert!(matches!(path::verify(&at,root,leaf,&chain,seconds_after_expiry),Err(path::Rejection::Time)));
    let lower=(timestamp-30000).div_ceil(1000);let upper=(timestamp+300000)/1000;
    assert!(cose::fresh_timestamp(timestamp,lower)&&cose::fresh_timestamp(timestamp,upper));
    assert!(!cose::fresh_timestamp(timestamp,lower-1)&&!cose::fresh_timestamp(timestamp,upper+1));
    println!("{}",serde_json::json!({
        "document_sha256":hex(&Sha256::digest(&b)),"embedded_root_sha256":hex(&Sha256::digest(root)),
        "document_timestamp_ms":timestamp,"verification_unix_seconds":t,"certificate_path_at_recorded_time":true,
        "original_cose_signature":true,"service_claims_accepted":false,"service_rejection_stage":rejected,
        "certificate_path_expired_at":seconds_after_expiry,"first_fresh_second":lower,"last_fresh_second":upper,
        "cabundle_root_equals_embedded_der":true,"native_helper_clock_matches_archive_second":true
    }));
}
