// ORIGINAL_MODULES
use confined_boundary::{attestation_acceptance as att, attestation_document as doc,
    attestation_parser as cose, attestation_path as path, nitro_client::Authority};
use path::Primitives;
use serde_cbor::Value;
use sha2::{Digest,Sha256};
use std::collections::BTreeMap;

fn bytes(v: &Value) -> &[u8] {
    let Value::Bytes(data) = v else { panic!("expected original CBOR byte string") };
    data
}
fn digest(input: &[u8]) -> String { format!("{:x}", Sha256::digest(input)) }

fn main() {
    let input = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let envelope = cose::decode(&input).unwrap();
    let fields: BTreeMap<Value,Value> = serde_cbor::from_slice(envelope.payload).unwrap();
    let leaf = bytes(&fields[&Value::Text("certificate".into())]);
    let Value::Array(certs) = &fields[&Value::Text("cabundle".into())] else { panic!("missing cabundle") };
    let chain: Vec<&[u8]> = certs.iter().map(bytes).collect();
    let Value::Integer(time) = fields[&Value::Text("timestamp".into())] else { panic!("missing timestamp") };
    let timestamp = u64::try_from(time).unwrap();
    let lower_fresh = (timestamp-30000).div_ceil(1000);
    let upper_fresh = (timestamp+300000)/1000;
    let verifier = approval::AtTime::new(timestamp/1000);
    let root = verifier.root();
    assert_eq!(chain[0],root);
    let validity: Vec<_> = chain.iter().copied().chain([leaf]).map(|der| {
        let p=path::profile(der).unwrap();
        (p.not_before,p.not_after)
    }).collect();
    let path_start = validity.iter().map(|r|r.0).max().unwrap();
    let path_end = validity.iter().map(|r|r.1).min().unwrap();
    let lo=path_start.max(lower_fresh);
    let hi=path_end.min(upper_fresh);
    assert!(lo<=timestamp/1000 && timestamp/1000<=hi);
    let leaf_key = path::verify_window(&verifier,root,leaf,&chain,path_start,path_end).unwrap();
    for (a,b) in [(path_start-1,path_end),(path_start,path_end+1),(path_end,path_start)] {
        assert!(matches!(path::verify_window(&verifier,root,leaf,&chain,a,b),Err(path::Rejection::Time)));
    }
    let signed = doc::signature_structure(envelope.protected,envelope.payload).unwrap();
    let hash = verifier.hash384(&signed).unwrap();
    assert!(verifier.verify_signature(leaf_key.point(),&hash,envelope.signature));
    assert!(cose::fresh_timestamp(timestamp,lower_fresh) && cose::fresh_timestamp(timestamp,upper_fresh));
    assert!(!cose::fresh_timestamp(timestamp,lower_fresh-1) && !cose::fresh_timestamp(timestamp,upper_fresh+1));
    assert!(!cose::fresh_timestamp(timestamp,u64::MAX/1000+1));
    for t in lo..=hi {
        let singleton=path::verify(&verifier,root,leaf,&chain,t).unwrap();
        assert_eq!(singleton.point(),leaf_key.point());
        assert!(cose::fresh_timestamp(timestamp,t));
    }
    assert!(matches!(att::verify_window(&verifier,root,&input,lo,hi),Err(att::Rejection::Document)));
    println!("{}",serde_json::json!({
        "document_sha256":digest(&input),"root_sha256":digest(root),"timestamp_ms":timestamp,
        "cabundle_then_leaf_validity_seconds":validity,"inclusive_path_window":[path_start,path_end],
        "inclusive_freshness_seconds":[lower_fresh,upper_fresh],"intersection_seconds":[lo,hi],
        "original_single_instant_path_and_freshness_agreements":hi-lo+1,
        "original_signed_cose_preimage_verified":true,"root_is_first_der":true,
        "outside_path_by_one_second_rejected":true,"reversed_path_window_rejected":true,
        "outside_freshness_by_one_second_and_overflow_rejected":true,
        "service_document_result":"Document"
    }));
}
