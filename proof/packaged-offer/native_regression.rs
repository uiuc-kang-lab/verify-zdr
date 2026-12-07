//! Test-only entry. Compare the public fields decoded by both implementations
//! and exercise the original AWS sample signature separately from service approval.
#![forbid(unsafe_code)]

include!(concat!(env!("CARGO_MANIFEST_DIR"), "/original_modules.rs"));

use confined_boundary::{
    attestation_acceptance as att, attestation_document as doc, attestation_parser as cose,
    attestation_path as path, nitro_client::Authority, offer, offer_qualification::AtTime,
    packaged_offer::unpack,
};
use selected_verifier::NativeVerifier;
use serde_cbor::Value;
use std::collections::BTreeMap;

fn fields(raw: &[u8]) -> bool {
    let Some(decoded) = unpack(&NativeVerifier, raw) else { return false };
    let cfg: config::ClientPolicy = serde_json::from_slice(raw).unwrap();
    let typed = cfg.policy().unwrap();
    let params = typed.deployment;
    assert_eq!(decoded.pcrs, [config::hex::<48>(&cfg.pcr0).unwrap(),
                              config::hex::<48>(&cfg.pcr1).unwrap(),
                              config::hex::<48>(&cfg.pcr2).unwrap()]);
    assert_eq!(decoded.measurement.as_slice(),typed.measurement);
    assert_eq!(decoded.deployment,[params.executable,params.model,params.tokenizer,params.configuration]);
    assert_eq!(decoded.deployment_digest,params.digest());
    true
}

fn bytes(v: &Value) -> &[u8] {
    let Value::Bytes(b) = v else { panic!("expected public field") };
    b
}

fn sample(raw_policy: &[u8], document: &[u8], output: &std::path::Path) {
    use path::Primitives;
    let t = 1680004560u64;
    let at = AtTime { primitives: NativeVerifier, instant:t };
    assert_eq!(at.root(), NativeVerifier.root());
    assert_eq!(at.now(), Some(t));
    let signed = cose::decode(document).unwrap();
    let payload: BTreeMap<Value,Value> = serde_cbor::from_slice(signed.payload).unwrap();
    let leaf = bytes(&payload[&Value::Text("certificate".into())]);
    let Value::Array(bundle) = &payload[&Value::Text("cabundle".into())] else { panic!("expected cabundle") };
    let bundle: Vec<_> = bundle.iter().map(bytes).collect();
    assert_eq!(bundle[0],at.root());
    let key = path::verify(&at,at.root(),leaf,&bundle,t).unwrap();
    let preimage = doc::signature_structure(signed.protected,signed.payload).unwrap();
    assert!(at.verify_signature(key.point(),&at.hash384(&preimage).unwrap(),signed.signature));
    assert!(matches!(att::verify(&at,at.root(),document,t),Err(att::Rejection::Document)));
    assert!(matches!(path::verify(&at,at.root(),leaf,&bundle,t+86400),Err(path::Rejection::Time)));
    assert!(fields(raw_policy));
    let deployment=unpack(&NativeVerifier,raw_policy).unwrap().deployment;
    // A transport envelope for the unchanged public AWS sample. The historical
    // document has no application binding and the production entry must reject it.
    let value=offer::Offer {
        key:[0x32;32], deployment, max_request:config::CHANNEL.max_request_bytes,
        max_response:config::CHANNEL.max_response_bytes, evidence:document,
    };
    let mut wire=vec![0;offer::HEADER+document.len()];
    assert!(offer::encode(&mut wire,value));
    std::fs::write(output,wire).unwrap();
}

fn main() {
    let a:Vec<_>=std::env::args_os().skip(1).collect();
    match a.as_slice() {
        [mode,policy] if mode=="fields" => {
            if !fields(&std::fs::read(policy).unwrap()) {std::process::exit(1);}
        }
        [mode,policy,doc,output] if mode=="sample" => {
            sample(&std::fs::read(policy).unwrap(),&std::fs::read(doc).unwrap(),output.as_ref());
        }
        _=>panic!("expected test operation"),
    }
}
