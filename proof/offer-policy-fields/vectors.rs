// ORIGINAL_MODULES
use confined_boundary::{offer_policy_fields::{self as staged, Fields}, preimage};
use selected_verifier::NativeVerifier;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

fn lower(bytes:&[u8])->String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn patterned(n:usize, k:usize)->String {
    lower(&(0..n).map(|i| (i*37+k) as u8).collect::<Vec<_>>())
}
fn base()->Value {
    json!({"manifest":{"version":1,"model_bytes":1192099840,
                       "executable_sha256":patterned(32,1),"model_sha256":patterned(32,78),
                       "tokenizer_sha256":patterned(32,155)},
           "pcr0":patterned(48,13),"pcr1":patterned(48,99),"pcr2":patterned(48,185)})
}
fn compare(raw:&[u8])->Option<Value> {
    let client:config::ClientPolicy=serde_json::from_slice(raw).unwrap();
    let m=&client.manifest;
    let f=Fields{version:m.version, model_bytes:m.model_bytes,
        executable:m.executable_sha256.as_bytes(), model:m.model_sha256.as_bytes(),
        tokenizer:m.tokenizer_sha256.as_bytes(), pcr0:client.pcr0.as_bytes(),
        pcr1:client.pcr1.as_bytes(), pcr2:client.pcr2.as_bytes()};
    let observed=client.policy().ok();
    let checked=staged::decode(&NativeVerifier,&f);
    assert_eq!(observed.is_some(),checked.is_some());
    let (native,proved)=(observed?,checked.unwrap());
    assert_eq!(native.platform,config::PLATFORM);
    let pcrs=[config::hex::<48>(&client.pcr0).unwrap(),config::hex::<48>(&client.pcr1).unwrap(),
              config::hex::<48>(&client.pcr2).unwrap()];
    assert_eq!(pcrs,proved.pcrs);
    let id=native.deployment;
    assert_eq!(proved.deployment,[id.executable,id.model,id.tokenizer,id.configuration]);
    assert_eq!(native.measurement,proved.measurement);
    assert_eq!(id.digest(),proved.deployment_digest);
    let mut config_bytes=b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0Noise_NK_25519_ChaChaPoly_SHA256".to_vec();
    config_bytes.extend([0,0,64,8,0,0,240,0]);
    assert_eq!(config_bytes,preimage::configuration(16392,61440));
    let mut measurements=b"confined-nitro/pcr012/v1\0".to_vec();
    for pcr in pcrs { measurements.extend(pcr); }
    let mut deployment=b"zdr-tee/deployment-identity/v1\0".to_vec();
    for digest in proved.deployment { deployment.extend(digest); }
    assert_eq!(proved.measurement[..],Sha256::digest(&measurements)[..]);
    assert_eq!(proved.deployment[3][..],Sha256::digest(config_bytes)[..]);
    assert_eq!(proved.deployment_digest[..],Sha256::digest(deployment)[..]);
    Some(json!({"measurement_sha256":lower(&proved.measurement),"configuration_sha256":lower(&proved.deployment[3]),
                "deployment_sha256":lower(&proved.deployment_digest)}))
}
fn main(){
    let alphabet=b"0123456789abcdefABCDEF";
    let mut pairs=0;
    for &hi in alphabet { for &lo in alphabet {
        let pair=[hi,lo];
        let s=std::str::from_utf8(&pair).unwrap();
        assert_eq!(staged::hex::<1>(&pair).unwrap(),config::hex::<1>(s).unwrap());
        pairs+=1;
    }}
    let ordinary=base();
    let raw=serde_json::to_vec(&ordinary).unwrap();
    let representative=compare(&raw).unwrap();
    let pretty=serde_json::to_vec_pretty(&ordinary).unwrap();
    assert_eq!(compare(&pretty).unwrap(),representative);
    let paths=["/pcr0","/pcr1","/pcr2","/manifest/executable_sha256","/manifest/model_sha256","/manifest/tokenizer_sha256"];
    let mut casing=ordinary.clone();
    for path in paths {
        let slot=casing.pointer_mut(path).unwrap();
        *slot=json!(slot.as_str().unwrap().to_ascii_uppercase());
    }
    assert_eq!(compare(&serde_json::to_vec(&casing).unwrap()).unwrap(),representative);
    let mut nonzero=ordinary.clone();
    for key in ["pcr0","pcr1","pcr2"] { nonzero[key]=json!("00".repeat(47)+"01"); }
    assert!(compare(&serde_json::to_vec(&nonzero).unwrap()).is_some());
    let mut all_zero_digest=ordinary.clone();
    all_zero_digest["manifest"]["executable_sha256"]=json!("00".repeat(32));
    assert!(compare(&serde_json::to_vec(&all_zero_digest).unwrap()).is_some());
    let rejects=|v|assert!(compare(&serde_json::to_vec(&v).unwrap()).is_none());
    for key in ["pcr0","pcr1","pcr2"] {
        let mut v=ordinary.clone();v[key]=json!("00".repeat(48));rejects(v);
    }
    for path in paths {
        let mut v=ordinary.clone();let item=v.pointer_mut(path).unwrap();
        *item=json!(&item.as_str().unwrap()[2..]);rejects(v);
    }
    for (key,value) in [("version",json!(2)),("model_bytes",json!(1192099839)),("model_bytes",json!(1192099841))] {
        let mut v=ordinary.clone();v["manifest"][key]=value;rejects(v);
    }
    println!("{}",json!({"signed_alphabet_pairs":pairs,"accepted_policy_encodings":5,"rejected_policy_encodings":12,
                         "lowercase_fixture_sha256":lower(&Sha256::digest(raw)),"lowercase_fixture":representative}));
}
