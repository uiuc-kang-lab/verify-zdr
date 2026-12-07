use confined_boundary as b;
use b::{extraction, inventory, joint_source, probe::Journal};
use std::{env,fs};
use vstd::prelude::{Ghost,Seq,nat};
use b::{attestation_acceptance,attestation_path,composition::{Failure,Transport},
    handshake::{Crypto,Endpoint,Session},nitro_client::{Attested,Authority,Initiator}};

// PUBLIC_REFUSAL_PRIMITIVES

struct PublicOffer;
impl joint_source::Generator for PublicOffer {
    fn offer(&self,prior:&[u8],nonce:&[u8;32],tape:&[u8])->Option<Vec<u8>> {
        assert_eq!(prior,b"fixed before either draw");
        assert_eq!(tape[1],nonce[0]);
        match tape[0] {0=>None,1=>Some(vec![]),2=>Some(vec![1,2,3]),_=>unreachable!()}
    }
}

fn main() {
    let document=fs::read(env::args_os().nth(1).unwrap()).unwrap();
    let ev=b::attestation_parser::decode(&document).unwrap();
    let msg=b::attestation_document::signature_structure(ev.protected,ev.payload).unwrap();
    let key=extraction::certificate_point(&document[932..1570]).unwrap();
    let mut history=Journal::new();
    history.enrollment(key);
    history.signing(key,b"unrelated");
    history.signing(key,&msg);
    history.signing(key,&msg);
    assert_eq!(inventory::capture(&history),vec![msg.clone(),msg.clone()]);
    for a in 0..3u8 {for b in 0..3u8 {
        let mut l=Attested{authority:Audit,noise:Noise};
        let mut r=Attested{authority:Audit,noise:Noise};
        let policy=confined_boundary::policy::Policy{platform:b"aws-nitro-enclaves-v1",measurement:&[0;48],deployment:&[[0;32];4]};
        let (prior,x,y)=joint_source::recorded(&PublicOffer,b"fixed before either draw",&mut history,&mut l,&mut r,
            policy,&[1;32],&[2;32],&[a,1],&[b,2],Ghost::assume_new(),Ghost::assume_new());
        assert_eq!(prior,vec![msg.clone(),msg.clone()]);
        assert_eq!(x.is_some(),a!=0);assert_eq!(y.is_some(),b!=0);
        assert!(x.is_none_or(|x| x.nonce==[1;32] && x.report.is_none()));
        assert!(y.is_none_or(|y| y.nonce==[2;32] && y.report.is_none()));
        assert_eq!(history.emitted().len(),4);
    }}
    println!("9 completed or stopped public refusal pairs; two original inventory records");
}
