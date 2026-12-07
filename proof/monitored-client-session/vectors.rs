include!(concat!(env!("CARGO_MANIFEST_DIR"), "/original_modules.rs"));
use confined_boundary::{
    attestation_path::Primitives, effects, incremental_signing_monitor::Slot,
    monitored_client_session::authorize, monitored_signing_callback::canonical,
    offer, online_signing_adapter::RawOracle, packaged_offer, preimage, release_policy_wire,
    stream::{Checked,Raw,Step},
};
use confined_tee::channel::noise_initiator;
use sha2::{Digest,Sha256};
use std::io::{self, Read, Write};

// STREAM_AND_RECEIPT_PRIMITIVES

#[derive(Default)]
struct VerifierPort { pending: Option<bool>, sent:usize, received:usize }
impl RawOracle for VerifierPort {
    fn send_check_raw(&mut self, key:&[u8], message:&[u8], signature:&[u8]) {
        assert!(self.pending.is_none());
        let verifier=selected_verifier::NativeVerifier;
        self.pending=Some(verifier.hash384(message).is_some_and(|d| verifier.verify_signature(key,&d,signature)));
        self.sent+=1;
    }
    fn receive_check_raw(&mut self)->bool {
        self.received+=1;
        self.pending.take().expect("no pending call")
    }
}
struct Link { input:io::Cursor<Vec<u8>>, sent:Vec<u8>, flushes:usize, flush_ok:bool }
impl Read for Link {
    fn read(&mut self,b:&mut[u8])->io::Result<usize> { self.input.read(b) }
}
impl Write for Link {
    fn write(&mut self,b:&[u8])->io::Result<usize> { self.sent.write(b) }
    fn flush(&mut self)->io::Result<()> {
        self.flushes+=1;
        if self.flush_ok { Ok(()) } else { Err(io::Error::other("probe flush stopped")) }
    }
}

fn stopped(raw:&[u8], inbound:&[u8], flush_ok:bool, challenge_attempted:bool) {
    let mut link=Link {input:io::Cursor::new(inbound.to_vec()),sent:vec![],flushes:0,flush_ok};
    let challenge=[0x52;32];
    let mut plain=[0;61450];
    let mut slots=[Slot::empty();2];
    let mut arena=[0;128];
    let mut port=canonical(VerifierPort::default(),&mut slots,&mut arena);
    let result=authorize::<_,_,_,ReceiptHash,_,_>(selected_verifier::NativeVerifier,
        noise_initiator(Box::new(snow::resolvers::DefaultResolver)),&mut Checked::new(StreamIo(&mut link)),
        raw,&challenge,b"public fixture",&mut [0;16560],&mut [0;32],&mut [0;48],&mut [0;61466],&mut plain,
        &mut vstd::prelude::Ghost::assume_new(),&mut vstd::prelude::Ghost::assume_new(),&mut port);
    assert!(result.is_none());
    let emitted=if challenge_attempted {[vec![0,0,0,32],challenge.to_vec()].concat()} else {vec![]};
    assert_eq!(link.sent,emitted);
    assert_eq!(link.flushes,usize::from(challenge_attempted));
    assert_eq!(link.input.position() as usize,inbound.len());
    assert_eq!((port.oracle.sent,port.oracle.received,port.oracle.pending),(0,0,None));
    assert_eq!(port.audit_status(),Some(false));
}

fn main() {
    let policy=release_policy_wire::encode(&release_policy_wire::Fields {
        executable:[0x24;32],model:[0x69;32],tokenizer:[0x82;32],pcrs:[[0x54;48],[0x18;48],[0x23;48]]});
    stopped(&policy,&[],true,true);
    stopped(&policy,&[0,0],true,true);
    stopped(&policy,&[0,0,0,0],true,true);
    stopped(&policy,&[],false,true);
    stopped(&policy[..674],&[],true,false);

    let selection=packaged_offer::unpack(&selected_verifier::NativeVerifier,&policy).unwrap();
    let archive=std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    // Preserve the public archived evidence exactly. Use a local envelope with
    // correct framing and config so the production verifier actually receives it.
    let mut deployment=selection.deployment;
    let request=256;
    let response=256;
    deployment[3]=Sha256::digest(preimage::configuration(request,response)).into();
    let mut wire=vec![0u8;offer::HEADER+archive.len()];
    assert!(offer::encode(&mut wire,offer::Offer{key:[0x52;32],deployment,
        max_request:request,max_response:response,evidence:&archive}));
    let decoded=offer::decode(&wire).unwrap();
    assert_eq!(decoded.evidence,archive);
    let inbound=[(wire.len() as u32).to_be_bytes().as_slice(),&wire].concat();
    stopped(&policy,&inbound,true,true);
    println!("{{\"stops\":6,\"historical_document_bytes\":{},\"offer_payload_bytes\":{},\"archived_offer_consumed\":true,\"archived_offer_verifier_calls\":0,\"stdout_capabilities\":0}}", archive.len(),wire.len());
}
