include!(concat!(env!("CARGO_MANIFEST_DIR"), "/original_modules.rs"));
use confined_boundary::{attested_client_session::authorize, effects, release_policy_wire, stream::{Checked,Raw,Step}};
use confined_tee::channel::noise_initiator;
use sha2::{Digest,Sha256};
use std::io::{self,Read,Write};

// STREAM_AND_RECEIPT_PRIMITIVES

struct Link { incoming:io::Cursor<Vec<u8>>, outgoing:Vec<u8>, flushes:usize, flush_ok:bool }
impl Read for Link {
    fn read(&mut self,b:&mut[u8])->io::Result<usize> {self.incoming.read(b)}
}
impl Write for Link {
    fn write(&mut self,b:&[u8])->io::Result<usize> {self.outgoing.write(b)}
    fn flush(&mut self)->io::Result<()> {
        self.flushes+=1;
        if self.flush_ok {Ok(())} else {Err(io::Error::other("write flush stopped"))}
    }
}
fn stopped(raw:&[u8], inbound:&[u8],flush_ok:bool,sends:bool) {
    let mut s=Link{incoming:io::Cursor::new(inbound.to_vec()),outgoing:vec![],flushes:0,flush_ok};
    let nonce=[0x52;32];
    let mut plain=[0;61450];
    let result=authorize::<_,_,_,ReceiptHash>(selected_verifier::NativeVerifier,
        noise_initiator(Box::new(snow::resolvers::DefaultResolver)),&mut Checked::new(StreamIo(&mut s)),
        raw,&nonce,b"private request",&mut [0;16560],&mut [0;24],&mut [0;40],&mut [0;61466],&mut plain);
    assert!(result.is_none());
    let expected=if sends {[vec![0,0,0,32],nonce.to_vec()].concat()}else{vec![]};
    assert_eq!(s.outgoing,expected);
    assert_eq!(s.flushes,usize::from(sends));
}
fn main(){
    let raw=release_policy_wire::encode(&release_policy_wire::Fields {
        executable:[0x24;32],model:[0x69;32],tokenizer:[0x82;32],pcrs:[[0x54;48],[0x18;48],[0x23;48]]});
    stopped(&raw, &[], true,true);
    stopped(&raw, &[0,0], true,true);
    stopped(&raw, &[0,0,0,0], true,true);
    stopped(&raw, &[], false,true);
    stopped(&raw[..674],&[],true,false);
    println!("{{\"empty_inbound\":true,\"partial_frame_header\":true,\"empty_frame\":true,\"challenge_flush_failed\":true,\"truncated_policy\":true}}");
}
