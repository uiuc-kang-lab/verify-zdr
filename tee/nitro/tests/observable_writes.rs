//! Software fixture for the real stream adapter and checked protocol sequence.
//! The registry is test-only evidence; these tests do not model Nitro hardware.
#![cfg(all(unix,feature="client"))]
use confined_nitro::{config::*,protocol};
use confined_tee::{channel::*,policy::*};
use std::{io::{self,Read,Write},os::unix::net::UnixStream,sync::{Arc,Mutex},time::Duration};

const EVIDENCE:&[u8]=b"test-evidence-token";
const SECRET:&str="never-write-this-private-request";
const ANSWER:&[u8]=b"never-write-this-private-response";
#[derive(Clone,Default)]
struct Authority(Arc<Mutex<Option<VerifiedEvidence>>>);
impl EvidenceProvider for Authority {
    fn evidence(&mut self,report_data:Digest)->Result<Vec<u8>,Error> {
        *self.0.lock().unwrap()=Some(VerifiedEvidence {
            profile:SecurityProfile {platform:PLATFORM.into(),measurement:vec![1;32],
                debug:false,application_enclave:false,tcb_status:TcbStatus::AwsManaged},report_data,
        });
        Ok(EVIDENCE.to_vec())
    }
}
impl EvidenceVerifier for Authority {
    fn verify(&mut self,bytes:&[u8])->Result<VerifiedEvidence,Error> {
        if bytes!=EVIDENCE {return Err(Error::Evidence);}
        self.0.lock().unwrap().clone().ok_or(Error::Evidence)
    }
}
struct Observed {stream:UnixStream,bytes:Arc<Mutex<Vec<u8>>>,remaining:usize}
impl Read for Observed {
    fn read(&mut self,bytes:&mut[u8])->io::Result<usize> {self.stream.read(bytes)}
}
impl Write for Observed {
    fn write(&mut self,bytes:&[u8])->io::Result<usize> {
        if self.remaining==0 {return Err(io::Error::new(io::ErrorKind::BrokenPipe,"injected partial write"));}
        let n=bytes.len().min(self.remaining);
        let written=self.stream.write(&bytes[..n])?;
        self.bytes.lock().unwrap().extend_from_slice(&bytes[..written]);
        self.remaining-=written;
        Ok(written)
    }
    fn flush(&mut self)->io::Result<()> {self.stream.flush()}
}
fn attempt(server_budget:usize,client_budget:usize,production_root:bool)->(bool,bool,Vec<u8>,Vec<u8>) {
    let identity=DeploymentIdentity {executable:[1;32],model:[2;32],tokenizer:[3;32],configuration:CHANNEL.digest()};
    let policy=Policy {platform:PLATFORM.into(),measurement:vec![1;32],deployment:identity.clone()};
    let mut authority=Authority::default();
    let mut verifier=authority.clone();
    let (client,server)=UnixStream::pair().unwrap();
    client.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    server.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    let client_bytes=Arc::new(Mutex::new(Vec::new()));
    let server_bytes=Arc::new(Mutex::new(Vec::new()));
    let mut client=Observed {stream:client,bytes:client_bytes.clone(),remaining:client_budget};
    let mut server=Observed {stream:server,bytes:server_bytes.clone(),remaining:server_budget};
    let worker=std::thread::spawn(move || protocol::serve(&mut server,identity,&mut authority,
        Box::new(snow::resolvers::DefaultResolver),|body,out| {
            assert_eq!(protocol::decode_request(body).unwrap().0,SECRET);
            out.fill(0x95);
            out[..ANSWER.len()].copy_from_slice(ANSWER);
            Ok(ANSWER.len())
        }).is_ok());
    let session=if production_root {
        protocol::connect_nitro(&mut client,&policy,Box::new(snow::resolvers::DefaultResolver))
    } else {
        protocol::connect(&mut client,&policy,&mut verifier,Box::new(snow::resolvers::DefaultResolver))
    };
    let succeeded=match session {
        Ok(session)=>match protocol::request(&mut client,session,&protocol::encode_request(SECRET,1).unwrap()) {
            Ok(response)=>{assert_eq!(response.body(),ANSWER);true},Err(_)=>false,
        },Err(_)=>false,
    };
    drop(client);
    let server_succeeded=worker.join().unwrap();
    let sent_client=client_bytes.lock().unwrap().clone();
    let sent_server=server_bytes.lock().unwrap().clone();
    for wire in [&sent_client,&sent_server] {
        assert!(!wire.windows(SECRET.len()).any(|part|part==SECRET.as_bytes()));
        assert!(!wire.windows(ANSWER.len()).any(|part|part==ANSWER));
    }
    (server_succeeded,succeeded,sent_server,sent_client)
}
fn lengths(mut bytes:&[u8])->Vec<usize> {
    let mut out=Vec::new();
    while !bytes.is_empty() {
        let n=u32::from_be_bytes(bytes[..4].try_into().unwrap()) as usize;
        assert!(bytes.len()>=n+4);
        out.push(n);
        bytes=&bytes[n+4..];
    }
    out
}
#[test]
fn actual_server_and_client_only_emit_public_metadata_and_ciphertext() {
    let (server_ok,client_ok,server,client)=attempt(usize::MAX,usize::MAX,false);
    assert!(server_ok&&client_ok);
    assert_eq!(lengths(&server),[176+EVIDENCE.len(),48,26+ANSWER.len()]);
    assert_eq!(lengths(&client),[32,48,25+8+SECRET.len(),32]);
}
#[test]
fn partial_writes_at_every_protocol_phase_never_fall_back_to_plaintext() {
    let server_offer=4+176+EVIDENCE.len();
    let server_response=server_offer+52;
    for start in [0,server_offer,server_response] {
        for inside in [0,1,4,10] {
            let budget=start+inside;
            let (server_ok,_,server,_)=attempt(budget,usize::MAX,false);
            assert!(!server_ok);
            assert_eq!(server.len(),budget);
        }
    }
    let client_request=36+52;
    let client_receipt=client_request+4+25+8+SECRET.len();
    for start in [0,36,client_request,client_receipt] {
        for inside in [0,1,4,10] {
            let budget=start+inside;
            let (_,client_ok,_,client)=attempt(usize::MAX,budget,false);
            assert!(!client_ok);
            assert_eq!(client.len(),budget);
        }
    }
}

#[test]
fn production_client_rejects_fixture_issuer_before_handshake() {
    let (server_ok,client_ok,server,client)=attempt(usize::MAX,usize::MAX,true);
    assert!(!server_ok && !client_ok);
    assert_eq!(lengths(&server),[176+EVIDENCE.len()]);
    assert_eq!(lengths(&client),[32]);
}
