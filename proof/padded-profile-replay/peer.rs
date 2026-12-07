//! Functional fixture peer. Python owns the Unix socketpair and passes one end on stdin.
use confined_boundary::{attestation_acceptance as acceptance, attestation_path, offer, preimage};
use confined_nitro::{config::{CHANNEL, ClientPolicy, Manifest}, protocol};
use confined_tee::{channel::{Error,EvidenceProvider,EvidenceVerifier,ServerHandshake},policy::{Policy,SecurityProfile,TcbStatus,VerifiedEvidence},wire};
use sha2::{Digest,Sha256,Sha384};
use snow::resolvers::DefaultResolver;
use std::{env,fs,io::{self,Read},os::{fd::AsFd,unix::net::UnixStream},process::Command,time::Duration};

fn hex(bytes:&[u8])->String {bytes.iter().map(|b|format!("{b:02x}")).collect()}
struct TestAuthority { checks:usize, issued:Option<[u8;32]> }
impl attestation_path::Primitives for TestAuthority {
    fn hash384(&self,b:&[u8])->Option<[u8;48]> {Some(Sha384::digest(b).into())}
    fn verify_signature(&self,point:&[u8],digest:&[u8;48],sig:&[u8])->bool {
        Command::new("python3").arg("-B").arg(env::var("VERIFY_ADAPTER").unwrap())
            .args(["verify",&hex(point),&hex(digest),&hex(sig)]).status().unwrap().success()
    }
}
impl acceptance::Primitives for TestAuthority {
    fn hash256(&self,b:&[u8])->[u8;32] {Sha256::digest(b).into()}
}
impl EvidenceProvider for TestAuthority {
    fn evidence(&mut self,binding:[u8;32])->Result<Vec<u8>,Error> {
        assert!(self.issued.replace(binding).is_none());
        let result=Command::new("python3").arg("-B").arg(env::var("ISSUER").unwrap())
            .arg(hex(&binding)).output().unwrap();
        assert!(result.status.success(),"{}",String::from_utf8_lossy(&result.stderr));
        Ok(result.stdout)
    }
}
impl EvidenceVerifier for TestAuthority {
    fn verify(&mut self,data:&[u8])->Result<VerifiedEvidence,Error> {
        self.checks+=1;
        let root=fs::read(env::var("FIXTURE_ROOT").unwrap()).unwrap();
        let result=acceptance::verify(self,&root,data,1_790_000_000).map_err(|_|Error::Evidence)?;
        let view=result.evidence();
        assert!(matches!(view.tcb,confined_boundary::policy::Tcb::AwsManaged));
        Ok(VerifiedEvidence{report_data:*view.binding,profile:SecurityProfile{
            platform:std::str::from_utf8(view.platform).unwrap().into(),measurement:view.measurement.to_vec(),
            debug:view.debug,application_enclave:view.application_enclave,tcb_status:TcbStatus::AwsManaged}})
    }
}
fn policy()->Policy {
    ClientPolicy{manifest:Manifest{version:1,model_bytes:1_192_099_840,executable_sha256:"01".repeat(32),
        model_sha256:"02".repeat(32),tokenizer_sha256:"03".repeat(32)},
        pcr0:"01".repeat(48),pcr1:"02".repeat(48),pcr2:"03".repeat(48)}.policy().unwrap()
}

fn main(){
    let args:Vec<_>=env::args().collect();
    let expect=args[2]=="match";
    let mut sock=UnixStream::from(io::stdin().as_fd().try_clone_to_owned().unwrap());
    sock.set_read_timeout(Some(Duration::from_secs(15))).unwrap();
    let mut auth=TestAuthority{checks:0,issued:None};
    let policy=policy();
    let digest=policy.deployment.configuration;
    assert_eq!(digest,CHANNEL.digest());
    if args[1]=="client" {
        let result=protocol::connect(&mut sock,&policy,&mut auth,Box::new(DefaultResolver));
        assert_eq!(result.is_ok(),expect);
        assert_eq!(auth.checks,usize::from(expect));
        println!("client {} verified={} config={}",if expect {"accepted"}else{"refused"},auth.checks,hex(&digest));
        return
    }
    let nonce:[u8;32]=wire::read_frame(&mut sock,32).unwrap().try_into().unwrap();
    let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,digest];
    let (server,offer_bytes)=ServerHandshake::begin(nonce,policy.deployment,CHANNEL,&mut auth,Box::new(DefaultResolver)).unwrap();
    let offer=offer::decode(&offer_bytes).unwrap();
    assert_eq!(offer.deployment,fields);
    assert_eq!((offer.max_request,offer.max_response),(16_392,61_440));
    let deployment=Sha256::digest(preimage::deployment(&fields)).into();
    let binding=Sha256::digest(preimage::binding(&nonce,&offer.key,&deployment)).into();
    assert_eq!(auth.issued,Some(binding));
    wire::write_frame(&mut sock,&offer_bytes,confined_tee::channel::MAX_OFFER_BYTES).unwrap();
    if expect {
        let first=wire::read_frame(&mut sock,48).unwrap();
        let (_,second)=server.finish(&first).unwrap();
        assert_eq!((first.len(),second.len()),(48,48));
        wire::write_frame(&mut sock,&second,48).unwrap();
    }
    // On refusal this observes every byte after the offer, including fragments.
    let mut suffix=Vec::new();
    sock.read_to_end(&mut suffix).unwrap();
    assert!(suffix.is_empty());
    println!("server issued=1 first={} second={} application_bytes=0 config={}",if expect{48}else{0},if expect{48}else{0},hex(&digest));
}
