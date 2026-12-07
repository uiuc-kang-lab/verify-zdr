use confined_boundary::{addressed::Address, composition::Handler, effects, issued, private_return::complete_fresh, submission, Completion};
use confined_tee::channel::{client_primitives,server_primitives};
include!("receipt_hash.in");

struct Model { expected:Vec<u8>, calls:usize }
impl Handler for Model {
    fn invoke(&mut self,req:&[u8],out:&mut[u8])->Completion {
        assert_eq!(req,self.expected);
        self.calls+=1;
        out[..6].copy_from_slice(b"answer");
        Completion::Complete(6)
    }
}
struct Sink { bytes:Vec<u8>, limit:usize }
impl effects::Io for Sink {
    fn write_all(&mut self,input:&[u8])->bool {
        let n=input.len().min(self.limit.saturating_sub(self.bytes.len()));
        self.bytes.extend_from_slice(&input[..n]);
        n==input.len()
    }
    fn read_exact(&mut self,_:&mut[u8])->bool {false}
    fn flush(&mut self)->bool {true}
}
fn main() {
    for (name,token,prompt,limit,polled) in [
        ("short_prompt",2u8,"p",36,2),("longer_prompt",3,"private material",36,2),
        ("short_receipt",4,"body",35,2),("wrong_socket",1,"body",36,3),("bad_tokens",0,"body",36,2),
        ("qwen3",8,"What is 2 + 2?",36,2)
    ] {
        let mut issuer=TestAuthority{checks:0,issued:None};
        let mut verifier=TestAuthority{checks:0,issued:None};
        let mut policy=policy();
        if name=="qwen3" {
            policy.deployment.model=confined_nitro::config::hex(&env::var("MODEL_SHA256").unwrap()).unwrap();
            policy.deployment.tokenizer=confined_nitro::config::hex(&env::var("TOKENIZER_SHA256").unwrap()).unwrap();
        }
        let fields=[policy.deployment.executable,policy.deployment.model,policy.deployment.tokenizer,policy.deployment.configuration];
        let expected=confined_boundary::policy::Policy{platform:policy.platform.as_bytes(),measurement:&policy.measurement,deployment:&fields};
        let (q,r)=(16_392,61_440);
        let nonce=[9;32];
        let mut sp=server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
        let start=confined_boundary::server::start(&mut sp,&nonce,&fields,q as u32,r as u32).unwrap();
        let mut offer=vec![0;start.offer_length()];assert!(start.encode(&mut offer));
        let mut first=[0;48];let mut second=[0;48];
        let accepted=confined_boundary::client::approve(&mut client_primitives(&mut verifier,Box::new(DefaultResolver)),expected,&nonce,&offer,&mut first).unwrap();
        let ready=issued::finish(start,&first,&mut second).unwrap();
        let client=accepted.finish(&second).unwrap();
        let owner=Address{context:4,attempt:7,socket:2};
        let mut body=b"ZNR1".to_vec();
        body.extend_from_slice(&(u32::from(token)).to_be_bytes());
        body.extend_from_slice(prompt.as_bytes());
        let mut model=Model{expected:body.clone(),calls:0};
        let submitted=submission::submit(owner,client,&body);
        assert_eq!(verifier.checks,1);
        if token==0 {assert!(submitted.is_none());println!("{name} rejected");continue;}
        let s=submitted.unwrap();
        body.fill(0);
        assert_eq!(s.wire().len(),q+33);
        assert_eq!(&s.wire()[..4],((q+29) as u32).to_be_bytes());
        let mut wire=vec![0;r+34];
        let mut rx=vec![0;q+13];
        let mut opened=vec![0;q+9];
        let mut response=vec![0;r+10];
        let mut tx=vec![0;r+14];
        let held=if name=="qwen3" {
            let weights=fs::read(env::var("ZDR_WEIGHTS").unwrap()).unwrap();
            assert_eq!(&Sha256::digest(&weights)[..],&policy.deployment.model);
            assert_eq!(confined_nitro::inference::tokenizer_digest(),policy.deployment.tokenizer);
            let mut workspace=confined_nitro::inference::Workspace::new().unwrap();
            let mut producer=workspace.producer(&weights,||false).unwrap();
            s.publish(ready,&mut producer,&mut rx,&mut opened,&mut response,&mut tx,&mut wire).unwrap()
        } else {
            let held=s.publish(ready,&mut model,&mut rx,&mut opened,&mut response,&mut tx,&mut wire).unwrap();
            assert_eq!(model.calls,1);
            held
        };
        assert!(rx.iter().chain(opened.iter()).chain(response.iter()).all(|&v|v==0));
        let mut sink=Sink{bytes:Vec::new(),limit};
        let mut dst=vec![0;r+10];
        let output=complete_fresh::<_,_,ReceiptHash>(held,Address{socket:polled,..owner},&mut sink,
            &wire,&mut vec![0;r+14],&mut dst);
        if polled==owner.socket {
            let mut receipt=vec![0,0,0,32];
            receipt.extend_from_slice(&Sha256::digest(&wire[4..]));
            assert_eq!(sink.bytes,&receipt[..limit]);
        } else {assert!(sink.bytes.is_empty());}
        if polled==owner.socket && limit==36 {
            let expected:&[u8]=if name=="qwen3" {b"2 + 2 = 4."} else {b"answer"};
            let private=output.unwrap();
            assert_eq!(&private[10..],expected);
            assert_eq!(&private[..10],&[2,0,0,0,0,0,0,0,0,0]);
            assert_eq!(&dst[..10],&[2,0,0,0,0,0,0,0,0,0]);
        } else {assert!(output.is_none());}
        println!("{name} request={} response={} receipt={}",q+33,wire.len(),sink.bytes.len());
    }
}
