// Local test harness. The tag fixture checks both released key directions and epoch nonce.
use confined_boundary::noise_nk as nk;
use confined_inference::{qwen3, text, tokenizer};
use public_external::{Assignment,BranchReply,ExternalReady,MissCut,Scheduler,PublicModel};
use public_external::application_frame::{Transfer,ReadStatus,WriteStatus};
use public_external::application_lane::Digest;
use public_external::flight_sessions::{In,Out,TrafficOracle};
use public_external::flight_sessions::first_read_pool::flight_stream::{Transfer as FirstTransfer,
    flight_history::{FirstFlight,PublicProjection,HandshakeOracle,query_driver::{Call,Command,Input,Action,Feedback}}};
use std::io::Write;
use std::process::{Command as Process,Stdio};

struct Sha256;
impl Digest for Sha256 {
    fn digest(bytes:&[u8])->[u8;32] {
        let mut child=Process::new("sha256sum").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        let result=child.wait_with_output().unwrap();
        assert!(result.status.success());
        from_hex(&std::str::from_utf8(&result.stdout).unwrap()[..64])
    }
}
fn from_hex(value:&str)->[u8;32] {
    std::array::from_fn(|i|u8::from_str_radix(&value[2*i..2*i+2],16).unwrap())
}
struct Secret([u8;32]);
impl nk::Secret for Secret { fn bytes(&self)->&[u8;32] {&self.0} }
struct TestAead;
impl nk::Primitives for TestAead {
    type Secret=Secret;
    fn import(&mut self,b:&[u8;32])->Secret {Secret(*b)}
    fn generate(&mut self)->Option<Secret>{unreachable!()}
    fn hash(&mut self,_:&[u8],_:&[u8])->Secret{unreachable!()}
    fn public(&mut self,_:&Secret)->[u8;32]{unreachable!()}
    fn dh(&mut self,_:&Secret,_:&[u8;32])->Option<Secret>{unreachable!()}
    fn seal(&mut self,k:&Secret,n:u64,ad:&[u8],p:&[u8],out:&mut[u8])->usize {
        assert_eq!(k.0,[0x62;32]); assert!(ad.is_empty()); assert_eq!(n,0);
        out[..p.len()].copy_from_slice(p);out[p.len()..].fill(0xb2);p.len()+16
    }
    fn open(&mut self,k:&Secret,n:u64,ad:&[u8],c:&[u8],p:&mut[u8])->Option<usize> {
        assert_eq!(k.0,[0x51;32]);assert!(ad.is_empty());assert_eq!(n,0);
        let end=c.len().checked_sub(16)?;
        if c[end..]!=[0xa1;16] {return None;}
        p.copy_from_slice(&c[..end]);Some(end)
    }
    fn wipe(&mut self,out:&mut[u8]){out.fill(0);}
}
struct Game;
impl HandshakeOracle for Game {
    type Reply=BranchReply;
    fn first(&mut self,_:Call)->Option<FirstFlight>{unreachable!()}
    fn respond(&mut self,c:Call,first:FirstFlight)->Option<BranchReply>{
        assert_eq!(c.context,0);assert_eq!(first.key,[0x24;32]);assert_eq!(first.tag,[0x24;16]);
        Some(BranchReply::Released(FirstFlight{key:[0x35;32],tag:[0x35;16]},[0x51;32],[0x62;32]))
    }
}
impl TrafficOracle for Game {fn apply(&mut self,_:Call,_:In)->Out{panic!("honest application port reached")}}
struct Identity;
impl PublicProjection for Identity {fn project(x:[u8;32])->[u8;32]{x}}
fn frame(b:&[u8])->Vec<u8>{[(b.len() as u32).to_be_bytes().as_slice(),b].concat()}
fn ready()->ExternalReady{
    let mut s=Scheduler::<Game,Identity,Sha256>::new(Game,1,0);
    for phase in [Input::Start,Input::Context,Input::Prologue] {
        if phase==Input::Context {assert_eq!(s.setup(Command::Epoch),Action::Enrolled(0));}
        assert!(matches!(s.setup(Command::Ask(phase,0)),Action::Forward(_)));
        assert_eq!(s.setup(Command::Feedback(phase,0,Feedback::Output)),Action::Recorded);
    }
    assert!(s.open_responder(0));assert!(s.read_first(0,FirstTransfer::Progress(&48u32.to_be_bytes())));
    assert!(s.read_first(0,FirstTransfer::Progress(&[0x24;48])));
    let mut cut=MissCut::capture(s,Assignment{context:0});
    let mut packet=vec![];for n in [3,1,48] {packet.extend(cut.write(Transfer::Progress(n)));}
    assert_eq!(packet,frame(&[0x35;48]));
    cut.flush(true).1.unwrap()
}
struct Scratch {
    cache:Vec<u32>,template:Vec<u8>,prompt:Vec<u32>,generated:Vec<u32>,
    scratch:Vec<u32>,normalized:Vec<u8>,logits:Vec<f32>,
}
fn context_limit_prompt()->String {
    let (mut template,mut tokens,mut scratch,mut normalized)=(vec![0;32768],vec![0;8192],vec![0;32768],vec![0;32768]);
    let mut user=String::from(" a");
    for _ in 0..4 {
        let n=tokenizer::format_chat(None,&user,&mut template).unwrap();
        let prompt=std::str::from_utf8(&template[..n]).unwrap();
        let count=tokenizer::encode(prompt,&mut tokens,&mut scratch,&mut normalized).unwrap();
        if count==2048 {return user;}
        let words=user.len()/2+2048-count;
        user=" a".repeat(words);
    }
    panic!("could not construct a 2048-token formatted prompt");
}
#[derive(Clone,Copy,PartialEq)]
enum Case { Complete,Cancelled,Rejected,InvalidTag,InvalidEnvelope,WrongReceipt,FailedResponseFlush }
fn run(case:Case,model:&PublicModel<Sha256>,s:&mut Scratch,limit:&str){
    let user=if case==Case::Rejected {&[0xff][..]} else if case==Case::Complete {limit.as_bytes()} else {b"hello"};
    let request=[&[if case==Case::InvalidEnvelope {7}else{1}][..],b"local-id",b"ZNR1",&1u32.to_be_bytes(),user].concat();
    let c=[request.as_slice(),&[if case==Case::InvalidTag {0xff}else{0xa1};16]].concat();
    let wire=frame(&c);let mut state=ready(); let mut off=0;
    while let ReadStatus::Need(n)=state.read_status() {
        let end=off+n.min(211);
        assert!(state.read(Transfer::Progress(&wire[off..end])));off=end;
    }
    let buffers=text::Buffers{template:&mut s.template,prompt_tokens:&mut s.prompt,generated_tokens:&mut s.generated,
        tokenizer_scratch:&mut s.scratch,normalized:&mut s.normalized,logits:&mut s.logits};
    let out=state.answer_public(TestAead,model,&mut s.cache,buffers,case!=Case::Complete);
    if matches!(case,Case::InvalidEnvelope|Case::InvalidTag) {assert!(out.is_none());return;}
    let mut out=out.unwrap().into_writer();let mut response=vec![];
    while matches!(out.status(),WriteStatus::Pending){
        let n=out.pending().len().min(7);
        response.extend_from_slice(out.advance(Transfer::Progress(n)));
    }
    let status=match case{Case::Complete=>0,Case::Rejected=>1,_=>2};
    let expected=[&[2][..],b"local-id",&[status],&[0xb2;16]].concat();
    assert_eq!(response,frame(&expected));
    let receipt=out.finish(case!=Case::FailedResponseFlush);
    if case==Case::FailedResponseFlush {assert!(receipt.is_none());return;}
    let mut receipt=receipt.unwrap();let mut digest=Sha256::digest(&expected);
    if case==Case::WrongReceipt {digest[0]^=1;}
    let framed=frame(&digest);let mut off=0;
    while let ReadStatus::Need(n)=receipt.status(){
        let end=off+n.min(6);
        assert!(receipt.read(Transfer::Progress(&framed[off..end])));off=end;
    }
    assert_eq!(receipt.accept::<Sha256>(),case!=Case::WrongReceipt);
}
fn main(){
    let path=std::env::args_os().nth(1).unwrap();
    let sha=from_hex(&std::env::args().nth(2).unwrap());
    assert!(PublicModel::<Sha256>::checked(&[],sha).is_none());
    let weights=std::fs::read(path).unwrap();
    let model=PublicModel::<Sha256>::checked(&weights,sha).unwrap();
    let mut buffers=Scratch{cache:vec![0;28*2048*2048],template:vec![0;32768],prompt:vec![0;4096],
        generated:vec![0;256],scratch:vec![0;32768],normalized:vec![0;32768],logits:vec![0.0;qwen3::VOCAB]};
    let limit=context_limit_prompt();
    for case in [Case::Complete,Case::Cancelled,Case::Rejected,Case::InvalidTag,Case::InvalidEnvelope,Case::FailedResponseFlush,Case::WrongReceipt]{
        run(case,&model,&mut buffers,&limit);
    }
    println!("public model verified; 2048-token context-limit completion, cancellation, bad UTF-8, bad tag, bad envelope, failed flush, wrong receipt");
}
