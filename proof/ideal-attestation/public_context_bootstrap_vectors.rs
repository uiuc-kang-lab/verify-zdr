// Public fixture. The issuer is a whitelist and the port records only ordinary
// setup queries and public replies. Hashes come from the local SHA-256 tool.
use public_context_bootstrap::{packet_environment::{self as pe,arguments::Arguments,PacketPort},
    packet_reduction::Sealed,public_context::{self as boot,Challenges,Claim,Issuer,Journal,Status}};
use query_driver::{Address,Call,Command,Input};
use vstd::seq::Seq;
use std::{io::Write,process::{Command as Process,Stdio}};

fn sha(bytes:&[u8])->[u8;32]{
    let mut child=Process::new("sha256sum").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(bytes).unwrap();
    let out=child.wait_with_output().unwrap();assert!(out.status.success());
    let text=std::str::from_utf8(&out.stdout).unwrap();
    std::array::from_fn(|i|u8::from_str_radix(&text[i*2..i*2+2],16).unwrap())
}
fn frame(bytes:&[u8])->Vec<u8>{
    let mut v=(bytes.len() as u32).to_be_bytes().to_vec();v.extend_from_slice(bytes);v
}
fn hex(bytes:&[u8])->String{bytes.iter().map(|v|format!("{v:02x}")).collect()}

#[derive(Debug,Copy,Clone,PartialEq,Eq)]
enum Fault{None,StartSilent,NoSlot,ContextSilent,ShortKey,LongKey,Unowned,NoDocument,EmptyDocument,HugeDocument,
    MaxDocument,ReadySilent,SwappedFrames,Truncated,Extra,MalformedNonce,Reused,WrongConfiguration,ZeroLimit,LongLimit,PriorStart}
struct Port{rolling:bool,fault:Fault,pub log:Vec<(Call,Address,u64)>,key:[u8;32]}
impl PacketPort for Port{
    type State=u64;
    // These trait entries exist in rustc metadata; Verus erases all callers.
    fn state(&self)->u64{self.log.len() as u64}
    fn invocations(&self)->Seq<pe::Wire>{unreachable!("erased specification")}
    fn game()->pe::PacketOracle<u64,u64>{unreachable!("erased specification")}
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,word:u64)->Option<Vec<u8>>{
        self.log.push((call,address,word));
        let mut key=self.key;if self.rolling{key[30]^=call.context as u8;}
        match (call.channel,args){
            (Input::Start,Arguments::Unit)=>{assert_eq!(address,Address::Root);
                (self.fault!=Fault::StartSilent).then_some(vec![1,4,9])}
            (Input::Context,Arguments::Unit)=>{
                assert_eq!(address,Address::Context(call.context as u128+1));
                match self.fault {Fault::ContextSilent=>None,Fault::ShortKey=>Some(key[..31].to_vec()),
                    Fault::LongKey=>Some(vec![3;33]),_=>Some(key.to_vec())}
            }
            (Input::Prologue,Arguments::Prologue(prologue,nonce,offer))=>{
                assert_eq!(address,Address::Context(call.context as u128+1));
                assert_eq!(&offer[4..36],&key);assert_eq!(nonce.len(),32);assert_eq!(prologue.len(),32);
                let mut raw=b"zdr-tee/deployment-identity/v1\0".to_vec();raw.extend_from_slice(&offer[36..164]);let dep=sha(&raw);
                let mut raw=b"confined-tee/attested-channel/v1\0Noise_NK_25519_ChaChaPoly_SHA256".to_vec();
                raw.extend_from_slice(&nonce);raw.extend_from_slice(&key);raw.extend_from_slice(&dep);assert_eq!(prologue,sha(&raw));
                let mut ready=frame(&nonce);ready.extend(frame(&offer));
                match self.fault{
                    Fault::ReadySilent=>None,Fault::SwappedFrames=>{let mut x=frame(&offer);x.extend(frame(&nonce));Some(x)},
                    Fault::Truncated=>{ready.pop();Some(ready)},Fault::Extra=>{ready.push(0);Some(ready)},_=>Some(ready)
                }
            }
            _=>panic!("different setup command or arguments"),
        }
    }
}
struct Scoped{rolling:bool,fault:Fault,key:[u8;32],authorized:usize,issues:usize}
impl Issuer for Scoped{
    type Permit=Claim;
    fn activity(&self)->Seq<boot::IssueEvent>{unreachable!("erased specification")}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!("erased specification")}
    fn authorized(_:Claim)->bool{unreachable!("erased specification")}
    fn statement(permit:&Claim)->Claim{*permit}
    fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!("erased specification")}
    fn hash(bytes:&[u8])->[u8;32]{sha(bytes)}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{
        self.authorized+=1;
        let mut k=self.key;if self.rolling{k[30]^=c.context as u8;}
        (c.key==k && c.context<=1 && self.fault!=Fault::Unowned).then_some(*c)
    }
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{
        self.issues+=1;let mut k=self.key;if self.rolling{k[30]^=c.context as u8;}assert_eq!(c.key,k);
        match self.fault{Fault::NoDocument=>None,Fault::EmptyDocument=>Some(Vec::new()),Fault::HugeDocument=>Some(vec![42;16385]),
            Fault::MaxDocument=>Some(vec![27;16384]),_=>Some(vec![0xa1,0x09,0x23])}
    }
}
fn run(fault:Fault,offset:usize,print:bool){
    let (req,resp)=(match fault{Fault::ZeroLimit=>0,Fault::LongLimit=>61441,_=>257u32},4098u32);
    let mut cfg=b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0Noise_NK_25519_ChaChaPoly_SHA256".to_vec();
    cfg.extend(req.to_be_bytes());cfg.extend(resp.to_be_bytes());
    let mut fields=[[4u8;32],[7u8;32],[8u8;32],sha(&cfg)];if fault==Fault::WrongConfiguration{fields[3][19]^=3;}
    let nonce:[u8;32]=std::array::from_fn(|i|(11+i)as u8);
    let key:[u8;32]=std::array::from_fn(|i|(159+i+offset)as u8);
    let mut book=Challenges::new();if fault==Fault::Reused{book.record(nonce);}
    let mut issuer=Scoped{rolling:false,fault,key,authorized:0,issues:0};
    let mut port=Sealed::new(Port{rolling:false,fault,log:Vec::new(),key},vec![61,67,71,73,79]);
    let (mut d,mut q)=pe::start(if fault==Fault::NoSlot{0}else{offset+1},2);
    for _ in 0..offset{d.step(Command::Epoch);}
    let prior=usize::from(fault==Fault::PriorStart);
    if prior>0{pe::dispatch(&mut d,&mut q,&mut port,Command::Ask(Input::Start,0),
        pe::arguments::Buffers{key:[0;32],first:vec![],second:vec![],third:vec![],original:false,counter:0},0);}
    let mut j=Journal::begin(&d,&q,&port);
    let status=boot::bootstrap(&mut issuer,&mut book,&mut d,&mut q,&mut port,&mut j,
        if fault==Fault::MalformedNonce{&nonce[..29]}else{&nonce},fields,req,resp);
    let (channel,expected)=match (&status,fault){
        (Status::InvalidLimits,Fault::ZeroLimit|Fault::LongLimit)|(Status::ConfigurationMismatch,Fault::WrongConfiguration)|
        (Status::MalformedChallenge,Fault::MalformedNonce)|(Status::StartRefused,Fault::PriorStart)=>("preflight",0),
        (Status::StartSilent,Fault::StartSilent)|(Status::EpochRefused,Fault::NoSlot)=>("start",1),
        (Status::ContextSilent,Fault::ContextSilent)|(Status::MalformedKey,Fault::ShortKey|Fault::LongKey)|
        (Status::Denied,Fault::Unowned)|(Status::IssueFailed,Fault::NoDocument)|(Status::BadEvidence,Fault::EmptyDocument|Fault::HugeDocument)=>("context",2),
        (Status::PrologueSilent(_),Fault::ReadySilent)|(Status::MalformedReady(_),Fault::SwappedFrames|Fault::Truncated|Fault::Extra)=>("prologue",3),
        (Status::Ready(o),Fault::None|Fault::MaxDocument|Fault::Reused)=>{
            assert_eq!(o.claim.context,offset);assert_eq!(o.claim.key,key);assert_eq!(o.claim.challenge,nonce);
            assert_eq!(&o.bytes[..4],b"ZTO1");assert_eq!(&o.bytes[164..168],&req.to_be_bytes());assert_eq!(&o.bytes[168..172],&resp.to_be_bytes());
            if print{println!("sample {} {} {}",hex(&o.claim.binding),hex(&o.bytes),hex(&nonce));}
            ("ready",3)
        }
        _=>panic!("unexpected status for {fault:?}"),
    };
    let (inner,remaining)=port.into_parts();
    assert_eq!(inner.log.len(),expected+prior);assert_eq!(q.calls.len(),expected+prior);
    assert_eq!(j.history.packets.len(),expected);
    for (observed,(actual,_,_)) in j.history.packets.iter().zip(&inner.log[prior..]){
        assert_eq!(observed.call,*actual);
        if observed.call.channel==Input::Context && fault==Fault::ShortKey{assert_eq!(observed.reply.as_ref().unwrap().len(),31);}
    }
    assert_eq!(remaining,vec![61,67,71,73,79][..5-expected-prior]);
    for (i,((call,_,word),qcall)) in inner.log[prior..].iter().zip(&q.calls[prior..]).enumerate(){
        assert_eq!(*qcall,*call);assert_eq!(call.channel,[Input::Start,Input::Context,Input::Prologue][i]);
        assert_eq!(call.context,if i==0{0}else{offset});assert_eq!(*word,[79,73,71][i]);
    }
    assert_eq!(issuer.authorized,usize::from(expected==3 || matches!(fault,Fault::Unowned|Fault::NoDocument|Fault::EmptyDocument|Fault::HugeDocument)));
    assert_eq!(issuer.issues,usize::from(expected==3 || matches!(fault,Fault::NoDocument|Fault::EmptyDocument|Fault::HugeDocument)));
    println!("{fault:?} context={offset} {channel} calls={expected}");
}
fn two_contexts(){
    let cfg:Vec<u8>=[b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0Noise_NK_25519_ChaChaPoly_SHA256".as_slice(),
        &257u32.to_be_bytes(),&4098u32.to_be_bytes()].concat();
    let deployment=[[4;32],[7;32],[8;32],sha(&cfg)];
    let nonce=[27;32];let key=[129;32];let mut book=Challenges::new();
    let mut issuer=Scoped{rolling:true,fault:Fault::None,key,authorized:0,issues:0};
    let mut port=Sealed::new(Port{rolling:true,fault:Fault::None,log:vec![],key},vec![5,4,3,2,1]);
    let (mut d,mut q)=pe::start(2,2);
    for (k,mode) in [boot::Mode::Fresh,boot::Mode::Next].into_iter().enumerate(){
        let mut j=Journal::begin(&d,&q,&port);
        let st=boot::bootstrap_from(&mut issuer,&mut book,&mut d,&mut q,&mut port,&mut j,&nonce,deployment,257,4098,mode);
        let Status::Ready(o)=st else{panic!("expected Ready")};
        let mut expected=key;expected[30]^=k as u8;
        assert_eq!(o.claim.key,expected);assert_eq!(o.claim.challenge,nonce);assert_eq!(o.claim.context,k);
        assert_eq!(j.history.events.len(),if k==0{7}else{5});assert_eq!(j.history.packets.len(),if k==0{3}else{2});
    }
    let (p,unused)=port.into_parts();assert!(unused.is_empty());assert_eq!(issuer.issues,2);
    let expected=[(Input::Start,0usize),(Input::Context,0),(Input::Prologue,0),(Input::Context,1),(Input::Prologue,1)];
    for (i,((label,_,word),qcall)) in p.log.iter().zip(&q.calls).enumerate(){
        assert_eq!((label.channel,label.context),expected[i]);assert_eq!(label,qcall);assert_eq!(*word,i as u64+1);
    }
    println!("two contexts one Start five calls distinct keys same nonce");
}
fn main(){
    for fault in [Fault::None,Fault::StartSilent,Fault::NoSlot,Fault::ContextSilent,Fault::ShortKey,Fault::LongKey,Fault::Unowned,
        Fault::NoDocument,Fault::EmptyDocument,Fault::HugeDocument,Fault::MaxDocument,Fault::ReadySilent,Fault::SwappedFrames,
        Fault::Truncated,Fault::Extra,Fault::MalformedNonce,Fault::Reused,Fault::WrongConfiguration,Fault::ZeroLimit,Fault::LongLimit,Fault::PriorStart]{
        run(fault,0,fault==Fault::None);
    }
    run(Fault::None,1,false);two_contexts();
}
