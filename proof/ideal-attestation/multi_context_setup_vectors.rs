// Reuse the frozen ordinary public-port and authorized-provider fixtures.
pub mod fixture{
#![allow(dead_code)]
include!("public_context_bootstrap_vectors.rs");
use multi_context_setup::multi_context::{self as multi,Attempt,End,Policy,Request};

struct Schedule{limit:usize,stop_key:Option<u8>,deployment:[[u8;32];4]}
impl Policy for Schedule{
    fn choose(&self,_past:Seq<multi::PublicAttempt>)->Option<Request>{unreachable!("erased specification")}
    fn decide(&self,past:&[Attempt])->Option<Request>{
        if past.len()>=self.limit{return None;}
        let nonce=if let Some(a)=past.last(){
            let Status::Ready(o)=&a.status else{panic!("a terminal result reached the policy")};
            if self.stop_key==Some(o.claim.key[30]){return None;}
            let mut n=o.claim.challenge;
            if past.len()>1{n[0]^=o.claim.key[30];}
            n
        }else{[27u8;32]};
        Some(Request{challenge:nonce.to_vec(),deployment:self.deployment,request:257,response:4098})
    }
}
// The predecessor's fixture authorizes only two context slots. This fixture
// explicitly enrolls three public keys for the three-context sample.
struct Three(Scoped);
impl Issuer for Three{
    type Permit=Claim;
    fn activity(&self)->Seq<boot::IssueEvent>{self.0.activity()}
    fn digest(b:Seq<u8>)->[u8;32]{Scoped::digest(b)}
    fn authorized(c:Claim)->bool{Scoped::authorized(c)}
    fn statement(c:&Claim)->Claim{*c}
    fn issued(c:Claim,b:Seq<u8>)->bool{Scoped::issued(c,b)}
    fn hash(b:&[u8])->[u8;32]{sha(b)}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{
        self.0.authorized+=1;let mut key=self.0.key;key[30]^=c.context as u8;
        (c.context<3 && c.key==key).then_some(*c)
    }
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{self.0.issue(c)}
}
struct Routed{base:Port,silent:Option<usize>,role:Vec<(Call,u64)>}
impl PacketPort for Routed{
    type State=u64;
    fn state(&self)->u64{(self.base.log.len()+self.role.len()) as u64}
    fn invocations(&self)->Seq<pe::Wire>{unreachable!("erased specification")}
    fn game()->pe::PacketOracle<u64,u64>{unreachable!("erased specification")}
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,word:u64)->Option<Vec<u8>>{
        if matches!(call.channel,Input::ResponderFlight|Input::InitiatorFirst){
            assert!(matches!((call.channel,args),(Input::ResponderFlight,Arguments::Peer(_, _))|(Input::InitiatorFirst,Arguments::Unit)));
            assert_eq!(address,Address::Session(1,1));self.role.push((call,word));return Some(vec![42]);
        }
        let result=self.base.invoke(call,address,args,word);
        if call.channel==Input::Context && self.silent==Some(call.context){None}else{result}
    }
}
fn args()->pe::arguments::Buffers{pe::arguments::Buffers{key:[0;32],first:vec![],second:vec![],third:vec![],original:false,counter:0}}
struct Case{n:usize,policy:usize,stop:Option<u8>,epochs:usize,silent:Option<usize>,prior:bool,expected:(End,usize,usize)}
pub fn verify(){
    let cfg:Vec<u8>=[b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0Noise_NK_25519_ChaChaPoly_SHA256".as_slice(),
        &257u32.to_be_bytes(),&4098u32.to_be_bytes()].concat();
    let fields=[[4;32],[7;32],[8;32],sha(&cfg)];let key=[129;32];
    let cases=[
        Case{n:0,policy:3,stop:None,epochs:3,silent:None,prior:false,expected:(End::Limit,0,0)},
        Case{n:4,policy:0,stop:None,epochs:3,silent:None,prior:false,expected:(End::Policy,0,0)},
        Case{n:1,policy:5,stop:None,epochs:3,silent:None,prior:false,expected:(End::Limit,1,3)},
        Case{n:4,policy:4,stop:Some(129),epochs:4,silent:None,prior:false,expected:(End::Policy,1,3)},
        Case{n:4,policy:4,stop:Some(128),epochs:4,silent:None,prior:false,expected:(End::Policy,2,5)},
        Case{n:3,policy:4,stop:None,epochs:4,silent:None,prior:false,expected:(End::Limit,3,7)},
        Case{n:4,policy:2,stop:None,epochs:4,silent:None,prior:false,expected:(End::Policy,2,5)},
        Case{n:4,policy:4,stop:None,epochs:1,silent:None,prior:false,expected:(End::Terminal,2,3)},
        Case{n:4,policy:4,stop:None,epochs:3,silent:Some(1),prior:false,expected:(End::Terminal,2,4)},
        Case{n:4,policy:4,stop:None,epochs:3,silent:Some(0),prior:false,expected:(End::Terminal,1,2)},
        Case{n:2,policy:4,stop:None,epochs:3,silent:None,prior:true,expected:(End::Terminal,1,0)}
    ];
    for (index,c) in cases.into_iter().enumerate(){
        let policy=Schedule{limit:c.policy,stop_key:c.stop,deployment:fields};
        let mut issuer=Three(Scoped{rolling:true,fault:Fault::None,key,authorized:0,issues:0});
        let mut port=Sealed::new(Routed{base:Port{rolling:true,fault:Fault::None,log:vec![],key},silent:c.silent,role:vec![]},
                                 (0..20u64).rev().collect());
        let (mut d,mut q)=pe::start(c.epochs,3);let mut book=Challenges::new();
        if c.prior{pe::dispatch(&mut d,&mut q,&mut port,Command::Ask(Input::Start,0),args(),0);}
        let initial=q.calls.len();
        let t=if let Some(stop)=c.stop{
            let checked=multi::KeyPolicy{base:Request{challenge:vec![27;32],deployment:fields,request:257,response:4098},cap:c.policy,stop};
            multi::run(&checked,&mut issuer,&mut book,&mut d,&mut q,&mut port,c.n)
        }else{multi::run(&policy,&mut issuer,&mut book,&mut d,&mut q,&mut port,c.n)};
        let (end,attempts,calls)=c.expected;assert_eq!(t.end,end);assert_eq!(t.attempts.len(),attempts);
        assert_eq!(q.calls.len()-initial,calls);
        assert_eq!(t.attempts.iter().map(|a|a.history.packets.len()).sum::<usize>(),calls);
        let mut flat=Vec::new();let mut ready=0;let mut last=None;
        for (i,a) in t.attempts.iter().enumerate(){
            flat.extend(a.history.packets.iter().map(|p|p.call));
            match &a.status{
                Status::Ready(o)=>{
                    ready+=1;assert_eq!(o.claim.context,i);assert_eq!(o.claim.key[30],129^i as u8);
                    assert_eq!(a.history.events.len(),if i==0{7}else{5});assert_eq!(a.challenge(),o.claim.challenge);
                    if i==1{assert_eq!(last,Some(o.claim.challenge));}if i==2{assert_ne!(last,Some(o.claim.challenge));}
                    last=Some(o.claim.challenge);
                }
                Status::ContextSilent=>{assert_eq!(a.history.packets.last().unwrap().reply,None);assert_eq!(i+1,attempts);}
                Status::EpochRefused|Status::StartRefused=>assert_eq!(i+1,attempts),
                _=>panic!("unexpected bootstrap diagnostic"),
            }
        }
        assert_eq!(&q.calls[initial..],flat);
        // Both role operations address an earlier ready slot, even after a
        // later context fails or the public stop rule fires.
        if ready>0{
            let (first,_)=pe::dispatch(&mut d,&mut q,&mut port,Command::Ask(Input::ResponderFlight,0),args(),0);
            assert!(matches!(first,query_driver::Action::Forward(_)));
            assert_eq!(d.step(Command::Attempt(0)),query_driver::Action::Enrolled(0));
            let (second,_)=pe::dispatch(&mut d,&mut q,&mut port,Command::Ask(Input::InitiatorFirst,0),args(),0);
            assert!(matches!(second,query_driver::Action::Forward(_)));
        }
        let (inner,unused)=port.into_parts();let consumed=initial+calls+if ready>0{2}else{0};
        assert_eq!(unused.len(),20-consumed);assert_eq!(inner.base.log.len(),initial+calls);
        for (i,(x,_,word)) in inner.base.log.iter().enumerate(){assert_eq!(*x,q.calls[i]);assert_eq!(*word,i as u64);}
        assert_eq!(inner.role.len(),if ready>0{2}else{0});
        for (i,(call,word)) in inner.role.iter().enumerate(){assert_eq!(*word,(initial+calls+i) as u64);assert_eq!(*call,q.calls[initial+calls+i]);}
        println!("{index} {end:?} attempts={attempts} ready={ready} setup_calls={calls} suffix_calls={}",inner.role.len());
    }
}
trait Nonce{fn challenge(&self)->[u8;32];}
impl Nonce for Attempt{fn challenge(&self)->[u8;32]{self.request.challenge.as_slice().try_into().unwrap()}}
}
fn main(){fixture::verify();}
