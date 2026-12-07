// Use the frozen public test port and its SHA-256 implementation. The bytes in
// this provider are fixture data. No attestation verification occurs here.
mod fixture {
#![allow(dead_code)]
include!(env!("ISSUANCE_PUBLIC_FIXTURE"));
use public_context_bootstrap::{issuance_refinement::prepare,multi_context::{self,KeyPolicy,Request}};
use boot::Mode;

struct Recording {
    provider: Scoped,
    claims: Vec<Claim>,
    returns: Vec<Option<usize>>,
}
impl Issuer for Recording {
    type Permit=Claim;
    fn activity(&self)->Seq<boot::IssueEvent>{unreachable!()}
    fn digest(_:Seq<u8>)->[u8;32]{unreachable!()}
    fn authorized(_:Claim)->bool{unreachable!()}
    fn statement(p:&Claim)->Claim{*p}
    fn issued(_:Claim,_:Seq<u8>)->bool{unreachable!()}
    fn hash(bytes:&[u8])->[u8;32]{sha(bytes)}
    fn authorize(&mut self,c:&Claim)->Option<Claim>{
        self.claims.push(*c);
        self.provider.authorize(c)
    }
    fn issue(&mut self,c:Claim)->Option<Vec<u8>>{
        let value=self.provider.issue(c);
        self.returns.push(value.as_ref().map(Vec::len));
        value
    }
}
fn same(c:&Claim,actual:&Claim) {
    assert_eq!((c.context,c.key,c.challenge,c.deployment,c.request,c.response,c.binding),
               (actual.context,actual.key,actual.challenge,actual.deployment,actual.request,actual.response,actual.binding));
}
pub fn run_cases() {
    let cfg=[b"confined-tee/config/v1\0one-request\0no-resume\0no-early-data\0Noise_NK_25519_ChaChaPoly_SHA256".as_slice(),
        &257u32.to_be_bytes(),&4098u32.to_be_bytes()].concat();
    let fields=[[4;32],[7;32],[8;32],sha(&cfg)];
    // The fixture provider admits contexts 0 and 1. KeyPolicy can stop sooner
    // based on the last observed public key (its 31st byte).
    for (fault,max,stop,expected,docs) in [
        (Fault::None,0,0,0,0),
        (Fault::None,3,129,1,1),
        (Fault::None,3,128,2,2),
        (Fault::None,4,0,3,2),
        (Fault::ContextSilent,3,0,0,0),
        (Fault::ShortKey,3,0,0,0),
        (Fault::LongKey,3,0,0,0),
        (Fault::Unowned,3,0,1,0),
        (Fault::NoDocument,3,0,1,1),
        (Fault::EmptyDocument,3,0,1,1),
        (Fault::HugeDocument,3,0,1,1),
        (Fault::MaxDocument,1,0,1,1),
        (Fault::ReadySilent,3,0,1,1),
        (Fault::SwappedFrames,3,0,1,1),
    ] {
        let key=[129;32];
        let mut issuer=Recording{provider:Scoped{rolling:true,fault,key,authorized:0,issues:0},
            claims:Vec::new(),returns:Vec::new()};
        let mut port=Sealed::new(Port{rolling:true,fault,log:vec![],key},(0..24).collect());
        let (mut d,mut q)=pe::start(5,2);
        let mut book=Challenges::new();
        let policy=KeyPolicy{base:Request{challenge:vec![13;32],deployment:fields,request:257,response:4098},cap:9,stop};
        let game=multi_context::run(&policy,&mut issuer,&mut book,&mut d,&mut q,&mut port,max);
        let attempts=game.attempts.len();
        let mut predicted=0;
        for (index,mut a) in game.attempts.into_iter().enumerate() {
            let mode=if index==0{Mode::Fresh}else{Mode::Next};
            let k=if index==0{1}else{0};
            if let Some(c)=prepare::<Recording>(mode,&a.request,&a.history) {
                let seen=&issuer.claims[predicted];
                same(&c,seen);
                predicted+=1;
                a.history.events.truncate(2*k+3);
                a.history.packets.truncate(k+1);
                same(&prepare::<Recording>(mode,&a.request,&a.history).unwrap(),seen);
                a.history.events.pop();
                assert!(prepare::<Recording>(mode,&a.request,&a.history).is_none());
            }
        }
        assert_eq!((predicted,issuer.claims.len(),issuer.returns.len()),(expected,expected,docs));
        match fault {
            Fault::EmptyDocument=>assert_eq!(issuer.returns,vec![Some(0)]),
            Fault::HugeDocument=>assert_eq!(issuer.returns,vec![Some(16385)]),
            Fault::MaxDocument=>assert_eq!(issuer.returns,vec![Some(16384)]),
            Fault::NoDocument=>assert_eq!(issuer.returns,vec![None]),
            _=>{},
        }
        println!("{fault:?} cap={max} stop={stop} attempts={attempts} authorize={predicted} issue={docs}");
    }
}
}
fn main(){fixture::run_cases()}
