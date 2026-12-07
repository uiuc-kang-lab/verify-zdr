// The checker supplies the pinned ordinary Snow resolver, issuer, markers,
// attestation parser, and production Workspace from the two identified sources.
use confined_producer::issued_model;
use std::{cell::Cell,path::Path};

const NONCE:[u8;32]=[9;32];
const ID:[u8;8]=[7;8];
const PROMPT:&[u8]=b"What is 2 + 2?";
const ANSWER:&[u8]=b"2 + 2 = 4.";
const REQ:u32=16392;
const RESP:u32=61440;
fn frame(bytes:&[u8])->Vec<u8>{[&(bytes.len() as u32).to_be_bytes()[..],bytes].concat()}

#[derive(Clone,Copy,Debug,PartialEq)]
enum Case { Success, Rejected, Cancelled, StopBeforeRequest, StopBeforeReceipt, ShortReceipt }
struct Trace { incoming:VecDeque<u8>, writing:Vec<u8>, frames:usize, read:usize, opened:Option<Vec<u8>> }
struct Peer {
    trace:Rc<RefCell<Trace>>, case:Case,
    pending:Option<nk::Initiator<noise::Primitives>>, client:Option<nk::Channel<noise::Primitives>>,
}
impl Io for Peer {
    fn observed(&self)->Seq<u8>{unreachable!()}
    fn received(&self)->Seq<u8>{unreachable!()}
    fn read_exact(&mut self,buf:&mut[u8])->bool{
        let mut t=self.trace.borrow_mut();
        let n=buf.len().min(t.incoming.len());
        for b in &mut buf[..n]{*b=t.incoming.pop_front().unwrap();}
        t.read+=n;
        n==buf.len()
    }
    fn write_all(&mut self,b:&[u8])->bool{self.trace.borrow_mut().writing.extend(b);true}
    fn flush(&mut self)->bool{
        let mut t=self.trace.borrow_mut();
        let raw=std::mem::take(&mut t.writing);
        assert_eq!(u32::from_be_bytes(raw[..4].try_into().unwrap()) as usize,raw.len()-4);
        let bytes=&raw[4..];
        t.frames+=1;
        match t.frames {
            1=>{
                let offer=b::offer::decode(bytes).unwrap();
                assert_eq!(offer.evidence,&[0xff,offer.key[0]]);
                assert!(nitro_client::verify_claims(&Audit,offer.evidence).is_none());
                let binding=digest(&preimage::binding(&NONCE,&offer.key,&digest(&preimage::deployment(&offer.deployment))));
                let mut first=[0u8;48];
                self.pending=Some(nk::initiate(engine(88),&offer.key,&binding,&mut first).unwrap());
                t.incoming.extend(frame(&first));
            },
            2=>{
                let mut client=nk::finish_initiator(self.pending.take().unwrap(),bytes).unwrap();
                let tag=if self.case==Case::Rejected{b"BAD!"}else{b"ZNR1"};
                let request=[&[1u8][..],&ID,tag,&8u32.to_be_bytes(),PROMPT].concat();
                let mut out=vec![0;request.len()+16];
                assert_eq!(client.seal_once(&request,&mut out).unwrap(),out.len());
                t.incoming.extend(frame(&out));self.client=Some(client);
            },
            3=>{
                let mut response=vec![0;bytes.len()-16];
                assert_eq!(self.client.as_mut().unwrap().open_once(bytes,&mut response).unwrap(),response.len());
                let (status,body)=match self.case{
                    Case::Rejected=>(1,&[][..]),Case::Cancelled=>(2,&[][..]),_=>(0,ANSWER),
                };
                assert_eq!(response,[&[2u8][..],&ID,&[status],body].concat());
                t.opened=Some(response);
                let mut receipt=frame(&digest(bytes));
                if self.case==Case::ShortReceipt{receipt.pop();}
                t.incoming.extend(receipt);
            },
            _=>panic!("unexpected fourth output"),
        }
        true
    }
}
fn main(){
    let path=std::env::args_os().nth(1).expect("packed model path");
    let weights=std::fs::read(Path::new(&path)).unwrap();
    assert_eq!(weights.len(),1192099840);
    use sha2::Digest as _;
    assert_eq!(format!("{:x}",sha2::Sha256::digest(&weights)),
               "a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9");
    let mut workspace=workspace::Workspace::new().unwrap();
    for case in [Case::Success,Case::Rejected,Case::Cancelled,Case::StopBeforeRequest,Case::StopBeforeReceipt,Case::ShortReceipt] {
        let owner=42usize;
        let polls=Cell::new(0);
        let producer=workspace.producer(&weights,||{polls.set(polls.get()+1);case==Case::Cancelled}).unwrap();
        let issuer=Restricted{mode:0,log:Rc::new(RefCell::new(vec![]))};
        let mut fields=[[0u8;32];4];
        fields[3]=digest(&preimage::configuration(REQ,RESP));
        let noise=b::noise::Noise::<_,SharedHash<HashChoiceOnly>>::new(engine(41));
        let provider=Provider::<_,_,_,HashChoiceOnly>::new(noise,issuer,Audit,
            Request{context:owner,nonce:[0;32],fields,req:REQ,rsp:RESP},Ghost::assume_new());
        let trace=Rc::new(RefCell::new(Trace{incoming:frame(&NONCE).into(),writing:vec![],frames:0,read:0,opened:None}));
        let peer=Peer{case,trace:trace.clone(),pending:None,client:None};
        let service=bridge::enroll(provider,peer,producer);
        let stop=match case{Case::StopBeforeRequest=>Some(Stage::Request),Case::StopBeforeReceipt=>Some(Stage::Receipt),_=>None};
        let outcome=issued_model::run_model(service,owner,&mut Forward::new(stop));
        match (case,outcome){
            (Case::StopBeforeRequest,Run::End(End::Stopped(Stage::Request),..))=>{},
            (Case::StopBeforeReceipt,Run::End(End::Stopped(Stage::Receipt),..))=>{},
            (Case::ShortReceipt,Run::End(End::Refused(Stage::Receipt),..))=>{},
            (Case::Success|Case::Rejected|Case::Cancelled,Run::End(End::Matched,..))=>{},
            _=>panic!("incorrect service outcome"),
        }
        let t=trace.borrow();
        let before_receipt=88+4+9+8+PROMPT.len()+16;
        let expected_read=match case{Case::StopBeforeRequest=>88,Case::StopBeforeReceipt=>before_receipt,
            Case::ShortReceipt=>before_receipt+35,_=>before_receipt+36};
        assert_eq!(t.read,expected_read);
        assert_eq!(t.frames,if case==Case::StopBeforeRequest{2}else{3});
        assert_eq!(t.opened.is_some(),case!=Case::StopBeforeRequest);
        assert_eq!(polls.get()>0,!matches!(case,Case::Rejected|Case::StopBeforeRequest));
        println!("{case:?} {} {} {}",t.frames,t.read,t.opened.as_ref().map_or(0,|r|r.len()));
    }
}
