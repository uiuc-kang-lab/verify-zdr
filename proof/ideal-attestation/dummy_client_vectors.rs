// Two fresh, local Noise peers per case. Only the test issuer/verifier use a
// binding marker. The compiled request path uses the production ReceiptHash.
use confined_boundary::{effects::{Io, measured_prelude::{provision,dummy_epoch}}, policy::Policy, server};
use confined_tee::{channel::{self, EvidenceProvider,EvidenceVerifier,ServiceConfig}, policy::{VerifiedEvidence,SecurityProfile,TcbStatus}};
use sha2::{Digest,Sha256};
use measured_client_wire::ClientWire;
use snow::resolvers::DefaultResolver;
use std::io::{pipe, PipeReader,PipeWriter,Read,Write};
use std::thread;



struct Marker(bool);
impl EvidenceProvider for Marker {
    fn evidence(&mut self,b:[u8;32])->Result<Vec<u8>,channel::Error>{Ok(b.to_vec())}
}
impl EvidenceVerifier for Marker {
    fn verify(&mut self,b:&[u8])->Result<VerifiedEvidence,channel::Error>{
        if !self.0{return Err(channel::Error::Evidence)}
        Ok(VerifiedEvidence{report_data:b.try_into().map_err(|_|channel::Error::Evidence)?,
            profile:SecurityProfile{platform:"aws-nitro-enclaves-v1".into(),measurement:vec![3;32],
                                    debug:false,application_enclave:false,tcb_status:TcbStatus::AwsManaged}})
    }
}

#[derive(Clone,Debug)]
enum Case{Good, RejectOffer, RequestCut(usize),ReceiptCut(usize),RequestFlush,ReceiptFlush,
          ResponseCut(usize),WrongId,InvalidStatus,AuthenticatedError,BadTag, Replay(Vec<u8>)}

struct Link {
    reader:PipeReader, writer:Option<PipeWriter>, app:bool, emitted:Vec<u8>, attempted:Vec<u8>,
    max_bytes:usize, flushes:usize, fail_flush:Option<usize>, relay:Option<Case>,
}
impl Link {
    fn new(reader:PipeReader,writer:PipeWriter)->Self {
        Self{reader,writer:Some(writer),app:false,emitted:vec![],attempted:vec![],max_bytes:usize::MAX,
             flushes:0,fail_flush:None,relay:None}
    }
    fn begin(&mut self){self.app=true;self.flushes=0;}
}
impl Io for Link {
    fn read_exact(&mut self,b:&mut[u8])->bool{self.reader.read_exact(b).is_ok()}
    fn write_all(&mut self,b:&[u8])->bool{
        let Some(w)=self.writer.as_mut() else{return false};
        if !self.app{return w.write_all(b).is_ok()}
        self.attempted.extend_from_slice(b);
        let n=b.len().min(self.max_bytes.saturating_sub(self.emitted.len()));
        let captured=&b[..n];
        self.emitted.extend_from_slice(captured);
        // Honest sender observation and relay-delivered bytes are distinct.
        let mut delivery=captured.to_vec();
        match &self.relay{
            Some(Case::BadTag) if !delivery.is_empty()=>*delivery.last_mut().unwrap()^=1,
            Some(Case::Replay(old))=>{assert_eq!(old.len(),delivery.len());delivery.clone_from(old);}
            _=>{}
        }
        w.write_all(&delivery).is_ok() && n==b.len()
    }
    fn flush(&mut self)->bool{
        if self.app{self.flushes+=1;if self.fail_flush==Some(self.flushes){return false}}
        self.writer.as_mut().is_some_and(|w|w.flush().is_ok())
    }
}

fn read_frame(link:&mut Link)->Option<Vec<u8>>{
    let mut h=[0;4]; if !link.read_exact(&mut h){return None}
    let n=u32::from_be_bytes(h) as usize; assert!(n<=61466);
    let mut v=vec![0;n]; link.read_exact(&mut v).then_some(v)
}
fn write_frame(link:&mut Link,b:&[u8])->bool{
    let mut v=(b.len() as u32).to_be_bytes().to_vec();v.extend_from_slice(b);link.write_all(&v)
}

fn session(case:Case,length:usize,response_body:usize)->Vec<u8>{
    let bound=if length>1000 {61440} else {64};
    let config=ServiceConfig{max_request_bytes:bound,max_response_bytes:61440};
    let deploy=[[11;32],[12;32],[13;32],config.digest()];
    let (rx1,tx1)=pipe().unwrap();let (rx2,tx2)=pipe().unwrap();
    let mut client=Link::new(rx1,tx2);
    let server_case=case.clone();
    let peer=thread::spawn(move||{
        let mut link=Link::new(rx2,tx1);let mut issuer=Marker(true);
        let mut primitives=channel::server_primitives(&mut issuer,Box::new(DefaultResolver)).unwrap();
        let succeeded=if matches!(server_case,Case::WrongId|Case::InvalidStatus|Case::AuthenticatedError){
            // Produce a genuinely authenticated response with selected record
            // fields on this connection. Keep the #232 handle sealed.
            let nonce=read_frame(&mut link).unwrap().try_into().unwrap();
            let h=server::start(&mut primitives,&nonce,&deploy,bound,61440).unwrap();
            let mut offer=vec![0;h.offer_length()];assert!(h.encode(&mut offer));assert!(write_frame(&mut link,&offer));
            let first=read_frame(&mut link).unwrap();let mut second=[0;48];
            let (mut channel,_,_)=h.finish(&first,&mut second).unwrap();assert!(write_frame(&mut link,&second));
            link.begin();
            let ct=read_frame(&mut link).unwrap();let mut record=vec![0;ct.len()-16];
            channel.open_once(&ct,&mut record).unwrap();
            assert_eq!(&record[0..9],&[1,0,0,0,0,0,0,0,0]);
            assert_eq!(&record[9..17],b"ZNR1\0\0\0\x01");assert!(record[17..].iter().all(|&x|x==32));
            let mut response=[0;10];response[0]=2;
            if matches!(server_case,Case::WrongId){response[7]=9;}
            response[9]=if matches!(server_case,Case::InvalidStatus){255}else{1};
            let mut out=[0;26];channel.seal_once(&response,&mut out).unwrap();write_frame(&mut link,&out)
        } else {
            let r=dummy_epoch::start(provision(primitives,deploy,bound,61440),&mut link);
            if let Ok(ready)=r.result {
                link.begin();
                if let Case::ResponseCut(n)=server_case{link.max_bytes=n;}
                link.relay=Some(server_case);
                dummy_epoch::answer(ready,&mut link,response_body).is_ok()
            } else {false}
        };
        drop(link.writer.take());
        let mut receipt=vec![];link.reader.read_to_end(&mut receipt).unwrap();
        (succeeded,link.emitted,receipt)
    });
    let mut verifier=Marker(!matches!(case,Case::RejectOffer));
    let mut primitives=channel::client_primitives(&mut verifier,Box::new(DefaultResolver));
    let policy=Policy{platform:b"aws-nitro-enclaves-v1",measurement:&[3;32],deployment:&deploy};
    let init=ClientWire::start(&mut client,&mut primitives,policy,&[0x25;32]);
    let req=length+29;
    let good=if let Ok(ready)=init{
        client.begin();
        match case {Case::RequestCut(k)=>client.max_bytes=k,Case::ReceiptCut(k)=>client.max_bytes=req+k,
            Case::RequestFlush=>client.fail_flush=Some(1),Case::ReceiptFlush=>client.fail_flush=Some(2),_=>{}}
        ready.exchange(&mut client,length).is_ok()
    }else{assert!(matches!(case,Case::RejectOffer));false};
    drop(client.writer.take());
    let (sent,response,receipt)=peer.join().unwrap();
    let authorized=(8..=bound as usize).contains(&length);
    let success=authorized && matches!(case,Case::Good|Case::AuthenticatedError);
    assert_eq!(good,success,"unexpected result {case:?}");
    assert_eq!(client.emitted,client.attempted[..client.emitted.len()]);
    if !authorized || matches!(case,Case::RejectOffer) {assert!(client.emitted.is_empty()&&receipt.is_empty());return response;}
    if let Case::RequestCut(k)=case{assert_eq!(client.emitted.len(),k);assert!(!sent&&receipt.is_empty());return response}
    assert_eq!(&client.emitted[..4],&((length+25) as u32).to_be_bytes());
    if success || matches!(case,Case::ReceiptCut(_)|Case::ReceiptFlush) {
        assert!(sent);let mut want=32u32.to_be_bytes().to_vec();want.extend_from_slice(&Sha256::digest(&response[4..]));
        let cut=if let Case::ReceiptCut(n)=case{n}else{36};
        assert_eq!(&receipt,&want[..cut]);assert_eq!(&client.emitted[req..],&want[..cut]);
    }else{assert_eq!(client.emitted.len(),req);assert!(receipt.is_empty())}
    response
}

fn main(){
    let saved=session(Case::Good,32,17);let mut sessions=1;
    for length in [0,7,8,9,64,65,61440] {session(Case::Good,length,25);sessions+=1;}
    for cut in [0,1,3,4,5,60] {session(Case::RequestCut(cut),32,17);sessions+=1;}
    for cut in [0,1,3,4,5,31,35] {session(Case::ReceiptCut(cut),32,17);sessions+=1;}
    for case in [Case::RequestFlush,Case::ReceiptFlush,Case::RejectOffer,Case::WrongId,
        Case::InvalidStatus,Case::AuthenticatedError,Case::BadTag,Case::Replay(saved),
        Case::ResponseCut(0),Case::ResponseCut(3),Case::ResponseCut(4),Case::ResponseCut(13)]{
        session(case,32,17);sessions+=1;
    }
    println!("{sessions} real Noise sessions exercised");
}
