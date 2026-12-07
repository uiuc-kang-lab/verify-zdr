
use serde_json::{json,Value};
use std::sync::mpsc::{self,Receiver,Sender};
const DEADLINE: Duration = Duration::from_secs(30);

enum Activation { Read(usize,usize), Receive, Confirm }
enum Reply { Bytes(usize,Vec<u8>,bool), Released(Vec<u8>), Confirmed }
#[derive(Default)]
struct Audit { writes:[Vec<u8>;2], reads:[Vec<u8>;2] }
struct Shared {
    commands:[Mutex<Receiver<Activation>>;2], replies:Sender<Reply>, audit:Mutex<Audit>,
}
impl Shared {
    fn command(&self,client:bool)->Activation {self.commands[usize::from(client)].lock().unwrap().recv_timeout(DEADLINE).unwrap()}
}
struct Wire {stream:TcpStream,client:bool,flushes:usize,body:Option<Vec<u8>>,shared:Arc<Shared>}
impl Wire {
    fn new(stream:TcpStream,client:bool,shared:Arc<Shared>)->Self {
        Self{stream,client,shared,flushes:0,body:None}
    }
    fn read_tcp(&mut self,b:&mut[u8]) {
        std::io::Read::read_exact(&mut self.stream,b).unwrap();
        self.shared.audit.lock().unwrap().reads[usize::from(self.client)].extend_from_slice(b);
    }
    // Header/payload can be separate protocol calls. All bytes arrive from
    // the live receiving socket under the host's addressed read budgets.
    fn read_frame(&mut self,phase:usize)->Vec<u8> {
        let mut frame=Vec::new();
        let mut width=None;
        loop {
            let Activation::Read(selected,budget)=self.shared.command(self.client) else {panic!("read expected")};
            assert_eq!(selected,phase);
            assert!(budget>0);
            let start=frame.len();
            if start<4 {
                let n=budget.min(4-start);
                frame.resize(start+n,0);self.read_tcp(&mut frame[start..]);
                if frame.len()==4 {
                    let length=u32::from_be_bytes(frame[..4].try_into().unwrap()) as usize;
                    assert!(length>0 && length<=61470);
                    width=Some(4+length);
                }
            }
            if let Some(total)=width {
                let remain=budget-(frame.len()-start);let available=total-frame.len();
                let old=frame.len();let take=remain.min(available);
                if take>0 {frame.resize(old+take,0);self.read_tcp(&mut frame[old..]);}
            }
            let bytes=frame[start..].to_vec();let short=bytes.len()<budget;
            self.shared.replies.send(Reply::Bytes(phase,bytes,short)).unwrap();
            if short {assert_eq!(Some(frame.len()),width);return frame;}
        }
    }
}
impl effects::Io for Wire {
    fn write_all(&mut self,b:&[u8])->bool {
        if self.client && self.flushes==3 && b.len()==4 {
            assert!(matches!(self.shared.command(self.client),Activation::Receive));
        }
        std::io::Write::write_all(&mut self.stream,b).unwrap();
        self.shared.audit.lock().unwrap().writes[usize::from(!self.client)].extend_from_slice(b);
        true
    }
    fn read_exact(&mut self,b:&mut[u8])->bool {
        if let Some(body)=self.body.take() {assert_eq!(b.len(),body.len());b.copy_from_slice(&body);return true;}
        let phase=match (self.client,self.flushes) {
            (true,1)=>Some(0),(false,1)=>Some(1),(true,2)=>Some(2),(false,2)=>Some(3),(true,3)=>Some(4),_=>None,
        };
        if let Some(p)=phase {
            let frame=self.read_frame(p);
            if p<3 {
                assert_eq!(b.len(),4);b.copy_from_slice(&frame[..4]);self.body=Some(frame[4..].to_vec());
            }else{
                assert_eq!(b.len(),frame.len());b.copy_from_slice(&frame);
            }
        }else{self.read_tcp(b);}
        true
    }
    fn flush(&mut self)->bool {
        std::io::Write::flush(&mut self.stream).unwrap();self.flushes+=1;true
    }
}
struct PrivateHandler {input:Vec<u8>,output:Vec<u8>,calls:usize}
impl Handler for PrivateHandler {
    fn invoke(&mut self,request:&[u8],out:&mut[u8])->Completion {
        assert_eq!(request,self.input.as_slice());self.calls+=1;
        out[..self.output.len()].copy_from_slice(&self.output);Completion::Complete(self.output.len())
    }
}
struct Worker {
    id:usize,send:[Sender<Activation>;2],recv:Receiver<Reply>,
    private:Receiver<Vec<u8>>,thread:std::thread::JoinHandle<Audit>,
    seen:[Vec<u8>;5],next:usize,nonce:[u8;32],receipt:Vec<u8>,
}
fn secret(id:usize)->(Vec<u8>,Vec<u8>) {
    let request=format!("private request for client {id}");
    let result=format!("approved private result {id}");
    ([&b"ZNR1\0\0\0\x02"[..],request.as_bytes()].concat(),result.into_bytes())
}
fn fingerprint(b:&[u8])->String {hex(&Sha256::digest(b))}
fn context(id:usize)->usize {71+id}
fn attempt(id:usize)->usize {13+id}
fn launch(id:usize,prior:&[u8],log:&mut Vec<Value>)->Worker {
    let mut fresh=[0;32];std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(),&mut fresh).unwrap();
    let mut hash=Sha256::new();hash.update(fresh);hash.update(prior);let nonce:[u8;32]=hash.finalize().into();
    let (to_service,service_cmd)=mpsc::channel();let (to_client,client_cmd)=mpsc::channel();let (events,recv)=mpsc::channel();let (recipient,private)=mpsc::channel();
    let shared=Arc::new(Shared{commands:[Mutex::new(service_cmd),Mutex::new(client_cmd)],replies:events,audit:Mutex::new(Audit::default())});
    let thread=std::thread::spawn(move||{
        let (client,service)=connection(shared.clone(),nonce);
        let (input,output)=secret(id);let mut h=PrivateHandler{input:input.clone(),output:output.clone(),calls:0};
        let mut pool=Pool::new();let addr=pool.register(context(id),attempt(id),client,service,&input).unwrap();
        assert_eq!((addr.socket,addr.context,addr.attempt),(0,context(id),attempt(id)));
        let mut wrong=addr;wrong.attempt=attempt(1-id);
        assert!(pool.run::<_,ReceiptHash>(wrong,&mut h).is_none());assert_eq!(h.calls,0);
        let run=pool.run::<_,ReceiptHash>(addr,&mut h).unwrap();
        assert!(pool.run::<_,ReceiptHash>(addr,&mut h).is_none());
        let (stage,record,confirm)=run.split();assert!(stage==Stage::Released);assert_eq!(h.calls,1);
        let record=record.unwrap();assert_eq!(&record[..10],&[2,0,0,0,0,0,0,0,0,0]);
        assert_eq!(&record[10..],output.as_slice());
        let receipt={let audit=shared.audit.lock().unwrap();let wire=&audit.writes[0];wire[wire.len()-36..].to_vec()};
        recipient.send(record).unwrap();shared.replies.send(Reply::Released(receipt)).unwrap();
        assert!(matches!(shared.command(false),Activation::Confirm));
        assert!(confirm.confirm::<ReceiptHash>().0);shared.replies.send(Reply::Confirmed).unwrap();
        let mut held=shared.audit.lock().unwrap();std::mem::take(&mut *held)
    });
    log.push(json!({"op":"launch","worker":id,"context":context(id),"attempt":attempt(id),"local_socket":0,
                    "prior_bytes":prior.len(),"prior_sha256":fingerprint(prior)}));
    Worker{id,send:[to_service,to_client],recv,private,thread,seen:Default::default(),next:0,nonce,receipt:Vec::new()}
}
impl Worker {
    fn read(&mut self,phase:usize,budget:usize,log:&mut Vec<Value>)->Vec<u8> {
        assert_eq!(self.next,phase);self.send[usize::from(phase%2==0)].send(Activation::Read(phase,budget)).unwrap();
        let Reply::Bytes(actual,bytes,short)=self.recv.recv_timeout(DEADLINE).unwrap() else {panic!("read reply")};
        assert_eq!(phase,actual);assert_eq!(short,bytes.len()<budget);
        let offset=self.seen[phase].len();self.seen[phase].extend_from_slice(&bytes);
        if short {self.next+=1;}
        let mut row=json!({"op":"read","worker":self.id,"phase":phase,"offset":offset,"budget":budget,
                           "received":bytes.len(),"short":short,"sha256":fingerprint(&bytes)});
        if bytes.len()<=32 {row["bytes_hex"]=json!(hex(&bytes));}
        log.push(row);bytes
    }
    fn handshake(&mut self,log:&mut Vec<Value>) {
        self.read(0,16565,log);self.read(1,53,log);self.read(2,53,log);
    }
    fn receive(&mut self,log:&mut Vec<Value>,private_log:&mut Vec<Value>) {
        assert_eq!(self.next,5);assert!(matches!(self.private.try_recv(),Err(mpsc::TryRecvError::Empty)));
        self.send[1].send(Activation::Receive).unwrap();
        let Reply::Released(receipt)=self.recv.recv_timeout(DEADLINE).unwrap() else{panic!("client receipt")};
        let expected=[&32u32.to_be_bytes()[..],&Sha256::digest(&self.seen[4][4..])[..]].concat();
        assert_eq!(receipt,expected);self.receipt=receipt;
        let record=self.private.recv_timeout(DEADLINE).unwrap();assert_eq!(&record[10..],secret(self.id).1);
        log.push(json!({"op":"receive","worker":self.id,"receipt_hex":hex(&self.receipt)}));
        private_log.push(json!({"recipient":self.id,"context":context(self.id),"attempt":attempt(self.id),
                                "record_sha256":fingerprint(&record),"result":std::str::from_utf8(&record[10..]).unwrap()}));
    }
    fn confirm(&self,signal:u8,log:&mut Vec<Value>) {
        self.send[0].send(Activation::Confirm).unwrap();
        assert!(matches!(self.recv.recv_timeout(DEADLINE).unwrap(),Reply::Confirmed));
        log.push(json!({"op":"confirm","worker":self.id,"signal":signal,"receipt_hex":hex(&self.receipt),"confirmed":true}));
    }
    fn audit(self)->Value {
        let a=self.thread.join().unwrap();assert_eq!(a.reads,a.writes);
        let challenge=[&32u32.to_be_bytes()[..],&self.nonce[..]].concat();
        let expected_client=[&challenge[..],&self.seen[1],&self.seen[3],&self.receipt].concat();
        let expected_server=[&self.seen[0][..],&self.seen[2],&self.seen[4]].concat();
        assert_eq!(a.writes[0],expected_client);assert_eq!(a.writes[1],expected_server);
        for (i,expected) in [(1,52),(2,52),(3,16425),(4,61474)] {assert_eq!(self.seen[i].len(),expected);}
        assert_eq!(&self.seen[3][..4],&16421u32.to_be_bytes());assert_eq!(&self.seen[4][..4],&61470u32.to_be_bytes());
        json!({"worker":self.id,"challenge_hex":hex(&challenge),"frames_hex":self.seen.iter().map(|f|hex(f)).collect::<Vec<_>>(),"client_stream_sha256":fingerprint(&expected_client),
               "service_stream_sha256":fingerprint(&expected_server),
               "phase_sha256":self.seen.iter().map(|f|fingerprint(f)).collect::<Vec<_>>()})
    }
}
fn main() {
    let mut log=Vec::new();let mut private=Vec::new();
    let mut a=launch(0,&[],&mut log);a.handshake(&mut log);
    let prefix=a.read(3,11,&mut log);assert_eq!(prefix.len(),11);
    let mut b=launch(1,&prefix,&mut log);b.handshake(&mut log);
    // The next request budget depends on a ciphertext byte already returned to the host.
    let width=3+usize::from(prefix[10]&3);b.read(3,width,&mut log);
    a.read(3,16414,&mut log);b.read(3,16425,&mut log);a.read(3,1,&mut log);
    b.read(4,17,&mut log);a.read(4,19,&mut log);b.read(4,61457,&mut log);
    a.read(4,61474,&mut log);b.read(4,1,&mut log);
    b.receive(&mut log,&mut private);a.receive(&mut log,&mut private);
    // The private environment discloses only one bit to this host decision.
    let signal=private[0]["result"].as_str().unwrap().as_bytes().last().unwrap()&1;
    if signal==1 {a.confirm(signal,&mut log);b.confirm(0,&mut log);}
    else {b.confirm(signal,&mut log);a.confirm(0,&mut log);}
    assert_ne!(a.nonce,b.nonce);assert_ne!(a.receipt,b.receipt);
    let report=json!({"public_log":log,"private_deliveries":private,"stream_audit":[a.audit(),b.audit()]});
    std::fs::write(std::env::var_os("FV_JOINT_TRACE").unwrap(),serde_json::to_vec(&report).unwrap()).unwrap();
    println!("2 live enrolled clients, addressed request/response fragments, 2 distinct private results, 2 confirmed ciphertext receipts");
}
