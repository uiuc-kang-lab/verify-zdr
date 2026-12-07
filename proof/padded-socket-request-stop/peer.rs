use confined_boundary::{effects,composition::Handler,Completion,socket_route::{self,ClientPeer,ServicePeer,completion::{Pool,Stage}},policy::Policy as Expected};
use confined_tee::{channel::{client_primitives,server_primitives},noise::Primitives};
use std::net::{TcpListener,TcpStream};
use std::sync::{Arc,Mutex};
include!("receipt_hash.in");

#[derive(Clone,Copy,Debug)]
enum Mode {Write(usize),Flush,Read(usize),Honest}
#[derive(Default)]
struct Labels {calls:Vec<String>,sent:Vec<u8>,seen:Vec<u8>}
struct Wire {stream:TcpStream,client:bool,flushes:usize,mode:Mode,labels:Arc<Mutex<Labels>>}
impl Wire {
    fn new(stream:TcpStream,client:bool,mode:Mode,labels:Arc<Mutex<Labels>>)->Self{
        Self{stream,client,mode,labels,flushes:0}
    }
}
impl effects::Io for Wire {
    fn write_all(&mut self,b:&[u8])->bool{
        if self.client && self.flushes==2 {
            let (n,ok)=match self.mode {Mode::Write(n)=>(n,false),_=>(b.len(),true)};
            assert_eq!(b.len(),16425);std::io::Write::write_all(&mut self.stream,&b[..n]).unwrap();
            let mut v=self.labels.lock().unwrap();v.sent.extend_from_slice(&b[..n]);v.calls.push(format!("write({n},{ok})"));
            return ok;
        }
        std::io::Write::write_all(&mut self.stream,b).is_ok()
    }
    fn flush(&mut self)->bool{
        let ok=std::io::Write::flush(&mut self.stream).is_ok();
        let is_request=self.client && self.flushes==2;self.flushes+=1;
        if is_request {
            let returned=ok && !matches!(self.mode,Mode::Flush);
            self.labels.lock().unwrap().calls.push(format!("flush({returned})"));return returned;
        }
        ok
    }
    fn read_exact(&mut self,b:&mut[u8])->bool{
        if !self.client && self.flushes==2 {
            let n=match self.mode{Mode::Read(n)=>n,_=>b.len()};
            assert_eq!(b.len(),16425);std::io::Read::read_exact(&mut self.stream,&mut b[..n]).unwrap();
            let ok=n==b.len();let mut v=self.labels.lock().unwrap();
            v.seen.extend_from_slice(&b[..n]);v.calls.push(format!("read({n},{ok})"));return ok;
        }
        std::io::Read::read_exact(&mut self.stream,b).is_ok()
    }
}
// QUALIFIED_TCP_CONNECTION
struct Echo(usize);
impl Handler for Echo {
    fn invoke(&mut self,b:&[u8],out:&mut[u8])->Completion{
        self.0+=1;assert_eq!(&b[8..],b"private input");out[0]=7;Completion::Complete(1)
    }
}
fn main(){
    let cases=[
        (Mode::Write(0),"write(0,false)"),(Mode::Write(3),"write(3,false)"),
        (Mode::Write(16425),"write(16425,false)"),(Mode::Flush,"write(16425,true) flush(false)"),
        (Mode::Read(0),"write(16425,true) flush(true) read(0,false)"),
        (Mode::Read(11),"write(16425,true) flush(true) read(11,false)"),
        (Mode::Read(16424),"write(16425,true) flush(true) read(16424,false)"),
        (Mode::Honest,"write(16425,true) flush(true) read(16425,true)")];
    let mut pool=Pool::new();let mut seats=Vec::new();
    for (i,(m,_)) in cases.iter().enumerate(){
        let stats=Arc::new(Mutex::new(Labels::default()));
        let (c,s)=connection(*m,stats.clone());
        let a=pool.register(3,i,c,s,b"ZNR1\0\0\0\x02private input").unwrap();
        seats.push((a,stats));
    }
    let mut wrong=seats[0].0;wrong.attempt=seats[1].0.attempt;
    let mut handler=Echo(0);
    assert!(pool.run::<_,ReceiptHash>(wrong,&mut handler).is_none());
    for i in [1usize,7,3,0,6,2,5,4]{
        let (a,labels)=&seats[i];let start=handler.0;
        let (stage,private,confirmation)=pool.run::<_,ReceiptHash>(*a,&mut handler).unwrap().split();
        let success=matches!(cases[i].0,Mode::Honest);
        assert_eq!(success,stage==Stage::Released);assert_eq!(!success,stage==Stage::RequestStopped);
        assert_eq!(handler.0-start,usize::from(success));assert_eq!(private.is_some(),success);
        if let Some(m)=private{assert_eq!(&m[10..],&[7]);}
        assert_eq!(confirmation.confirm::<ReceiptHash>().0,success);
        assert!(pool.run::<_,ReceiptHash>(*a,&mut handler).is_none());
        let stats=labels.lock().unwrap();
        assert_eq!(stats.calls.join(" "),cases[i].1);
        assert!(stats.sent.starts_with(&stats.seen));
        println!("socket={i} {} calls={} release={success}",cases[i].1,handler.0-start);
    }
}
