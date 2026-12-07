use confined_boundary::{effects,composition::Handler,Completion, socket_route::{self,ClientPeer,ServicePeer,completion::{Pool,Stage}},policy::Policy as Expected};
use confined_tee::{channel::{client_primitives,server_primitives},noise::Primitives};
use std::net::{TcpListener,TcpStream,Shutdown};
include!("receipt_hash.in");

#[derive(Clone,Copy,PartialEq,Debug)]
enum Fault { Honest, ResponseWrite, ResponseFlush, ResponseRead, ReceiptWrite, ReceiptFlush, ServiceRead }
struct Wire {stream:TcpStream,f:Fault,client:bool,flushes:usize,response:usize,receipt:usize}
impl Wire {
    fn new(stream:TcpStream,f:Fault,client:bool)->Self {Self{stream,f,client,flushes:0,response:0,receipt:0}}
}
impl effects::Io for Wire {
    fn write_all(&mut self,b:&[u8])->bool{
        let response=!self.client && self.flushes==2;
        let receipt=self.client && self.flushes==3;
        let cap=if response && self.f==Fault::ResponseWrite{7}
            else if receipt && self.f==Fault::ReceiptWrite && b.len()==32{31}else{b.len()};
        let sent=std::io::Write::write_all(&mut self.stream,&b[..cap]).is_ok();
        if response && sent {self.response+=cap;}
        if receipt && cap<b.len(){self.stream.shutdown(Shutdown::Write).unwrap();}
        sent && cap==b.len()
    }
    fn read_exact(&mut self,b:&mut[u8])->bool{
        let response=self.client && self.flushes==3;
        let receipt=!self.client && self.flushes==3;
        let cap=if response && self.f==Fault::ResponseRead {11}
            else if receipt && self.f==Fault::ServiceRead && b.len()==32 {31}else{b.len()};
        let mut n=0;
        while n<cap {
            match std::io::Read::read(&mut self.stream,&mut b[n..cap]) {
                Ok(0)=>break,Ok(k)=>n+=k,Err(e) if e.kind()==std::io::ErrorKind::Interrupted=>continue,Err(_)=>break
            }
        }
        if receipt {self.receipt+=n;}
        if response && n<b.len(){self.stream.shutdown(Shutdown::Write).unwrap();}
        n==b.len()
    }
    fn flush(&mut self)->bool{
        let ok=std::io::Write::flush(&mut self.stream).is_ok();
        let fail=(!self.client && self.flushes==2 && self.f==Fault::ResponseFlush)
            || (self.client && self.flushes==3 && self.f==Fault::ReceiptFlush);
        self.flushes+=1;
        ok && !fail
    }
}
// QUALIFIED_TCP_CONNECTION

struct Echo(Vec<u8>);
impl Handler for Echo {
    fn invoke(&mut self,b:&[u8],out:&mut[u8])->Completion {
        assert_eq!(&b[..8],b"ZNR1\0\0\0\x02");
        self.0.extend_from_slice(&b[8..]);
        out[..b.len()-8].copy_from_slice(&b[8..]);Completion::Complete(b.len()-8)
    }
}
fn main(){
    let modes=[Fault::Honest,Fault::ResponseWrite,Fault::ResponseFlush,Fault::ResponseRead,
               Fault::ReceiptWrite,Fault::ReceiptFlush,Fault::ServiceRead,Fault::Honest];
    let mut pool=Pool::new();let mut addresses=Vec::new();
    for (i,&mode) in modes.iter().enumerate(){
        let (c,s)=connection(mode);
        let body=[&b"ZNR1\0\0\0\x02"[..],&[i as u8]].concat();
        let a=pool.register(8,20+i,c,s,&body).unwrap();
        assert_eq!(a.socket,i);addresses.push(a);
    }
    let mut wrong=addresses[0];wrong.attempt=addresses[1].attempt;
    let mut h=Echo(Vec::new());
    assert!(pool.run::<_,ReceiptHash>(wrong,&mut h).is_none());assert!(h.0.is_empty());
    for i in [7usize,1,4,0,2,5,3,6] {
        let a=addresses[i];let mode=modes[i];let before=h.0.len();
        let run=pool.run::<_,ReceiptHash>(a,&mut h).unwrap();
        assert_eq!(&h.0[before..],&[i as u8]);
        assert!(pool.run::<_,ReceiptHash>(a,&mut h).is_none());
        let(stage,private,confirmation)=run.split();
        let expected=match mode{
            Fault::ResponseWrite|Fault::ResponseFlush=>Stage::ResponseWriteStopped,
            Fault::ResponseRead=>Stage::ResponseReadStopped,
            Fault::ReceiptWrite|Fault::ReceiptFlush=>Stage::ReceiptStopped,
            Fault::ServiceRead|Fault::Honest=>Stage::Released,
        };
        assert!(stage==expected);
        let released=private.is_some();
        assert_eq!(released,mode==Fault::Honest || mode==Fault::ServiceRead);
        if let Some(m)=private {assert_eq!(&m[..10],&[2,0,0,0,0,0,0,0,0,0]);assert_eq!(&m[10..],&[i as u8]);}
        let (confirmed,service)=confirmation.confirm::<ReceiptHash>();
        assert_eq!(confirmed,mode==Fault::Honest || mode==Fault::ReceiptFlush);
        println!("{i} {mode:?} response={} receipt={} release={released} confirmation={confirmed}",service.response,service.receipt);
    }
}
