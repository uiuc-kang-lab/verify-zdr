// Run the erased verified controller with one blocking TCP read per submitted ticket.
use outstanding::pending::{Backend,Event,Returned,Seat,Status,Table};
use outstanding::wire_port::Read as Key;
use std::io::{Read,Write};
use std::net::{Shutdown,TcpListener,TcpStream};
use std::sync::{Arc,atomic::{AtomicUsize,Ordering}};
use std::thread::{self,JoinHandle};
use std::time::{Duration,Instant};
use vstd::prelude::{Ghost,nat};

struct Socket {
    stream:TcpStream,
    frame_len:usize,
    calls:Arc<AtomicUsize>,
}
struct Ticket(Option<JoinHandle<Status>>);
impl Drop for Ticket {
    fn drop(&mut self) {
        if let Some(handle)=self.0.take() {handle.join().unwrap();}
    }
}
impl Backend for Socket {
    type Ticket=Ticket;
    // Rust requires these erased specification methods in the trait vtable.
    // Any attempt to invoke one during a concrete replay fails the fixture.
    fn submitted(&self)->nat {unreachable!("specification executed")}
    fn finished(&self)->nat {unreachable!("specification executed")}
    fn active(&self)->Option<Key> {unreachable!("specification executed")}
    fn owns(&self,_:&Ticket)->bool {unreachable!("specification executed")}
    fn identity(_:&Ticket)->nat {unreachable!("specification executed")}
    fn submit(&mut self,k:Key)->Ticket {
        let mut stream=self.stream.try_clone().unwrap();
        let end=self.frame_len;
        let calls=Arc::clone(&self.calls);
        let (entered,ready)=std::sync::mpsc::sync_channel(0);
        let handle=thread::spawn(move || {
            let mut data=vec![0;k.budget];
            calls.fetch_add(1,Ordering::SeqCst);
            entered.send(()).unwrap();
            match stream.read(&mut data) {
                Ok(n) if n==k.budget && k.offset+n<=end =>Status::Returned(Returned::Data(data,false)),
                Ok(n) if k.offset+n==end && n<k.budget=>{
                    data.truncate(n);
                    Status::Returned(Returned::Data(data,true))
                }
                _=>Status::Fault,
            }
        });
        ready.recv().unwrap();
        Ticket(Some(handle))
    }
    fn poll(&mut self,t:&mut Ticket)->Status {
        if t.0.as_ref().unwrap().is_finished() {t.0.take().unwrap().join().unwrap()} else {Status::Waiting}
    }
}

fn socket(frame_len:usize)->(Seat<Socket>,TcpStream,Arc<AtomicUsize>) {
    let listener=TcpListener::bind(("127.0.0.1",0)).unwrap();
    let peer=TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (local,_)=listener.accept().unwrap();
    local.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    let calls=Arc::new(AtomicUsize::new(0));
    (Seat::idle(Socket{stream:local,frame_len,calls:Arc::clone(&calls)}),peer,calls)
}

fn done(table:&mut Table<Socket>,key:Key)->Returned {
    let deadline=Instant::now()+Duration::from_secs(5);
    loop {
        match table.poll(key) {
            Event::Wait(k) if k==key && Instant::now()<deadline=>thread::yield_now(),
            Event::Complete(k,r) if k==key=>return r,
            _=>panic!("read did not return its addressed frame"),
        }
    }
}

fn main(){
    for slow in 0..2 {
        let (a,ap,ac)=socket(1);
        let (b,bp,bc)=socket(1);
        let mut peers=[ap,bp];let calls=[ac,bc];
        let mut table=Table::new(vec![a,b],Ghost::assume_new());
        let fast=1-slow;
        let k=Key{socket:slow,phase:3,offset:0,budget:1};
        let other=Key{socket:fast,..k};
        assert!(matches!(table.begin(k),Event::Wait(id) if id==k));
        assert!(matches!(table.begin(k),Event::Denied));
        assert!(matches!(table.poll(Key{budget:2,..k}),Event::Denied));
        for _ in 0..4 {assert!(matches!(table.poll(k),Event::Wait(id) if id==k));}
        assert!(matches!(table.begin(other),Event::Wait(_)));
        peers[fast].write_all(&[20+fast as u8]).unwrap();
        assert!(matches!(done(&mut table,other),Returned::Data(bytes,false) if bytes==[20+fast as u8]));
        assert!(matches!(table.poll(other),Event::Denied));
        assert!(matches!(table.poll(k),Event::Wait(id) if id==k));
        peers[slow].write_all(&[20+slow as u8]).unwrap();
        assert!(matches!(done(&mut table,k),Returned::Data(bytes,false) if bytes==[20+slow as u8]));
        // A positive-budget end probe waits for genuine socket EOF.
        let probe=Key{offset:1,..k};
        assert!(matches!(table.begin(probe),Event::Wait(_)));
        assert!(matches!(table.poll(probe),Event::Wait(_)));
        peers[slow].shutdown(Shutdown::Write).unwrap();
        assert!(matches!(done(&mut table,probe),Returned::Data(bytes,true) if bytes.is_empty()));
        let open=Key{offset:1,..other};
        assert!(matches!(table.begin(open),Event::Wait(_)));
        assert!(matches!(table.halt(),Event::Halt));
        assert!(matches!(table.poll(open),Event::Denied));
        assert!(matches!(table.begin(open),Event::Denied));
        assert_eq!(calls[slow].load(Ordering::SeqCst),2);
        assert_eq!(calls[fast].load(Ordering::SeqCst),2);
        // Close and join the retained call after the observed stop.
        peers[fast].shutdown(Shutdown::Write).unwrap();
        drop(table);
        println!("slow={slow} fast={fast} socket_reads=4 fast_completed_while_slow_waited=true eof_probe_returned=true stop_retained=true");
    }
}
