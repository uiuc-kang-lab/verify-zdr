// The mask is a test equivalence relation. It does not implement a curve operation.
use issued_inputs::{Adapter,Submission};
use issued_outputs::{Packet,Private,ProtectedSink,RawPort,Replies,Reply,
    first_publications::History,issuer_submission::admit_responder,prior_membership::PublicProjection};
use query_driver::{Address,Call,Input};
use wire_origin::{Answer,Flight,IssuedOracle,Payload};
use std::{cell::RefCell,rc::Rc};

thread_local! {
    static PROJECTIONS:std::cell::Cell<usize> = const {std::cell::Cell::new(0)};
}
struct TestClass;
impl PublicProjection for TestClass {
    fn project(mut key:[u8;32])->[u8;32]{PROJECTIONS.with(|n|n.set(n.get()+1));key[0]&=0x7f;key}
}
struct Sink;
impl ProtectedSink for Sink {
    fn retain(&mut self,_:Private){panic!("unexpected auxiliary effect")}
    fn withdraw(&mut self)->Option<Private>{None}
}
struct Game(Rc<RefCell<Vec<Option<(usize,Flight,bool)>>>>);

fn bytes(point:u8,tag:u8)->Flight {
    let mut f=[point;48];f[32..].fill(tag);f
}
fn packet(f:Flight)->Packet {
    let mut frame=48u32.to_be_bytes().to_vec();frame.extend_from_slice(&f);
    Packet{point:f[..32].try_into().unwrap(),tag:f[32..].to_vec(),frame}
}
impl RawPort for Game {
    fn exchange(&mut self,input:&Submission<'_>)->Option<Reply>{
        match (input.port,input.address) {
            (Input::InitiatorFirst,Address::Session(_,1))=>Some(Reply::First(packet(bytes(7,1)))),
            (Input::InitiatorFirst,Address::Session(_,2))=>None,
            (Input::InitiatorFirst,Address::Session(_,3))=>{
                let mut p=packet(bytes(23,1));p.frame.truncate(7);Some(Reply::First(p))
            }
            (Input::InitiatorFirst,Address::Session(_,4))=>Some(Reply::First(packet(bytes(19,3)))),
            _=>None,
        }
    }
    fn exchange_at(&mut self,input:&Submission<'_>,past:&History)->Option<Reply>{
        let classification=admit_responder(input).map(|call|past.classify::<TestClass>(&call).parts());
        self.0.borrow_mut().push(classification);
        self.exchange(input)
    }
}
fn main(){
    let observed=Rc::new(RefCell::new(Vec::new()));
    let mut src=Adapter::new(Replies::new(Game(observed.clone()),Sink));
    let mut calls=0usize;
    let mut step=|context:usize,session:usize,p:Payload,expected:Option<bool>| {
        let event=match &p {
            Payload::Peer(f)=>Some((context,*f,expected.unwrap())),
            _=>None
        };
        let at=Call{context,session,channel:if event.is_some(){Input::ResponderFlight}else{Input::InitiatorFirst}};
        let projections=PROJECTIONS.with(|n|n.get());
        let answer=src.call(at,&p);
        let added=PROJECTIONS.with(|n|n.get())-projections;
        let expected_projections=[1,0,0,1,0,2,2,2,2,1,0,2,2,2,2];
        assert_eq!(added,expected_projections[calls]);
        calls+=1;
        assert_eq!(observed.borrow().len(),calls);
        assert_eq!(observed.borrow().last().unwrap(),&event);
        answer
    };
    let submit=|out:Answer|assert!(matches!(out,Answer::First(_)));
    assert!(matches!(step(0,0,Payload::Peer(bytes(7,1)),Some(false)),Answer::Quiet));
    assert!(matches!(step(0,1,Payload::First,None),Answer::Quiet));
    assert!(matches!(step(0,2,Payload::First,None),Answer::Fault));
    assert!(matches!(step(0,0,Payload::Peer(bytes(23,1)),Some(false)),Answer::Quiet));
    submit(step(0,0,Payload::First,None));
    // The first game output has returned. This fixture never writes a socket.
    step(0,0,Payload::Peer(bytes(7,1)),Some(true));
    step(0,0,Payload::Peer(bytes(7,99)),Some(true));
    let mut other_wire=bytes(7,22);other_wire[0]|=0x80;
    step(0,0,Payload::Peer(other_wire),Some(true));
    step(0,0,Payload::Peer(bytes(8,1)),Some(false));
    step(1,0,Payload::Peer(bytes(7,1)),Some(false));
    submit(step(1,3,Payload::First,None));
    step(0,0,Payload::Peer(bytes(19,3)),Some(false));
    step(1,0,Payload::Peer(bytes(19,77)),Some(true));
    step(1,0,Payload::Peer(bytes(7,1)),Some(false));
    step(0,0,Payload::Peer(bytes(7,1)),Some(true));
    assert_eq!(observed.borrow().len(),15);
    assert_eq!(PROJECTIONS.with(|n|n.get()),19);
    println!("15 normalized V2 calls preserved context, projected membership, and the full admitted peer");
}
