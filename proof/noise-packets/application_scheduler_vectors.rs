// Exercise the public, erased Rust scheduler with an inspectable addressed game.
use application_scheduler::{Event, Outcome, Position, Scheduler};
use application_scheduler::application_frame::{Transfer, REQUEST_BODY, RESPONSE_BODY};
use application_scheduler::application_lane::{Digest, Side, Stage};
use application_scheduler::flight_sessions::{In, Out, Publication, SendResult, TrafficOracle};
use application_scheduler::flight_sessions::first_read_pool::flight_stream::{
    Transfer as FirstTransfer, flight_history::{FirstFlight, HandshakeOracle, PublicProjection,
        query_driver::{Action, Call, Command, Feedback, Input}},
};
use std::{cell::RefCell, rc::Rc};

#[derive(Debug, PartialEq)]
struct Submitted { call: Call, bytes: Vec<u8>, use_original: Option<bool> }
type Journal = Rc<RefCell<Vec<Submitted>>>;
struct Recorder(Journal);
struct Identity;
impl PublicProjection for Identity {
    fn project(key: [u8; 32]) -> [u8; 32] { key }
}
struct TestDigest;
impl Digest for TestDigest {
    fn digest(bytes: &[u8]) -> [u8; 32] {
        let mut d = [0u8; 32];
        for (i, b) in bytes.iter().enumerate() { d[i % 32] = d[i % 32].wrapping_mul(31).wrapping_add(*b); }
        d
    }
}
impl HandshakeOracle for Recorder {
    type Reply = FirstFlight;
    fn first(&mut self, c: Call) -> Option<FirstFlight> {
        Some(FirstFlight { key: [c.session as u8; 32], tag: [c.context as u8; 16] })
    }
    fn respond(&mut self, c: Call, peer: FirstFlight) -> Option<FirstFlight> {
        Some(FirstFlight { key: [0x80 + c.context as u8; 32], tag: [peer.key[0]; 16] })
    }
}
impl TrafficOracle for Recorder {
    fn apply(&mut self, c: Call, input: In) -> Out {
        let (bytes, flag, out) = match input {
            In::Finish(f) => ([f.key.as_slice(), f.tag.as_slice()].concat(), None, Out::FinishOk),
            In::Request(v,b) | In::Response(v,b) => {
                let sealed = [v.as_slice(), &[0xd3;16]].concat();
                (v, Some(b), Out::Ciphertext(sealed))
            },
            In::ReceiveRequest(v) => (v, None, Out::Silent),
            In::ReceiveResponse(v) => { let hash = TestDigest::digest(&v); (v, None, Out::Receipt(hash)) },
        };
        self.0.borrow_mut().push(Submitted { call: c, bytes, use_original: flag });
        out
    }
}
type Machine = Scheduler<Recorder, Identity, TestDigest>;
use Side::{Client, Server};

fn port(s: &mut Machine, ch: Input, id: usize) {
    assert!(matches!(s.setup(Command::Ask(ch,id)),Action::Forward(_)));
    assert_eq!(s.setup(Command::Feedback(ch,id,Feedback::Output)),Action::Recorded);
}

fn configured(contexts: &[usize]) -> (Machine, Journal) {
    let seen = Journal::default();
    let mut s = Machine::new(Recorder(seen.clone()),2,contexts.len());
    port(&mut s,Input::Start,0);
    for ctx in 0..2 {
        assert_eq!(s.setup(Command::Epoch),Action::Enrolled(ctx));
        port(&mut s,Input::Context,ctx);
        port(&mut s,Input::Prologue,ctx);
        assert!(s.open_responder(ctx));
    }
    for (id,&ctx) in contexts.iter().enumerate() {
        assert_eq!(s.setup(Command::Attempt(ctx)),Action::Enrolled(id));
        assert!(matches!(s.initiate(id),Publication::Started(call,_) if call.session == id && call.context == ctx));
    }
    for ch in [Input::InitiatorFirst, Input::ResponderFlight, Input::InitiatorFinish,
               Input::InitiatorSend, Input::ResponderReceive, Input::ResponderSend, Input::InitiatorReceive] {
        assert_eq!(s.setup(Command::Ask(ch,0)),Action::Refused);
        assert_eq!(s.setup(Command::Feedback(ch,0,Feedback::Output)),Action::Refused);
    }
    (s, seen)
}

fn applied(s: &mut Machine, side: Side, id: usize, event: Event, expected: bool) {
    assert!(matches!(s.step(side,id,event),Outcome::Applied(v) if v == expected));
}

fn first_wire(s: &mut Machine, id: usize, flush: bool) -> Vec<u8> {
    assert!(!s.first_flush(id,true));
    let mut wire = Vec::new();
    while let Some(need) = s.next_write(Client,id) {
        assert!(!s.first_flush(id,true));
        let n = need.min(13);
        let SendResult::Bytes(fragment) = s.write_first(id,FirstTransfer::Progress(n)) else { panic!() };
        assert_eq!(fragment.len(),n);
        wire.extend(fragment);
    }
    assert!(s.first_flush(id,flush));
    assert!(!s.first_flush(id,true));
    wire
}

fn first_read(s: &mut Machine, ctx: usize, wire: &[u8], matched: bool) {
    let mut offset = 0;
    while let Some(need) = s.next_read(Server,ctx) {
        let n = need.min(11);
        assert!(s.read_first(ctx,FirstTransfer::Progress(&wire[offset..offset+n])));
        offset += n;
    }
    assert_eq!(offset,wire.len());
    let decision = s.respond(ctx).unwrap();
    assert_eq!(decision.call.context,ctx);
    assert_eq!(decision.call.channel,Input::ResponderFlight);
    assert_eq!(decision.matched,matched);
}

fn write_part(s: &mut Machine, side: Side, id: usize, n: usize) -> Vec<u8> {
    let Outcome::Bytes(b) = s.step(side,id,Event::Write(Transfer::Progress(n))) else { panic!() };
    assert_eq!(b.len(),n);
    b
}

fn drain(s: &mut Machine, side: Side, id: usize, flush: bool) -> Vec<u8> {
    let mut wire = Vec::new();
    while let Some(n) = s.next_write(side,id) {
        applied(s,side,id,Event::Flush(true),false);
        wire.extend(write_part(s,side,id,n.min(2053)));
    }
    applied(s,side,id,Event::Flush(flush),true);
    applied(s,side,id,Event::Flush(true),false);
    wire
}

fn body(s: &mut Machine, side: Side, id: usize, wire: &[u8]) {
    let mut offset = 0;
    while let Some(n) = s.next_read(side,id) {
        applied(s,side,id,Event::Dispatch,false);
        let count = n.min(3011);
        applied(s,side,id,Event::Read(Transfer::Progress(&wire[offset..offset+count])),true);
        offset += count;
    }
    assert_eq!(offset,wire.len());
    applied(s,side,id,Event::Dispatch,true);
}

fn framed(bytes: &[u8]) -> Vec<u8> {
    [(bytes.len() as u32).to_be_bytes().as_slice(),bytes].concat()
}

fn expected_plain(side: Side, n: usize) -> Vec<u8> {
    let mut v = match side {
        Client => [b"\x01".as_slice(), &[0;8], b"ZNR1", &1u32.to_be_bytes()].concat(),
        Server => [b"\x02".as_slice(), &[0;9]].concat(),
    };
    v.resize(n,b' ');
    v
}

fn requests() {
    let (mut s, seen) = configured(&[1,0,1]);
    let first0 = first_wire(&mut s,0,true);
    let first1 = first_wire(&mut s,1,true);
    first_wire(&mut s,2,false);
    assert_eq!(s.status(Client,2),Position::Closed);
    assert!(matches!(s.step(Client,2,Event::Dispatch),Outcome::Unavailable));
    // Service contexts and client attempts deliberately use opposite identifiers.
    first_read(&mut s,0,&first1,true);
    first_read(&mut s,1,&first0,true);
    // Interleave partial writes on independent server seats.
    let mut reply0 = write_part(&mut s,Server,0,2);
    let reply1 = drain(&mut s,Server,1,true);
    assert_eq!(s.next_write(Server,0),Some(2));
    reply0.extend(drain(&mut s,Server,0,true));
    body(&mut s,Client,0,&reply1);
    body(&mut s,Client,1,&reply0);
    for (id,ctx) in [(0,1),(1,0)] {
        let expected = Submitted { call: Call { channel:Input::InitiatorFinish,context:ctx,session:id },
            bytes:[&[0x80 + ctx as u8;32][..], &[id as u8;16]].concat(), use_original:None };
        assert_eq!(seen.borrow()[id],expected);
    }

    for (side, ch, limits) in [(Client,Input::InitiatorSend,(17,REQUEST_BODY+9)),
                                 (Server,Input::ResponderSend,(10,RESPONSE_BODY+10))] {
        let (min,max) = limits;
        for (id, n) in [(1,max),(0,min)] {
            let records = seen.borrow().len();
            let stage = s.status(side,id);
            for bad in [0,min-1,max+1,usize::MAX] {
                applied(&mut s,side,id,Event::SendLength(bad),false);
                assert_eq!(seen.borrow().len(),records);
                assert_eq!(s.status(side,id),stage);
            }
            applied(&mut s,side,id,Event::SendLength(n),true);
            let v = expected_plain(side,n);
            let label = Call { channel:ch, context:if side==Client {1-id} else {id},
                               session:if side==Client {id} else {0} };
            assert_eq!(seen.borrow()[records],Submitted { call:label,bytes:v.clone(),use_original:Some(false) });
            let wire = drain(&mut s,side,id,true);
            let cipher = [v.as_slice(),&[0xd3;16]].concat();
            assert_eq!(wire,framed(&cipher));
            let recv_side = if side==Client {Server} else {Client};
            let recv_id = 1-id;
            body(&mut s,recv_side,recv_id,&wire);
            let recv_call = if recv_side==Server { Call { channel:Input::ResponderReceive,context:recv_id,session:0 } }
                            else { Call { channel:Input::InitiatorReceive,context:id,session:recv_id } };
            assert_eq!(seen.borrow()[records+1],Submitted { call:recv_call,bytes:cipher,use_original:None });
        }
    }
    assert_eq!(seen.borrow().len(),10);
    for id in 0..2 {
        applied(&mut s,Client,id,Event::ReceiptDecision(true),true);
        let mut receipt = drain(&mut s,Client,id,true);
        if id==1 { receipt[4] ^= 1; }
        body(&mut s,Server,1-id,&receipt);
        let expected = if id==0 {Stage::Done} else {Stage::Closed};
        assert_eq!(s.status(Server,1-id),Position::Application(expected));
    }
}

fn closed_flushes() {
    let (mut s, seen) = configured(&[0,1]);
    let mut first = first_wire(&mut s,0,true);
    first_read(&mut s,0,&first,true);
    drain(&mut s,Server,0,false);
    assert_eq!(s.status(Server,0),Position::Application(Stage::Closed));
    // A public unmatched handshake can deliver a second flight and then closes.
    first[4] ^= 0x7f;
    first_read(&mut s,1,&first,false);
    drain(&mut s,Server,1,true);
    assert_eq!(s.status(Server,1),Position::Application(Stage::Closed));
    assert!(seen.borrow().is_empty());

    let second = [&[0x80;32][..], &[0;16]].concat();
    body(&mut s,Client,0,&framed(&second));
    let original = vec![0x97;23];
    applied(&mut s,Client,0,Event::SendRecord(original.clone(),true),true);
    assert_eq!(seen.borrow().last().unwrap().bytes,original);
    assert_eq!(seen.borrow().last().unwrap().use_original,Some(true));
    drain(&mut s,Client,0,false);
    assert_eq!(s.status(Client,0),Position::Application(Stage::Closed));
    applied(&mut s,Client,0,Event::Read(Transfer::Progress(&[0,0,0,32])),false);
    assert_eq!(seen.borrow().len(),2);
}

fn main() {
    requests();
    closed_flushes();
    println!("two interleaved sessions, four canonical length endpoints, sixteen refused lengths, successful and failed flushes");
}
