// Consume the actual syscall request lengths and returned bytes from a single selected guest.
use application_scheduler::{
    application_frame::Transfer, application_lane::{Digest, Side, Stage}, flight_sessions as ports,
    Event, Outcome, Position, Scheduled, Scheduler,
};
use ports::first_read_pool::flight_stream::{
    flight_history::{query_driver::{Action, Call, Command, Feedback, Input},
                    FirstFlight, HandshakeOracle, PublicProjection},
    Transfer as First,
};
use ports::{In, Out, Publication, SendResult, TrafficOracle};
use vstd::prelude::Ghost;
use std::{cell::RefCell, io::{self, BufRead},rc::Rc};

struct Identity;
impl Digest for Identity { fn digest(_: &[u8]) -> [u8; 32] { unreachable!() } }
impl PublicProjection for Identity { fn project(k: [u8;32]) -> [u8;32] { k } }
struct PinnedFlights { first: FirstFlight, second: FirstFlight, calls: Rc<RefCell<Vec<Call>>> }
impl HandshakeOracle for PinnedFlights {
    type Reply=FirstFlight;
    fn first(&mut self,c:Call)->Option<FirstFlight> {
        self.calls.borrow_mut().push(c);
        Some(self.first)
    }
    fn respond(&mut self,_:Call,_:FirstFlight)->Option<FirstFlight> { unreachable!() }
}
impl TrafficOracle for PinnedFlights {
    fn apply(&mut self,c:Call,input:In)->Out {
        self.calls.borrow_mut().push(c);
        let In::Finish(f)=input else { panic!("unexpected application call") };
        assert_eq!(f.key,self.second.key);
        assert_eq!(f.tag,self.second.tag);
        Out::FinishOk
    }
}
fn unhex(s:&str)->Vec<u8> {
    assert!(s.is_ascii() && s.len()%2==0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2],16).unwrap()).collect()
}
fn flight(wire:&[u8])->FirstFlight {
    assert_eq!(wire[..4],[0,0,0,48]);
    FirstFlight { key:wire[4..36].try_into().unwrap(),tag:wire[36..].try_into().unwrap() }
}
fn one(line:&str) {
    let fields:Vec<_>=line.split_whitespace().collect();
    assert_eq!(fields.len(),3);
    let first=unhex(fields[0]);
    let second=unhex(fields[1]);
    assert_eq!((first.len(),second.len()),(52,52));
    let calls=Rc::new(RefCell::new(Vec::new()));
    let mut s=Scheduler::<_,Identity,Identity>::new(PinnedFlights{
        first:flight(&first),second:flight(&second),calls:calls.clone(),
    },1,1);
    for ch in [Input::Start,Input::Context,Input::Prologue] {
        if ch==Input::Context { assert_eq!(s.setup(Command::Epoch),Action::Enrolled(0)); }
        assert!(matches!(s.setup(Command::Ask(ch,0)),Action::Forward(_)));
        assert_eq!(s.setup(Command::Feedback(ch,0,Feedback::Output)),Action::Recorded);
    }
    assert_eq!(s.setup(Command::Attempt(0)),Action::Enrolled(0));
    assert!(matches!(s.initiate(0),Publication::Started(_, _)));
    let mut sent=Vec::new();
    for count in [4,48] {
        let SendResult::Bytes(part)=s.write_first(0,First::Progress(count)) else { panic!("first output") };
        sent.extend(part);
    }
    assert_eq!(sent,first);
    s.begin_second(0,Ghost::assume_new());
    let mut offset=0;
    let reads:Vec<_>=fields[2].split(',').collect();
    for (index,read) in reads.iter().enumerate() {
        let (want,ret)=read.split_once('/').unwrap();
        let want:usize=want.parse().unwrap();
        let ret:usize=ret.parse().unwrap();
        assert_eq!(s.next_read(Side::Client,0),Some(want));
        assert_eq!(want,if offset<4 {4-offset} else {52-offset});
        assert!(ret<=want && want>0);
        if ret==0 {
            assert_eq!(index+1,reads.len());
            s.zero_second(0,Ghost::assume_new(),Ghost::assume_new(),vec![Scheduled::Initiate(0), Scheduled::FirstFlush(0,true),
                Scheduled::Application(Side::Client,0,Event::Read(Transfer::Progress(&second[offset..]))),
                Scheduled::Application(Side::Client,0,Event::Dispatch),
                Scheduled::Application(Side::Client,0,Event::SendRecord(vec![0;17],false))]);
            assert_eq!(s.status(Side::Client,0),Position::Application(Stage::Closed));
            assert_eq!(&*calls.borrow(), &[Call{channel:Input::InitiatorFirst,context:0,session:0}]);
            println!("EOF {offset} {want} 1 0");
            return;
        }
        s.advance_second(0,&second[offset..offset+ret],Ghost::assume_new(),Ghost::assume_new());
        offset+=ret;
    }
    assert_eq!(offset,52);
    assert!(matches!(s.step(Side::Client,0,Event::Dispatch),Outcome::Applied(true)));
    assert_eq!(s.status(Side::Client,0),Position::Application(Stage::RequestInput));
    assert_eq!(&*calls.borrow(), &[Call{channel:Input::InitiatorFirst,context:0,session:0},
                                  Call{channel:Input::InitiatorFinish,context:0,session:0}]);
    println!("COMPLETE 52 0 1 1");
}
fn main() {
    for line in io::stdin().lock().lines() { one(&line.unwrap()); }
}
