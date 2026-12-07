//! All strict prefixes of the two archived public 52-byte packet fixtures.
use application_scheduler::{
    application_frame::Transfer, application_lane::{Digest, Side, Stage}, flight_sessions as ports,
    Event, Outcome, Position, PublicStep, Scheduled, Scheduler,
};
use ports::first_read_pool::flight_stream::{
    flight_history::{
        query_driver::{Action, Call, Command, Feedback, Input}, FirstFlight, HandshakeOracle,
        PublicProjection,
    }, Transfer as First,
};
use ports::{In, Out, Publication, SendResult, TrafficOracle};
use std::{cell::RefCell, rc::Rc};
include!("archive_inputs.rs");

struct Fixture(Rc<RefCell<Vec<Call>>>);
struct Identity;
impl PublicProjection for Identity {
    fn project(key: [u8; 32]) -> [u8; 32] { key }
}
impl Digest for Identity {
    fn digest(_: &[u8]) -> [u8; 32] { unreachable!("no application receipt") }
}
fn decode(frame: &[u8; 52]) -> FirstFlight {
    assert_eq!(frame[..4], [0, 0, 0, 48]);
    FirstFlight { key: frame[4..36].try_into().unwrap(), tag: frame[36..].try_into().unwrap() }
}
fn same(flight: FirstFlight, frame: &[u8; 52]) {
    assert_eq!(flight.key, frame[4..36]);
    assert_eq!(flight.tag, frame[36..]);
}
impl HandshakeOracle for Fixture {
    type Reply = FirstFlight;
    fn first(&mut self, c: Call) -> Option<FirstFlight> {
        self.0.borrow_mut().push(c);
        Some(decode(&FIRST[c.context]))
    }
    fn respond(&mut self, c: Call, first: FirstFlight) -> Option<FirstFlight> {
        self.0.borrow_mut().push(c);
        same(first, &FIRST[c.context]);
        Some(decode(&SECOND[c.context]))
    }
}
impl TrafficOracle for Fixture {
    fn apply(&mut self, c: Call, input: In) -> Out {
        self.0.borrow_mut().push(c);
        let In::Finish(second) = input else { panic!("traffic was submitted on a stopped address") };
        same(second, &SECOND[c.context]);
        assert_eq!(c.channel, Input::InitiatorFinish);
        Out::FinishOk
    }
}
type Machine = Scheduler<Fixture, Identity, Identity>;

fn enable(m: &mut Machine, channel: Input, id: usize) {
    assert!(matches!(m.setup(Command::Ask(channel,id)), Action::Forward(_)));
    assert_eq!(m.setup(Command::Feedback(channel,id,Feedback::Output)), Action::Recorded);
}

fn future(m: &mut Machine, side: Side) {
    let mut later = vec![Scheduled::Setup(Command::Epoch), Scheduled::Setup(Command::Attempt(0))];
    match side {
        Side::Server => later.extend([
            Scheduled::Open(0), Scheduled::ReadFirst(0,First::Progress(&FIRST[0][..4])),
            Scheduled::ReadFirst(0,First::Progress(&FIRST[0][4..])), Scheduled::Respond(0),
        ]),
        Side::Client => later.extend([
            Scheduled::Initiate(0), Scheduled::WriteFirst(0,First::Progress(4)),
            Scheduled::FirstFlush(0,true), Scheduled::Application(side,0,Event::Read(Transfer::Progress(&SECOND[0][..4]))),
            Scheduled::Application(side,0,Event::Read(Transfer::Progress(&SECOND[0][4..]))),
        ]),
    }
    later.extend([
        Scheduled::Application(side,0,Event::Dispatch), Scheduled::Application(side,0,Event::SendRecord(vec![0;17],true)),
        Scheduled::ReadFirst(1,First::Progress(&FIRST[1][..4])), Scheduled::ReadFirst(1,First::Progress(&FIRST[1][4..])),
        Scheduled::Respond(1), Scheduled::Application(Side::Server,1,Event::Write(Transfer::Progress(4))),
        Scheduled::Application(Side::Server,1,Event::Write(Transfer::Progress(48))),
        Scheduled::Application(Side::Server,1,Event::Flush(true)),
        Scheduled::Application(Side::Client,1,Event::Read(Transfer::Progress(&SECOND[1][..4]))),
        Scheduled::Application(Side::Client,1,Event::Read(Transfer::Progress(&SECOND[1][4..]))),
        Scheduled::Application(Side::Client,1,Event::Dispatch),
        Scheduled::Application(side,0,Event::Dispatch),
    ]);
    m.isolation_over_schedule(side,0,later);
}

fn run(side: Side, cut: usize) {
    let trace = Rc::new(RefCell::new(Vec::new()));
    let mut m = Machine::new(Fixture(trace.clone()),3,3);
    enable(&mut m,Input::Start,0);
    for id in 0..2 {
        assert_eq!(m.setup(Command::Epoch),Action::Enrolled(id));
        enable(&mut m,Input::Context,id);
        enable(&mut m,Input::Prologue,id);
        assert!(m.open_responder(id));
        assert_eq!(m.setup(Command::Attempt(id)),Action::Enrolled(id));
        assert!(matches!(m.initiate(id),Publication::Started(c,_) if c.session==id));
        let mut wire = Vec::new();
        for n in [4,48] {
            let SendResult::Bytes(part) = m.write_first(id,First::Progress(n)) else { panic!("first write") };
            wire.extend(part);
        }
        assert_eq!(wire,FIRST[id]);
        assert!(m.first_flush(id,true));
    }
    let wire = match side {
        Side::Server => &FIRST[0],
        Side::Client => {
            assert!(m.read_first(0,First::Progress(&FIRST[0][..4])));
            assert!(m.read_first(0,First::Progress(&FIRST[0][4..])));
            let r = m.respond(0).unwrap();
            assert!(r.matched);
            same(r.reply.unwrap(), &SECOND[0]);
            let mut wire = Vec::new();
            for n in [4,48] {
                let Outcome::Bytes(part) = m.step(Side::Server,0,Event::Write(Transfer::Progress(n)))
                    else { panic!("second write") };
                wire.extend(part);
            }
            assert_eq!(wire,SECOND[0]);
            assert!(matches!(m.step(Side::Server,0,Event::Flush(true)),Outcome::Applied(true)));
            &SECOND[0]
        },
    };
    let previous = trace.borrow().clone();
    assert_eq!(previous.len(), if side == Side::Client {3} else {2});
    for offset in 0..cut {
        assert!(m.flight_needs_input(side,0));
        let next = m.next_read(side,0);
        assert!(m.interrupt_flight(side,0,false));
        assert_eq!(m.next_read(side,0),next);
        let part = &wire[offset..offset+1];
        let answer = match side {
            Side::Server => m.isolated_step(Scheduled::ReadFirst(0,First::Progress(part))),
            Side::Client => m.isolated_step(Scheduled::Application(side,0,Event::Read(Transfer::Progress(part)))),
        };
        assert!(matches!(answer,PublicStep::Applied(true)|PublicStep::Application(Outcome::Applied(true))));
    }
    if cut == 52 {
        assert!(!m.flight_needs_input(side,0));
        assert!(!m.interrupt_flight(side,0,true));
        match side {
            Side::Server => assert!(m.respond(0).is_some()),
            Side::Client => assert!(matches!(m.step(side,0,Event::Dispatch),Outcome::Applied(true))),
        }
        assert_eq!(trace.borrow().len(),previous.len()+1);
        return;
    }
    assert!(m.flight_needs_input(side,0));
    match side {
        Side::Server => assert!(m.respond(0).is_none()),
        Side::Client => assert!(matches!(m.step(side,0,Event::Dispatch),Outcome::Applied(false))),
    }
    assert!(m.interrupt_flight(side,0,false));
    assert!(m.interrupt_flight(side,0,true));
    assert!(!m.interrupt_flight(side,0,true));
    assert_eq!(*trace.borrow(),previous);
    assert_eq!(m.next_read(side,0),None);
    assert_eq!(m.next_write(side,0),None);
    future(&mut m,side);
    assert!(matches!(m.status(side,0), Position::Closed | Position::Application(Stage::Closed)));
    assert_eq!(m.status(Side::Client,1),Position::Application(Stage::RequestInput));
    let reached = trace.borrow();
    assert_eq!(reached[..previous.len()],previous);
    assert_eq!(&reached[previous.len()..], &[
        Call{channel:Input::ResponderFlight,context:1,session:0},
        Call{channel:Input::InitiatorFinish,context:1,session:1},
    ]);
}

fn main() {
    for side in [Side::Server,Side::Client] {
        for cut in 0..=52 { run(side,cut); }
    }
    println!("104 partial EOF cuts; 104 rejected early dispatches; 104 foreign responder flights and finishes; 2 ready flights survived the stop probe");
}
