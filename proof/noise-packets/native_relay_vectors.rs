//! Replay the native relay's observed event order over one two-peer Scheduler.
use application_scheduler::{
    application_frame::{Phase, Transfer, REQUEST_BODY, RESPONSE_BODY}, application_lane::{Digest, Side, Stage},
    flight_sessions as ports, Event, Outcome, Position, Scheduler,
};
use confined_boundary::{composition::encode_response, records, Completion, Gate, RequestDisposition};
use ports::first_read_pool::flight_stream::{
    flight_history::query_driver::{Action, Call, Command, Feedback, Input}, Transfer as FirstTransfer,
};
use ports::{Publication, SendResult};
use Side::{Client, Server};
use snow_traffic::{digest, Cofactor, Observations, SnowGame};
use std::{cell::RefCell, collections::BTreeMap, io::{self, BufRead}};

mod snow_traffic;

fn native_seed(role: &[u8], context: usize, attempt: usize) -> [u8; 32] {
    let role = match role {
        b"responder static" => { assert_eq!(attempt, 0); "static" }
        b"initiator ephemeral" => { assert_eq!(attempt, context); "client" }
        b"responder ephemeral" => { assert_eq!(attempt, 0); "server" }
        b"binding" => "binding",
        _ => panic!("unknown native seed role"),
    };
    let case = std::env::args().nth(1).unwrap();
    digest(format!("native paired session {case}/{context}/{role}").as_bytes())
}

thread_local! { static HASH_INPUTS: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) }; }
struct Sha;
impl Digest for Sha {
    fn digest(bytes: &[u8]) -> [u8; 32] {
        HASH_INPUTS.with(|inputs| inputs.borrow_mut().push(bytes.to_vec()));
        digest(bytes)
    }
}
type Machine = Scheduler<SnowGame, Cofactor, Sha>;
const MAX_NEW_TOKENS: u32 = 256;
const ID: [u8; 8] = [0; 8];
const ANSWER: &[u8] = b"2 + 2 = 4.";

fn hex(bytes: &[u8]) -> String { bytes.iter().map(|v| format!("{v:02x}")).collect() }
fn port(m: &mut Machine, channel: Input, lane: usize) {
    assert!(matches!(m.setup(Command::Ask(channel, lane)), Action::Forward(_)));
    assert_eq!(m.setup(Command::Feedback(channel, lane, Feedback::Output)), Action::Recorded);
}
fn applied(m: &mut Machine, side: Side, lane: usize, event: Event) {
    assert!(matches!(m.step(side, lane, event), Outcome::Applied(true)));
}
fn sender(phase: &str) -> Side {
    match phase { "first" | "request" | "receipt" => Client, "second" | "response" => Server, _ => panic!("bad phase") }
}
fn request(lane: usize, model: bool) -> Vec<u8> {
    let prompt: &[u8] = if lane == 0 || model { b"What is 2 + 2?" } else { &[0xff] };
    [&[1u8], &ID[..], b"ZNR1", &8u32.to_be_bytes(), prompt].concat()
}
fn authorized_response(opened: &[u8], model: bool) -> Vec<u8> {
    assert!(records::validate_request(opened, REQUEST_BODY));
    let mut gate = Gate::new();
    assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed) && gate.enter_handler());
    let body = &opened[9..];
    assert_eq!(records::inference_tokens(body, REQUEST_BODY - 8, MAX_NEW_TOKENS), Some(8));
    let mut record = vec![0; 10 + RESPONSE_BODY];
    let completion = match std::str::from_utf8(&body[8..]) {
        Err(_) => Completion::Rejected,
        Ok("What is 2 + 2?") if model => {
            record[10..10 + ANSWER.len()].copy_from_slice(ANSWER);
            Completion::Complete(ANSWER.len())
        }
        Ok("What is 2 + 2?") => Completion::Cancelled,
        Ok(_) => panic!("unexpected native prompt"),
    };
    let used = encode_response(&mut gate, &mut record, opened, completion);
    record.truncate(used);
    record
}

#[derive(Default)]
struct Peer {
    frames: BTreeMap<String, Vec<u8>>, response: Option<Vec<u8>>, pending: Option<(u8, Vec<u8>)>,
    delivered: Option<(u8, Vec<u8>)>, auth_error: bool, verdict: Option<u8>,
    client_sent: usize, client_received: usize, server_sent: usize, server_received: usize,
}
struct Replay {
    machine: Machine, opens: Observations, peers: [Peer; 2], model: bool,
    cuts: usize, fragments: usize, received: usize, receipt_dispatches: usize,
}
impl Replay {
    fn new(model: bool) -> Self {
        let (game, opens) = SnowGame::new(true);
        let mut machine = Machine::new(game, 2, 2);
        port(&mut machine, Input::Start, 0);
        for lane in 0..2 {
            assert_eq!(machine.setup(Command::Epoch), Action::Enrolled(lane));
            port(&mut machine, Input::Context, lane);
            port(&mut machine, Input::Prologue, lane);
            assert!(machine.open_responder(lane));
        }
        for lane in 0..2 {
            assert_eq!(machine.setup(Command::Attempt(lane)), Action::Enrolled(lane));
            assert!(matches!(machine.initiate(lane), Publication::Started(c, _) if c.session == lane && c.context == lane));
        }
        Self {machine, opens, peers: Default::default(), model, cuts: 0, fragments: 0, received: 0, receipt_dispatches: 0}
    }

    fn emit(&mut self, lane: usize, phase: &str, observed: &str) {
        let side = sender(phase);
        let p = &mut self.peers[lane];
        let m = &mut self.machine;
        match phase {
            "request" => applied(m, Client, lane, Event::SendRecord(request(lane, self.model), false)),
            "response" => applied(m, Server, lane, Event::SendRecord(p.response.take().unwrap(), false)),
            _ => (),
        }
        let mut frame = Vec::new();
        while let Some(n) = m.next_write(side, lane) {
            assert!(n > 0);
            let bytes = if phase == "first" {
                let SendResult::Bytes(b) = m.write_first(lane, FirstTransfer::Progress(n)) else { panic!("first write") }; b
            } else {
                let Outcome::Bytes(b) = m.step(side, lane, Event::Write(Transfer::Progress(n))) else { panic!("frame write") }; b
            };
            assert_eq!(bytes.len(), n);
            frame.extend(bytes);
        }
        assert_eq!(hex(&frame), observed, "native emitted frame mismatch: {lane} {phase}");
        assert_eq!(u32::from_be_bytes(frame[..4].try_into().unwrap()) as usize, frame.len()-4);
        if phase == "first" { assert!(m.first_flush(lane, true)); } else { applied(m, side, lane, Event::Flush(true)); }
        if phase == "receipt" {
            assert_eq!(m.status(Client, lane), Position::Application(Stage::Done));
            p.delivered = Some(p.pending.take().unwrap());
        }
        match side { Client => p.client_sent += frame.len(), Server => p.server_sent += frame.len() }
        assert!(p.frames.insert(phase.to_owned(), frame).is_none());
    }

    fn relay(&mut self, dest: usize, phase: &str, src: usize, sizes: &str) {
        let side = match sender(phase) { Client => Server, Server => Client };
        let frame = self.peers[src].frames[phase].as_slice();
        let m = &mut self.machine;
        let mut offset = 0;
        for width in sizes.split(',').map(|v| v.parse::<usize>().unwrap()) {
            assert!(width > 0 && width == 3.min(frame.len() - offset), "native relay write cut mismatch");
            let stop = offset + width;
            self.cuts += 1;
            while offset < stop {
                let need = m.next_read(side, dest).expect("addressed reader must still need input");
                assert!(need > 0);
                let end = stop.min(offset + need);
                let part = &frame[offset..end];
                if phase == "first" { assert!(m.read_first(dest, FirstTransfer::Progress(part))); }
                else { applied(m, side, dest, Event::Read(Transfer::Progress(part))); }
                offset = end;
                self.fragments += 1;
            }
        }
        assert_eq!(offset, frame.len(), "undelivered relay frame suffix");
        assert_eq!(m.next_read(side, dest), None);
        self.received += offset;
        let p = &mut self.peers[dest];
        match side { Client => p.client_received += offset, Server => p.server_received += offset }
        match phase {
            "first" => {
                let routed = m.respond(dest).unwrap();
                assert!(routed.matched && routed.reply.is_some());
            }
            "second" => {
                applied(m, Client, dest, Event::Dispatch);
                assert_eq!(m.status(Client, dest), Position::Application(Stage::RequestInput));
            }
            "request" => {
                applied(m, Server, dest, Event::Dispatch);
                let opened = self.opens.last(Call { channel: Input::ResponderReceive, context: dest, session: 0 }).unwrap();
                assert_eq!(opened, request(dest, self.model));
                p.response = Some(authorized_response(&opened, self.model));
            }
            "response" => {
                applied(m, Client, dest, Event::Dispatch);
                let opened = self.opens.last(Call { channel: Input::InitiatorReceive, context: dest, session: dest });
                if let Some(bytes) = opened {
                    let status = records::validate_response(&bytes, &ID, RESPONSE_BODY).unwrap();
                    assert_eq!(m.status(Client, dest), Position::Application(Stage::ReceiptDecision));
                    applied(m, Client, dest, Event::ReceiptDecision(true));
                    p.pending = Some((status, bytes));
                } else {
                    assert_eq!(m.status(Client, dest), Position::Application(Stage::Closed));
                    assert_eq!(m.next_write(Client, dest), None);
                    p.auth_error = true;
                }
            }
            "receipt" => {
                let mut work = None;
                assert!(matches!(m.observed_step(Server, dest, Event::Dispatch, &mut work), Outcome::Applied(true)));
                let work = work.unwrap();
                let held = &p.frames["response"][4..];
                HASH_INPUTS.with(|inputs| assert_eq!(inputs.take(), vec![held.to_vec()]));
                assert!(work.compared && work.hashed_bytes == held.len());
                p.verdict = Some(match m.status(Server, dest) {
                    Position::Application(Stage::Done) => 0xff, Position::Application(Stage::Closed) => 0x04,
                    _ => panic!("unexpected receipt disposition"),
                });
                self.receipt_dispatches += 1;
            }
            _ => unreachable!(),
        }
    }

    fn eof(&mut self, lane: usize) {
        assert_eq!(self.machine.status(Server, lane), Position::Application(Stage::Reading(Phase::Receipt)));
        assert_eq!(self.machine.next_read(Server, lane), Some(4));
        applied(&mut self.machine, Server, lane, Event::Read(Transfer::Stopped));
        assert_eq!(self.machine.status(Server, lane), Position::Application(Stage::Closed));
        assert!(self.peers[lane].verdict.replace(3).is_none());
    }

    fn report(self) {
        for (i, p) in self.peers.into_iter().enumerate() {
            assert!(p.response.is_none() && p.pending.is_none());
            assert_eq!(p.auth_error, p.delivered.is_none());
            let (status, record) = p.delivered.map(|(s, b)| (s.to_string(), hex(&b))).unwrap_or(("-".into(), "-".into()));
            println!("peer {i} {status} {record} {} {:02x} {} {} {} {}", u8::from(p.auth_error), p.verdict.unwrap(),
                     p.client_sent, p.client_received, p.server_sent, p.server_received);
            for (phase, f) in p.frames { println!("frame {i} {phase} {}", hex(&digest(&f))); }
        }
        println!("counts {} {} {} {}", self.received, self.cuts, self.fragments, self.receipt_dispatches);
    }
}
fn main() {
    let mut replay = Replay::new(std::env::args().nth(1).unwrap() == "model-answer");
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        match fields.as_slice() {
            ["read", lane, phase, frame] => replay.emit(lane.parse().unwrap(), phase, frame),
            ["deliver", lane, phase, src, sizes] => replay.relay(lane.parse().unwrap(), phase, src.parse().unwrap(), sizes),
            ["eof", lane] => replay.eof(lane.parse().unwrap()),
            _ => panic!("invalid native observation"),
        }
    }
    replay.report();
}
