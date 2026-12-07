//! Fixed offline two-client experiment. Its only continuation input is read after CUT.
use application_scheduler::{
    application_frame::{Transfer, REQUEST_BODY, RESPONSE_BODY},
    application_lane::{Digest, Side},
    flight_sessions as ports, serve, Arbiter, Board, Event, Outcome, PublicStep, Quota, Scheduled,
    Worker,
};
use confined_boundary::{composition::encode_response, records, Completion, Gate, RequestDisposition};
use ports::first_read_pool::flight_stream::{
    flight_history::{
        query_driver::{Action, Call, Command, Feedback, Input},
        FirstFlight, HandshakeOracle,
    },
    Transfer as FirstTransfer,
};
use ports::{In, Out, Publication, SendResult, TrafficOracle};
use snow_traffic::{digest, packet, Cofactor, Observations, SnowGame};
use std::cell::RefCell;
use std::io::{self, Write};
use std::rc::Rc;
use std::sync::OnceLock;

mod snow_traffic;

const ID: [u8; 8] = [0; 8];
const TEST_REQUEST: &[u8] = b"\x01\x00\x00\x00\x00\x00\x00\x00\x00A";
const TEST_ANSWER: &[u8] = b"public";

fn native_seed(role: &[u8], context: usize, attempt: usize) -> [u8; 32] {
    let role = match role {
        b"responder static" if attempt == 0 => "static",
        b"initiator ephemeral" if attempt == context => "client",
        b"responder ephemeral" if attempt == 0 => "server",
        b"binding" if attempt == 0 => "binding",
        _ => panic!("unexpected public fixture seed"),
    };
    digest(format!("native paired session honest/{context}/{role}").as_bytes())
}

struct Sha;
impl Digest for Sha {
    fn digest(bytes: &[u8]) -> [u8; 32] { digest(bytes) }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn nth(channel: Input) -> usize {
    match channel {
        Input::InitiatorReceive => 0,
        Input::InitiatorSend => 1,
        Input::ResponderReceive => 2,
        Input::ResponderSend => 3,
        Input::InitiatorFirst => 4,
        Input::ResponderFlight => 5,
        Input::InitiatorFinish => 6,
        _ => panic!("unmetered channel"),
    }
}

#[derive(Default)]
struct Audit {
    by_lane: [[usize; 7]; 2],
}

struct ObservedGame {
    inner: SnowGame,
    audit: Rc<RefCell<Audit>>,
}

impl ObservedGame {
    fn returned(&mut self, c: Call, input: &[u8], kind: &str, output: &[u8]) {
        self.audit.borrow_mut().by_lane[c.context][nth(c.channel)] += 1;
        println!("CALL {} {} {:?} {} {kind} {}", c.context, c.session, c.channel,
                 field(input), field(output));
    }
}

fn field(data: &[u8]) -> String {
    if data.is_empty() { "-".into() } else { hex(data) }
}

impl HandshakeOracle for ObservedGame {
    type Reply = FirstFlight;

    fn first(&mut self, c: Call) -> Option<FirstFlight> {
        let output = self.inner.first(c);
        self.returned(c, &[], "flight", &packet(output.expect("fixture first flight")));
        output
    }

    fn respond(&mut self, c: Call, peer: FirstFlight) -> Option<FirstFlight> {
        let output = self.inner.respond(c, peer);
        self.returned(c, &packet(peer), "flight", &packet(output.expect("fixture response flight")));
        output
    }
}

impl TrafficOracle for ObservedGame {
    fn apply(&mut self, c: Call, input: In) -> Out {
        let operand = match &input {
            In::Finish(flight) => packet(*flight).to_vec(),
            In::Request(record, original) | In::Response(record, original) => {
                assert!(!original);
                record.clone()
            }
            In::ReceiveRequest(wire) | In::ReceiveResponse(wire) => wire.clone(),
        };
        let out = self.inner.apply(c, input);
        let (kind, bytes): (&str, &[u8]) = match &out {
            Out::FinishOk => ("finished", &[]),
            Out::Silent => ("silent", &[]),
            Out::Ciphertext(wire) => ("cipher", wire),
            Out::Receipt(hash) => ("receipt", hash),
        };
        self.returned(c, &operand, kind, bytes);
        out
    }
}

#[derive(Default)]
struct Storage {
    frames: [[OnceLock<Vec<u8>>; 5]; 2],
    continuation: OnceLock<[u8; 1]>,
}

#[derive(Clone, Copy)]
enum Phase { First, Second, Request, Response, Receipt }

impl Phase {
    fn geometry(self) -> (Side, usize) {
        match self {
            Self::First => (Side::Client, 48),
            Self::Second => (Side::Server, 48),
            Self::Request => (Side::Client, TEST_REQUEST.len() + 16),
            Self::Response => (Side::Server, 10 + TEST_ANSWER.len() + 16),
            Self::Receipt => (Side::Client, 32),
        }
    }
}

// Released operations reference immutable frame buffers until the board is dropped.
struct Replay<'a> {
    storage: &'a Storage,
    board: Board<'a, FirstFlight>,
    worker: Worker<'a, ObservedGame, Cofactor, Sha>,
    audit: Rc<RefCell<Audit>>,
    opens: Observations,
    sent: [usize; 2],
    received: [usize; 2],
}

impl<'a> Replay<'a> {
    fn new(storage: &'a Storage) -> Self {
        let (inner, opens) = SnowGame::new(true);
        let audit = Rc::new(RefCell::new(Audit::default()));
        let quota = Quota::new(ObservedGame { inner, audit: audit.clone() }, 2, 2, [2; 7], None);
        let (board, worker) = Arbiter::new(quota).split();
        Self { storage, board, worker, audit, opens, sent: [0; 2], received: [0; 2] }
    }

    fn tick(&mut self, op: Scheduled<'a>) -> PublicStep<FirstFlight> {
        let id = self.board.release(op).expect("owner available");
        assert!(serve(&mut self.board, &mut self.worker, id));
        self.board.deliver(id).expect("worker completed").expect("within the shared quotas")
    }

    fn setup(&mut self, cmd: Command) -> Action {
        let PublicStep::Setup(answer) = self.tick(Scheduled::Setup(cmd)) else { panic!("setup") };
        answer
    }

    fn enable(&mut self, ch: Input, id: usize) {
        assert!(matches!(self.setup(Command::Ask(ch, id)), Action::Forward(_)));
        assert_eq!(self.setup(Command::Feedback(ch, id, Feedback::Output)), Action::Recorded);
    }

    fn applied(&mut self, side: Side, lane: usize, event: Event<'a>, value: bool) {
        assert!(matches!(self.tick(Scheduled::Application(side, lane, event)),
                         PublicStep::Application(Outcome::Applied(x)) if x == value));
    }

    fn begin(&mut self, lane: usize) {
        assert_eq!(self.setup(Command::Epoch), Action::Enrolled(lane));
        self.enable(Input::Context, lane);
        self.enable(Input::Prologue, lane);
        assert!(matches!(self.tick(Scheduled::Open(lane)), PublicStep::Applied(true)));
        assert_eq!(self.setup(Command::Attempt(lane)), Action::Enrolled(lane));
        assert!(matches!(self.tick(Scheduled::Initiate(lane)),
            PublicStep::Initiate(Publication::Started(c, _)) if c.context == lane && c.session == lane));
    }

    fn emit(&mut self, lane: usize, phase: Phase) -> &'a [u8] {
        let (side, size) = phase.geometry();
        let mut frame = Vec::with_capacity(size + 4);
        for count in [4, size] {
            let bytes = if matches!(phase, Phase::First) {
                let PublicStep::FirstWrite(SendResult::Bytes(part)) =
                    self.tick(Scheduled::WriteFirst(lane, FirstTransfer::Progress(count)))
                    else { panic!("first write") };
                part
            } else {
                let PublicStep::Application(Outcome::Bytes(part)) = self.tick(Scheduled::Application(
                    side, lane, Event::Write(Transfer::Progress(count))))
                    else { panic!("application write") };
                part
            };
            assert_eq!(bytes.len(), count);
            frame.extend(bytes);
        }
        assert_eq!(frame[..4], (size as u32).to_be_bytes());
        if matches!(phase, Phase::First) {
            assert!(matches!(self.tick(Scheduled::FirstFlush(lane, true)), PublicStep::Applied(true)));
        } else {
            self.applied(side, lane, Event::Flush(true), true);
        }
        let slot = &self.storage.frames[lane][phase as usize];
        slot.set(frame).expect("one emission per phase");
        slot.get().unwrap()
    }

    fn wire(&mut self, lane: usize, phase: Phase, partial: bool) {
        let (source, _) = phase.geometry();
        let frame = self.emit(lane, phase);
        let delivered = if partial { &frame[..frame.len()-1] } else { frame };
        let (dest, direction) = match source {
            Side::Client => {
                self.sent[lane] += delivered.len();
                (Side::Server, "from")
            }
            Side::Server => {
                self.received[lane] += delivered.len();
                (Side::Client, "to")
            }
        };
        println!("WIRE {lane} {direction} {}", hex(delivered));
        for part in [&delivered[..4], &delivered[4..]] {
            if matches!(phase, Phase::First) {
                assert!(matches!(self.tick(Scheduled::ReadFirst(lane, FirstTransfer::Progress(part))),
                                 PublicStep::Applied(true)));
            } else {
                self.applied(dest, lane, Event::Read(Transfer::Progress(part)), true);
            }
        }
    }

    fn run_to_response(&mut self, lane: usize, partial: bool) {
        self.begin(lane);
        self.wire(lane, Phase::First, false);
        assert!(matches!(self.tick(Scheduled::Respond(lane)),
            PublicStep::Respond(Some(r)) if r.call.context == lane && r.matched && r.reply.is_some()));
        self.wire(lane, Phase::Second, false);
        self.applied(Side::Client, lane, Event::Dispatch, true);
        self.applied(Side::Client, lane, Event::SendRecord(TEST_REQUEST.to_vec(), false), true);
        self.wire(lane, Phase::Request, false);
        self.applied(Side::Server, lane, Event::Dispatch, true);
        let request = self.opens.last(Call { channel: Input::ResponderReceive, context: lane, session: 0 })
            .expect("actual Snow service request open");
        assert_eq!(request, TEST_REQUEST);
        assert!(records::validate_request(&request, REQUEST_BODY));
        let mut gate = Gate::new();
        assert!(gate.admit(RequestDisposition::DecryptedAndWellFormed) && gate.enter_handler());
        let mut answer = vec![0; 10 + TEST_ANSWER.len()];
        answer[10..].copy_from_slice(TEST_ANSWER);
        let used = encode_response(&mut gate, &mut answer, &request, Completion::Complete(TEST_ANSWER.len()));
        assert_eq!(used, answer.len());
        self.applied(Side::Server, lane, Event::SendRecord(answer, false), true);
        self.wire(lane, Phase::Response, partial);
    }

    fn finish_read(&mut self, lane: usize) {
        self.applied(Side::Client, lane, Event::Dispatch, true);
        let record = self.opens.last(Call { channel: Input::InitiatorReceive, context: lane, session: lane });
        if let Some(record) = record {
            assert_eq!(records::validate_response(&record, &ID, RESPONSE_BODY), Some(0));
            self.applied(Side::Client, lane, Event::ReceiptDecision(true), true);
            self.wire(lane, Phase::Receipt, false);
            self.applied(Side::Server, lane, Event::Dispatch, true);
            println!("DELIVER {lane} {}", hex(&record));
        } else {
            self.no_receipt(lane);
            println!("AUTH_REJECT {lane}");
        }
    }

    fn no_receipt(&mut self, lane: usize) {
        self.applied(Side::Client, lane, Event::ReceiptDecision(true), false);
        assert!(matches!(self.tick(Scheduled::Application(Side::Client, lane,
            Event::Write(Transfer::Progress(4)))), PublicStep::Application(Outcome::Bytes(v)) if v.is_empty()));
    }

    fn snapshot(&self, label: &str) {
        let counts = self.worker.counts();
        let audit = self.audit.borrow();
        for index in 0..7 {
            assert_eq!(counts[index], audit.by_lane[0][index] + audit.by_lane[1][index]);
        }
        let list = |xs: &[usize]| xs.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(",");
        println!("STATE {label} {} {} {} {} {}", list(&counts), list(&audit.by_lane[0]),
                 list(&audit.by_lane[1]), list(&self.sent), list(&self.received));
    }
}

fn main() {
    assert_eq!(std::env::args().count(), 1);
    let storage = Storage::default();
    let mut replay = Replay::new(&storage);
    replay.enable(Input::Start, 0);
    replay.run_to_response(0, true);
    replay.applied(Side::Client, 0, Event::Dispatch, false);
    replay.no_receipt(0);
    replay.snapshot("hold");
    replay.run_to_response(1, false);
    replay.finish_read(1);
    replay.applied(Side::Client, 0, Event::Dispatch, false);
    replay.no_receipt(0);
    replay.snapshot("cut");
    println!("CUT");
    io::stdout().flush().unwrap();

    let mut suffix = String::new();
    assert_ne!(io::stdin().read_line(&mut suffix).unwrap(), 0);
    match suffix.trim() {
        "54" | "55" => {
            let byte = u8::from_str_radix(suffix.trim(), 16).unwrap();
            let part = storage.continuation.get_or_init(|| [byte]);
            println!("WIRE 0 to {}", hex(part));
            replay.applied(Side::Client, 0, Event::Read(Transfer::Progress(part)), true);
            replay.received[0] += part.len();
            replay.finish_read(0);
        }
        "EOF" => {
            replay.applied(Side::Client, 0, Event::Read(Transfer::Stopped), true);
            replay.applied(Side::Client, 0, Event::Dispatch, false);
            replay.no_receipt(0);
            println!("READ_STOP 0");
        }
        _ => panic!("continuation outside the published fixture"),
    }
    replay.snapshot("final");
}
