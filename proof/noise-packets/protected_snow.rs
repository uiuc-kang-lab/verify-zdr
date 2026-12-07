// Replays one enrolled connection using the selected Snow game. The reference
// fixture derives the handshake flights, both Split keys and all wire records
// independently. Only this test harness has access to those deterministic keys.
use application_scheduler::{
    application_frame::Transfer, application_lane::{Digest, Side, Stage},
    flight_sessions as ports, Event, Outcome, Position, ProtectedConversation, ReleaseMode,
    Scheduler, WireController,
};
use confined_boundary::{composition::{Failure, Handler, Transport}, Completion};
use ports::{Publication, SendResult};
use ports::first_read_pool::flight_stream::{
    flight_history::query_driver::{Action, Command, Feedback, Input}, Transfer as FirstTransfer,
};
use snow::{params::CipherChoice, resolvers::{CryptoResolver, DefaultResolver}, types::Cipher};
use snow_traffic::{Cofactor, SnowGame};
use std::{cell::{Cell, RefCell}, rc::Rc};

mod snow_traffic;
mod reference;
use reference::*;

thread_local! {
    static HASH_INPUTS: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}
struct Hash;
impl Digest for Hash {
    fn digest(data: &[u8]) -> [u8; 32] {
        HASH_INPUTS.with(|inputs| inputs.borrow_mut().push(data.to_vec()));
        snow_traffic::digest(data)
    }
}

struct Receiver { cipher: Box<dyn Cipher>, counter: u64 }
impl Receiver {
    fn new(key: &[u8; 32], counter: u64) -> Self {
        let mut cipher = DefaultResolver.resolve_cipher(&CipherChoice::ChaChaPoly).unwrap();
        cipher.set(key);
        Self { cipher, counter }
    }
}
impl Transport for Receiver {
    fn open(&mut self, wire: &[u8], out: &mut [u8]) -> Result<usize, Failure> {
        let size = self.cipher.decrypt(self.counter, &[], wire, out).map_err(|_| Failure::Crypto)?;
        self.counter += 1;
        Ok(size)
    }
    fn seal(&mut self, _: &[u8], _: &mut [u8]) -> Result<usize, Failure> {
        panic!("only the addressed game may seal")
    }
}
struct Answer { cancelled: bool, calls: Rc<Cell<usize>> }
impl Handler for Answer {
    fn invoke(&mut self, request: &[u8], out: &mut [u8]) -> Completion {
        assert_eq!(request, REQUEST_BODY);
        self.calls.set(self.calls.get() + 1);
        if self.cancelled { return Completion::Cancelled; }
        out[..ANSWER.len()].copy_from_slice(ANSWER);
        Completion::Complete(ANSWER.len())
    }
}
type Machine = Scheduler<SnowGame, Cofactor, Hash>;
type Protected = ProtectedConversation<SnowGame, Cofactor, Hash, Receiver, Receiver, Answer>;
type Wire<'a> = WireController<'a, SnowGame, Cofactor, Hash, Receiver, Receiver, Answer>;

fn boot() -> Machine {
    let (game, _) = SnowGame::new(true);
    let mut machine = Machine::new(game, 1, 1);
    for channel in [Input::Start, Input::Context, Input::Prologue] {
        if channel == Input::Context { assert_eq!(machine.setup(Command::Epoch), Action::Enrolled(0)); }
        assert!(matches!(machine.setup(Command::Ask(channel, 0)), Action::Forward(_)));
        assert_eq!(machine.setup(Command::Feedback(channel, 0, Feedback::Output)), Action::Recorded);
    }
    assert!(machine.open_responder(0));
    assert_eq!(machine.setup(Command::Attempt(0)), Action::Enrolled(0));
    assert!(matches!(machine.initiate(0), Publication::Started(_, _)));
    let mut first = Vec::new();
    while let Some(n) = machine.next_write(Side::Client, 0) {
        let SendResult::Bytes(b) = machine.write_first(0, FirstTransfer::Progress(n.min(3))) else { panic!() };
        first.extend(b);
    }
    assert_eq!(first, FIRST);
    assert!(machine.first_flush(0, true));
    let mut off = 0;
    while let Some(n) = machine.next_read(Side::Server, 0) {
        let end = off + n.min(5);
        assert!(machine.read_first(0, FirstTransfer::Progress(&first[off..end])));
        off = end;
    }
    assert_eq!(off, FIRST.len());
    let reply = machine.respond(0).unwrap();
    assert!(reply.matched && reply.reply.is_some());
    let mut second = Vec::new();
    while let Some(n) = machine.next_write(Side::Server, 0) {
        let Outcome::Bytes(b) = machine.step(Side::Server, 0, Event::Write(Transfer::Progress(n.min(7)))) else { panic!() };
        second.extend(b);
    }
    assert_eq!(second, SECOND);
    assert!(matches!(machine.step(Side::Server, 0, Event::Flush(true)), Outcome::Applied(true)));
    let mut off = 0;
    while let Some(n) = machine.next_read(Side::Client, 0) {
        let end = off + n.min(3);
        assert!(matches!(machine.step(Side::Client, 0, Event::Read(Transfer::Progress(&second[off..end]))), Outcome::Applied(true)));
        off = end;
    }
    assert_eq!(off, SECOND.len());
    assert!(matches!(machine.step(Side::Client, 0, Event::Dispatch), Outcome::Applied(true)));
    machine
}

fn write(wire: &mut Wire<'_>, side: Side, flush: bool) -> Vec<u8> {
    let mut bytes = Vec::new();
    while let Some(n) = wire.next_write(side) {
        let Outcome::Bytes(b) = wire.wire(side, Event::Write(Transfer::Progress(n.min(7)))) else { panic!() };
        bytes.extend(b);
    }
    assert!(matches!(wire.wire(side, Event::Flush(flush)), Outcome::Applied(true)));
    bytes
}
fn read(wire: &mut Wire<'_>, side: Side, bytes: &[u8]) {
    let mut offset = 0;
    while let Some(n) = wire.next_read(side) {
        let end = offset + n.min(5);
        assert!(matches!(wire.wire(side, Event::Read(Transfer::Progress(&bytes[offset..end]))), Outcome::Applied(true)));
        offset = end;
    }
    assert_eq!(offset, bytes.len());
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case { Complete, Cancelled, ForeignServiceKey, WrongClientCounter, AuthenticatedOtherId, FailedReceiptFlush, ShortReceipt, MismatchedReceipt }

fn exercise(case: Case) {
    use Case::*;
    use Side::{Client, Server};
    let calls = Rc::new(Cell::new(0));
    let client = Receiver::new(&SEND_KEY, u64::from(case == WrongClientCounter));
    let server = Receiver::new(if case == ForeignServiceKey { &FOREIGN_RECEIVE_KEY } else { &RECEIVE_KEY }, 0);
    let handler = Answer { cancelled: case == Cancelled, calls: calls.clone() };
    let mut owner = Protected::protect(boot(), 0, 0, client, server, handler, *ID, 64, 32).unwrap();
    assert!(matches!(owner.request(REQUEST_BODY), Outcome::Applied(true)));
    let mut wire = owner.controller();
    let request = write(&mut wire, Client, true);
    assert_eq!(request, REQUEST);
    read(&mut wire, Server, &request);
    owner.serve(ReleaseMode::Record);
    let mut wire = owner.controller();
    if case == ForeignServiceKey {
        assert_eq!(calls.get(), 0);
        assert!(wire.next_write(Server).is_none());
        assert!(owner.deliver().is_none());
        return;
    }
    assert_eq!(calls.get(), 1);
    let sent = write(&mut wire, Server, true);
    let (expected, receipt) = if case == Cancelled { (CANCELLED, CANCEL_RECEIPT) } else { (COMPLETE, COMPLETE_RECEIPT) };
    assert_eq!(sent, expected);
    let received = if case == AuthenticatedOtherId { OTHER_ID } else { &sent };
    read(&mut wire, Client, received);
    wire.finish();
    if matches!(case, WrongClientCounter | AuthenticatedOtherId) {
        assert_eq!(wire.status(Client), Position::Application(Stage::Closed));
        assert!(wire.next_write(Client).is_none());
        assert!(owner.deliver().is_none());
        return;
    }
    let digest_frame = write(&mut wire, Client, case != FailedReceiptFlush);
    assert_eq!(digest_frame, receipt);
    let mut delivered_receipt = digest_frame;
    if case == ShortReceipt {
        delivered_receipt[..4].copy_from_slice(&31u32.to_be_bytes());
        delivered_receipt.truncate(4 + 31);
    } else if case == MismatchedReceipt {
        *delivered_receipt.last_mut().unwrap() ^= 1;
    }
    read(&mut wire, Server, &delivered_receipt);
    HASH_INPUTS.with(|inputs| inputs.borrow_mut().clear());
    let mut work = None;
    assert!(matches!(wire.observed_wire(Server, Event::Dispatch, &mut work), Outcome::Applied(true)));
    let work = work.unwrap();
    assert_eq!(work.hashed_bytes, sent.len() - 4);
    assert_eq!(work.compared, case != ShortReceipt);
    HASH_INPUTS.with(|inputs| assert_eq!(inputs.take(), vec![sent[4..].to_vec()]));
    let expected = if matches!(case, ShortReceipt | MismatchedReceipt) { Stage::Closed } else { Stage::Done };
    assert_eq!(wire.status(Server), Position::Application(expected));
    if case == FailedReceiptFlush {
        assert_eq!(wire.status(Client), Position::Application(Stage::Closed));
        assert!(owner.deliver().is_none());
        return;
    }
    let private = owner.deliver().unwrap();
    let (status, body) = if case == Cancelled { (2, &[][..]) } else { (0, &ANSWER[..]) };
    assert_eq!(private.status, status);
    assert_eq!(private.record, [&[2u8][..], ID, &[status], body].concat());
}

fn main() {
    use Case::*;
    for c in [Complete, Cancelled, ForeignServiceKey, WrongClientCounter, AuthenticatedOtherId, FailedReceiptFlush, ShortReceipt, MismatchedReceipt] {
        exercise(c);
        println!("{c:?}");
    }
}
