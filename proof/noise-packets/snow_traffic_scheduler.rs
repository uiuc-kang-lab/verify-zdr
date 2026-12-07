use application_scheduler::{application_frame::Transfer, application_lane::{Digest, Side, Stage},
    flight_sessions as ports, Event, Outcome, Position, Scheduler};
use confined_boundary::records::{inference_tokens, validate_request, validate_response};
use ports::first_read_pool::flight_stream::{flight_history::query_driver::{Action, Call, Command, Feedback, Input},
    Transfer as FirstTransfer};
use ports::{Publication, SendResult};
use length_dummy::{from_length, Role};
use snow_traffic::{digest, Cofactor, SnowGame};
use std::fmt::Write;

mod snow_traffic;

struct Sha;
impl Digest for Sha {
    fn digest(bytes: &[u8]) -> [u8; 32] { digest(bytes) }
}

type Machine = Scheduler<SnowGame, Cofactor, Sha>;

fn applied(s: &mut Machine, side: Side, event: Event) {
    assert!(matches!(s.step(side, 0, event), Outcome::Applied(true)));
}

fn write(s: &mut Machine, side: Side) -> Vec<u8> {
    let mut wire = Vec::new();
    assert!(matches!(s.step(side, 0, Event::Write(Transfer::Interrupted)), Outcome::Bytes(b) if b.is_empty()));
    while let Some(need) = s.next_write(side, 0) {
        let n = need.min(3);
        let Outcome::Bytes(fragment) = s.step(side, 0, Event::Write(Transfer::Progress(n))) else { panic!() };
        assert_eq!(n, fragment.len());
        wire.extend(fragment);
    }
    applied(s, side, Event::Flush(true));
    assert_eq!(wire[..4], u32::try_from(wire.len()-4).unwrap().to_be_bytes());
    wire
}

fn read(s: &mut Machine, side: Side, wire: &[u8]) {
    let mut offset = 0;
    applied(s, side, Event::Read(Transfer::Interrupted));
    while let Some(need) = s.next_read(side, 0) {
        let end = offset + need.min(5);
        applied(s, side, Event::Read(Transfer::Progress(&wire[offset..end])));
        offset = end;
    }
    assert_eq!(offset, wire.len());
    applied(s, side, Event::Dispatch);
}

fn hex(bytes: &[u8]) -> String {
    let mut s = String::new();
    for b in bytes { write!(s, "{b:02x}").unwrap(); }
    s
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum Case { Honest, LengthReal, LengthIdeal, AlterResponse, WrongId, AlterReceipt }

fn exercise(case: Case) {
    use Side::{Client, Server};
    let (game, observed) = SnowGame::new(case != Case::LengthIdeal);
    let lengths = matches!(case, Case::LengthReal | Case::LengthIdeal);
    let mut s = Machine::new(game, 1, 1);
    assert!(matches!(s.setup(Command::Ask(Input::Start, 0)), Action::Forward(_)));
    assert_eq!(s.setup(Command::Feedback(Input::Start, 0, Feedback::Output)), Action::Recorded);
    assert_eq!(s.setup(Command::Epoch), Action::Enrolled(0));
    for bootstrap in [Input::Context, Input::Prologue] {
        assert!(matches!(s.setup(Command::Ask(bootstrap, 0)), Action::Forward(_)));
        assert_eq!(s.setup(Command::Feedback(bootstrap, 0, Feedback::Output)), Action::Recorded);
    }
    assert!(s.open_responder(0));
    assert_eq!(s.setup(Command::Attempt(0)), Action::Enrolled(0));
    assert!(matches!(s.initiate(0), Publication::Started(_, _)));
    let mut first = Vec::new();
    while let Some(need) = s.next_write(Client, 0) {
        let n = need.min(3);
        let SendResult::Bytes(fragment) = s.write_first(0, FirstTransfer::Progress(n)) else { panic!() };
        assert_eq!(fragment.len(), n);
        first.extend(fragment);
    }
    assert_eq!(first[..4], 48u32.to_be_bytes());
    assert!(s.first_flush(0, true));
    let mut offset = 0;
    while let Some(need) = s.next_read(Server, 0) {
        let end = offset + need.min(5);
        assert!(s.read_first(0, FirstTransfer::Progress(&first[offset..end])));
        offset = end;
    }
    assert_eq!(offset, first.len());
    let routed = s.respond(0).unwrap();
    assert!(routed.matched && routed.reply.is_some());
    let second = write(&mut s, Server);
    read(&mut s, Client, &second);
    assert_eq!(s.status(Client, 0), Position::Application(Stage::RequestInput));

    let id = if lengths { [0u8; 8] } else { *b"client-A" };
    let request = [b"\x01", id.as_slice(), b"ZNR1\0\0\0\x02question0"].concat();
    let q = if lengths { Event::SendLength(request.len()) } else { Event::SendRecord(request.clone(), false) };
    applied(&mut s, Client, q);
    let request_wire = write(&mut s, Client);
    read(&mut s, Server, &request_wire);
    let opened = observed.last(Call { channel: Input::ResponderReceive, session: 0, context: 0 }).unwrap();
    assert_eq!(opened, if lengths { from_length(Role::Request, request.len()) } else { request });
    assert!(validate_request(&opened, 16_392));
    assert_eq!(inference_tokens(&opened[9..], 16_384, 256), Some(if lengths { 1 } else { 2 }));
    // Model the service's private completion using the ID of the opened request.
    let response_id = if case == Case::WrongId { b"client-B" } else { &opened[1..9] };
    let response = [b"\x02", response_id, b"\0answer0"].concat();
    let reply = if lengths { Event::SendLength(response.len()) } else { Event::SendRecord(response, false) };
    applied(&mut s, Server, reply);
    let mut response_wire = write(&mut s, Server);
    if case == Case::AlterResponse { *response_wire.last_mut().unwrap() ^= 1; }
    read(&mut s, Client, &response_wire);
    let received = observed.last(Call { channel: Input::InitiatorReceive, session: 0, context: 0 });
    if case == Case::AlterResponse {
        assert!(received.is_none());
        assert_eq!(s.status(Client, 0), Position::Application(Stage::Closed));
        assert!(s.next_write(Client, 0).is_none());
        return;
    }
    assert_eq!(s.status(Client, 0), Position::Application(Stage::ReceiptDecision));
    let allowed = validate_response(&received.unwrap(), &id, 61_440).is_some();
    applied(&mut s, Client, Event::ReceiptDecision(allowed));
    if case == Case::WrongId {
        assert!(!allowed && s.next_write(Client, 0).is_none());
        assert_eq!(s.status(Client, 0), Position::Application(Stage::Closed));
        return;
    }
    assert!(allowed);
    let mut receipt = write(&mut s, Client);
    assert_eq!(receipt[4..], digest(&response_wire[4..]));
    if case == Case::AlterReceipt { *receipt.last_mut().unwrap() ^= 1; }
    read(&mut s, Server, &receipt);
    assert_eq!(s.status(Client, 0), Position::Application(Stage::Done));
    if case == Case::AlterReceipt {
        assert_eq!(s.status(Server, 0), Position::Application(Stage::Closed));
    } else {
        assert_eq!(s.status(Server, 0), Position::Application(Stage::Done));
        let schedule = match case { Case::Honest => "honest", Case::LengthReal => "real-length",
            Case::LengthIdeal => "ideal-length", _ => unreachable!() };
        println!("facade {} {} {} {} {} {}", schedule, hex(&first[4..]), hex(&second[4..]),
            hex(&request_wire[4..]), hex(&response_wire[4..]), hex(&receipt[4..]));
    }
}

fn main() {
    for case in [Case::Honest, Case::LengthReal, Case::LengthIdeal, Case::AlterResponse, Case::WrongId, Case::AlterReceipt] { exercise(case); }
    println!("controls altered-response authenticated-wrong-id altered-receipt");
}
