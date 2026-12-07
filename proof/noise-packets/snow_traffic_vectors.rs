use application_scheduler::flight_sessions as ports;
mod snow_traffic;

use confined_boundary::records::{inference_tokens, validate_request, validate_response};
use length_dummy::{from_length, Role};
use ports::{In, Out, Publication, SendResult, Sessions};
use ports::first_read_pool::flight_stream::Transfer;
use ports::first_read_pool::flight_stream::flight_history::FirstFlight;
use ports::first_read_pool::flight_stream::flight_history::query_driver::{Action, Call, Command, Feedback, Input};
use snow_traffic::{digest, packet, Cofactor, Observations, SnowGame};
use std::fmt::Write;

type Machine = Sessions<SnowGame, Cofactor>;

fn hex(bytes: &[u8]) -> String {
    let mut s = String::new();
    for byte in bytes { write!(s, "{byte:02x}").unwrap(); }
    s
}

// The attempted order is deliberately different from the context order.
const CONTEXT: [usize; 3] = [1, 0, 1];
const ID: [[u8; 8]; 2] = [*b"client-A", *b"client-B"];

fn request(i: usize) -> Vec<u8> {
    [b"\x01", ID[i].as_slice(), b"ZNR1\0\0\0\x02", b"question", &[b'0' + i as u8]].concat()
}
fn response(i: usize) -> Vec<u8> {
    [b"\x02", ID[i].as_slice(), b"\0answer", &[b'0' + i as u8]].concat()
}

fn feedback(s: &mut Machine, input: Input, id: usize, result: Feedback) {
    assert_eq!(s.control(Command::Feedback(input, id, result)), Action::Recorded);
}

fn setup(real: bool) -> (Machine, Observations) {
    let (g, observed) = SnowGame::new(real);
    let mut s = Machine::new(g, 2, 3);
    let boot = Command::Ask(Input::Start, 0);
    assert!(matches!(s.control(boot), Action::Forward(_)));
    feedback(&mut s, Input::Start, 0, Feedback::Output);
    for i in 0..2 {
        assert_eq!(s.control(Command::Epoch), Action::Enrolled(i));
        for ch in [Input::Context, Input::Prologue] {
            assert!(matches!(s.control(Command::Ask(ch, i)), Action::Forward(_)));
            feedback(&mut s, ch, i, Feedback::Output);
        }
        assert!(s.open(i));
    }
    for (i, owner) in CONTEXT.iter().enumerate() {
        assert_eq!(s.control(Command::Attempt(*owner)), Action::Enrolled(i));
    }
    (s, observed)
}

fn first_wire(s: &mut Machine, i: usize) -> Vec<u8> {
    let Publication::Started(call, row) = s.publish(i) else { panic!("missing first flight") };
    assert_eq!((call.context, call.session), (CONTEXT[i], i));
    feedback(s, Input::InitiatorFirst, i, Feedback::Output);
    let mut wire = Vec::new();
    while let Some(room) = s.remaining_write(row) {
        let n = room.min(5);
        let SendResult::Bytes(fragment) = s.send(row, Transfer::Progress(n)) else { panic!() };
        wire.extend(fragment);
    }
    assert_eq!(&wire[..4], &48u32.to_be_bytes());
    assert_eq!(wire.len(), 52);
    wire
}

fn respond(s: &mut Machine, context: usize, first: &[u8]) -> Option<FirstFlight> {
    assert!(s.receive(context, Transfer::Progress(&first[..4])));
    for chunk in first[4..].chunks(7) {
        assert!(s.receive(context, Transfer::Progress(chunk)));
    }
    let result = s.dispatch(context).unwrap();
    let flag = match (result.matched, result.reply.is_some()) {
        (_, false) => Feedback::Abandon,
        (true, true) => Feedback::Output,
        (false, true) => Feedback::Leaked,
    };
    feedback(s, Input::ResponderFlight, context, flag);
    result.reply
}

fn connected(s: &mut Machine) -> [(Vec<u8>, FirstFlight); 2] {
    let a = first_wire(s, 0);
    let b = first_wire(s, 1);
    let second_b = respond(s, CONTEXT[1], &b).unwrap();
    let second_a = respond(s, CONTEXT[0], &a).unwrap();
    for (i, reply) in [(0, second_a), (1, second_b)] {
        let r = s.application(i, In::Finish(reply)).unwrap();
        assert_eq!((r.call.session, r.call.context), (i, CONTEXT[i]));
        assert!(matches!(r.output, Out::FinishOk));
    }
    [(a, second_a), (b, second_b)]
}

fn cipher(out: Out) -> Vec<u8> {
    let Out::Ciphertext(bytes) = out else { panic!("missing transport output") };
    bytes
}

fn conversations(real: bool, req_original: bool, resp_original: bool) {
    let (mut s, obs) = setup(real);
    let handshake = connected(&mut s);
    let mut reqs = [Vec::new(), Vec::new()];
    let mut replies = [Vec::new(), Vec::new()];
    for i in [1, 0] {
        reqs[i] = cipher(s.application(i, In::Request(request(i), req_original)).unwrap().output);
        assert!(s.application(i, In::Request(request(i), req_original)).is_none());
    }
    for i in [0, 1] {
        let r = s.application(CONTEXT[i], In::ReceiveRequest(reqs[i].clone())).unwrap();
        assert!(matches!(r.output, Out::Silent));
        assert_eq!(r.call, Call { channel: Input::ResponderReceive, session: 0, context: CONTEXT[i] });
        let received = obs.last(r.call).unwrap();
        let want = if real || req_original { request(i) } else { from_length(Role::Request, request(i).len()) };
        assert_eq!(received, want);
        assert!(validate_request(&received, 16_392));
        assert_eq!(inference_tokens(&received[9..], 16_384, 256), Some(if real || req_original { 2 } else { 1 }));
        replies[i] = cipher(s.application(CONTEXT[i], In::Response(response(i), resp_original)).unwrap().output);
    }
    for i in [1, 0] {
        let r = s.application(i, In::ReceiveResponse(replies[i].clone())).unwrap();
        let Out::Receipt(hash) = r.output else { panic!("missing authenticated receipt release") };
        assert_eq!(hash, digest(&replies[i]));
        let received = obs.last(r.call).unwrap();
        let original = real || resp_original;
        let expected = if original { response(i) } else { from_length(Role::Response, response(i).len()) };
        assert_eq!(received, expected);
        assert_eq!(validate_response(&received, &ID[i], 61_440), original.then_some(0));
        assert_eq!(validate_response(&received, &[0;8], 61_440), (!original).then_some(0));
        assert!(s.application(i, In::ReceiveResponse(replies[i].clone())).is_none());
        println!("wire {} {} {} {} {} {} {} {} {}", u8::from(real), u8::from(req_original),
                 u8::from(resp_original), i, hex(&handshake[i].0[4..]), hex(&packet(handshake[i].1)),
                 hex(&reqs[i]), hex(&replies[i]), hex(&hash));
    }
}

fn controls() {
    let (mut s, _) = setup(true);
    let mut wire = first_wire(&mut s, 0);
    wire[51] ^= 1;
    assert!(respond(&mut s, CONTEXT[0], &wire).is_none());
    assert!(s.application(CONTEXT[0], In::ReceiveRequest(Vec::new())).is_none());

    for bad_tag in [false, true] {
        let (mut s, _) = setup(true);
        let a = first_wire(&mut s, 0);
        // A different attempt in the very same responder context.
        first_wire(&mut s, 2);
        let mut second = respond(&mut s, CONTEXT[0], &a).unwrap();
        let target = if bad_tag { second.tag[15] ^= 1; 0 } else { 2 };
        assert!(matches!(s.application(target, In::Finish(second)).unwrap().output, Out::Silent));
        assert!(s.application(target, In::Request(request(0), true)).is_none());
    }

    for cross in [false, true] {
        let (mut s, obs) = setup(true);
        connected(&mut s);
        let qa = cipher(s.application(0, In::Request(request(0), true)).unwrap().output);
        let mut qb = cipher(s.application(1, In::Request(request(1), true)).unwrap().output);
        if cross { qb = qa; } else { *qb.last_mut().unwrap() ^= 1; }
        let r = s.application(CONTEXT[1], In::ReceiveRequest(qb)).unwrap();
        assert!(matches!(r.output, Out::Silent) && obs.last(r.call).is_none());
        assert!(s.application(CONTEXT[1], In::ReceiveRequest(Vec::new())).is_none());

        let (mut s, obs) = setup(true);
        connected(&mut s);
        let mut replies = Vec::new();
        for i in 0..2 {
            let q = cipher(s.application(i, In::Request(request(i), true)).unwrap().output);
            let r = s.application(CONTEXT[i], In::ReceiveRequest(q)).unwrap();
            assert_eq!(obs.last(r.call).unwrap(), request(i));
            replies.push(cipher(s.application(CONTEXT[i], In::Response(response(i), true)).unwrap().output));
        }
        let mut chosen = replies[usize::from(cross)].clone();
        if !cross { *chosen.last_mut().unwrap() ^= 1; }
        let r = s.application(0, In::ReceiveResponse(chosen)).unwrap();
        assert!(matches!(r.output, Out::Silent) && obs.last(r.call).is_none());
        assert!(s.application(0, In::ReceiveResponse(replies[0].clone())).is_none());
    }

    // Game receipt eligibility is AEAD authentication. Application delivery also
    // checks ID, role, status and capacity before the receipt is written.
    let (mut s, obs) = setup(true);
    connected(&mut s);
    let q = cipher(s.application(0, In::Request(request(0), true)).unwrap().output);
    let r = s.application(CONTEXT[0], In::ReceiveRequest(q)).unwrap();
    assert_eq!(obs.last(r.call).unwrap(), request(0));
    let invalid = response(1);
    let p = cipher(s.application(CONTEXT[0], In::Response(invalid, true)).unwrap().output);
    let r = s.application(0, In::ReceiveResponse(p.clone())).unwrap();
    assert!(matches!(r.output, Out::Receipt(h) if h == digest(&p)));
    assert_eq!(validate_response(&obs.last(r.call).unwrap(), &ID[0], 61_440), None);
    println!("controls first-tag second-tag same-context-attempt request-tag request-context response-tag response-context authenticated-wrong-id");
}

fn main() {
    for real in [false, true] {
        for q in [false, true] {
            for r in [false, true] {
                conversations(real, q, r);
            }
        }
    }
    controls();
}
