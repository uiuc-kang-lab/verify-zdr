//! Ordinary Rust execution of the verified router with the repository's Snow backend.
use curve25519_dalek::montgomery::MontgomeryPoint;
use flight_history::{FirstFlight, HandshakeOracle, FirstResult, FlightHistory, Key, PublicProjection};
use flight_history::query_driver::{Action, Call, Command, Feedback, Input};
use snow::Builder;
use std::io::{self, BufRead};

struct Cofactor;
impl PublicProjection for Cofactor {
    fn project(key: Key) -> Key {
        MontgomeryPoint(key).mul_bits_be([true, false, false, false].into_iter()).to_bytes()
    }
}

const SEED: Key = [0x37; 32];
const SUITE: &str = "Noise_NK_25519_ChaChaPoly_SHA256";

struct SnowFirst { silent: Option<usize> }

fn initiator(context: usize) -> snow::HandshakeState {
    let public = MontgomeryPoint::mul_base_clamped([0x52; 32]).to_bytes();
    Builder::new(SUITE.parse().unwrap()).remote_public_key(&public).unwrap()
        .prologue(&u64::try_from(context).unwrap().to_be_bytes()).unwrap()
        .fixed_ephemeral_key_for_testing_only(&SEED).build_initiator().unwrap()
}

fn first_packet(client: &mut snow::HandshakeState) -> FirstFlight {
    let mut bytes = [0; 48];
    assert_eq!(client.write_message(&[], &mut bytes).unwrap(), bytes.len());
    FirstFlight { key: bytes[..32].try_into().unwrap(), tag: bytes[32..].try_into().unwrap() }
}

impl HandshakeOracle for SnowFirst {
    type Reply = [u8; 48];

    fn first(&mut self, call: Call) -> Option<FirstFlight> {
        assert_eq!(call.channel, Input::InitiatorFirst);
        if Some(call.session) == self.silent { return None; }
        Some(first_packet(&mut initiator(call.context)))
    }

    fn respond(&mut self, call: Call, peer: FirstFlight) -> Option<Self::Reply> {
        assert_eq!(call.channel, Input::ResponderFlight);
        let mut responder = Builder::new(SUITE.parse().unwrap())
            .local_private_key(&[0x52; 32]).unwrap()
            .prologue(&u64::try_from(call.context).unwrap().to_be_bytes()).unwrap()
            .build_responder().unwrap();
        let mut packet = [0; 48];
        packet[..32].copy_from_slice(&peer.key);
        packet[32..].copy_from_slice(&peer.tag);
        assert_eq!(responder.read_message(&packet, &mut []).ok()?, 0);
        let mut second = [0; 48];
        assert_eq!(responder.write_message(&[], &mut second).unwrap(), second.len());
        Some(second)
    }
}

type History = FlightHistory<SnowFirst, Cofactor>;

#[derive(Default)]
struct Coverage {
    histories: usize,
    decisions: usize,
    replies: usize,
}

fn ready(counts: &mut Coverage, silent: Option<usize>) -> History {
    counts.histories += 1;
    let mut h = History::new(SnowFirst { silent }, 2, 4);
    assert!(matches!(h.first(0), FirstResult::Refused));
    assert!(h.responder(0, FirstFlight { key: [0; 32], tag: [0; 16] }).is_none());
    assert!(matches!(h.control(Command::Ask(Input::Start, 0)), Action::Forward(_)));
    assert_eq!(h.control(Command::Feedback(Input::Start, 0, Feedback::Output)), Action::Recorded);
    for context in 0..2 {
        assert_eq!(h.control(Command::Epoch), Action::Enrolled(context));
        for input in [Input::Context, Input::Prologue] {
            assert!(matches!(h.control(Command::Ask(input, context)), Action::Forward(_)));
            assert_eq!(h.control(Command::Feedback(input, context, Feedback::Output)), Action::Recorded);
        }
    }
    h
}

fn enroll(h: &mut History, attempt: usize, context: usize) {
    assert_eq!(h.control(Command::Attempt(context)), Action::Enrolled(attempt));
}

fn publish(h: &mut History, attempt: usize, context: usize) -> FirstFlight {
    assert_eq!(h.control(Command::Ask(Input::InitiatorFirst, attempt)), Action::Refused);
    let FirstResult::Published(call, flight) = h.first(attempt) else { panic!("expected an initiator output") };
    assert_eq!((call.context, call.session), (context, attempt));
    assert!(matches!(h.first(attempt), FirstResult::Refused));
    flight
}

fn check(counts: &mut Coverage, h: &mut History, context: usize, peer: FirstFlight, expected: bool, authenticated: bool) {
    assert_eq!(h.control(Command::Ask(Input::ResponderFlight, context)), Action::Refused);
    let routed = h.responder(context, peer).unwrap();
    assert_eq!(routed.call, Call { channel: Input::ResponderFlight, context, session: 0 });
    assert_eq!(routed.matched, expected);
    assert_eq!(routed.reply.is_some(), authenticated);
    counts.decisions += 1;
    if let Some(second) = routed.reply {
        let mut client = initiator(context);
        let first = first_packet(&mut client);
        assert_eq!(first.key, peer.key);
        assert_eq!(first.tag, peer.tag);
        assert_eq!(client.read_message(&second, &mut []).unwrap(), 0);
        counts.replies += 1;
    }
    assert!(h.responder(context, peer).is_none());
}

fn parse_key(s: &str) -> Key {
    assert_eq!(s.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&s[2*i..2*i+2], 16).unwrap())
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "project" {
        for line in io::stdin().lock().lines() {
            let value = Cofactor::project(parse_key(&line.unwrap()));
            for byte in value { print!("{byte:02x}"); }
            println!();
        }
        return;
    }
    assert_eq!(args[1], "histories");
    let honest = MontgomeryPoint::mul_base_clamped(SEED).to_bytes();
    let mut top_alias = honest;
    top_alias[31] ^= 0x80;
    let translated = parse_key(&args[2]);
    let twist = parse_key(&args[3]);
    assert_ne!(translated, honest);
    assert_ne!(translated, top_alias);
    let unrelated = MontgomeryPoint::mul_base_clamped([0x81; 32]).to_bytes();
    let mut counts = Coverage::default();
    for (peer, expected) in [(honest, true), (top_alias, true), (translated, true),
                             (unrelated, false), ([0; 32], false), (twist, false)] {
        let mut h = ready(&mut counts, None);
        enroll(&mut h, 0, 1);
        let first = publish(&mut h, 0, 1);
        assert_eq!(first.key, honest);
        // Nothing has delivered this flight. Abandonment cannot undo its public output.
        assert_eq!(h.control(Command::Feedback(Input::InitiatorFirst, 0, Feedback::Abandon)), Action::Recorded);
        let packet = FirstFlight { key: peer, tag: first.tag };
        check(&mut counts, &mut h, 0, packet, false, false);
        check(&mut counts, &mut h, 1, packet, expected, peer == honest);
    }

    let mut h = ready(&mut counts, None);
    enroll(&mut h, 0, 1);
    check(&mut counts, &mut h, 1, first_packet(&mut initiator(1)), false, true);
    publish(&mut h, 0, 1);
    assert!(h.responder(1, first_packet(&mut initiator(1))).is_none());

    let mut h = ready(&mut counts, Some(0));
    enroll(&mut h, 0, 1);
    assert!(matches!(h.first(0), FirstResult::Silent(Call { context: 1, session: 0, .. })));
    assert_eq!(h.control(Command::Feedback(Input::InitiatorFirst, 0, Feedback::Output)), Action::Recorded);
    check(&mut counts, &mut h, 1, first_packet(&mut initiator(1)), false, true);

    let mut h = ready(&mut counts, None);
    for (attempt, context) in [(0, 1), (1, 1), (2, 0)] {
        enroll(&mut h, attempt, context);
        assert_eq!(publish(&mut h, attempt, context).key, honest);
    }
    let mut modified = first_packet(&mut initiator(0));
    modified.tag[0] ^= 1;
    check(&mut counts, &mut h, 0, modified, true, false);
    check(&mut counts, &mut h, 1, first_packet(&mut initiator(1)), true, true);
    println!("{} histories, {} responder decisions, {} authenticated replies", counts.histories, counts.decisions, counts.replies);
}
