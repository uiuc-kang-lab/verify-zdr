use flight_sessions::{Publication, SendResult, Sessions};
use flight_sessions::first_read_pool::flight_stream::{ReadCut, Transfer};
use flight_sessions::first_read_pool::flight_stream::flight_history::{FirstFlight, HandshakeOracle, Key, PublicProjection};
use flight_sessions::first_read_pool::flight_stream::flight_history::query_driver::{Action, Call, Command, Feedback, Input};

struct Projection;
impl PublicProjection for Projection { fn project(key: Key) -> Key { key } }

fn payload(id: usize) -> FirstFlight {
    let seed = id as u8 + 1;
    FirstFlight {
        key: std::array::from_fn(|i| seed.wrapping_mul(23).wrapping_add(i as u8)),
        tag: std::array::from_fn(|i| seed.wrapping_mul(47).wrapping_sub(i as u8)),
    }
}

fn frame(id: usize) -> Vec<u8> {
    let p = payload(id);
    [48u32.to_be_bytes().as_slice(), &p.key, &p.tag].concat()
}

struct Backend;
impl HandshakeOracle for Backend {
    type Reply = [u8; 16];
    fn first(&mut self, call: Call) -> Option<FirstFlight> {
        assert_eq!(call.channel, Input::InitiatorFirst);
        (call.session != 3).then(|| payload(call.session))
    }
    fn respond(&mut self, call: Call, p: FirstFlight) -> Option<Self::Reply> {
        assert_eq!(call.channel, Input::ResponderFlight);
        Some(p.tag)
    }
}
type Machine = Sessions<Backend, Projection>;

fn ack(s: &mut Machine, input: Input, id: usize) {
    assert!(matches!(s.control(Command::Ask(input, id)), Action::Forward(_)));
    assert_eq!(s.control(Command::Feedback(input, id, Feedback::Output)), Action::Recorded);
}
fn machine() -> Machine {
    let mut s = Machine::new(Backend, 3, 4);
    ack(&mut s, Input::Start, 0);
    for context in 0..3 {
        assert_eq!(s.control(Command::Epoch), Action::Enrolled(context));
        ack(&mut s, Input::Context, context);
        ack(&mut s, Input::Prologue, context);
        assert!(s.open(context));
    }
    for (id, ctx) in [1, 1, 2, 0].into_iter().enumerate() {
        assert_eq!(s.control(Command::Attempt(ctx)), Action::Enrolled(id));
    }
    s
}
fn publish(s: &mut Machine, id: usize) -> usize {
    let Publication::Started(call, row) = s.publish(id) else { panic!("expected writer") };
    assert_eq!(call.session, id);
    assert_eq!(s.remaining_write(row), Some(4));
    assert!(matches!(s.publish(id), Publication::Refused));
    row
}
fn write(s: &mut Machine, row: usize, n: usize) -> Vec<u8> {
    let SendResult::Bytes(b) = s.send(row, Transfer::Progress(n)) else { panic!("expected bytes") };
    assert_eq!(b.len(), n);
    b
}
fn feed(s: &mut Machine, ctx: usize, bytes: &[u8]) {
    let mut offset = 0;
    while offset < bytes.len() {
        let Some(ReadCut::Need(n)) = s.read_status(ctx) else { panic!("expected live reader") };
        let k = (bytes.len() - offset).min(n).min(7);
        assert!(s.receive(ctx, Transfer::Progress(&bytes[offset..offset + k])));
        offset += k;
    }
}

fn main() {
    for boundary in 0..=52 {
        let mut s = machine();
        assert!(matches!(s.publish(3), Publication::Silent(_)));
        // Publication order differs from attempt order.
        let other = publish(&mut s, 2);
        let source = publish(&mut s, 0);
        assert_eq!((other, source), (0, 1));
        assert_eq!(s.send(9, Transfer::Progress(1)), SendResult::Refused);
        let mut forwarded = Vec::new();
        while forwarded.len() < boundary {
            let room = s.remaining_write(source).unwrap();
            assert_eq!(s.send(source, Transfer::Progress(0)), SendResult::Refused);
            assert_eq!(s.send(source, Transfer::Progress(room + 1)), SendResult::Refused);
            assert_eq!(s.send(source, Transfer::Interrupted), SendResult::Interrupted);
            let n = room.min(3).min(boundary - forwarded.len());
            let part = write(&mut s, source, n);
            feed(&mut s, 1, &part);
            forwarded.extend(part);
        }
        assert_eq!(forwarded, frame(0)[..boundary]);
        assert_eq!(s.remaining_write(other), Some(4));
        if boundary < 52 {
            assert_eq!(s.send(source, Transfer::Stopped), SendResult::Stopped);
            assert_eq!(s.remaining_write(source), None);
            assert!(s.dispatch(1).is_none());
            // The network may deliver bytes of its own choice after a stopped writer.
            feed(&mut s, 1, &frame(0)[boundary..]);
        }
        assert_eq!(s.send(source, Transfer::Progress(1)), SendResult::Refused);
        let later = publish(&mut s, 1);
        assert_eq!(later, 2);
        let r = s.dispatch(1).unwrap();
        assert!(r.matched);
        assert_eq!(r.reply, Some(payload(0).tag));
        assert!(s.dispatch(1).is_none() && !s.open(1));
        // A complete independently generated packet from another context still routes
        // its original bytes; only the addressed context participates in the class lookup.
        feed(&mut s, 0, &frame(0));
        let r = s.dispatch(0).unwrap();
        assert!(!r.matched);
        assert_eq!(r.reply, Some(payload(0).tag));
        assert!(s.receive(2, Transfer::Stopped));
        assert!(!s.open(2) && !s.receive(2, Transfer::Interrupted));
    }

    // All 2-way choices of initial unsplit-header progress and first body progress.
    for header in 1..=4 {
        for body in 1..=48 {
            let mut s = machine();
            let a = publish(&mut s, 0);
            let b = publish(&mut s, 1);
            let mut first = write(&mut s, a, header);
            let mut second = write(&mut s, b, 4);
            if header != 4 { first.extend(write(&mut s, a, 4 - header)); }
            first.extend(write(&mut s, a, body));
            second.extend(write(&mut s, b, 48));
            if body != 48 { first.extend(write(&mut s, a, 48 - body)); }
            assert_eq!((first, second), (frame(0), frame(1)));
            assert_eq!((s.remaining_write(a), s.remaining_write(b)), (None, None));
        }
    }
    println!("53 transfer boundaries, 192 two-writer schedules");
}
