//! Exercise the erased stream adapter with an inspectable, deterministic oracle.
use flight_stream::{FirstRead, FirstWrite, ReadCut, StartWrite, Transfer};
use flight_stream::flight_history::{FirstFlight, FlightHistory, HandshakeOracle, Key, PublicProjection};
use flight_stream::flight_history::query_driver::{Action, Call, Command, Feedback, Input};

fn packet() -> FirstFlight {
    FirstFlight {
        key: std::array::from_fn(|i| 17 + 3 * i as u8),
        tag: std::array::from_fn(|i| 251 - 5 * i as u8),
    }
}

fn frame() -> Vec<u8> {
    let f = packet();
    [48u32.to_be_bytes().as_slice(), &f.key, &f.tag].concat()
}

struct Projection;
impl PublicProjection for Projection {
    fn project(key: Key) -> Key { key }
}
struct Oracle { silent: bool }
impl HandshakeOracle for Oracle {
    type Reply = [u8; 16];

    fn first(&mut self, call: Call) -> Option<FirstFlight> {
        assert_eq!(call.channel, Input::InitiatorFirst);
        (!self.silent).then(packet)
    }

    fn respond(&mut self, call: Call, peer: FirstFlight) -> Option<Self::Reply> {
        assert_eq!(call.channel, Input::ResponderFlight);
        (peer.key == packet().key).then_some(peer.tag)
    }
}
type History = FlightHistory<Oracle, Projection>;

fn history(silent: bool) -> History {
    let mut h = History::new(Oracle { silent }, 2, 1);
    let setup = |h: &mut History, input, id| {
        assert!(matches!(h.control(Command::Ask(input, id)), Action::Forward(_)));
        assert_eq!(h.control(Command::Feedback(input, id, Feedback::Output)), Action::Recorded);
    };
    setup(&mut h, Input::Start, 0);
    for context in 0..2 {
        assert_eq!(h.control(Command::Epoch), Action::Enrolled(context));
        setup(&mut h, Input::Context, context);
        setup(&mut h, Input::Prologue, context);
    }
    assert_eq!(h.control(Command::Attempt(1)), Action::Enrolled(0));
    h
}

fn published(h: &mut History) -> FirstWrite {
    let StartWrite::Published(call, writer) = FirstWrite::publish(h, 0) else { panic!("expected output") };
    assert_eq!((call.context, call.session), (1, 0));
    assert!(matches!(FirstWrite::publish(h, 0), StartWrite::Refused));
    writer
}

fn feed(mut s: FirstRead, mut data: &[u8], max: usize) -> FirstRead {
    while !data.is_empty() {
        let ReadCut::Need(need) = s.status() else { panic!("unexpected terminal frame") };
        let n = need.min(max).min(data.len());
        s = s.received(Transfer::Interrupted).unwrap();
        s = s.received(Transfer::Progress(&data[..n])).unwrap();
        data = &data[n..];
    }
    s
}

fn read_at(h: &mut History, context: usize, wire: &[u8], matched: bool) {
    let mut read = FirstRead::new(context);
    read = feed(read, wire, 7);
    let result = read.dispatch(h).unwrap();
    assert_eq!(result.call.context, context);
    assert_eq!(result.matched, matched);
    assert_eq!(result.reply.unwrap().as_slice(), &wire[36..]);
}

fn main() {
    let wire = frame();
    // Vary the cut through the whole wire, including after the complete frame
    // has arrived. Dispatch is where membership must observe a publication.
    for split in 0..=wire.len() {
        let mut h = history(false);
        let mut a = FirstRead::new(1);
        let mut b = FirstRead::new(0);
        a = feed(a, &wire[..split], 3);
        b = feed(b, &wire[..split], 2);
        let writer = published(&mut h);
        assert_eq!(writer.pending(), &wire[..4]);
        drop(writer);
        b = feed(b, &wire[split..], 5);
        a = feed(a, &wire[split..], 9);
        assert!(!b.dispatch(&mut h).unwrap().matched);
        let routed = a.dispatch(&mut h).unwrap();
        assert!(routed.matched);
        assert_eq!(routed.reply, Some(packet().tag));
    }

    // Any proper prefix can be dropped/terminated without consuming admission.
    // A terminal write preserves the already published entry at every wire cut.
    for split in 0..=wire.len() {
        let mut h = history(false);
        let mut tx = published(&mut h);
        let mut observed = Vec::new();
        while observed.len() < split {
            tx = tx.written(Transfer::Interrupted).unwrap();
            let offered = tx.pending();
            let n = offered.len().min(split - observed.len()).min(5);
            observed.extend_from_slice(&offered[..n]);
            tx = tx.written(Transfer::Progress(n)).unwrap();
        }
        assert_eq!(observed, &wire[..split]);
        assert_eq!(tx.pending().is_empty(), split == 52);
        if split < wire.len() {
            assert!(tx.written(Transfer::Stopped).is_none());
            let mut stopped = FirstRead::new(1);
            stopped = feed(stopped, &observed, 3);
            assert!(matches!(stopped.status(), ReadCut::Need(_)));
            assert!(stopped.received(Transfer::Stopped).is_none());
            let withheld = feed(FirstRead::new(1), &observed, 4);
            assert!(withheld.dispatch(&mut h).is_none());
        }
        read_at(&mut h, 1, &wire, true);
    }

    // All admissible short body sizes complete the native frame; no game call
    // follows. Invalid big-endian headers never open a body read.
    for size in 1..48u32 {
        let mut h = history(false);
        let mut r = FirstRead::new(1);
        r = feed(r, &size.to_be_bytes(), 1);
        assert_eq!(r.status(), ReadCut::Need(size as usize));
        r = feed(r, &wire[4..4 + size as usize], 1);
        assert_eq!(r.status(), ReadCut::Complete);
        assert!(r.dispatch(&mut h).is_none());
        read_at(&mut h, 1, &wire, false);
    }
    for size in [0, 49, 255, 256, 0x10000, 0x1000000, u32::MAX] {
        let mut h = history(false);
        let mut r = FirstRead::new(1);
        r = feed(r, &u32::to_be_bytes(size), 3);
        assert_eq!(r.status(), ReadCut::InvalidHeader);
        assert!(r.dispatch(&mut h).is_none());
        read_at(&mut h, 1, &wire, false);
    }

    let mut h = history(true);
    assert!(matches!(FirstWrite::publish(&mut h, 0), StartWrite::Silent(_)));
    read_at(&mut h, 1, &wire, false);
    let mut h = history(false);
    read_at(&mut h, 1, &wire, false);
    drop(published(&mut h));
    let mut spent = FirstRead::new(1);
    spent = feed(spent, &wire, 48);
    assert!(spent.dispatch(&mut h).is_none());

    let mut altered = wire.clone();
    altered[51] ^= 0xff;
    let mut h = history(false);
    drop(published(&mut h));
    read_at(&mut h, 1, &altered, true);
    altered[4] ^= 0xff;
    let mut h = history(false);
    drop(published(&mut h));
    let mut r = FirstRead::new(1);
    r = feed(r, &altered, 48);
    let routed = r.dispatch(&mut h).unwrap();
    assert!(!routed.matched);
    assert_eq!(routed.reply, None);
    println!("53 interleavings, 53 write prefixes, 52 incomplete reads, 47 short bodies, 7 invalid headers");
}
