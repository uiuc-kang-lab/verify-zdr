use owned_application::{application_read::Phase as ReadPhase, InputStep, Place, ReadEnd};

trait ReadPackets {
    fn framed(&mut self, where_: Place, bytes: Vec<u8>) -> ReadEnd;
    fn server_receive(&mut self, ctx: usize, b: Vec<u8>) -> Outcome {
        match self.framed(Place::Server(ctx), b) {
            ReadEnd::Packet(o) => o,
            ReadEnd::Pending => Outcome::Waiting,
            _ => Outcome::Refused,
        }
    }
    fn client_receive(&mut self, socket: usize, b: Vec<u8>) -> Outcome {
        match self.framed(Place::Client(socket), b) {
            ReadEnd::Packet(o) => o,
            ReadEnd::Pending => Outcome::Waiting,
            _ => Outcome::Refused,
        }
    }
}
impl<H: owned_application::Checkpoint> ReadPackets for App<'_, '_, '_, H> {
    fn framed(&mut self, at: Place, bytes: Vec<u8>) -> ReadEnd {
        let Some(first) = self.read_status(at) else {
            return ReadEnd::Pending;
        };
        if first.phase != ReadPhase::Header || first.active {
            return ReadEnd::Pending;
        }
        let header = (bytes.len() as u32).to_be_bytes();
        for part in [header.as_slice(), bytes.as_slice()] {
            if matches!(self.read_status(at).unwrap().phase, ReadPhase::LengthError) {
                break;
            }
            assert!(self.input(at, InputStep::Enter));
            assert!(!self.input(at, InputStep::Enter));
            assert!(!self.input(at, InputStep::Return(true)));
            for b in part.chunks(3) {
                assert!(self.input(at, InputStep::Bytes(b.to_vec())));
                assert!(matches!(self.dispatch_read(at), ReadEnd::Pending));
            }
            assert!(!self.input(at, InputStep::Return(false)));
            assert!(self.input(at, InputStep::Return(true)));
        }
        self.dispatch_read(at)
    }
}
fn received_receipts(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    for case in 0..5 {
        let calls = Rc::default();
        let sink = Rc::default();
        let mut app = App::new(
            Game {
                epochs: vec![make_epoch(23, 42, d)],
                audit: Default::default(),
                silent: false,
                fault: false,
            },
            Selected::new(*d, model),
            Echo {
                calls,
                synthetic: None,
            },
            1,
            1,
        );
        let offer = issue(&mut app, 23);
        let s = connect(
            &mut app,
            d,
            0,
            0,
            23,
            port(*b"owner-id", b"abc", &sink),
            &offer,
        );
        assert_eq!(app.submit(s), Outcome::Published);
        let req = wire(&mut app, s, Output::Request, Some(true));
        assert_eq!(app.server_receive(0, req[4..].to_vec()), Outcome::Granted);
        assert_eq!(app.respond(s), Outcome::Published);
        let response = wire(&mut app, s, Output::Response, None);
        assert!(app.read_status(Place::Receipt(0)).is_none());
        assert_eq!(
            app.client_receive(s, response[4..].to_vec()),
            Outcome::Published
        );
        let ack = wire(&mut app, s, Output::Receipt, Some(true));
        assert!(app.complete(s).0);
        assert_eq!(sink.borrow().len(), 1);
        assert!(app.returned(s, Output::Response, case != 3));
        let at = Place::Receipt(0);
        match case {
            0 => assert!(matches!(
                app.framed(at, ack[4..].to_vec()),
                ReadEnd::Receipt(true)
            )),
            1 => {
                let mut bad = ack[4..].to_vec();
                bad[31] ^= 1;
                assert!(matches!(app.framed(at, bad), ReadEnd::Receipt(false)));
            }
            2 => assert!(matches!(app.framed(at, vec![0; 33]), ReadEnd::Malformed)),
            3 => assert!(app.read_status(at).is_none()),
            4 => {
                assert!(app.input(at, InputStep::Enter));
                assert!(app.input(at, InputStep::Bytes(vec![0, 0, 0])));
                assert!(app.input(at, InputStep::Return(false)));
                assert!(matches!(app.dispatch_read(at), ReadEnd::Io));
            }
            _ => unreachable!(),
        }
        assert!(!app.complete(s).0);
        assert_eq!(sink.borrow().len(), 1);
        if case < 2 {
            assert!(matches!(app.dispatch_read(at), ReadEnd::Pending));
        }
    }
}

fn interleaved_reads(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    let sinks = [Rc::default(), Rc::default()];
    let mut app = App::new(
        Game {
            epochs: vec![make_epoch(23, 42, d), make_epoch(24, 52, d)],
            audit: Default::default(),
            silent: false,
            fault: false,
        },
        Selected::new(*d, model),
        Echo {
            calls: Default::default(),
            synthetic: None,
        },
        2,
        2,
    );
    let mut requests = Vec::new();
    for (i, sink) in sinks.iter().enumerate() {
        let nonce = 23 + i as u8;
        let offer = issue(&mut app, nonce);
        let s = connect(
            &mut app,
            d,
            i,
            i,
            nonce,
            port([i as u8; 8], b"secret", sink),
            &offer,
        );
        assert_eq!(app.submit(s), Outcome::Published);
        requests.push(wire(&mut app, s, Output::Request, Some(true)));
    }
    let a = Place::Server(0);
    assert!(app.input(a, InputStep::Enter));
    assert!(app.input(a, InputStep::Bytes(requests[0][..3].to_vec())));
    assert_eq!(app.read_status(a).unwrap().remaining, 1);
    assert_eq!(
        app.server_receive(1, requests[1][4..].to_vec()),
        Outcome::Granted
    );
    assert_eq!(app.respond(1), Outcome::Published);
    let response = wire(&mut app, 1, Output::Response, Some(true));
    let b = Place::Client(1);
    assert!(app.input(b, InputStep::Enter));
    assert!(app.input(b, InputStep::Bytes(response[..4].to_vec())));
    assert!(app.input(b, InputStep::Return(true)));
    assert!(app.input(b, InputStep::Enter));
    assert!(app.input(b, InputStep::Bytes(response[4..7].to_vec())));
    assert!(app.input(a, InputStep::Bytes(requests[0][3..4].to_vec())));
    assert!(app.input(a, InputStep::Return(true)));
    assert!(app.input(a, InputStep::Enter));
    assert!(app.input(a, InputStep::Bytes(requests[0][4..7].to_vec())));
    assert_eq!(app.respond(0), Outcome::Waiting);
    assert!(app.input(b, InputStep::Bytes(response[7..].to_vec())));
    assert!(matches!(app.dispatch_read(b), ReadEnd::Pending));
    assert!(!app.complete(1).0);
    assert!(app.input(b, InputStep::Return(true)));
    assert!(matches!(
        app.dispatch_read(b),
        ReadEnd::Packet(Outcome::Published)
    ));
    let ack = wire(&mut app, 1, Output::Receipt, Some(true));
    assert!(app.complete(1).0);
    assert!(matches!(
        app.framed(Place::Receipt(1), ack[4..].to_vec()),
        ReadEnd::Receipt(true)
    ));
    assert!(app.input(a, InputStep::Return(false)));
    assert!(matches!(app.dispatch_read(a), ReadEnd::Io));
    assert!(matches!(app.dispatch_read(a), ReadEnd::Io));
    assert_eq!(app.respond(0), Outcome::Waiting);
    assert!(!app.complete(0).0);
    assert!(sinks[0].borrow().is_empty());
    assert_eq!(sinks[1].borrow().len(), 1);
    println!("fragmented request, response and receipt reads, five receipt schedules and an overlapping stopped server read");
}

fn crossed_receipts(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    let sinks = [Rc::default(), Rc::default()];
    let mut app = App::new(
        Game {
            epochs: vec![make_epoch(23, 42, d), make_epoch(24, 52, d)],
            audit: Default::default(),
            silent: false,
            fault: false,
        },
        Selected::new(*d, model),
        Echo {
            calls: Default::default(),
            synthetic: None,
        },
        2,
        2,
    );
    let mut receipts = Vec::new();
    for (i, sink) in sinks.iter().enumerate() {
        let nonce = 23 + i as u8;
        let offer = issue(&mut app, nonce);
        let s = connect(
            &mut app,
            d,
            i,
            i,
            nonce,
            port([i as u8; 8], b"same input", sink),
            &offer,
        );
        assert_eq!(app.submit(s), Outcome::Published);
        let req = wire(&mut app, s, Output::Request, Some(true));
        assert_eq!(app.server_receive(i, req[4..].to_vec()), Outcome::Granted);
        assert_eq!(app.respond(s), Outcome::Published);
        let sealed = wire(&mut app, s, Output::Response, Some(true));
        assert_eq!(
            app.client_receive(s, sealed[4..].to_vec()),
            Outcome::Published
        );
        let ack = wire(&mut app, s, Output::Receipt, Some(true));
        assert!(app.complete(s).0);
        receipts.push(ack[4..].to_vec());
    }
    assert_ne!(receipts[0], receipts[1]);
    assert!(matches!(
        app.framed(Place::Receipt(0), receipts[1].clone()),
        ReadEnd::Receipt(false)
    ));
    assert!(matches!(
        app.framed(Place::Receipt(1), receipts[1].clone()),
        ReadEnd::Receipt(true)
    ));
    assert_eq!(sinks[0].borrow().len(), 1);
    assert_eq!(sinks[1].borrow().len(), 1);
}
