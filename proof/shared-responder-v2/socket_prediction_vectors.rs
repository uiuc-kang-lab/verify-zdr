// These sessions use the original-payload Noise port. Decrypted packets expose
// any accidental use of the private source record by the prediction dispatcher.
fn transcripts(
    d: &Deployment,
    model: &PublicModel<'_, HashModel>,
    prediction: Prediction,
    jobs: [([u8; 8], &[u8]); 2],
) -> Vec<Reference> {
    let audit = Rc::new(RefCell::new(Observed::default()));
    let calls = Rc::default();
    let mut app = App::new(
        Game {
            epochs: vec![make_epoch(23, 42, d), make_epoch(24, 52, d)],
            audit: Rc::clone(&audit),
            silent: false,
            fault: false,
        },
        Selected::new(*d, model),
        Echo { calls: Rc::clone(&calls), synthetic: None },
        2,
        2,
        prediction,
    );
    let sinks = [Rc::default(), Rc::default()];
    let mut offers = vec![issue(&mut app, 23), issue(&mut app, 24)];
    let mut sockets = vec![0; 2];
    let mut requests = vec![Vec::new(); 2];
    for ctx in [1, 0] {
        let (id, body) = jobs[ctx];
        let s = connect(&mut app, d, ctx, 1 - ctx, 23 + ctx as u8,
            port(id, body, &sinks[ctx]), &offers.pop().unwrap());
        sockets[ctx] = s;
        assert_eq!(app.submit(s), Outcome::Published);
        assert_eq!(app.respond(s), Outcome::Waiting);
        requests[ctx] = wire(&mut app, s, Output::Request, Some(true));
    }
    let mut views = Vec::new();
    for ctx in 0..2 {
        let s = sockets[ctx];
        let request = std::mem::take(&mut requests[ctx]);
        assert_eq!(app.server_receive(ctx, request[4..].to_vec()), Outcome::Granted);
        assert_eq!(app.respond(s), Outcome::Published);
        assert_eq!(app.respond(s), Outcome::Waiting);
        let response = wire(&mut app, s, Output::Response, None);
        assert_eq!(app.client_receive(s, response[4..].to_vec()), Outcome::Published);
        let receipt = wire(&mut app, s, Output::Receipt, None);
        assert!(!app.complete(s).0);
        assert!(sinks[ctx].borrow().is_empty());
        assert!(app.returned(s, Output::Receipt, true));
        assert!(app.complete(s).0);
        assert!(!app.complete(s).0);
        assert!(app.returned(s, Output::Response, true));
        assert!(matches!(app.framed(Place::Receipt(ctx), receipt[4..].to_vec()), ReadEnd::Receipt(true)));

        let q = prediction.request_body.min(256) as usize;
        let r = prediction.response_body.min(256) as usize;
        let (id, body) = jobs[ctx];
        let plain = reference(d, 23 + ctx as u8, 42 + 10 * ctx as u8, 1 - ctx, id, body, false);
        let fixed = reference(d, 23 + ctx as u8, 42 + 10 * ctx as u8, 1 - ctx, id, body, true);
        assert_eq!(request.len(), 4 + 25 + q);
        assert_eq!(response.len(), 4 + 26 + r);
        assert_eq!(receipt, frame(&Sha256::digest(&response[4..])));
        assert_eq!(request == fixed.request, q == body.len());
        assert_eq!(response == fixed.response, r + 10 == plain.value.len());
        assert_eq!(*sinks[ctx].borrow(), [plain.value.clone()]);
        assert_eq!(audit.borrow().opened[ctx], (ctx, dummy(false, q + 9)));
        assert_eq!(audit.borrow().received[ctx], (1 - ctx, dummy(true, r + 10)));
        views.push(Reference { request, response, receipt, value: plain.value });
    }
    assert_eq!(*calls.borrow(), [jobs[0].1, jobs[1].1]);
    views
}

fn interrupted_headers(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    let body = b"abc";
    let id = *b"alice-id";
    let fixed = reference(d, 23, 42, 0, id, body, true);
    let prediction = Prediction { request_body: 3, response_body: 256 };
    for end in 0..=4 {
        let sink = Rc::default();
        let mut app = App::new(
            Game { epochs: vec![make_epoch(23, 42, d)], audit: Default::default(), silent: false, fault: false },
            Selected::new(*d, model), Echo { calls: Default::default(), synthetic: None }, 1, 1, prediction,
        );
        let offer = issue(&mut app, 23);
        let s = connect(&mut app, d, 0, 0, 23, port(id, body, &sink), &offer);
        assert_eq!(app.submit(s), Outcome::Published);
        let request = wire(&mut app, s, Output::Request, Some(true));
        assert_eq!(request, fixed.request);
        assert_eq!(app.server_receive(0, request[4..].to_vec()), Outcome::Granted);
        assert_eq!(app.respond(s), Outcome::Published);
        let observed = app.progress(s, Output::Response, end);
        assert_eq!(&observed, &282u32.to_be_bytes()[..end]);
        assert_eq!(observed == fixed.response[..end], end <= 2);
        assert!(app.returned(s, Output::Response, false));
        assert!(app.progress(s, Output::Response, 1).is_empty());
        assert!(app.read_status(Place::Receipt(0)).is_none());
        assert!(!app.complete(s).0);
        assert!(sink.borrow().is_empty());
    }
}

pub fn compare(d: &Deployment, model: &PublicModel<'_, HashModel>) {
    interrupted_headers(d, model);
    let prediction = Prediction { request_body: 3, response_body: 3 };
    let left = transcripts(d, model, prediction, [(*b"alice-01", b"abc"), (*b"bobby-01", b"\0cancel")]);
    let right = transcripts(d, model, prediction, [(*b"alice-02", b"a longer request"), (*b"bobby-02", b"xyz")]);
    for (a, b) in left.iter().zip(right) {
        assert_eq!((&a.request, &a.response, &a.receipt), (&b.request, &b.response, &b.receipt));
        assert_ne!(a.value, b.value);
    }
    transcripts(d, model, Prediction { request_body: u32::MAX, response_body: 0 },
        [(*b"alice-03", b""), (*b"bobby-03", b"\0")]);
    transcripts(d, model, Prediction { request_body: 0, response_body: u32::MAX },
        [(*b"alice-04", b""), (*b"bobby-04", b"\0")]);
}
