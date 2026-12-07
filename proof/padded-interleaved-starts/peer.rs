struct Gate {
    prior: std::sync::mpsc::SyncSender<Vec<u8>>,
    permit: std::sync::mpsc::Receiver<bool>,
}

fn gated_response(wire: &mut Wire, bytes: &[u8]) -> bool {
    let (gate, request) = {
        let mut labels = wire.labels.lock().unwrap();
        (labels.gate.take(), labels.seen.clone())
    };
    if let Some(gate) = gate {
        gate.prior.send(request).unwrap();
        if !gate.permit.recv_timeout(Duration::from_secs(120)).unwrap() { return false; }
    }
    let sent = std::io::Write::write_all(&mut wire.stream, bytes).is_ok();
    assert!(sent);
    wire.labels.lock().unwrap().response += bytes.len();
    sent
}

fn run_worker(mode: Mode, nonce: [u8; 32], gate: Option<Gate>) -> (usize,usize,bool) {
    let labels = Arc::new(Mutex::new(Labels {gate, ..Labels::default()}));
    let (client, service) = connection(mode, labels.clone(), nonce);
    let mut pool = Pool::new();
    let addr = pool.register(1, 0, client, service, b"ZNR1\0\0\0\x02private input").unwrap();
    let (stage, record, confirmation) = pool.run::<_,ReceiptHash>(addr, &mut Echo(0)).unwrap().split();
    let released = stage == Stage::Released;
    assert_eq!(record.is_some(), released);
    assert_eq!(confirmation.confirm::<ReceiptHash>().0, released);
    let labels = labels.lock().unwrap();
    (labels.seen.len(), labels.response, released)
}

fn main() {
    for stop in [true, false] {
        let (prior, request) = std::sync::mpsc::sync_channel(0);
        let (resume, permit) = std::sync::mpsc::sync_channel(0);
        let a = std::thread::spawn(move || run_worker(Mode::Honest, challenge(&[]), Some(Gate {prior,permit})));
        let prefix = request.recv_timeout(Duration::from_secs(120)).unwrap();
        assert_eq!(prefix.len(), 16425);
        assert_eq!(&prefix[..4], &16421u32.to_be_bytes());
        let mode = if stop {Mode::Read(11)} else {Mode::Honest};
        let (b_read, _, _) = run_worker(mode, challenge(&prefix), None);
        resume.send(b_read == prefix.len()).unwrap();
        let (a_read, a_response, a_release) = a.join().unwrap();
        println!("A_request={a_read} B_read={b_read} A_response={a_response} A_release={a_release}");
    }
}
