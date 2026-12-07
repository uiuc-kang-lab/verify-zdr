fn challenge(prefix: &[u8]) -> [u8; 32] {
    let mut fresh = [0; 32];
    std::io::Read::read_exact(&mut std::fs::File::open("/dev/urandom").unwrap(), &mut fresh).unwrap();
    let mut hash = Sha256::new();
    hash.update(fresh);
    hash.update(prefix);
    hash.finalize().into()
}

fn launch(mode: Mode, nonce: [u8; 32]) -> (Vec<u8>, usize, bool) {
    let labels = Arc::new(Mutex::new(Labels::default()));
    let (client, service) = connection(mode, labels.clone(), nonce);
    let mut pool = Pool::new();
    let addr = pool.register(1, 0, client, service, b"ZNR1\0\0\0\x02private input").unwrap();
    let mut handler = Echo(0);
    let (stage, record, confirmation) = pool.run::<_,ReceiptHash>(addr, &mut handler).unwrap().split();
    let success = stage == Stage::Released;
    assert_eq!(handler.0, usize::from(success));
    assert_eq!(record.is_some(), success);
    assert_eq!(confirmation.confirm::<ReceiptHash>().0, success);
    let labels = labels.lock().unwrap();
    (labels.sent.clone(), labels.seen.len(), success)
}

fn main() {
    for initial in [Mode::Write(3), Mode::Honest] {
        let (first, _, _) = launch(initial, challenge(&[]));
        let next = if first.len() == 3 { Mode::Read(11) } else { Mode::Honest };
        let (_, read, released) = launch(next, challenge(&first));
        println!("first={} second_read={read} second_released={released}", first.len());
    }
}
