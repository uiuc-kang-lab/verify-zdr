impl effects::Io for Wire {
    fn write_all(&mut self, bytes: &[u8]) -> bool {
        if !self.raw_write(bytes) { return false; }
        self.labels.lock().unwrap().writes[usize::from(!self.client)].extend_from_slice(bytes);
        true
    }
    fn read_exact(&mut self, bytes: &mut [u8]) -> bool {
        if !self.raw_read(bytes) { return false; }
        self.labels.lock().unwrap().reads[usize::from(self.client)].extend_from_slice(bytes);
        true
    }
    fn flush(&mut self) -> bool { self.raw_flush() }
}

fn frames(mut input: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let len = u32::from_be_bytes(input[..4].try_into().unwrap()) as usize;
        let (frame, rest) = input.split_at(len + 4);
        out.push(frame);
        input = rest;
    }
    out
}

fn main() {
    use std::io::{Read, Write};
    use std::process::{Command, Stdio};
    let mut data = Vec::new();
    for _ in 0..3 {
        let mut nonce = [0;32];
        std::fs::File::open("/dev/urandom").unwrap().read_exact(&mut nonce).unwrap();
        let labels = Arc::new(Mutex::new(Labels::default()));
        let (client, server) = connection(Mode::Honest, labels.clone(), nonce);
        let mut pool = Pool::new();
        let address = pool.register(7, 0, client, server, b"ZNR1\0\0\0\x02private input").unwrap();
        let (stage, record, receipt) = pool.run::<_,ReceiptHash>(address, &mut Echo(0)).unwrap().split();
        assert!(stage==Stage::Released && record.is_some() && receipt.confirm::<ReceiptHash>().0);
        let trace = labels.lock().unwrap();
        assert_eq!(trace.writes, trace.reads);
        let client = frames(&trace.reads[0]);
        let server = frames(&trace.reads[1]);
        assert_eq!(client.iter().map(|x| x.len()).collect::<Vec<_>>(), [36,52,16425,36]);
        assert_eq!(server.len(), 3);
        assert_eq!((server[1].len(),server[2].len()), (52,61474));
        for frame in [server[0], client[1], server[1], client[2], server[2]] {
            data.extend_from_slice(frame);
        }
    }
    let mut observer = Command::new(std::env::var_os("FV_ROSTER_OBSERVER").unwrap())
        .stdin(Stdio::piped()).spawn().unwrap();
    observer.stdin.take().unwrap().write_all(&data).unwrap();
    assert!(observer.wait().unwrap().success());
}
