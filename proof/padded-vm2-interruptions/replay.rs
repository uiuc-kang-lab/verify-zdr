use serde_json::{json, Value};
use std::io::{Read as _, Write as _};
use std::net::Shutdown;
use std::sync::mpsc::{self, Receiver, Sender};

const RESPONSE: usize = 61_474;
const DEADLINE: Duration = Duration::from_secs(30);

#[derive(Debug, PartialEq)]
enum Activation {
    Read,
    Receive,
    Confirm,
}

#[derive(Debug, PartialEq)]
enum Event {
    Enrolled,
    ReadPending,
    ReadReturned(usize, bool),
    Stopped,
    Released,
    Confirmed,
}

#[derive(Default)]
struct Traffic {
    response: Vec<u8>,
    received: Vec<u8>,
    receipt: Vec<u8>,
    confirmed_receipt: Vec<u8>,
}

struct Shared {
    cut: Option<usize>,
    traffic: Mutex<Traffic>,
    events: Sender<Event>,
    commands: Mutex<Receiver<Activation>>,
}

impl Shared {
    fn await_command(&self, command: Activation) {
        assert_eq!(
            self.commands
                .lock()
                .unwrap()
                .recv_timeout(DEADLINE)
                .unwrap(),
            command
        );
    }
}

struct Wire {
    stream: TcpStream,
    client: bool,
    shared: Arc<Shared>,
    flushes: usize,
}

impl Wire {
    fn new(stream: TcpStream, client: bool, shared: Arc<Shared>) -> Self {
        Self {
            stream,
            client,
            shared,
            flushes: 0,
        }
    }
}

impl effects::Io for Wire {
    fn write_all(&mut self, bytes: &[u8]) -> bool {
        let receipt = self.client && self.flushes == 3;
        if receipt && self.shared.traffic.lock().unwrap().receipt.is_empty() {
            self.shared.await_command(Activation::Receive);
        }
        self.stream.write_all(bytes).unwrap();
        let mut traffic = self.shared.traffic.lock().unwrap();
        if !self.client && self.flushes == 2 {
            traffic.response.extend_from_slice(bytes);
        } else if receipt {
            traffic.receipt.extend_from_slice(bytes);
        }
        true
    }

    fn read_exact(&mut self, buffer: &mut [u8]) -> bool {
        if self.client && self.flushes == 3 {
            assert_eq!(buffer.len(), RESPONSE);
            self.shared.events.send(Event::ReadPending).unwrap();
            self.shared.await_command(Activation::Read);
            let count = self.shared.cut.unwrap_or(buffer.len());
            self.stream.read_exact(&mut buffer[..count]).unwrap();
            if self.shared.cut.is_some() {
                self.stream.shutdown(Shutdown::Both).unwrap();
            }
            self.shared
                .traffic
                .lock()
                .unwrap()
                .received
                .extend_from_slice(&buffer[..count]);
            let complete = count == buffer.len();
            self.shared
                .events
                .send(Event::ReadReturned(count, complete))
                .unwrap();
            return complete;
        }
        self.stream.read_exact(buffer).unwrap();
        if !self.client && self.flushes == 3 {
            self.shared
                .traffic
                .lock()
                .unwrap()
                .confirmed_receipt
                .extend_from_slice(buffer);
        }
        true
    }

    fn flush(&mut self) -> bool {
        self.stream.flush().unwrap();
        self.flushes += 1;
        true
    }
}

struct PrivateHandler {
    input: Vec<u8>,
    output: Vec<u8>,
    calls: usize,
}

impl Handler for PrivateHandler {
    fn invoke(&mut self, request: &[u8], out: &mut [u8]) -> Completion {
        assert_eq!(request, self.input);
        self.calls += 1;
        out[..self.output.len()].copy_from_slice(&self.output);
        Completion::Complete(self.output.len())
    }
}

struct Worker {
    commands: Sender<Activation>,
    events: Receiver<Event>,
    recipient: Receiver<Vec<u8>>,
    thread: std::thread::JoinHandle<Value>,
}

impl Worker {
    fn expect(&self, expected: Event) {
        assert_eq!(self.events.recv_timeout(DEADLINE).unwrap(), expected);
    }

    fn resume(&self, cmd: Activation) {
        self.commands.send(cmd).unwrap();
    }

    fn collect(self) -> Value {
        let mut row = self.thread.join().unwrap();
        let records: Vec<_> = self.recipient.into_iter().map(|r| hex(&r)).collect();
        row["private_records_hex"] = json!(records);
        row
    }
}

fn launch(id: usize, cut: Option<usize>) -> Worker {
    let (to_worker, commands) = mpsc::channel();
    let (events, from_worker) = mpsc::channel();
    let (deliver, recipient) = mpsc::channel();
    let thread = std::thread::spawn(move || {
        let shared = Arc::new(Shared {
            cut,
            traffic: Mutex::new(Traffic::default()),
            commands: Mutex::new(commands),
            events,
        });
        let mut challenge = [0u8; 32];
        std::fs::File::open("/dev/urandom")
            .unwrap()
            .read_exact(&mut challenge)
            .unwrap();
        let (client, service) = connection(shared.clone(), challenge);
        let request = format!("private request for client {id}");
        let input = [b"ZNR1\0\0\0\x02".as_slice(), request.as_bytes()].concat();
        let mut handler = PrivateHandler {
            input: input.clone(),
            output: format!("approved private result {id}").into_bytes(),
            calls: 0,
        };
        let mut pool = Pool::new();
        let addr = pool
            .register(71 + id, 13 + id, client, service, &input)
            .unwrap();
        assert_eq!(
            (addr.context, addr.attempt, addr.socket),
            (71 + id, 13 + id, 0)
        );
        shared.events.send(Event::Enrolled).unwrap();
        let run = pool.run::<_, ReceiptHash>(addr, &mut handler).unwrap();
        let retry_refused = pool.run::<_, ReceiptHash>(addr, &mut handler).is_none();
        assert!(retry_refused);
        assert_eq!(handler.calls, 1);
        let (stage, record, confirmation) = run.split();
        let (stage_name, confirmed) = if cut.is_some() {
            assert!(stage == Stage::ResponseReadStopped && record.is_none());
            shared.events.send(Event::Stopped).unwrap();
            ("ResponseReadStopped", None)
        } else {
            assert!(stage == Stage::Released);
            let result = record.unwrap();
            assert_eq!(&result[..10], &[2, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
            assert_eq!(&result[10..], &handler.output);
            deliver.send(result).unwrap();
            shared.events.send(Event::Released).unwrap();
            shared.await_command(Activation::Confirm);
            let confirmed = confirmation.confirm::<ReceiptHash>().0;
            assert!(confirmed);
            shared.events.send(Event::Confirmed).unwrap();
            ("Released", Some(confirmed))
        };
        let traffic = shared.traffic.lock().unwrap();
        assert_eq!(traffic.response.len(), RESPONSE);
        assert_eq!(
            traffic.received,
            traffic.response[..cut.unwrap_or(RESPONSE)]
        );
        let expected_receipt = if cut.is_some() {
            Vec::new()
        } else {
            [
                &32u32.to_be_bytes()[..],
                &Sha256::digest(&traffic.response[4..])[..],
            ]
            .concat()
        };
        assert_eq!(traffic.receipt, expected_receipt);
        assert_eq!(traffic.confirmed_receipt, expected_receipt);
        json!({
            "worker": id, "challenge_hex": hex(&challenge),
            "response_hex": hex(&traffic.response), "received_hex": hex(&traffic.received),
            "receipt_hex": hex(&traffic.receipt), "confirmed_receipt_hex": hex(&traffic.confirmed_receipt),
            "confirmed": confirmed, "stage": stage_name, "retry_refused": retry_refused
        })
    });
    Worker {
        commands: to_worker,
        events: from_worker,
        recipient,
        thread,
    }
}

fn run_case(interrupted: usize, cut: usize) -> Value {
    let survivor = 1 - interrupted;
    let mut events = Vec::new();
    let mut workers = Vec::new();
    for id in 0..2 {
        let worker = launch(id, (id == interrupted).then_some(cut));
        worker.expect(Event::Enrolled);
        events.push(
            json!({"op":"enroll","worker":id,"context":71+id,"attempt":13+id,"local_socket":0}),
        );
        workers.push(worker);
    }
    for (id, worker) in workers.iter().enumerate() {
        worker.expect(Event::ReadPending);
        events.push(json!({"op":"read_pending","worker":id}));
    }
    for (id, count, complete) in [(interrupted, cut, false), (survivor, RESPONSE, true)] {
        workers[id].resume(Activation::Read);
        workers[id].expect(Event::ReadReturned(count, complete));
        events.push(json!({"op":"read_returned","worker":id,"received":count,"complete":complete}));
        if !complete {
            workers[id].expect(Event::Stopped);
            assert!(matches!(
                workers[survivor].events.try_recv(),
                Err(mpsc::TryRecvError::Empty)
            ));
        }
    }
    let worker = &workers[survivor];
    assert!(matches!(
        worker.recipient.try_recv(),
        Err(mpsc::TryRecvError::Empty)
    ));
    worker.resume(Activation::Receive);
    worker.expect(Event::Released);
    events.push(json!({"op":"receive","worker":survivor}));
    worker.resume(Activation::Confirm);
    worker.expect(Event::Confirmed);
    events.push(json!({"op":"confirm","worker":survivor}));
    let rows: Vec<_> = workers.into_iter().map(Worker::collect).collect();
    assert_ne!(rows[0]["challenge_hex"], rows[1]["challenge_hex"]);
    assert_ne!(rows[0]["response_hex"], rows[1]["response_hex"]);
    for (id, row) in rows.iter().enumerate() {
        assert_eq!(
            row["private_records_hex"].as_array().unwrap().len(),
            usize::from(id == survivor)
        );
    }
    json!({"interrupted":interrupted,"cut":cut,"events":events,"workers":rows})
}

fn main() {
    let mut cases = Vec::new();
    for interrupted in 0..2 {
        for cut in [3, 4, RESPONSE - 1] {
            cases.push(run_case(interrupted, cut));
        }
    }
    let target = std::env::var_os("FV_VM2_TRACE").unwrap();
    std::fs::write(target, serde_json::to_vec(&json!({"cases":cases})).unwrap()).unwrap();
    println!(
        "6 two-worker TCP interruptions, 6 private deliveries and 6 separately confirmed receipts"
    );
}
