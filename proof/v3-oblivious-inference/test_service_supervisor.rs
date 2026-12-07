//! Real TCP controls for the staged response gate and supervised model slot.
#![forbid(unsafe_code)]
use confined_boundary::{composition::Handler, Completion};
use confined_inference::v3_wire::{REQUEST_BYTES, RESPONSE_BYTES};
use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::fd::AsFd;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{channel, TryRecvError};
use std::thread;
use std::time::{Duration, Instant};

mod response_release;
use response_release::{PollDeadline, ResponseStream};
mod supervised_model;

const TIMEOUT: Duration = Duration::from_secs(15);
const RECORD: [u8; RESPONSE_BYTES] = *b"V3A1\0\0\0\x02\0\0\0\x11\0\0\x01\xe8";
const ZERO_COUNT: [u8; RESPONSE_BYTES] = *b"V3A1\0\0\0\0\0\0\0\0\0\0\0\0";
const REQUEST: [u8; REQUEST_BYTES] = [0x35; REQUEST_BYTES];

fn tcp() -> (TcpStream, TcpStream) {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let service = listener.accept().unwrap().0;
    for stream in [&peer, &service] {
        stream.set_read_timeout(Some(TIMEOUT)).unwrap();
        stream.set_write_timeout(Some(TIMEOUT)).unwrap();
    }
    (peer, service)
}

struct Producer<F>(F);
impl<F: FnMut(&[u8], &mut [u8]) -> Completion> Handler for Producer<F> {
    fn invoke(&mut self, request: &[u8], response: &mut [u8]) -> Completion {
        (self.0)(request, response)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Early,
    CountZero,
    Held,
    ProducerFailed,
    InitializerFailed,
    SocketError,
}

static FAILED_INITIALIZATIONS: AtomicUsize = AtomicUsize::new(0);

fn fail_initialization() -> bool {
    FAILED_INITIALIZATIONS.fetch_add(1, Ordering::SeqCst);
    false
}

fn exchange(mode: Mode) {
    let (mut peer, mut service) = tcp();
    let (started, entered) = channel();
    let (resume, permit) = channel();
    let (finished, done) = channel();
    thread::scope(|scope| {
        let task = scope.spawn(move || {
            let deadline = PollDeadline::new(service.as_fd().try_clone_to_owned().unwrap());
            let mut gate = ResponseStream::new(&mut service, REQUEST_BYTES, &deadline);
            let mut request = [0; REQUEST_BYTES];
            let model_deadline = &deadline;
            let mut producer = Producer(move |input: &[u8], out: &mut [u8]| {
                assert!(mode != Mode::InitializerFailed);
                assert_eq!(input, REQUEST);
                started.send(()).unwrap();
                if mode == Mode::Held || mode == Mode::SocketError {
                    permit.recv_timeout(TIMEOUT).unwrap();
                }
                assert!(!model_deadline.cancelled());
                out.copy_from_slice(if mode == Mode::CountZero {
                    &ZERO_COUNT
                } else {
                    &RECORD
                });
                if mode == Mode::ProducerFailed {
                    Completion::Failed
                } else {
                    Completion::Complete(RESPONSE_BYTES)
                }
            });
            let result = supervised_model::exchange(
                &mut producer,
                &deadline,
                if mode == Mode::InitializerFailed { fail_initialization } else { || true },
                |handler| {
                    gate.read_exact(&mut request)?;
                    let mut output = [0xff; RESPONSE_BYTES];
                    assert!(deadline.before_response()?);
                    assert!(matches!(
                        handler.invoke(&request, &mut output),
                        Completion::Complete(RESPONSE_BYTES)
                    ));
                    assert!(!deadline.before_response()?);
                    assert!(!deadline.cancelled());
                    gate.write_all(&output)?;
                    gate.flush()?;
                    let mut receipt = [0];
                    gate.read_exact(&mut receipt)?;
                    assert_eq!(receipt, [0x52]);
                    gate.finish()
                },
            );
            finished.send(()).unwrap();
            result
        });
        peer.write_all(&REQUEST[..REQUEST_BYTES - 1]).unwrap();
        let before = Instant::now();
        peer.write_all(&REQUEST[REQUEST_BYTES - 1..]).unwrap();
        if mode != Mode::InitializerFailed {
            entered.recv_timeout(TIMEOUT).unwrap();
        }
        let mut output = [0xff; RESPONSE_BYTES];
        peer.read_exact(&mut output).unwrap();
        assert!(before.elapsed() >= Duration::from_secs(2));
        let expected = match mode {
            Mode::Early => RECORD,
            Mode::CountZero => ZERO_COUNT,
            _ => [0; RESPONSE_BYTES],
        };
        assert_eq!(output, expected);
        if mode == Mode::SocketError {
            peer.shutdown(Shutdown::Write).unwrap();
        } else {
            peer.write_all(&[0x52]).unwrap();
        }
        // The evaluator cannot finish until the peer has observed EOF.
        assert_eq!(peer.read(&mut [0]).unwrap(), 0);
        if mode == Mode::Held || mode == Mode::SocketError {
            assert_eq!(done.try_recv(), Err(TryRecvError::Empty));
            resume.send(()).unwrap();
        }
        let result = task.join().unwrap();
        if mode == Mode::SocketError {
            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        } else {
            result.unwrap();
        }
    });
}

#[test]
fn eligible_record_appears_only_after_response_target() {
    exchange(Mode::Early);
}
#[test]
fn timely_v3a1_count_zero_is_distinct_from_slot_miss() {
    exchange(Mode::CountZero);
}
#[test]
fn held_worker_misses_and_peer_observes_eof_before_join() {
    exchange(Mode::Held);
}
#[test]
fn failed_worker_cannot_publish_its_written_bytes() {
    exchange(Mode::ProducerFailed);
}
#[test]
fn failed_initializer_skips_producer_and_publishes_scheduled_miss() {
    let before = FAILED_INITIALIZATIONS.load(Ordering::SeqCst);
    exchange(Mode::InitializerFailed);
    assert_eq!(FAILED_INITIALIZATIONS.load(Ordering::SeqCst), before + 1);
}
#[test]
fn truncated_receipt_shuts_down_peer_before_join() {
    exchange(Mode::SocketError);
}

#[test]
fn truncated_request_never_arms_and_errors_cancel() {
    let (mut peer, mut service) = tcp();
    let deadline = PollDeadline::new(service.as_fd().try_clone_to_owned().unwrap());
    let mut gate = ResponseStream::new(&mut service, 2, &deadline);
    peer.write_all(&[1]).unwrap();
    peer.shutdown(Shutdown::Write).unwrap();
    let mut buf = [0];
    gate.read_exact(&mut buf).unwrap();
    assert_eq!(gate.read(&mut buf).unwrap(), 0);
    assert!(deadline.wait_response().is_err());
    assert!(deadline.before_response().is_err());
    assert!(deadline.cancelled());
    assert!(gate.write(&[1]).is_err());
    gate.finish().unwrap();
}

#[test]
fn poll_freezes_the_live_socket_state() {
    for early_half_close in [false, true] {
        let (mut peer, mut service) = tcp();
        let deadline = PollDeadline::new(service.as_fd().try_clone_to_owned().unwrap());
        let mut gate = ResponseStream::new(&mut service, 1, &deadline);
        peer.write_all(&[1]).unwrap();
        if early_half_close {
            peer.shutdown(Shutdown::Write).unwrap();
        }
        gate.read_exact(&mut [0]).unwrap();
        let timeout = Instant::now() + TIMEOUT;
        while !response_release::completed_before_consumption(&deadline) {
            assert!(
                Instant::now() < timeout,
                "waiters did not finish independently"
            );
            thread::sleep(Duration::from_millis(1));
        }
        if !early_half_close {
            peer.shutdown(Shutdown::Write).unwrap();
        }
        // The peer is half-closed in both cases when the consumer first asks.
        assert_eq!(deadline.cancelled(), early_half_close);
        assert_eq!(deadline.cancelled(), early_half_close);
        // A second ResponseStream on the same epoch cannot re-arm either clock.
        let mut second = io::Cursor::new([1]);
        let mut duplicate = ResponseStream::new(&mut second, 1, &deadline);
        assert!(duplicate.read_exact(&mut [0]).is_err());
    }
}
