//! Held evaluator, rejected input and failure controls for the joined service.
#![forbid(unsafe_code)]
use confined_boundary::{composition::Handler, Completion};
use confined_inference::v3_wire::{REQUEST_BYTES, RESPONSE_BYTES};
use std::cell::RefCell;
use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::os::fd::AsFd;
use std::sync::mpsc::{channel, Sender};
use std::time::Duration;
mod supervised_model;
mod response_release;
use response_release::{PollDeadline, ResponseStream};

thread_local! { static SAMPLED: RefCell<Option<Sender<()>>> = const { RefCell::new(None) }; }
fn after_sample() {
    SAMPLED.with(|s| {
        if let Some(tx) = s.take() {
            tx.send(()).unwrap();
        }
    });
}

struct Producer<F>(F);
impl<F: FnMut(&[u8], &mut [u8]) -> Completion> Handler for Producer<F> {
    fn invoke(&mut self, request: &[u8], output: &mut [u8]) -> Completion {
        (self.0)(request, output)
    }
}

#[derive(PartialEq, Eq, Copy, Clone)]
enum Mode { Held, Timely, Panics, BadWidth, NoInvoke, InitFailed }

fn run(mode: Mode) {
    let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
    let mut peer = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let mut service = listener.accept().unwrap().0;
    let timeout = Duration::from_secs(12);
    peer.set_read_timeout(Some(timeout)).unwrap();
    let (observed, sample) = channel();
    let (release, permit) = channel();
    let (began, entered) = channel();
    let task = std::thread::spawn(move || {
        SAMPLED.with(|s| s.replace(Some(observed)));
        let deadline = PollDeadline::new(service.as_fd().try_clone_to_owned().unwrap());
        let mut gate = ResponseStream::new(&mut service, REQUEST_BYTES, &deadline);
        let mut producer = Producer(move |_: &[u8], out: &mut [u8]| {
            assert!(matches!(mode, Mode::Held | Mode::Timely | Mode::Panics));
            began.send(()).unwrap();
            if mode == Mode::Held { permit.recv_timeout(timeout).unwrap(); }
            if mode == Mode::Panics { panic!("injected evaluator failure"); }
            out.fill(0x43);
            Completion::Complete(RESPONSE_BYTES)
        });
        let establish: fn() -> bool = if mode == Mode::InitFailed { || false } else { || true };
        supervised_model::exchange(&mut producer, &deadline, establish, |handler| {
            let mut req = [0; REQUEST_BYTES];
            gate.read_exact(&mut req)?;
            if mode == Mode::NoInvoke { return Err(io::Error::other("rejected frame")); }
            let input = if mode == Mode::BadWidth { &req[..1] } else { &req };
            let mut out = [0xff; RESPONSE_BYTES];
            let result = handler.invoke(input, &mut out);
            assert!(match mode {
                Mode::Panics => result == Completion::Failed,
                Mode::BadWidth => result == Completion::Rejected,
                _ => result == Completion::Complete(RESPONSE_BYTES),
            });
            assert_eq!(out, [if mode == Mode::Timely { 0x43 } else { 0 }; RESPONSE_BYTES]);
            assert_eq!(handler.invoke(&req, &mut [0; RESPONSE_BYTES]), Completion::Failed);
            gate.write_all(&out)?;
            gate.finish()
        })
    });
    peer.write_all(&[0; REQUEST_BYTES]).unwrap();
    if mode == Mode::Held {
        entered.recv_timeout(timeout).unwrap();
        sample.recv_timeout(timeout).unwrap();
        // The slot has already been sampled. The worker is still inside the
        // producer, so even the first response byte must be unavailable.
        peer.set_nonblocking(true).unwrap();
        assert_eq!(peer.read(&mut [0]).unwrap_err().kind(), io::ErrorKind::WouldBlock);
        peer.set_nonblocking(false).unwrap();
        release.send(()).unwrap();
    }
    if mode != Mode::NoInvoke {
        let mut bytes = [0xff; RESPONSE_BYTES];
        peer.read_exact(&mut bytes).unwrap();
        assert_eq!(bytes, [if mode == Mode::Timely { 0x43 } else { 0 }; RESPONSE_BYTES]);
    }
    assert_eq!(peer.read(&mut [0]).unwrap(), 0);
    assert_eq!(task.join().unwrap().is_err(), matches!(mode, Mode::NoInvoke | Mode::Panics));
}

#[test] fn late_worker_blocks_even_the_sampled_miss() { run(Mode::Held); }
#[test] fn timely_worker_preserves_sample() { run(Mode::Timely); }
#[test] fn panicking_worker_erases_sample_and_fails_supervisor() { run(Mode::Panics); }
#[test] fn invalid_width_releases_waiting_worker() { run(Mode::BadWidth); }
#[test] fn rejected_session_releases_worker_without_invocation() { run(Mode::NoInvoke); }
#[test] fn failed_initializer_preserves_miss() { run(Mode::InitFailed); }
