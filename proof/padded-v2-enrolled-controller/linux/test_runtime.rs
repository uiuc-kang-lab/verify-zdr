//! Link and execute the strictly compiled controller, with fixture-only erased witnesses.
mod source;

use confined_boundary::{effects::Hash, noise_nk};
use fixture::{
    dynamic_emission, enrolled_controller::{Disposition, Ingress, Outcome, Read, Source},
    enrolled_reader::PollStatus, host_consult, ideal_sender::Flow,
    public_history::{ApplicationRow, Event, Row},
    reserved_serial_controller::{Integrated, RuntimeAction},
    serial_dispatch::{Decision, Offer, Slot}, serial_route::{self, Kind, Lazy},
    serial_work::CutWork,
};
use source::LinuxSource;
use std::fs::File;
use std::io::{self, Write};
use std::os::fd::{FromRawFd, OwnedFd};
use vstd::prelude::{nat, FnSpec, Ghost, Seq};

const ADDRESS: u64 = 42;
const NONBLOCK: i32 = 0o4000;
const FUEL: usize = 5;

unsafe extern "C" {
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
}

struct FixtureRow;
impl ApplicationRow for FixtureRow {
    fn public_event(&self) -> fixture::actors::Event { unreachable!("proof-only fixture row") }
}
static ROW: FixtureRow = FixtureRow;

#[derive(Copy, Clone)]
enum Action { Launch, Request }
impl host_consult::Action for Action {
    fn choice(&self) -> fixture::raw_history::Choice { unreachable!("proof-only fixture action") }
}
impl RuntimeAction for Action {
    fn ordinary(&self) -> bool { true }
}
impl serial_route::Runtime for Action {
    fn kind(&self) -> Kind {
        match self { Self::Launch => Kind::Launch, Self::Request => Kind::Ordinary }
    }
}

#[derive(Default)]
struct Callbacks { requests: usize, designations: usize }
impl serial_route::Callbacks<'static, FixtureRow, Action> for Callbacks {
    fn rules(&self) -> serial_route::Rules { unreachable!("proof-only fixture rules") }
    fn owns(&self) -> FnSpec<(Seq<dynamic_emission::Move>,), bool> { unreachable!("proof-only own moves") }
    fn calls(&self) -> serial_route::Calls { unreachable!("proof-only fixture calls") }

    fn request(&mut self, rows: &[Row<'static, FixtureRow>], signal: &[u8], action: &Action) -> Option<usize> {
        assert!(rows.is_empty() && signal.is_empty() && matches!(action, Action::Request));
        self.requests += 1;
        Some(0)
    }
    fn response(&mut self, _: &[Row<'static, FixtureRow>], _: &[u8], _: &Action) -> Option<usize> {
        panic!("stock request must take precedence")
    }
    fn designate(&mut self, rows: &[Row<'static, FixtureRow>], signal: &[u8], index: usize) -> bool {
        assert!(rows.is_empty() && signal.is_empty() && index == 0);
        self.designations += 1;
        false
    }
    fn fallback(&mut self, _: &[Row<'static, FixtureRow>], _: &[u8], _: &Action, _: Slot,
                _: Ghost<Seq<dynamic_emission::Move>>) -> Offer<'static> {
        panic!("stock request must not call fallback")
    }
}

struct FixtureHash;
impl Hash for FixtureHash {
    fn digest(_: Seq<u8>) -> [u8; 32] { unreachable!("proof-only digest") }
    fn sha256(_: &[u8]) -> [u8; 32] { panic!("the fixture does not hash") }
}

struct FixtureSecret;
impl noise_nk::Secret for FixtureSecret {
    fn view(&self) -> Seq<u8> { unreachable!("proof-only secret view") }
    fn bytes(&self) -> &[u8; 32] { panic!("the fixture does not use secrets") }
}

struct FixtureCrypto;
impl noise_nk::Primitives for FixtureCrypto {
    type Secret = FixtureSecret;
    fn sha(_: Seq<u8>) -> Seq<u8> { unreachable!("proof-only crypto model") }
    fn public_model(_: Seq<u8>) -> Seq<u8> { unreachable!("proof-only crypto model") }
    fn dh_model(_: Seq<u8>, _: Seq<u8>) -> Option<Seq<u8>> { unreachable!("proof-only crypto model") }
    fn seal_model(_: Seq<u8>, _: u64, _: Seq<u8>, _: Seq<u8>) -> Seq<u8> { unreachable!("proof-only crypto model") }
    fn open_model(_: Seq<u8>, _: u64, _: Seq<u8>, _: Seq<u8>) -> Option<Seq<u8>> {
        unreachable!("proof-only crypto model")
    }
    fn import(&mut self, _: &[u8; 32]) -> Self::Secret { panic!("no crypto calls") }
    fn generate(&mut self) -> Option<Self::Secret> { panic!("no crypto calls") }
    fn hash(&mut self, _: &[u8], _: &[u8]) -> Self::Secret { panic!("no crypto calls") }
    fn public(&mut self, _: &Self::Secret) -> [u8; 32] { panic!("no crypto calls") }
    fn dh(&mut self, _: &Self::Secret, _: &[u8; 32]) -> Option<Self::Secret> { panic!("no crypto calls") }
    fn seal(&mut self, _: &Self::Secret, _: u64, _: &[u8], _: &[u8], _: &mut [u8]) -> usize {
        panic!("no crypto calls")
    }
    fn open(&mut self, _: &Self::Secret, _: u64, _: &[u8], _: &[u8], _: &mut [u8]) -> Option<usize> {
        panic!("no crypto calls")
    }
    fn wipe(&mut self, _: &mut [u8]) { panic!("no crypto calls") }
}

struct CountedSource { linux: LinuxSource, calls: usize }
impl Source for CountedSource {
    fn calls(&self) -> nat { unreachable!("proof-only source call count") }
    fn next(&self) -> Outcome { unreachable!("proof-only source outcome") }

    fn read(&mut self, buffer: &mut [u8; 64]) -> Read {
        self.calls += 1;
        self.linux.read(buffer)
    }
}

type Seat = Integrated<'static, FixtureRow>;

struct Fixture {
    ingress: Ingress,
    source: CountedSource,
    seat: Seat,
    router: Lazy<Callbacks>,
}

fn pipe(flags: i32) -> (OwnedFd, File) {
    let mut fds = [-1; 2];
    // A successful Linux pipe2 initializes both owned descriptor numbers.
    assert_eq!(unsafe { pipe2(fds.as_mut_ptr(), flags) }, 0);
    unsafe { (OwnedFd::from_raw_fd(fds[0]), File::from_raw_fd(fds[1])) }
}

fn record(bit: bool) -> Vec<u8> {
    format!("{{\"address\":{ADDRESS},\"accepted\":{bit}}}\n").into_bytes()
}

impl Fixture {
    fn new() -> (Self, File) {
        let (descriptor, writer) = pipe(NONBLOCK);
        let storage = (0..FUEL).map(|_| Row { signal: &[], event: Event::Application(&ROW) }).collect();
        let mut seat = Seat::start::<()>(storage, 7, Some(5), FUEL, Ghost::assume_new(), Ghost::assume_new()).unwrap();
        let mut router = Lazy::start(Callbacks::default());
        for first in [true, false] {
            let (launch, _, _) = seat.advance::<_, _, FixtureHash, FixtureCrypto, ()>(
                &mut router, &Action::Launch, &[], None, Ghost::assume_new(), Ghost::assume_new(),
                Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(),
            );
            if first {
                assert!(matches!(launch, Decision::Mark { index: 0, corrupt: false }));
            } else {
                assert!(matches!(launch, Decision::Honest));
            }
        }
        (Self {
            ingress: Ingress::start(ADDRESS), seat, router,
            source: CountedSource { linux: LinuxSource::new(descriptor).unwrap(), calls: 0 },
        }, writer)
    }

    fn poll(&mut self, address: u64) -> Disposition {
        let (disposition, _) = self.ingress.poll::<_, _, ()>(
            &mut self.source, address, &mut self.seat, Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(),
        );
        self.source.linux.finish(&disposition);
        disposition
    }

    fn stock(&mut self, address: u64) -> (Disposition, Option<(Decision<'static>, CutWork)>) {
        let (disposition, decision) = self.ingress.stock::<_, _, _, _, FixtureHash, FixtureCrypto, ()>(
            &mut self.source, address, &mut self.seat, &mut self.router, &Action::Request, &[], None,
            Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(), Ghost::assume_new(),
        );
        self.source.linux.finish(&disposition);
        (disposition, decision.map(|(move_out, work, _)| (move_out, work)))
    }
}

fn assert_request(actual: Option<(Decision<'static>, CutWork)>, bit: bool) {
    match actual {
        Some((Decision::Send { flow: Flow::Request, enabled }, work)) => {
            assert_eq!(enabled, bit);
            assert!(work.request && work.own && !work.response && !work.appended);
            assert_eq!(work.attempt, bit);
        }
        _ => panic!("the original stock slot must dispatch the reached pipe bit"),
    }
}

fn ready_stock() {
    for bit in [true, false] {
        let (mut f, mut writer) = Fixture::new();
        let bytes = record(bit);
        writer.write_all(&bytes[..9]).unwrap();
        assert!(matches!(f.poll(ADDRESS + 1), Disposition::Foreign));
        assert_eq!(f.source.calls, 0);
        assert!(matches!(f.poll(ADDRESS), Disposition::Read(PollStatus::Open)));
        assert!(matches!(f.poll(ADDRESS), Disposition::Read(PollStatus::Open)));
        assert_eq!(f.source.calls, 2);
        writer.write_all(&bytes[9..]).unwrap();
        let (status, result) = f.stock(ADDRESS);
        assert!(matches!(status, Disposition::Read(PollStatus::Open)));
        assert_request(result, bit);
        assert_eq!(f.source.calls, 3);
        drop(writer);
        let (eof, repeat) = f.stock(ADDRESS);
        assert!(matches!(eof, Disposition::Read(PollStatus::Closed)));
        assert!(matches!(repeat, Some((Decision::Public, CutWork { attempt: false, .. }))));
        assert_eq!(f.source.calls, 4);
        assert!(matches!(f.poll(ADDRESS), Disposition::Closed));
        assert_eq!(f.source.calls, 4);
        let counts = f.router.into_backend();
        assert_eq!((counts.designations, counts.requests), (1, 2));
    }
    println!("stock_accept=send_true stock_refuse=send_false foreign=no_read would_block=preserves_prompt request=one_shot");
}

fn split_delivery_then_eof() {
    let (mut f, mut writer) = Fixture::new();
    writer.write_all(&record(false)).unwrap();
    assert!(matches!(f.poll(ADDRESS), Disposition::Read(PollStatus::Open)));
    drop(writer);
    assert!(matches!(f.poll(ADDRESS), Disposition::Read(PollStatus::Closed)));
    let (closed, result) = f.stock(ADDRESS);
    assert!(matches!(closed, Disposition::Closed));
    assert_request(result, false);
    assert_eq!(f.source.calls, 2);
    println!("ready_poll_then_clean_eof=retains_original_stock_decision");
}

fn invalid_aborts() {
    for truncated in [false, true] {
        let (mut f, mut writer) = Fixture::new();
        if truncated {
            writer.write_all(&record(true)[..9]).unwrap();
            assert!(matches!(f.poll(ADDRESS), Disposition::Read(PollStatus::Open)));
            drop(writer);
        } else {
            writer.write_all(b"not a prompt record").unwrap();
        }
        assert!(matches!(f.stock(ADDRESS), (Disposition::Read(PollStatus::Invalid), None)));
        let calls = f.source.calls;
        assert_eq!(calls, if truncated { 2 } else { 1 });
        assert!(matches!(f.stock(ADDRESS), (Disposition::Closed, None)));
        assert!(matches!(f.stock(ADDRESS + 1), (Disposition::Foreign, None)));
        assert_eq!(f.source.calls, calls);
        assert!(f.source.linux.take_error().is_none());
        let counts = f.router.into_backend();
        assert_eq!((counts.designations, counts.requests), (1, 0));
    }
    println!("malformed=aborts_stock partial_eof=aborts_stock closed_enrollment=no_read_or_dispatch");
}

fn shape() {
    let (blocking, _writer) = pipe(0);
    let error = LinuxSource::new(blocking).err().unwrap();
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    println!("blocking_anonymous_pipe=refused");
}

fn main() {
    ready_stock();
    split_delivery_then_eof();
    invalid_aborts();
    shape();
}
