//! Exercise the original enrolled reader with real Linux anonymous pipes.
mod live;

use live::{Decision, EnrolledReader, Notice, PollStatus};
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

const ADDRESS: u64 = 42;
const NONBLOCK: i32 = 0o4000;
const FIONREAD: std::ffi::c_ulong = 0x541b;

unsafe extern "C" {
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
    fn ioctl(fd: i32, request: std::ffi::c_ulong, ...) -> i32;
}

fn pipe(flags: i32) -> (OwnedFd, File) {
    let mut descriptors = [-1, -1];
    // A successful Linux pipe2 initializes both owned descriptor numbers.
    assert_eq!(unsafe { pipe2(descriptors.as_mut_ptr(), flags) }, 0);
    unsafe { (OwnedFd::from_raw_fd(descriptors[0]), File::from_raw_fd(descriptors[1])) }
}

fn enrolled() -> (EnrolledReader, File) {
    let (reader, writer) = pipe(NONBLOCK);
    (EnrolledReader::new(ADDRESS, reader).unwrap(), writer)
}

fn record(address: u64, accepted: bool) -> Vec<u8> {
    format!("{{\"address\":{address},\"accepted\":{accepted}}}\n").into_bytes()
}

fn poll_open(gate: &mut EnrolledReader, address: u64) {
    assert!(matches!(gate.poll(address), Ok((PollStatus::Open, None))));
}

fn closed(gate: &mut EnrolledReader) {
    assert!(matches!(gate.poll(ADDRESS), Ok((PollStatus::Closed, None))));
}

fn invalid(gate: &mut EnrolledReader, address: u64) {
    match gate.poll(address) {
        Err(failure) if matches!(failure.status, PollStatus::Invalid) => {
            assert_eq!(failure.error.kind(), io::ErrorKind::InvalidData);
        }
        _ => panic!("the first invalid input must report InvalidData and retire"),
    }
    assert!(matches!(gate.poll(address), Ok((PollStatus::Closed, None))));
    assert!(matches!(gate.select(address), Decision::Wait));
}

fn notify(gate: &mut EnrolledReader, expected: bool) {
    match gate.poll(ADDRESS) {
        Ok((PollStatus::Open, Some(Notice { session: 0, accepted }))) => assert_eq!(accepted, expected),
        _ => panic!("one typed enrolled notice expected"),
    }
}

fn selected_splits() {
    let mut split_cases = 0;
    for bit in [false, true] {
        let bytes = record(ADDRESS, bit);
        for split in 1..bytes.len() {
            let (mut gate, mut writer) = enrolled();
            poll_open(&mut gate, ADDRESS); // Empty pipe still has a writer.
            writer.write_all(&bytes[..split]).unwrap();
            poll_open(&mut gate, ADDRESS);
            poll_open(&mut gate, ADDRESS); // WouldBlock preserves the prefix.
            assert!(matches!(gate.select(ADDRESS), Decision::Wait));
            writer.write_all(&bytes[split..]).unwrap();
            assert!(matches!(gate.select(ADDRESS), Decision::Wait)); // Only poll reads.
            poll_open(&mut gate, ADDRESS + 1); // Foreign poll leaves the queued suffix.
            notify(&mut gate, bit);
            poll_open(&mut gate, ADDRESS);
            assert!(matches!(gate.select(ADDRESS + 1), Decision::Wait));
            drop(writer);
            closed(&mut gate);
            assert!(matches!(gate.select(ADDRESS), Decision::Request(0, actual) if actual == bit));
            assert!(matches!(gate.select(ADDRESS), Decision::Wait));
            closed(&mut gate);
            split_cases += 1;
        }
    }
    println!("split_cases={split_cases} would_block=preserves_prefix foreign=no_read completed_eof=preserves_selection");
}

fn terminal_cases() {
    let (mut empty, writer) = enrolled();
    drop(writer);
    closed(&mut empty);
    assert!(matches!(empty.select(ADDRESS), Decision::Wait));

    let (mut partial, mut writer) = enrolled();
    writer.write_all(&record(ADDRESS, true)[..11]).unwrap();
    poll_open(&mut partial, ADDRESS);
    drop(writer);
    invalid(&mut partial, ADDRESS);

    let mut trailing = record(ADDRESS, true);
    trailing.push(b'x');
    for bytes in [record(ADDRESS + 1, true), b"not a canonical record".to_vec(), trailing] {
        let (mut gate, mut writer) = enrolled();
        writer.write_all(&bytes).unwrap();
        invalid(&mut gate, ADDRESS);
    }

    let (mut gate, mut writer) = enrolled();
    writer.write_all(&record(ADDRESS, true)).unwrap();
    gate.stop();
    closed(&mut gate);
    assert!(matches!(gate.select(ADDRESS), Decision::Wait));
    let (mut gate, mut writer) = enrolled();
    writer.write_all(&record(ADDRESS, false)).unwrap();
    notify(&mut gate, false);
    assert!(matches!(gate.select(ADDRESS), Decision::Request(0, false)));
    assert!(matches!(gate.select(ADDRESS), Decision::Wait));
    println!("empty_eof=closed truncated_eof=invalid malformed=invalid explicit_stop=closed fresh_refusal=one_shot");
}

fn read_budget_and_shape() {
    let (reader, mut writer) = pipe(NONBLOCK);
    // The harness alone keeps a passive observation alias. It reads only
    // after the enrolled reader retires, to locate the kernel read boundary.
    let mut witness = File::from(reader.try_clone().unwrap());
    let mut gate = EnrolledReader::new(ADDRESS, reader).unwrap();
    let payload: Vec<u8> = (0..96).collect();
    writer.write_all(&payload).unwrap();
    invalid(&mut gate, ADDRESS);
    let mut leftover = [0; 64];
    let n = witness.read(&mut leftover).unwrap();
    assert_eq!(&leftover[..n], &payload[64..]);
    drop(writer);

    let (blocking, _writer) = pipe(0);
    let (_reader, writer) = pipe(NONBLOCK);
    let regular = File::open("/proc/self/status").unwrap();
    for descriptor in [blocking, writer.into(), regular.into()] {
        let error = EnrolledReader::new(ADDRESS, descriptor).err().unwrap();
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }
    println!("one_read_bytes=64 kernel_tail=32 blocking_writer_regular=refused");
}

fn queued(reader: &OwnedFd) -> usize {
    let mut count = 0_i32;
    // FIONREAD returns the current pipe occupancy without consuming bytes.
    assert_eq!(unsafe { ioctl(reader.as_raw_fd(), FIONREAD, &mut count as *mut i32) }, 0);
    usize::try_from(count).unwrap()
}

fn tight_enrollment_budget() {
    let address = u64::MAX;
    let bytes = record(address, false);
    assert_eq!(bytes.len(), 50);
    let (reader, mut writer) = pipe(NONBLOCK);
    let observation = reader.try_clone().unwrap();
    let mut gate = EnrolledReader::new(address, reader).unwrap();
    let mut reads = 0;
    let mut returned = 0;
    for (index, byte) in bytes.iter().enumerate() {
        writer.write_all(std::slice::from_ref(byte)).unwrap();
        let before = queued(&observation);
        assert_eq!(before, 1);
        let poll = gate.poll(address);
        if index + 1 == bytes.len() {
            assert!(matches!(poll, Ok((PollStatus::Open, Some(Notice { session: 0, accepted: false })))));
        } else {
            assert!(matches!(poll, Ok((PollStatus::Open, None))));
        }
        let after = queued(&observation);
        assert_eq!(after, 0);
        reads += 1;
        returned += before - after;
    }
    assert!(matches!(gate.select(address), Decision::Request(0, false)));
    writer.write_all(&[b'x'; 64]).unwrap();
    let before = queued(&observation);
    assert_eq!(before, 64);
    invalid(&mut gate, address);
    let after = queued(&observation);
    assert_eq!(after, 0);
    reads += 1;
    returned += before - after;
    assert_eq!((reads, returned), (51, 114));
    println!("max_address_false_reads={reads} max_address_false_bytes={returned} notices=1 final_poll=invalid");
}

fn main() {
    selected_splits();
    terminal_cases();
    read_budget_and_shape();
    tight_enrollment_budget();
}
