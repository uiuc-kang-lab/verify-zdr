// This fixture sends fixed public test literals over local Unix-domain sockets.
use lifetime::lifetime_observer::{run, Limit, Milestone, Public, Record};
use std::fs::File;
use std::os::fd::OwnedFd;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream;

fn read(stream: &mut File, connection: u64, requested: usize) -> Record<Vec<u8>> {
    let mut public = vec![0; requested];
    let result = match stream.read(&mut public) {
        Ok(n) => {
            public.truncate(n);
            n as i64
        }
        Err(e) if e.kind() == ErrorKind::WouldBlock => {
            public.clear();
            -i64::from(e.raw_os_error().unwrap())
        }
        other => panic!("unexpected local fixture read {other:?}"),
    };
    Record::Observed(Public::Read {
        connection, requested: requested as u64, result, annotation: public,
    })
}

include!("native_paths.rs");

fn main() {
    let paths = checked_native_paths();
    for path in paths {
        let seen = run(11, usize::MAX, Limit, path);
        let (events, rule, terminal) = seen.results();
        assert!(events.is_empty() && !rule && !terminal);
    }
    println!("all extracted ordinary worker paths project to an open empty public prefix");
    let (owner, peer) = UnixStream::pair().unwrap();
    peer.set_nonblocking(true).unwrap();
    // Exercise POSIX read/write directly on this private socket pair.
    let mut owner=File::from(OwnedFd::from(owner));
    let mut peer=File::from(OwnedFd::from(peer));
    let duplicate = owner.try_clone().unwrap();
    let (unrelated, other_peer) = UnixStream::pair().unwrap();
    let mut other_peer=File::from(OwnedFd::from(other_peer));
    drop(unrelated);
    owner.write_all(b"public").unwrap();
    let mut records = vec![
        Record::Local(Milestone::DecoderReset), Record::Local(Milestone::WorkspaceDrop),
        read(&mut peer, 11, 0), read(&mut other_peer, 22, 1),
        Record::Local(Milestone::CloseAttempt),
    ];
    drop(owner);
    records.push(Record::Local(Milestone::CloseReturn));
    records.push(read(&mut peer, 11, 6));
    records.push(read(&mut peer, 11, 2)); // The remaining open reference delays EOF.
    records.push(Record::Local(Milestone::WorkerReturn));
    records.push(Record::Observed(Public::Other(b"public status".to_vec())));
    drop(duplicate);
    records.push(read(&mut peer, 11, 3));
    records.push(Record::Observed(Public::Other(b"after EOF".to_vec())));
    let observed = run(11, usize::MAX, Limit, records);
    let (seen, by_rule, eof) = observed.results();
    assert!(!by_rule && eof && seen.len() == 6);
    let mut read_sizes = Vec::new();
    for item in seen {
        match &item.token {
            Public::Read { result, annotation, .. } => {
                read_sizes.push((*result, item.terminal));
                if *result == 6 { assert_eq!(annotation, b"public"); }
            }
            Public::Other(data) => assert_eq!(data, b"public status"),
        }
    }
    assert_eq!(&read_sizes[..3], &[(0,false), (0,false), (6,false)]);
    assert!(read_sizes[3].0 < 0 && !read_sizes[3].1);
    assert_eq!(read_sizes[4], (0,true));
    println!("zero-length, other-connection EOF, queued bytes, EAGAIN, published exit and matched EOF");

    let seed: Vec<Record<Vec<u8>>> = [Milestone::CloseAttempt, Milestone::CloseReturn, Milestone::Park]
        .into_iter().map(Record::Local).collect();
    let unfinished = run(11, usize::MAX, Limit, seed);
    let (seen, by_rule, eof) = unfinished.results();
    assert!(seen.is_empty() && !by_rule && !eof);
    println!("internal cleanup and exhausted finite prefix remain open");

    let early = run(11, 1, Limit, vec![
        Record::Observed(Public::Other(b"first".to_vec())), read(&mut peer, 11, 1),
    ]);
    let (seen, by_rule, eof) = early.results();
    assert!(seen.len() == 1 && by_rule && !eof);
    println!("public rule can stop before a genuine matched EOF");
}
