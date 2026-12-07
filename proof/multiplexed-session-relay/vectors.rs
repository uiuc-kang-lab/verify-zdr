use relay::multiplexed_session_relay::Relay;
use std::{
    io::{Read, Write},
    net::Shutdown,
    os::unix::net::UnixStream,
    thread,
};

fn copy_pair(mut tcp: UnixStream, mut vsock: UnixStream) -> Result<(), Box<dyn std::error::Error>> {
    use std::io;
    // PRODUCTION_TWO_WAY_COPY
}

fn host_pair() -> (UnixStream, UnixStream, thread::JoinHandle<bool>) {
    let (client, tcp) = UnixStream::pair().unwrap();
    let (service, vsock) = UnixStream::pair().unwrap();
    (client, service, thread::spawn(move || copy_pair(tcp, vsock).is_ok()))
}

fn host() {
    let (mut client_a, mut service_a, a) = host_pair();
    let (mut client_b, mut service_b, b) = host_pair();
    let (mut client_c, mut service_c, c) = host_pair();
    let (mut client_d, mut service_d, d) = host_pair();
    for client in [&mut client_a, &mut client_b, &mut client_d] {
        client.write_all(b"same").unwrap();
    }
    client_b.write_all(b"BB").unwrap();
    client_a.write_all(b"AA").unwrap();
    client_d.write_all(b"AA").unwrap();
    for client in [&client_b, &client_c, &client_d, &client_a] {
        client.shutdown(Shutdown::Write).unwrap();
    }
    for (service, request) in [(&mut service_a, &b"sameAA"[..]), (&mut service_c, b""), (&mut service_b, b"sameBB"), (&mut service_d, b"sameAA")] {
        let mut observed = Vec::new();
        service.read_to_end(&mut observed).unwrap();
        assert_eq!(observed.as_slice(), request);
    }
    service_b.write_all(b"rrB").unwrap();
    service_a.write_all(b"rrA").unwrap();
    service_d.write_all(b"rrA").unwrap();
    for service in [&service_a, &service_c, &service_d, &service_b] {
        service.shutdown(Shutdown::Write).unwrap();
    }
    for (client, response) in [(&mut client_b, &b"rrB"[..]), (&mut client_a, b"rrA"), (&mut client_c, b""), (&mut client_d, b"rrA")] {
        let mut observed = Vec::new();
        client.read_to_end(&mut observed).unwrap();
        assert_eq!(observed.as_slice(), response);
    }
    for worker in [a, b, c, d] { assert!(worker.join().unwrap()); }
}

fn main() {
    let mut r = Relay::new();
    let mut dst = [0xef; 8];
    assert_eq!(r.receive(4, true, &mut dst, 5), 0);
    assert_eq!(r.send(4, true, b"aaaaZ", 3), 3);
    assert_eq!(r.send(5, true, b"aaaaZ", 3), 3);
    assert_eq!(r.send(4, false, b"reverse", 4), 4);
    assert_eq!(r.receive(5, true, &mut dst, 2), 2);
    assert_eq!(dst, [b'a', b'a', 0xef, 0xef, 0xef, 0xef, 0xef, 0xef]);
    assert_eq!(r.receive(4, true, &mut dst, 1), 1);
    assert_eq!(r.send(4, true, b"XY", usize::MAX), 2);
    assert_eq!(r.send(5, true, b"UV", 2), 2);
    assert_eq!(r.receive(4, false, &mut dst, usize::MAX), 4);
    assert_eq!(&dst[..4], b"reve");
    assert_eq!(r.receive(4, true, &mut dst, usize::MAX), 4);
    assert_eq!(&dst[..4], b"aaXY");
    assert_eq!(r.receive(5, true, &mut dst, usize::MAX), 3);
    assert_eq!(&dst[..3], b"aUV");
    assert_eq!(r.receive(5, false, &mut dst, usize::MAX), 0);
    assert_eq!(r.send(9, false, b"undelivered", 3), 3);
    assert_eq!(r.receive(9, false, &mut dst, 0), 0);
    assert_eq!(r.receive(9, false, &mut dst[..1], 3), 1);
    assert_eq!(dst[0], b'u');
    host();
    println!("{{\"fifo_connections\":3,\"host_relay_instances\":4,\"undelivered_bytes_at_stop\":2}}");
}
