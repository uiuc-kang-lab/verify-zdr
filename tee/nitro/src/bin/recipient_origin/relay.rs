//! Local TCP compatibility for the unchanged framed client. The public relay
//! carries only its Nitro offer, handshake and encrypted service packets.
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::os::fd::AsFd;
use std::thread::{self, JoinHandle};
use std::time::Duration;
use vsock::VsockStream;

const PARENT_CID: u32 = 3;
const SERVICE_RELAY_PORT: u32 = 5110;
const TIMEOUT: Duration = Duration::from_secs(240);

fn enable_loopback() -> io::Result<()> {
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    // SIOCGIFFLAGS and SIOCSIFFLAGS both take a live ifreq with a NUL-
    // terminated interface name. Preserve all flags other than IFF_UP.
    unsafe {
        let fd = libc::socket(libc::AF_INET, libc::SOCK_DGRAM | libc::SOCK_CLOEXEC, 0);
        if fd < 0 { return Err(io::Error::last_os_error()); }
        let sock = OwnedFd::from_raw_fd(fd);
        let mut req: libc::ifreq = std::mem::zeroed();
        req.ifr_name[0] = b'l' as libc::c_char;
        req.ifr_name[1] = b'o' as libc::c_char;
        if libc::ioctl(sock.as_raw_fd(), libc::SIOCGIFFLAGS, &mut req) != 0 {
            return Err(io::Error::last_os_error());
        }
        if req.ifr_ifru.ifru_flags & libc::IFF_UP as libc::c_short == 0 {
            req.ifr_ifru.ifru_flags |= libc::IFF_UP as libc::c_short;
            if libc::ioctl(sock.as_raw_fd(), libc::SIOCSIFFLAGS, &req) != 0 {
                return Err(io::Error::last_os_error());
            }
        }
    }
    Ok(())
}

fn exchange_offer(client: &mut (impl Read + Write), service: &mut (impl Read + Write)) -> io::Result<[u8; 32]> {
    let mut length = [0; 4];
    client.read_exact(&mut length)?;
    if u32::from_be_bytes(length) != 32 {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut challenge = [0; 32];
    client.read_exact(&mut challenge)?;
    service.write_all(&length)?;
    service.write_all(&challenge)?;
    service.flush()?;
    service.read_exact(&mut length)?;
    let size = u32::from_be_bytes(length) as usize;
    if !confined_nitro::recipient::SERVICE_OFFER_SIZES.contains(&size) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut offer = vec![0; size];
    service.read_exact(&mut offer)?;
    let digest = confined_nitro::recipient::service_offer_binding(&challenge, &offer)?;
    client.write_all(&length)?;
    client.write_all(&offer)?;
    client.flush()?;
    Ok(digest)
}

fn forward(mut client: TcpStream) -> io::Result<[u8; 32]> {
    let mut parent = VsockStream::connect_with_cid_port(PARENT_CID, SERVICE_RELAY_PORT)?;
    client.set_read_timeout(Some(TIMEOUT))?;
    client.set_write_timeout(Some(TIMEOUT))?;
    parent.set_read_timeout(Some(TIMEOUT))?;
    parent.set_write_timeout(Some(TIMEOUT))?;
    let digest = exchange_offer(&mut client, &mut parent)?;
    let mut request = client.try_clone()?;
    let mut upstream = parent.try_clone()?;
    thread::scope(|scope| {
        let sender = scope.spawn(move || {
            let result = io::copy(&mut request, &mut upstream);
            let _ = upstream.shutdown(Shutdown::Write);
            result
        });
        let result = io::copy(&mut parent, &mut client);
        let _ = client.shutdown(Shutdown::Write);
        sender.join().map_err(|_| io::Error::other("request relay stopped"))??;
        result.map(|_| digest)
    })
}

pub struct Relay {
    address: SocketAddr,
    task: JoinHandle<io::Result<[u8; 32]>>,
}

impl Relay {
    pub fn start() -> io::Result<Self> {
        enable_loopback()?;
        let listener = TcpListener::bind((std::net::Ipv4Addr::LOCALHOST, 0))?;
        let address = listener.local_addr()?;
        listener.set_nonblocking(true)?;
        let task = thread::spawn(move || {
            let deadline = super::pipeline::now()? + 30_000_000_000;
            loop {
                super::pipeline::wait_readable(listener.as_fd(), deadline)?;
                match listener.accept() {
                    Ok((client, _)) => return forward(client),
                    Err(e) if matches!(e.kind(), io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock) => continue,
                    Err(e) => return Err(e),
                }
            }
        });
        Ok(Self { address, task })
    }

    pub fn address(&self) -> SocketAddr { self.address }

    pub fn finish(self) -> io::Result<[u8; 32]> {
        self.task.join().map_err(|_| io::Error::other("service relay stopped"))?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::net::UnixStream;

    #[test]
    fn binds_exact_service_frames_and_preserves_next_flight() {
        let (mut client, mut client_relay) = UnixStream::pair().unwrap();
        let (mut service, mut service_relay) = UnixStream::pair().unwrap();
        let mut offer = vec![0x9b; 177];
        offer[176] = 0x87;
        let challenge = [0xbd; 32];
        let frame = [32u32.to_be_bytes().as_slice(), &challenge].concat();
        let reply = [177u32.to_be_bytes().as_slice(), offer.as_slice()].concat();
        client.write_all(&frame).unwrap();
        client.write_all(b"next").unwrap();
        service.write_all(&reply).unwrap();
        service.write_all(b"more").unwrap();
        let digest = exchange_offer(&mut client_relay, &mut service_relay).unwrap();
        assert_eq!(digest, confined_nitro::recipient::service_offer_binding(&challenge, &offer).unwrap());
        let mut got = vec![0; reply.len()];
        client.read_exact(&mut got).unwrap();
        assert_eq!(got, reply);
        let mut sent = [0; 36];
        service.read_exact(&mut sent).unwrap();
        assert_eq!(&sent[..], &frame);
        let mut flight = [0; 4];
        client_relay.read_exact(&mut flight).unwrap();
        assert_eq!(&flight, b"next");
        service_relay.read_exact(&mut flight).unwrap();
        assert_eq!(&flight, b"more");
    }

    #[test]
    fn rejects_incomplete_or_out_of_range_offer() {
        for (demand, sent) in [(176u32, 0usize), (12439, 0), (177, 176)] {
            let (mut client, mut client_relay) = UnixStream::pair().unwrap();
            let (mut service, mut service_relay) = UnixStream::pair().unwrap();
            client.write_all(&32u32.to_be_bytes()).unwrap();
            client.write_all(&[0; 32]).unwrap();
            service.write_all(&demand.to_be_bytes()).unwrap();
            service.write_all(&vec![0; sent]).unwrap();
            service.shutdown(Shutdown::Write).unwrap();
            assert!(exchange_offer(&mut client_relay, &mut service_relay).is_err());
        }
    }
}
