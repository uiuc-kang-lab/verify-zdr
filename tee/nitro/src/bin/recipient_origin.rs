//! Common measured origin and addressed recipient for the two public hardware
//! qualification cases. Only a challenge-bound NSM completion document leaves.
#[cfg(target_os = "linux")]
#[path = "recipient_origin/pipeline.rs"]
mod pipeline;
#[cfg(target_os = "linux")]
#[path = "recipient_origin/relay.rs"]
mod relay;

#[cfg(target_os = "linux")]
mod guest {
    use confined_nitro::recipient;
    use sha2::{Digest, Sha256};
    use std::io::{self, Read, Write};
    use std::os::fd::{AsFd, OwnedFd};
    use std::os::unix::net::UnixStream;
    use std::process::{Child, Command, Stdio};
    use std::time::Duration;
    use zeroize::Zeroizing;

    fn invalid() -> io::Error { io::Error::other("recipient qualification failed") }

    fn transaction(selector: u8) -> [u8; 32] {
        let mut digest = Sha256::new();
        digest.update(b"fv-zdr/recipient-slots/public-fixture/v1\0");
        digest.update([selector]);
        digest.finalize().into()
    }

    fn fixture_matches(selector: u8, slots: &[u8; recipient::SLOT_BYTES]) -> io::Result<()> {
        // The input and reference are paired in the measurement. There is no
        // API accepting a caller-provided expected answer. validate_slots has
        // checked all four buffers and their tails before invoking this check.
        let (first, second, prefix) = match selector {
            0 => (1u64, 2u64, [b'2', b' ', b'+']),
            1 => (0u64, 0u64, [0, 0, 0]),
            _ => return Err(invalid()),
        };
        let mut difference = u64::from((slots[0] ^ prefix[0]) | (slots[1120] ^ prefix[1])
            | (slots[1121] ^ prefix[2]));
        for (slot, expected) in slots.chunks_exact(1120).zip([first, second, 0, 0]) {
            let count = u64::from_le_bytes(slot[1088..1096].try_into().map_err(|_| invalid())?);
            difference |= count ^ expected;
        }
        // Materialize the entire mismatch word before exposing the result.
        if std::hint::black_box(difference) == 0 { Ok(()) } else { Err(invalid()) }
    }

    fn deadline(stream: &UnixStream) -> io::Result<()> {
        let timeout = Some(Duration::from_secs(480));
        stream.set_read_timeout(timeout)?;
        stream.set_write_timeout(timeout)
    }

    fn receive_in_child() -> io::Result<()> {
        let fd = io::stdin().as_fd().try_clone_to_owned()?;
        let mut channel = UnixStream::from(fd);
        channel.peer_addr()?;
        deadline(&channel)?;
        let mut epoch = Zeroizing::new([0u8; 32]);
        let mut selector = [0u8; 1];
        channel.read_exact(epoch.as_mut())?;
        channel.read_exact(&mut selector)?;
        let (origin, sink) = recipient::self_guest_policies()?;
        recipient::receive_guest(&mut channel, &sink.deployment, &origin, &epoch,
            |slots| fixture_matches(selector[0], slots))
    }

    struct RecipientProcess(Option<Child>);

    impl RecipientProcess {
        fn finish(mut self) -> io::Result<()> {
            let status = self.0.as_mut().ok_or_else(invalid)?.wait()?;
            self.0.take();
            if status.success() { Ok(()) } else { Err(invalid()) }
        }
    }

    impl Drop for RecipientProcess {
        fn drop(&mut self) {
            if let Some(child) = &mut self.0 {
                let _ = child.kill();
                let _ = child.wait();
            }
        }
    }

    fn qualify(selector: u8, challenge: &[u8; 32]) -> io::Result<Vec<u8>> {
        if selector > 1 { return Err(invalid()); }
        let (origin, sink) = recipient::self_guest_policies()?;
        let epoch = recipient::fresh_guest_epoch()?;
        let (mut private, peer) = UnixStream::pair()?;
        deadline(&private)?;
        let child = Command::new("/proc/self/exe")
            .arg("recipient-child")
            .env_clear()
            .stdin(Stdio::from(OwnedFd::from(peer)))
            .stdout(Stdio::null()).stderr(Stdio::null()).spawn()?;
        let recipient_child = RecipientProcess(Some(child));
        private.write_all(epoch.as_ref())?;
        private.write_all(&[selector])?;
        let (slots, service) = super::pipeline::acquire(selector)?;
        recipient::send_guest(&mut private, &sink, &origin.deployment, &epoch, &slots)?;
        drop(slots);
        drop(private);
        recipient_child.finish()?;
        recipient::completion_guest(challenge, &transaction(selector), &service)
    }

    pub fn run() -> io::Result<()> {
        let args: Vec<_> = std::env::args_os().skip(1).collect();
        if args.len() == 1 && args[0] == "recipient-child" { return receive_in_child(); }
        if !args.is_empty() { return Err(invalid()); }
        let listener = vsock::VsockListener::bind_with_cid_port(libc::VMADDR_CID_ANY, 5120)?;
        let (mut host, _) = listener.accept()?;
        host.set_read_timeout(Some(Duration::from_secs(30)))?;
        host.set_write_timeout(Some(Duration::from_secs(30)))?;
        let mut challenge = [0u8; 32];
        let mut selector = [0u8; 1];
        host.read_exact(&mut challenge)?;
        host.read_exact(&mut selector)?;
        let quote = qualify(selector[0], &challenge)?;
        if quote.is_empty() || quote.len() > 16384 { return Err(invalid()); }
        host.write_all(&(quote.len() as u32).to_be_bytes())?;
        host.write_all(&quote)?;
        host.shutdown(std::net::Shutdown::Write)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn fixture_identity_and_comparison() {
            assert_ne!(transaction(0), transaction(1));
            let mut slots = [0; recipient::SLOT_BYTES];
            assert!(fixture_matches(1,&slots).is_ok());
            assert!(fixture_matches(0,&slots).is_err());
            slots[0]=b'2';
            slots[1120..1122].copy_from_slice(b" +");
            slots[1088]=1;
            slots[1120+1088]=2;
            assert!(fixture_matches(0,&slots).is_ok());
            slots[2*1120+1088]=1;
            assert!(fixture_matches(0,&slots).is_err());
        }
    }
}

fn main() {
    #[cfg(target_os = "linux")]
    if guest::run().is_ok() { return; }
    std::process::exit(1);
}
