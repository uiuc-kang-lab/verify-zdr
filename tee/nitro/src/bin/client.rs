//! Run on the trusted user's machine, never on the untrusted relay host.
use confined_nitro::{
    config::{ClientPolicy, MAX_INPUT},
    protocol,
};
use confined_tee::channel::ResponseStatus;
use std::{
    io::{Read, Write},
    net::TcpStream,
    os::fd::AsFd,
    time::Duration,
};
use zeroize::Zeroizing;

// Clone the descriptor, not its pathname: this retains the same open-file
// description (offset, append mode and sockets) without a global stdio read.
fn unbuffered(file: &impl AsFd) -> std::io::Result<std::fs::File> {
    Ok(file.as_fd().try_clone_to_owned()?.into())
}

struct PromptSource<R>(R);

impl<R: Read> confined_boundary::prompt::Source for PromptSource<R> {
    type Error = std::io::Error;

    fn read(&mut self, dst: &mut [u8]) -> confined_boundary::prompt::ReadStep<Self::Error> {
        use confined_boundary::prompt::ReadStep;
        match self.0.read(dst) {
            Ok(n) if n <= dst.len() => ReadStep::Bytes(n),
            Ok(_) => ReadStep::Error(std::io::Error::new(
                std::io::ErrorKind::InvalidData, "read exceeded the supplied slice",
            )),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => ReadStep::Interrupted,
            Err(e) => ReadStep::Error(e),
        }
    }
}

// Allocate the full bound before any plaintext is read. A growing Vec can
// leave an earlier prompt copy in an allocator block that Zeroizing never sees.
fn read_prompt(input: impl Read) -> std::io::Result<Zeroizing<Vec<u8>>> {
    let mut bytes = Zeroizing::new(vec![0; MAX_INPUT + 1]);
    let filled = confined_boundary::prompt::read_to_limit(&mut PromptSource(input), &mut bytes)?
        .ok_or_else(|| std::io::Error::other("input too large"))?;
    bytes.truncate(filled);
    Ok(bytes)
}

struct ClientOutput<W>(W);

impl<W: Write> confined_boundary::stdout::Sink for ClientOutput<W> {
    type Error = std::io::Error;

    fn write(&mut self, bytes: &[u8]) -> confined_boundary::stdout::WriteStep<Self::Error> {
        use confined_boundary::stdout::WriteStep;
        match self.0.write(bytes) {
            Ok(n) if n <= bytes.len() => WriteStep::Bytes(n),
            Ok(_) => WriteStep::Error(std::io::Error::new(
                std::io::ErrorKind::InvalidData, "write exceeded the supplied slice",
            )),
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => WriteStep::Interrupted,
            Err(e) => WriteStep::Error(e),
        }
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.0.flush()
    }
}

fn release_response<W: Write>(
    status: ResponseStatus,
    body: &[u8],
    open: impl FnOnce() -> std::io::Result<W>,
) -> std::io::Result<()> {
    use confined_boundary::stdout::{authorize, ReleaseError};
    let authorized = authorize(status == ResponseStatus::Complete, body)
        .ok_or_else(|| std::io::Error::other("enclave rejected/cancelled/failed request"))?;
    authorized
        .write_to(&mut ClientOutput(open()?))
        .map_err(|e| match e {
            ReleaseError::WriteZero => std::io::ErrorKind::WriteZero.into(),
            ReleaseError::Write(e) | ReleaseError::Flush(e) => e,
        })
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        return Err("usage: nitro-client POLICY.json RELAY:PORT MAX_NEW_TOKENS < prompt".into());
    }
    let policy_bytes = std::fs::read(&args[1])?;
    if policy_bytes.len() > 16384 {
        return Err("policy too large".into());
    }
    let config: ClientPolicy = serde_json::from_slice(&policy_bytes)?;
    let policy = config.policy()?;
    let tokens = args[3].parse()?;
    let mut stream = TcpStream::connect(&args[2])?;
    stream.set_read_timeout(Some(Duration::from_secs(1800)))?;
    stream.set_write_timeout(Some(Duration::from_secs(30)))?;
    let session = protocol::connect_nitro(
        &mut stream,
        &policy,
        Box::new(snow::resolvers::DefaultResolver),
    )?;
    // Do not read application input until the enclave is authenticated.
    // Stdin's global BufReader retains a separate plaintext copy. Read the
    // Unix descriptor as an unbuffered File instead; clients run on macOS/Linux.
    let input = read_prompt(unbuffered(&std::io::stdin())?)?;
    let body = protocol::encode_request(std::str::from_utf8(&input)?, tokens)
        .map_err(|_| "request rejected")?;
    drop(input);
    let response = protocol::request(&mut stream, session, &body)?;
    drop(body);
    release_response(response.status(), response.body(), || {
        unbuffered(&std::io::stdout())
    })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{self, ErrorKind};

    // Short reads and EINTR are realistic pipe behavior. Every supplied slice
    // must stay in the allocation first handed to Read; no old prompt buffer is
    // abandoned as the prompt grows.
    struct Fragmented {
        remaining: usize,
        base: Option<usize>,
        delivered: usize,
        interrupted: bool,
    }
    impl Read for Fragmented {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            let base = *self.base.get_or_insert(out.as_ptr() as usize);
            assert_eq!(out.as_ptr() as usize, base + self.delivered);
            assert_eq!(out.len(), MAX_INPUT + 1 - self.delivered);
            if !self.interrupted {
                self.interrupted = true;
                return Err(ErrorKind::Interrupted.into());
            }
            let n = self.remaining.min(out.len()).min(3);
            out[..n].fill(b'x');
            self.remaining -= n;
            self.delivered += n;
            Ok(n)
        }
    }
    #[test]
    fn input_never_reallocates_after_plaintext_arrives() {
        for len in [0, 1, 4097, MAX_INPUT] {
            let result = read_prompt(Fragmented {
                remaining: len,
                base: None,
                delivered: 0,
                interrupted: false,
            })
            .unwrap();
            assert_eq!(result.as_slice(), vec![b'x'; len]);
        }
    }
    #[test]
    fn oversized_input_is_rejected_at_the_first_extra_byte() {
        let mut input = io::Cursor::new(vec![b'x'; MAX_INPUT + 100]);
        assert!(read_prompt(&mut input).is_err());
        assert_eq!(input.position(), (MAX_INPUT + 1) as u64);
    }
    #[test]
    fn failure_after_partial_input_is_not_a_request() {
        struct Broken(bool);
        impl Read for Broken {
            fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
                if self.0 {
                    return Err(ErrorKind::BrokenPipe.into());
                }
                self.0 = true;
                out[..6].copy_from_slice(b"secret");
                Ok(6)
            }
        }
        assert_eq!(
            read_prompt(Broken(false)).unwrap_err().kind(),
            ErrorKind::BrokenPipe
        );
    }

    #[test]
    fn impossible_native_read_count_is_rejected() {
        struct Overreports;
        impl Read for Overreports {
            fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
                Ok(out.len() + 1)
            }
        }
        assert_eq!(read_prompt(Overreports).unwrap_err().kind(), ErrorKind::InvalidData);
    }

    #[derive(Default)]
    struct ScriptedOutput {
        steps: std::collections::VecDeque<io::Result<usize>>,
        bytes: Vec<u8>,
        flushes: usize,
        flush_error: Option<ErrorKind>,
    }

    impl Write for ScriptedOutput {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let n = self.steps.pop_front().expect("unexpected write")?;
            if n <= bytes.len() {
                self.bytes.extend_from_slice(&bytes[..n]);
            }
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            self.flushes += 1;
            match self.flush_error {
                Some(kind) => Err(kind.into()),
                None => Ok(()),
            }
        }
    }

    #[test]
    fn rejected_status_never_opens_stdout() {
        for status in [
            ResponseStatus::Rejected,
            ResponseStatus::Cancelled,
            ResponseStatus::Failed,
        ] {
            assert!(release_response::<Vec<u8>>(status, b"unreleased", || {
                panic!("stdout opened for a rejected status")
            })
            .is_err());
        }
    }

    #[test]
    fn completed_status_emits_each_byte_once_then_flushes() {
        let mut out = ScriptedOutput {
            steps: [Ok(2), Err(ErrorKind::Interrupted.into()), Ok(1), Ok(3)].into(),
            ..Default::default()
        };
        release_response(ResponseStatus::Complete, b"abcdef", || Ok(&mut out)).unwrap();
        assert_eq!((out.bytes.as_slice(), out.flushes), (&b"abcdef"[..], 1));
        let mut empty = ScriptedOutput::default();
        release_response(ResponseStatus::Complete, b"", || Ok(&mut empty)).unwrap();
        assert_eq!(empty.flushes, 1);
    }

    #[test]
    fn flush_failure_preserves_the_full_accepted_body_and_original_error() {
        for kind in [ErrorKind::BrokenPipe, ErrorKind::Interrupted] {
            let mut out = ScriptedOutput {
                steps: [Ok(3)].into(),
                flush_error: Some(kind),
                ..Default::default()
            };
            let err =
                release_response(ResponseStatus::Complete, b"abc", || Ok(&mut out)).unwrap_err();
            assert_eq!(err.kind(), kind);
            assert_eq!((out.bytes.as_slice(), out.flushes), (&b"abc"[..], 1));
        }
    }

    #[test]
    fn write_failure_keeps_only_the_accepted_prefix() {
        for (step, expected) in [
            (Ok(0), ErrorKind::WriteZero),
            (Ok(100), ErrorKind::InvalidData),
            (Err(ErrorKind::BrokenPipe.into()), ErrorKind::BrokenPipe),
        ] {
            let mut out = ScriptedOutput {
                steps: [Ok(2), step].into(),
                ..Default::default()
            };
            let err =
                release_response(ResponseStatus::Complete, b"abcdef", || Ok(&mut out)).unwrap_err();
            assert_eq!(err.kind(), expected);
            assert_eq!((out.bytes.as_slice(), out.flushes), (&b"ab"[..], 0));
        }
    }

    #[test]
    fn descriptor_clone_preserves_offset_and_append_behavior() {
        use std::io::{Seek, SeekFrom};
        let path = std::env::temp_dir().join(format!(
            "nitro-client-fd-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let mut original = std::fs::OpenOptions::new()
            .read(true)
            .append(true)
            .create_new(true)
            .open(&path)
            .unwrap();
        // Unlink immediately; the open descriptors retain the public fixture
        // and the file cannot be left behind if a later assertion fails.
        std::fs::remove_file(&path).unwrap();
        original.write_all(b"prefix").unwrap();
        original.seek(SeekFrom::Start(2)).unwrap();
        assert_eq!(
            read_prompt(unbuffered(&original).unwrap())
                .unwrap()
                .as_slice(),
            b"efix"
        );
        assert_eq!(original.stream_position().unwrap(), 6);
        original.seek(SeekFrom::Start(0)).unwrap();
        unbuffered(&original).unwrap().write_all(b"suffix").unwrap();
        original.seek(SeekFrom::Start(0)).unwrap();
        let mut actual = String::new();
        original.read_to_string(&mut actual).unwrap();
        assert_eq!(actual, "prefixsuffix");
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    if run().is_err() {
        eprintln!("nitro-client: request failed");
        std::process::exit(1);
    }
}
