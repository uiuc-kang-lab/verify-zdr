//! Own the Linux descriptor that feeds the verified enrolled notice reader.
use std::fs::{self, File};
use std::io::{self, Read};
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::{FileTypeExt, MetadataExt};

pub use enrolled_reader::{enrolled_reader::PollStatus, prompt_gate::{Decision, Notice}};
use enrolled_reader::{enrolled_reader::{self as reader, Poll, READ_LIMIT}, wire_gate::WireGate};

const F_GETFL: std::ffi::c_int = 3;
const O_ACCMODE: std::ffi::c_int = 3;
const O_NONBLOCK: std::ffi::c_int = 0o4000;

unsafe extern "C" {
    fn fcntl(fd: std::ffi::c_int, cmd: std::ffi::c_int, ...) -> std::ffi::c_int;
}

pub struct ReadFailure {
    pub status: PollStatus,
    pub error: io::Error,
}

pub struct EnrolledReader {
    address: u64,
    reader: Option<File>,
    gate: WireGate,
}

impl EnrolledReader {
    /// Take ownership of the original dedicated pipe reader. The caller
    /// controls the writer and prevents changes through descriptor aliases.
    pub fn new(address: u64, descriptor: OwnedFd) -> io::Result<Self> {
        let reader = File::from(descriptor);
        check_reader(&reader)?;
        Ok(Self { address, reader: Some(reader), gate: WireGate::start(address) })
    }

    /// Poll only the current enrollment. This does not spend the stock request.
    pub fn poll(&mut self, address: u64) -> Result<(PollStatus, Option<Notice>), ReadFailure> {
        if address != self.address {
            return Ok((PollStatus::Open, None));
        }
        let Some(reader) = &mut self.reader else {
            return Ok((PollStatus::Closed, None));
        };
        let mut bytes = [0; READ_LIMIT];
        let (poll, error) = match reader.read(&mut bytes) {
            Ok(0) => (Poll::Eof, None),
            Ok(n) => (Poll::Bytes(&bytes[..n]), None),
            Err(error) if matches!(error.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => {
                (Poll::Wait, None)
            }
            Err(error) => (Poll::Failed, Some(error)),
        };
        let (status, notice) = reader::apply(&mut self.gate, poll);
        if !matches!(status, PollStatus::Open) {
            self.reader = None;
        }
        match error {
            Some(error) => Err(ReadFailure { status, error }),
            None if matches!(status, PollStatus::Invalid) => Err(ReadFailure {
                status,
                error: io::Error::new(io::ErrorKind::InvalidData, "invalid or truncated prompt record"),
            }),
            None => Ok((status, notice)),
        }
    }

    /// The original stock caller selects after consuming any published notice.
    pub fn select(&mut self, address: u64) -> Decision {
        reader::select(&mut self.gate, address)
    }

    pub fn stop(&mut self) {
        self.gate.stop();
        self.reader = None;
    }
}

fn check_reader(reader: &File) -> io::Result<()> {
    let fd = reader.as_raw_fd();
    let metadata = reader.metadata()?;
    let inode = metadata.ino();
    let name = fs::read_link(format!("/proc/self/fd/{fd}"))?;
    // F_GETFL reads flags for the owned descriptor and takes no variadic argument.
    let flags = unsafe { fcntl(fd, F_GETFL) };
    if flags < 0 {
        return Err(io::Error::last_os_error());
    }
    if fd <= 2
        || !metadata.file_type().is_fifo()
        || name.as_os_str() != format!("pipe:[{inode}]").as_str()
        || flags & O_ACCMODE != 0
        || flags & O_NONBLOCK == 0
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected a nonblocking anonymous prompt read end",
        ));
    }
    for standard in 0..=2 {
        match fs::metadata(format!("/proc/self/fd/{standard}")) {
            Ok(alias) if (alias.dev(), alias.ino()) == (metadata.dev(), inode) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "prompt pipe aliases standard I/O",
                ));
            }
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}
