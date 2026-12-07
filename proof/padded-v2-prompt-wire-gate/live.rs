//! Trusted Linux ingress for the enrolled stock request gate.
use std::fs::{self, File};
use std::io::{self, Read};
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::{FileTypeExt, MetadataExt};

pub use prompt_wire_gate::prompt_gate::Decision;
use prompt_wire_gate::wire_gate::{Status, WireGate};

const READ_BUDGET: usize = 64;
const F_GETFL: std::ffi::c_int = 3;
const O_ACCMODE: std::ffi::c_int = 3;
const O_NONBLOCK: std::ffi::c_int = 0o4000;

unsafe extern "C" {
    fn fcntl(fd: std::ffi::c_int, cmd: std::ffi::c_int, ...) -> std::ffi::c_int;
}

pub struct PromptGate {
    address: u64,
    reader: Option<File>,
    gate: WireGate,
}

impl PromptGate {
    /// Takes ownership of the dedicated prompt reader for this enrollment.
    /// The caller holds writer custody and controls other aliases and file flags.
    pub fn new(address: u64, reader: OwnedFd) -> io::Result<Self> {
        let reader = File::from(reader);
        check_reader(&reader)?;
        Ok(Self {
            address,
            reader: Some(reader),
            gate: WireGate::start(address),
        })
    }

    /// Give the selected stock route at most one nonblocking read before its decision.
    /// The caller can process cancellation between invocations.
    pub fn select(&mut self, address: u64) -> io::Result<Decision> {
        if address != self.address {
            return Ok(Decision::Wait);
        }
        if let Some(reader) = &mut self.reader {
            let mut bytes = [0; READ_BUDGET];
            let status = match reader.read(&mut bytes) {
                Ok(0) => {
                    let partial = self.gate.has_partial();
                    self.reader = None;
                    let ended = self.gate.eof();
                    if !partial {
                        return Ok(self.gate.select(address));
                    }
                    ended
                }
                Ok(n) => self.gate.feed(&bytes[..n]),
                Err(error)
                    if matches!(
                        error.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                    ) =>
                {
                    Status::Pending
                }
                Err(error) => {
                    self.stop();
                    return Err(error);
                }
            };
            if matches!(status, Status::Stopped) {
                self.stop();
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid or truncated prompt record",
                ));
            }
        }
        Ok(self.gate.select(address))
    }

    /// Retire the gate and drop any unread prompt bytes.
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
