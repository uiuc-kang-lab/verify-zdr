//! Own a qualified Linux pipe and supply only its actual read outcome.
use fixture::{enrolled_controller::{Disposition, Outcome, Read, Source}, enrolled_reader::PollStatus};
use std::fs::{self, File};
use std::io::{self, Read as _};
use std::os::fd::{AsRawFd, OwnedFd};
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use vstd::prelude::nat;

const F_GETFL: std::ffi::c_int = 3;
const O_ACCMODE: std::ffi::c_int = 3;
const O_NONBLOCK: std::ffi::c_int = 0o4000;

unsafe extern "C" {
    fn fcntl(fd: std::ffi::c_int, cmd: std::ffi::c_int, ...) -> std::ffi::c_int;
}

pub struct LinuxSource {
    reader: Option<File>,
    error: Option<io::Error>,
}

impl LinuxSource {
    /// The caller enforces custody of this original read end and its writer.
    pub fn new(descriptor: OwnedFd) -> io::Result<Self> {
        let reader = File::from(descriptor);
        check_reader(&reader)?;
        Ok(Self { reader: Some(reader), error: None })
    }

    /// After a checked ingress operation, release the descriptor on retirement.
    pub fn finish(&mut self, disposition: &Disposition) {
        if matches!(disposition, Disposition::Read(PollStatus::Closed | PollStatus::Invalid | PollStatus::Failed)) {
            self.reader = None;
        }
    }

    /// Preserve the original OS error through the typed Failed disposition.
    pub fn take_error(&mut self) -> Option<io::Error> {
        self.error.take()
    }
}

impl Source for LinuxSource {
    // Plain Rust sees the Verus trait slots, but the compiled ingress never calls them.
    fn calls(&self) -> nat { unreachable!("proof-only source call count") }
    fn next(&self) -> Outcome { unreachable!("proof-only source outcome") }

    fn read(&mut self, buffer: &mut [u8; 64]) -> Read {
        let Some(reader) = self.reader.as_mut() else {
            return Read::Eof;
        };
        match reader.read(buffer) {
            Ok(0) => Read::Eof,
            Ok(n) => Read::Data(n),
            Err(error) if matches!(error.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) => Read::Wait,
            Err(error) => {
                self.error = Some(error);
                Read::Failed
            }
        }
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
