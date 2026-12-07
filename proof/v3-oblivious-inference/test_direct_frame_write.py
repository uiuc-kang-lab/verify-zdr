"""Exercise the direct frame loop and Rust error conversion on Linux pipes."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from check_direct_frame_write import check_loop, negative_controls
from check_genuine_frame import DIRECT_CLIENT
from check_uniform_qualification import routine
from compare_response_decoder import Image


SOURCE = Path(__file__).with_name("direct_frame.rs").resolve()
FRAME = b"0123456789abcdef!"


def native_loop(binary):
    image = Image(binary, hashlib.sha256(binary.read_bytes()).hexdigest())
    body = routine(image, "v3_write_private_frame")
    costs = check_loop(body)
    negative_controls(body)
    start = min(body)
    return costs, image.data(".text", start, body[max(body)][0]-start)


def exercise(pinned=None):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        # Compile the same Rust adapter so WriteZero, InvalidData and OS errno
        # are distinguished at the public io::Result boundary.
        (root/"direct_frame.rs").write_bytes(SOURCE.read_bytes())
        program = root/"probe.rs"
        program.write_text('''mod direct_frame;
use direct_frame::FrameSink;
use std::{fs::File, io::ErrorKind, os::fd::FromRawFd};
fn main() {
    let mut pipe = unsafe {File::from_raw_fd(1)};
    let status = match pipe.write_fixed(b"0123456789abcdef!") {
        Ok(()) => 0,
        Err(error) => match error.kind() {
            ErrorKind::WriteZero => 40,
            ErrorKind::InvalidData => 41,
            _ => error.raw_os_error().unwrap_or(42),
        }
    };
    std::process::exit(status)
}
''')
        probe = root/"probe"
        subprocess.run(["rustc","--edition=2021","-O",program,"-o",probe],check=True)
        loop_cost, loop_bytes = native_loop(probe)
        if pinned is not None:
            if hashlib.sha256(pinned.read_bytes()).hexdigest() != DIRECT_CLIENT:
                raise ValueError("expected the enrolled direct framed client")
            if native_loop(pinned) != (loop_cost, loop_bytes):
                raise ValueError("pipe probe differs from the enrolled direct frame loop")
        if loop_cost != dict(through_first_syscall=3, complete=7, extra_eintr=6, extra_short=12):
            raise ValueError("different direct frame route counts")

        # Injected short returns transfer no data: the following actual write
        # must send just the indicated suffix. EINTR must retry the full frame.
        for injection, attempts, expected, status in (
                (None, [(0,17)], FRAME, 0),
                ("error=EINTR", [(0,"-1 EINTR"),(0,17)], FRAME, 0),
                ("retval=1", [(0,1),(1,16)], FRAME[1:], 0),
                ("retval=16", [(0,16),(16,1)], FRAME[16:], 0),
                ("retval=0", [(0,0)], b"", 40),
                ("error=EIO", [(0,"-1 EIO")], b"", 5),
                ("retval=18", [(0,18)], b"", 41)):
            trace = root/"trace"
            flags = ["-e", f"inject=write:{injection}:when=1"] if injection else []
            proc = subprocess.run(["strace","-qq","-e","trace=write","-o",trace,*flags,probe],
                                  capture_output=True,timeout=10)
            rows = trace.read_text().splitlines()
            if (proc.stdout,proc.stderr,proc.returncode) != (expected,b"",status) or len(rows) != len(attempts):
                raise ValueError(f"unexpected result for direct write {injection}: {rows}")
            for line,(offset,result) in zip(rows,attempts):
                data = FRAME[offset:].decode()
                if not re.fullmatch(rf'write\(1, "{data}", {len(data)}\)\s+= {result}(?: \([^)]*\))*',line):
                    raise ValueError(f"unexpected direct write attempt: {line}")
        read_fd, write_fd = os.pipe()
        os.close(read_fd)
        with os.fdopen(write_fd,"wb") as closed_pipe:
            proc = subprocess.run([probe], stdout=closed_pipe, stderr=subprocess.PIPE,timeout=10)
        if (proc.returncode,proc.stderr) != (32,b""):
            raise ValueError("direct closed pipe did not preserve EPIPE")


class DirectFrameWriteTest(unittest.TestCase):
    def test_linux_write_paths(self):
        exercise()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    exercise(parser.parse_args().binary)
