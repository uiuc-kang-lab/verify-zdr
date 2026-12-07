"""Exercise the physically clocked simulator with the bit supplied after expiration."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import socket
import subprocess
import tempfile
import time

from prearmed_trace import CREATE, SET, WIDTH

BINARY = "a1afebb3388597a7df1795ddba64b8290cdcea0d31257414e8f893f07928a08e"


def trial(binary, supplied):
    with tempfile.TemporaryDirectory() as directory, socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as receiver:
        root = Path(directory)
        path = root/"observer.sock"
        trace = root/"trace"
        receiver.bind(str(path))
        cutoff = time.monotonic_ns() + 50_000_000
        command = ["strace","-qq","-o",str(trace),"-e","trace=timerfd_create,timerfd_settime,read,sendto",
                   "-e","raw=read,sendto",str(binary),str(cutoff),str(path)]
        with subprocess.Popen(command,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
            try:
                until = time.monotonic()+5
                while time.monotonic()<until:
                    rows = trace.read_text().splitlines() if trace.exists() else []
                    creates = [m for r in rows if (m:=CREATE.fullmatch(r))]
                    arms = [m for r in rows if (m:=SET.fullmatch(r))]
                    if len(creates)==len(arms)==1 and creates[0][1]==arms[0][1]:
                        fd = int(creates[0][1])
                        read = re.compile(rf"read\({fd:#x}, 0x[0-9a-f]+, 0x8\)\s+= 0x8")
                        if any(read.fullmatch(r) for r in rows):
                            break
                    if child.poll() is not None:
                        raise ValueError("simulator exited before expiration")
                    time.sleep(.001)
                else:
                    raise ValueError("timer expiration read missing")
                target=int(arms[0][2])*10**9+int(arms[0][3])
                receiver.setblocking(False)
                try:
                    receiver.recv(2)
                except BlockingIOError:
                    pass
                else:
                    raise ValueError("notification preceded disclosure")
                before=time.monotonic_ns()
                stdout, stderr=child.communicate(supplied,timeout=3)
                if not cutoff<=target<cutoff+WIDTH or not target<=before or stdout:
                    raise ValueError("invalid simulated timer target or output")
                valid=supplied in (b"\x00",b"\x01")
                if valid:
                    if child.returncode or stderr or receiver.recv(2)!=supplied:
                        raise ValueError("incorrect simulated readiness")
                elif child.returncode==0:
                    raise ValueError("absent or malformed disclosure accepted")
                try:
                    receiver.recv(2)
                except BlockingIOError:
                    pass
                else:
                    raise ValueError("extra simulated datagram")
                return dict(input_hex=supplied.hex(),cutoff_ns=cutoff,target_ns=target,
                            bit_supplied_or_eof_ns=before,datagrams=int(valid))
            finally:
                if child.poll() is None:
                    child.kill()


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("simulator",type=Path)
    binary=cli.parse_args().simulator.resolve()
    digest=hashlib.sha256(binary.read_bytes()).hexdigest()
    if digest!=BINARY:
        raise ValueError("different physical simulator")
    print(json.dumps(dict(simulator_sha256=digest,
                          checks=[trial(binary, data) for data in (b"\x00",b"\x01",b"",b"\x02")]),indent=2))
