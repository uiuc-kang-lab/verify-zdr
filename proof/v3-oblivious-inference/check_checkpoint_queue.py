"""Exercise the pinned notification simulator across a real Unix datagram queue cut."""
from contextlib import ExitStack
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import time

from check_prearmed_simulator import BINARY
from checkpoint_queue_observer import fill_queue


def wait_for_write(pid, expires):
    # The process is our child. Match x86-64 write(fd, buf, 1) to an actual
    # socket descriptor. No read of the buffer or of private memory is needed.
    proc = Path("/proc") / str(pid)
    while time.monotonic() < expires:
        fields = (proc/"syscall").read_text().split()
        if len(fields) >= 4 and fields[0] == "1" and int(fields[3], 16) == 1:
            fd = int(fields[1], 16)
            if os.readlink(proc/"fd"/str(fd)).startswith("socket:["):
                return fd
        time.sleep(.001)
    raise ValueError("child did not enter a one-byte socket write")


def drain(sock):
    records = []
    while True:
        try:
            records.append(sock.recv(2))
        except BlockingIOError:
            return records


def trial(binary, bit, stop):
    with tempfile.TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as observer, ExitStack() as writers:
        address = str(Path(tmp)/"observer.sock")
        observer.bind(address)
        observer.setblocking(False)
        count = fill_queue(address, writers)
        cutoff = time.monotonic_ns()+50_000_000
        with subprocess.Popen([binary,str(cutoff),address], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            try:
                child.stdin.write(bytes([bit]))
                child.stdin.flush()
                fd = wait_for_write(child.pid, time.monotonic()+5)
                if stop:
                    child.kill()
                elif observer.recv(2) != b"Q":
                    raise ValueError("queue head changed")
                stdout, stderr = child.communicate(timeout=3)
                pending = drain(observer)
                if stop:
                    expected = [b"Q"]*count
                else:
                    expected = [b"Q"]*(count-1) + [bytes([bit])]
                if pending != expected or child.returncode != (-9 if stop else 0) or stdout or stderr:
                    raise ValueError("unexpected queued notification across process exit")
                return dict(bit=bit, killed_before_space=stop, queued_before=count,
                            blocked_socket_fd=fd, notifications_after_exit=int(not stop))
            finally:
                if child.poll() is None:
                    child.kill()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("simulator",type=Path)
    binary = cli.parse_args().simulator.resolve()
    if hashlib.sha256(binary.read_bytes()).hexdigest() != BINARY:
        raise ValueError("different physical simulator")
    print(json.dumps(dict(simulator_sha256=BINARY, checks=[
        trial(binary,bit,stop) for bit in (0,1) for stop in (True,False)]),indent=2))
