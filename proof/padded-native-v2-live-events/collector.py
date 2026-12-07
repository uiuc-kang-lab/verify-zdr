"""Run the signed V2 client with addressed Linux x86 execution notices."""
import argparse
import errno
import fcntl
import hashlib
import ipaddress
import json
import os
from pathlib import Path
import platform
import re
import signal
import stat
import sys

import linux

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "padded-native-v2-event-source"))
sys.path.insert(0, str(ROOT / "tee/release"))
from event_source import (EventSource, Launch, LocalCompletion, Mapping,
                          PAGE, PROMPT, PromptNotice, Stop, load_bias)
from run_padded_v2 import CLIENT, CLIENT_BYTES, POLICY, snapshot, verify_signature

APPROVED = 0x1CB704


def identity(metadata):
    return metadata.st_dev, metadata.st_ino


def endpoint(relay):
    host, separator, port = relay.rpartition(":")
    if not separator or not port.isdecimal() or not 0 < int(port) < 65536:
        raise ValueError("relay must be a numeric IPv4 endpoint")
    address = ipaddress.IPv4Address(host)
    return f"{address.packed[::-1].hex().upper()}:{int(port):04X}"


def channels(prompt_fd, completion_fd):
    standard = {identity(os.fstat(fd)) for fd in (0, 1, 2)}
    seen = set(standard)
    for fd in (prompt_fd, completion_fd):
        metadata = os.fstat(fd)
        options = fcntl.fcntl(fd, fcntl.F_GETFL)
        if (fd <= 2 or identity(metadata) in seen or not stat.S_ISFIFO(metadata.st_mode)
                or os.readlink(f"/proc/self/fd/{fd}") != f"pipe:[{metadata.st_ino}]"
                or (options & os.O_ACCMODE) != os.O_WRONLY or options & os.O_NONBLOCK):
            raise ValueError("event channels require separate blocking pipe write ends")
        seen.add(identity(metadata))


def image_mapping(proc, executable):
    expected = os.fstat(executable)
    if identity((proc / "exe").stat()) != identity(expected):
        raise ValueError("different traced executable")
    device = os.major(expected.st_dev), os.minor(expected.st_dev)
    rows = []
    for line in (proc / "maps").read_text().splitlines():
        region, flags, offset, dev, inode, *_ = line.split(maxsplit=5)
        if (flags == "r-xp" and int(inode) == expected.st_ino
                and tuple(int(part, 16) for part in dev.split(":")) == device):
            lo, hi = (int(part, 16) for part in region.split("-"))
            rows.append(Mapping(lo, hi, int(offset, 16)))
    if len(rows) != 1:
        raise ValueError("expected one selected executable segment")
    return rows[0]


def socket_inode(proc, descriptor):
    match = re.fullmatch(r"socket:\[([1-9][0-9]*)\]", os.readlink(proc / "fd" / str(descriptor)))
    if match is None:
        raise ValueError("approved descriptor is not a socket")
    return int(match[1])


def qualify_socket(proc, descriptor, relay):
    inode = socket_inode(proc, descriptor)
    rows = [row.split() for row in (proc / "net/tcp").read_text().splitlines()[1:]]
    match = [row for row in rows if int(row[9]) == inode and row[2] == relay and row[3] != "0A"]
    if len(match) != 1:
        raise ValueError("approved stream is not connected to the enrolled relay")
    return inode


def publish(notice, prompt_fd, completion_fd):
    if isinstance(notice, PromptNotice):
        fd, item = prompt_fd, {"address": notice.address, "accepted": notice.accepted}
    elif isinstance(notice, LocalCompletion):
        fd, item = completion_fd, {"address": notice.address, "local_complete": True}
    else:
        raise ValueError("wrong trusted notice")
    wire = (json.dumps(item, separators=(",", ":")) + "\n").encode("ascii")
    if len(wire) > 512 or os.write(fd, wire) != len(wire):
        raise ValueError("event channel publication failed")


def trace(pid, binary, executable, address, relay, prompt_fd, completion_fd):
    linux.begin_exec(pid)
    proc = Path("/proc") / str(pid)
    mapped = image_mapping(proc, executable)
    bias = load_bias(binary, mapped)
    sites = (bias + APPROVED,)
    instance = object()
    source = None
    descriptor = None
    linux.arm(pid, sites)
    forward = 0
    while True:
        linux.ptrace(linux.CONT, pid, 0, forward)
        status = linux.wait(pid)
        forward = 0
        code = linux.exit_status(status)
        if code is not None:
            if source is not None:
                source.close()
            return code
        if not os.WIFSTOPPED(status):
            raise ValueError("unexpected client wait status")
        event = status >> 16
        signo = os.WSTOPSIG(status)
        if event:
            if event in (linux.FORK, linux.VFORK, linux.CLONE):
                linux.extra_child(pid)
            raise ValueError("unexpected creation or exec on the selected client")
        info = linux.signal_info(pid)
        if info[0] != signo:
            raise ValueError("unexpected stop signal")
        if signo != signal.SIGTRAP or info[1] != linux.TRAP_HWBKPT:
            forward = signo
            continue
        pc, sp = linux.instruction_pointer(pid, sites, info)
        if image_mapping(proc, executable) != mapped:
            raise ValueError("selected executable mapping changed")
        if source is None:
            descriptor = linux.approved_descriptor(pid, sp)
            inode = qualify_socket(proc, descriptor, relay)
            original = Launch(instance, address, pid, inode, mapped, POLICY)
            source = EventSource(binary, original)
        else:
            inode = socket_inode(proc, descriptor)
            notice = source.observe(Stop(instance, pid, pid, inode, pc, True))
            publish(notice, prompt_fd, completion_fd)
        sites = source.breakpoints()
        linux.arm(pid, sites)


def launch(client, policy, operator_key, relay, tokens, address, prompt_fd, completion_fd):
    if (sys.platform != "linux" or platform.machine() != "x86_64"
            or os.sysconf("SC_PAGESIZE") != PAGE):
        raise ValueError("the collector requires native Linux x86_64 with 4 KiB pages")
    if not 0 <= address < 1 << 64:
        raise ValueError("invalid session address")
    relay_key = endpoint(relay)
    channels(prompt_fd, completion_fd)
    signed = verify_signature(policy, operator_key)
    if hashlib.sha256(signed).hexdigest() != POLICY:
        raise ValueError("policy outside the qualified profile")
    with client.open("rb") as file:
        binary = file.read(CLIENT_BYTES + 1)
    if len(binary) != CLIENT_BYTES or hashlib.sha256(binary).hexdigest() != CLIENT:
        raise ValueError("client outside the qualified profile")
    executable = snapshot("v2-traced-client", binary)
    try:
        config = snapshot("v2-traced-policy", signed)
        try:
            return start_client(binary, executable, config, address, relay, relay_key,
                                tokens, prompt_fd, completion_fd)
        finally:
            os.close(config)
    finally:
        os.close(executable)


def start_client(binary, executable, config, address, relay, relay_key, tokens, prompt_fd, completion_fd):
    pid = os.fork()
    if pid == 0:
        try:
            close_child_fds(executable, config)
            linux.ptrace(linux.TRACEME, 0)
            os.kill(os.getpid(), signal.SIGSTOP)
            os.set_inheritable(config, True)
            os.execve(executable, ["nitro-client", f"/proc/self/fd/{config}", relay, tokens], {})
        finally:
            os._exit(127)
    try:
        pidfd = os.pidfd_open(pid)
    except OSError:
        # Our own unreaped child is still reserved to this parent.
        os.kill(pid, signal.SIGKILL)
        linux.wait(pid)
        raise
    try:
        return trace(pid, binary, executable, address, relay_key, prompt_fd, completion_fd)
    finally:
        linux.terminate(pid, pidfd)
        os.close(pidfd)


def close_child_fds(executable, config):
    allowed = {0, 1, 2, executable, config}
    for name in os.listdir("/proc/self/fd"):
        fd = int(name)
        if fd not in allowed:
            try:
                os.close(fd)
            except OSError as error:
                if error.errno != errno.EBADF:
                    raise


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("policy", type=Path)
    parser.add_argument("operator_key", type=Path)
    parser.add_argument("relay")
    parser.add_argument("tokens")
    parser.add_argument("address", type=int)
    parser.add_argument("--prompt-fd", type=int, required=True)
    parser.add_argument("--completion-fd", type=int, required=True)
    try:
        sys.exit(launch(**vars(parser.parse_args())))
    except OSError as error:
        # Kernel and peer-specific detail remains inside the trusted launcher.
        sys.exit("client event collection failed" if error.errno != errno.EINTR else "client event collection interrupted")
    except ValueError as error:
        sys.exit(str(error))
