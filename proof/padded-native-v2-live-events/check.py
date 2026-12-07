"""Check the live collector's operands and safe local Linux boundaries."""
import hashlib
import json
import lzma
import os
from pathlib import Path
import resource
import runpy
import signal
import socket

from capstone import CS_AC_WRITE
from capstone.x86_const import X86_OP_MEM, X86_REG_RSP

import collector
import linux
from event_source import LocalCompletion, PromptNotice

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NATIVE = HERE.parent / "padded-x86-nitro"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reject(action):
    try:
        action()
    except (ValueError, OSError):
        return
    raise ValueError("negative control accepted")


def check_approval(binary, checker):
    module = runpy.run_path(str(checker))
    ops = module["disassemble"](binary)
    source, destination = module["HANDSHAKE_OK"]
    branches = [pc for pc, op in ops.items() if destination in module["successors"](op)]
    if collector.APPROVED != destination or branches != [source]:
        raise ValueError("approval stop does not identify its successful edge")
    operands = {
        0x1CB631: ("mov", "dword ptr [rsp + 4], eax"),
        0x1CB6A9: ("lea", "rsi, [rsp + 4]"),
        0x1CB8E0: ("lea", "rsi, [rsp + 4]"),
    }
    for pc, expected in operands.items():
        if (ops[pc].mnemonic, ops[pc].op_str) != expected:
            raise ValueError("changed original stream descriptor operand")
    stores = [pc for pc, op in ops.items() if 0x1CB631 <= pc <= 0x1CB8F3 and any(
        arg.type == X86_OP_MEM and arg.access & CS_AC_WRITE and arg.mem.base == X86_REG_RSP
        and arg.mem.disp < 8 and arg.mem.disp + arg.size > 4 for arg in op.operands
    )]
    if stores != [0x1CB631]:
        raise ValueError("stream descriptor slot is overwritten in main")
    return hex(destination)


def check_breakpoints():
    sites = (0x7F0100010000, 0x7F0100020000, 0x7F0100030000, 0x7F0100040000)
    control = linux.enables(sites)
    if control != 0x55:
        raise ValueError("unexpected x86 local enable bits")
    for slot, pc in enumerate(sites):
        trap = (signal.SIGTRAP, linux.TRAP_HWBKPT, pc)
        hit = linux.X86_DR6_CLEAR | (1 << slot)
        linux.verify_breakpoint(trap, pc, hit, control, sites, sites)
        for params in (
            ((signal.SIGTRAP, -6, pc), pc, hit, control, sites, sites),
            ((signal.SIGTRAP, linux.TRAP_HWBKPT, pc + 1), pc, hit, control, sites, sites),
            (trap, pc, hit ^ 0xF, control, sites, sites),
            (trap, pc, hit | 0x4000, control, sites, sites),
            (trap, pc, hit, control | (1 << 16), sites, sites),
            (trap, pc, hit, control, sites[::-1], sites),
        ):
            reject(lambda: linux.verify_breakpoint(*params))
    return len(sites)


def check_pipes():
    public_r, public_w = os.pipe()
    private_r, private_w = os.pipe()
    try:
        collector.channels(public_w, private_w)
        reject(lambda: collector.channels(public_w, public_w))
        reject(lambda: collector.channels(public_r, private_w))
        reject(lambda: collector.channels(1, private_w))
        collector.publish(PromptNotice(12, False), public_w, private_w)
        collector.publish(LocalCompletion(13), public_w, private_w)
        public = os.read(public_r, 512)
        private = os.read(private_r, 512)
        if public != b'{"address":12,"accepted":false}\n' or private != b'{"address":13,"local_complete":true}\n':
            raise ValueError("wrong notice channels or record widths")
    finally:
        for fd in (public_r, public_w, private_r, private_w):
            os.close(fd)


def check_socket():
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as listener:
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        host, port = listener.getsockname()
        with socket.create_connection((host, port)) as connection:
            peer, _ = listener.accept()
            with peer:
                proc = Path("/proc/self")
                relay = collector.endpoint(f"{host}:{port}")
                local = collector.endpoint(f"{host}:{connection.getsockname()[1]}")
                original = collector.qualify_socket(proc, connection.fileno(), relay)
                if original != collector.socket_inode(proc, connection.fileno()):
                    raise ValueError("different live socket identity")
                reject(lambda: collector.qualify_socket(proc, connection.fileno(), local))
                reject(lambda: collector.qualify_socket(proc, peer.fileno(), relay))
                reject(lambda: collector.socket_inode(proc, 0))


def check_owned_child():
    # This fixture runs only the local shell, under the same initial ptrace
    # stop and sealed snapshot identity checks as the selected client.
    shell = Path("/bin/sh").read_bytes()
    executable = collector.snapshot("v2-tracer-test", shell)
    inherited_r, inherited_w = os.pipe()
    try:
        os.set_inheritable(inherited_w, True)
        pid = os.fork()
        if pid == 0:
            try:
                collector.close_child_fds(executable, executable)
                resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
                linux.ptrace(linux.TRACEME, 0)
                os.kill(os.getpid(), signal.SIGSTOP)
                os.execve(executable, ["sh", "-c", "kill -TRAP $$"], {})
            finally:
                os._exit(127)
        pidfd = os.pidfd_open(pid)
        try:
            linux.begin_exec(pid)
            proc = Path("/proc") / str(pid)
            if (proc / "fd" / str(inherited_w)).exists():
                raise ValueError("unneeded inherited pipe reached the child")
            mapped = collector.image_mapping(proc, executable)
            if mapped.hi <= mapped.lo:
                raise ValueError("empty executable mapping")
            replacement = collector.snapshot("distinct-v2-tracer-test", shell)
            try:
                reject(lambda: collector.image_mapping(proc, replacement))
            finally:
                os.close(replacement)
            linux.ptrace(linux.CONT, pid)
            status = linux.wait(pid)
            if not os.WIFSTOPPED(status) or os.WSTOPSIG(status) != signal.SIGTRAP:
                raise ValueError("failed to observe shell's self-sent trap")
            signo, cause, _ = linux.signal_info(pid)
            if signo != signal.SIGTRAP or cause == linux.TRAP_HWBKPT:
                raise ValueError("userspace signal misclassified as hardware")
            linux.ptrace(linux.CONT, pid, 0, signal.SIGTRAP)
            if linux.exit_status(linux.wait(pid)) != 128 + signal.SIGTRAP:
                raise ValueError("original signal was not delivered")
        finally:
            linux.terminate(pid, pidfd)
            os.close(pidfd)
    finally:
        os.close(inherited_r)
        os.close(inherited_w)
        os.close(executable)


def main():
    archive = NATIVE / "nitro-client-x86.xz"
    prompt = NATIVE / "prompt-acceptance-cut-evidence.json"
    native_checker = NATIVE / "prompt_acceptance_cut.py"
    binary = lzma.decompress(archive.read_bytes())
    qualification = json.loads(prompt.read_bytes())
    if (sha(binary) != collector.CLIENT or qualification["client_sha256"] != collector.CLIENT
            or qualification["inputs_sha256"][str(native_checker.relative_to(ROOT))] != sha(native_checker.read_bytes())):
        raise ValueError("different selected executable or prompt proof")
    approval = check_approval(binary, native_checker)
    slots = check_breakpoints()
    check_pipes()
    check_socket()
    check_owned_child()
    paths = [archive, prompt, native_checker, HERE / "collector.py", HERE / "linux.py",
             HERE / "check.py", ROOT / "tee/release/run_padded_v2.py",
             HERE.parent / "padded-native-v2-event-source/event_source.py"]
    return {
        "client_sha256": collector.CLIENT,
        "approved_stream_stop": approval,
        "checked_debug_slot_models": slots,
        "live_x86_client_trace": False,
        "host_kernel_checks": ["original traced exec and sealed mapping", "userspace SIGTRAP delivery",
                               "local stream and peer identity", "separate local notice pipes"],
        "inputs_sha256": {str(path.relative_to(ROOT)): sha(path.read_bytes()) for path in paths},
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
