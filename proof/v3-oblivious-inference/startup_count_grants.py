"""Enforce count-only grants in the freshly exec'd enrolled x86-64 startup stub."""
import argparse
import ctypes
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import signal
import platform
import struct

from host_task_lifecycle import LIBC, SETOPTIONS, TRACEME, CONT, ptrace, require, start_counter

CLIENT_SHA256 = "f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be"
ENTRY = 0xa70cc0
# Each successor is the fall-through here except the last direct CALL.
ENCODINGS = tuple(bytes.fromhex(op) for op in (
    "31ed", "4989d1", "5e", "4889e2", "4883e4f0", "50", "54", "4531c0", "31c9",
    "488d3d15950000", "67e84fa92f00"))
PCS = [ENTRY]
for op in ENCODINGS[:-1]:
    PCS.append(PCS[-1]+len(op))
PCS.append(0xd6b630)
LIMIT = len(ENCODINGS)
FIXTURES = Path(__file__).with_name("native-gate-fixture")
TRACEEXEC = 4
OPTIONS = (1 << TRACEEXEC) | 1 | 0x100000  # TRACEEXEC, TRACESYSGOOD, EXITKILL
POLICY = {(): 2, (2,): 3, (2, 5): 1, (2, 5, 6): 5, (2, 5, 6, 11): 0}


def image_fd(path):
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC)
    try:
        with os.fdopen(os.dup(fd), "rb") as f:
            raw = f.read()
        require(sha256(raw).hexdigest() == CLIENT_SHA256 and raw[:6] == b"\x7fELF\x02\x01"
                and int.from_bytes(raw[24:32], "little") == ENTRY, "different framed client or ELF entry")
        phoff, = struct.unpack_from("<Q", raw, 32)
        entsize, count = struct.unpack_from("<HH", raw, 54)
        text = b"".join(ENCODINGS)
        segments = [struct.unpack_from("<IIQQQQQQ", raw, phoff+i*entsize) for i in range(count)]
        offset, = [off+ENTRY-start for kind, mode, off, start, _, size, _, _ in segments
                   if kind == 1 and mode == 5 and start <= ENTRY <= start+size-len(text)]
        require(raw[offset:offset+len(text)] == text and
                PCS[-2]+6+int.from_bytes(ENCODINGS[-1][-4:], "little", signed=True) == PCS[-1],
                "different startup instruction sequence")
        return fd
    except BaseException:
        os.close(fd)
        raise


def stop(child, signo, event=0):
    pid, status = os.waitpid(child, 0)
    require(pid == child and os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signo and
            status >> 16 == event, "unexpected traced task stop")


def ip(child):
    # RIP is the 17th word of x86-64 Linux user_regs_struct.
    ctypes.set_errno(0)
    value = LIBC.ptrace(3, child, ctypes.c_void_p(16*8), ctypes.c_void_p())  # PEEKUSER
    if value == -1 and ctypes.get_errno():
        raise OSError(ctypes.get_errno(), "startup RIP")
    return value


def quiesce(child, image):
    stop(child, signal.SIGSTOP)
    ptrace(SETOPTIONS, child, OPTIONS)
    ptrace(CONT, child)
    stop(child, signal.SIGTRAP, TRACEEXEC)
    require(os.path.samestat(os.stat(f"/proc/{child}/exe"), os.fstat(image)), "different executable after exec")
    with open(f"/proc/{child}/exe", "rb") as live:
        require(sha256(live.read()).hexdigest() == CLIENT_SHA256, "running executable changed")
    base = ip(child)-ENTRY
    require(base >= 0 and base % 4096 == 0, "invalid initial image placement")
    with open(f"/proc/{child}/mem", "rb", buffering=0) as mem:
        stub = b"".join(ENCODINGS)
        require(os.pread(mem.fileno(), len(stub), base+ENTRY) == stub, "different mapped startup code")
    # TRACEEXEC precedes syscall exit. Complete execveat while the child
    # still cannot retire its first userspace instruction.
    ptrace(24, child)  # PTRACE_SYSCALL
    stop(child, signal.SIGTRAP | 0x80)
    data = ctypes.create_string_buffer(88)
    n = LIBC.ptrace(0x420e, child, ctypes.c_void_p(len(data)), ctypes.cast(data, ctypes.c_void_p))
    require(n >= 33 and data.raw[0] == 2 and int.from_bytes(data.raw[4:8], "little") == 0xc000003e and
            data.raw[24:33] == bytes(9) and ip(child) == base+ENTRY, "unconfirmed successful exec syscall exit")
    return base


def finish_sample(fd, paused):
    try:
        fcntl.ioctl(fd, 0x2401, 0)  # PERF_EVENT_IOC_DISABLE
        data = os.read(fd, 24)
        require(len(data) == 24, "short hardware counter read")
        ticks, enabled, running = struct.unpack("=QQQ", data)
        if paused:
            require(ticks == 0 and running == enabled, "inactive counter control failed")
        else:
            require(running > 0 and running == enabled, "unavailable or multiplexed user counter")
        return [ticks, enabled, running]
    finally:
        os.close(fd)


def trap(child, code):
    stop(child, signal.SIGTRAP)
    info = ctypes.create_string_buffer(128)
    ptrace(0x4202, child, ctypes.addressof(info))
    require(struct.unpack_from("=iii", info.raw) == (signal.SIGTRAP, 0, code),
            "unexpected instruction trap code")


def hwbreak(child, index, value):
    # offsetof(struct user, u_debugreg) on Linux x86-64 is 848. Only an
    # execution comparator on our fresh child's verified next stop is armed.
    require(index in (0, 6, 7), "unexpected debug register")
    if LIBC.ptrace(6, child, ctypes.c_void_p(848+8*index), ctypes.c_void_p(value)) < 0:
        raise OSError(ctypes.get_errno(), "configure startup execution breakpoint")


def exercise(path, arm, policy, *, pmu=False, breakpoint=False):
    require(os.uname().machine == "x86_64" and arm in ("admitted", "refused"), "unqualified platform or fixture")
    require(type(policy) is dict and all(type(k) is tuple and type(v) is int and
            all(type(i) is int for i in k) for k,v in policy.items()), "need a count-only policy table")
    record = (FIXTURES/arm/"private.record").read_bytes()
    require(len(record) == 65, "invalid 65-byte input fixture")
    image = image_fd(path)
    inp, writer = os.pipe()
    child = None
    pidfd = None
    try:
        try:
            require(os.write(writer, record) == 65, "incomplete closed-pipe fixture")
        finally:
            os.close(writer)
        child = os.fork()
        if child == 0:
            try:
                os.dup2(inp, 0)
                os.close(inp)
                ptrace(TRACEME, 0)
                os.kill(os.getpid(), signal.SIGSTOP)
                os.execve(image, ["nitro-framed-client", "/opt/v3/policy.json", "127.0.0.1:1", "2"], {})
            finally:
                os._exit(120)
        pidfd = os.pidfd_open(child)
        base = quiesce(child, image)
        index = 0
        history = []
        samples = []
        paused = []
        while True:
            grant = policy.get(tuple(history))
            require(type(grant) is int and 0 <= grant <= LIMIT-index, "invalid public grant")
            if not grant:
                break
            if pmu:
                paused.append(finish_sample(start_counter(child), True))
            require(ip(child) == base+PCS[index], "unexpected instruction before grant")
            if breakpoint:
                hwbreak(child, 7, 0)
                hwbreak(child, 6, 0)
                hwbreak(child, 0, base+PCS[index+grant])
                hwbreak(child, 7, 1)
            fd = start_counter(child) if pmu else None
            try:
                if breakpoint:
                    ptrace(CONT, child)
                    trap(child, 4)  # TRAP_HWBKPT before the next instruction.
                    index += grant
                    require(ip(child) == base+PCS[index], "incorrect grant breakpoint")
                    hwbreak(child, 7, 0)
                for _ in range(0 if breakpoint else grant):
                    require(ip(child) == base+PCS[index], "unexpected instruction before step")
                    ptrace(9, child)  # PTRACE_SINGLESTEP
                    trap(child, 2)  # TRAP_TRACE after this instruction.
                    require(ip(child) == base+PCS[index+1], "step did not reach its single-instruction successor")
                    index += 1
            finally:
                if fd is not None:
                    samples.append(finish_sample(fd, False))
            history.append(index)
        require(os.read(inp, 65) == record, "startup consumed private bytes")
        return {"counts": history, "pmu": samples, "paused": paused}
    finally:
        if child:
            try:
                if pidfd is not None:
                    signal.pidfd_send_signal(pidfd, signal.SIGKILL)
                else:
                    os.kill(child, signal.SIGKILL)  # still our unreaped direct child
                os.waitpid(child, 0)
            except ProcessLookupError:
                pass
        if pidfd is not None:
            os.close(pidfd)
        os.close(inp)
        os.close(image)


POLICIES = {
    "adaptive": POLICY,
    "block": {(): LIMIT, (LIMIT,): 0},
    "units": {tuple(range(1, i+1)): int(i < LIMIT) for i in range(LIMIT+1)},
}


def collect(path, repeats):
    require(1 <= repeats <= 32, "use 1 to 32 fresh repetitions")
    rows = []
    for rep in range(repeats):
        for name, policy in POLICIES.items():
            for method in ("step", "breakpoint"):
                arms = ("admitted", "refused")
                for arm in (arms if rep % 2 == 0 else reversed(arms)):
                    observed = exercise(path, arm, policy, pmu=True, breakpoint=method=="breakpoint")
                    rows.append(dict(rep=rep, policy=name, arm=arm, method=method, **observed))
    return dict(schema=1, client=CLIENT_SHA256, kernel=platform.release(), repeats=repeats, rows=rows)


def validate(report, *, require_match=False):
    require(report["schema"] == 1 and report["client"] == CLIENT_SHA256, "different census identity")
    repeats = report["repeats"]
    require(type(repeats) is int and 1 <= repeats <= 32, "invalid repetitions")
    remaining = {(i,n,m,a) for i in range(repeats) for n in POLICIES
                 for m in ("step", "breakpoint") for a in ("admitted","refused")}
    mismatches = 0
    grants = 0
    for row in report["rows"]:
        key = (row["rep"],row["policy"],row["method"],row["arm"])
        require(key in remaining, "unexpected or repeated measurement")
        remaining.remove(key)
        policy = POLICIES[row["policy"]]
        counts = row["counts"]
        require(len(counts) == len(row["paused"]) == len(row["pmu"]), "incomplete counter series")
        history = []
        for count, parked, running in zip(counts,row["paused"],row["pmu"]):
            grant = policy.get(tuple(history))
            require(type(count) is int and grant and count == (history[-1] if history else 0)+grant,
                    "different count grant")
            for sample in (parked, running):
                require(len(sample)==3 and all(type(x) is int and x>=0 for x in sample)
                        and sample[1] == sample[2], "invalid or multiplexed counter")
            require(parked[0]==0 and running[1]>0, "counter control failed")
            mismatches += running[0] != grant
            grants += 1
            history.append(count)
        require(policy.get(tuple(history)) == 0, "incomplete public policy")
    require(not remaining, "missing measurements")
    require(not require_match or mismatches == 0, "PMU differs from retired instruction ordinal")
    return dict(fresh_execs=len(report["rows"]), grants=grants, pmu_mismatches=mismatches)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    opts = cli.add_mutually_exclusive_group(required=True)
    opts.add_argument("--client", type=Path)
    opts.add_argument("--replay", type=Path)
    cli.add_argument("--repeats", type=int, default=8)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--require-match", action="store_true")
    args = cli.parse_args()
    report = collect(args.client,args.repeats) if args.client else json.loads(args.replay.read_text())
    summary = validate(report, require_match=args.require_match)
    if args.output:
        args.output.write_text(json.dumps(report,separators=(",",":"))+"\n")
    print(json.dumps(summary))
