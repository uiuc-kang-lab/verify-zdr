"""Bind the production generation cancellation predicate to the ARM64 Linux ppoll result."""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import re
import select
import shutil
import socket
import struct
import subprocess
import sys
import tempfile

from first_flight_client import wire
from first_flight_recv import SVC
from check_first_flight_recv import IMAGES
from test_binding import file_offset

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CALLBACK = 0xB0D48C
CALL = 0xB0D4B8
RETURN = 0xB0D4BC
POLL = 0xB89F0C
MASK = 0x2038


def little(machine, node):
    return [machine.a.extract(bit+7, bit, node) for bit in range(0, node.getBitvectorSize(), 8)]


def replay(image, mode, outcome, site="callback"):
    inline = site == "inline"
    s = wire.Wire(image, stack_bytes=672, sp_offset=512)
    callback = s.place("callback", 8)
    captured = s.place("borrow captured by producer", 8)
    stream = s.place("cancellation stream", 4)
    tls = s.place("musl thread", 208, True)
    s.words(callback, captured)
    s.words(captured, stream)
    fd = s.symbol("borrowed_descriptor", 7, 32)
    s.write(stream, little(s, fd))
    errno_before = s.symbol("previous_errno", 65, 32)
    s.write(tls+s.bv(36), little(s, errno_before))
    s.write(tls+s.bv(44), [0]*4)
    s.write(tls+s.bv(48), [int(mode == "direct")])
    s.reg(s.r.tpidr_el0, tls+s.bv(200))
    if inline:
        s.words(s.sp+s.bv(24), captured)
        s.put(x29=s.sp+s.bv(64))
        s.start(0xB0DE6C)
    else:
        s.put(x0=callback)
        s.start(CALLBACK)
    saved = {k: s.word(k) for k in ("sp", *(f"x{i}" for i in range(19, 30)))}
    if not inline:
        saved["x30"] = s.word("x30")
    s.until(0xB0DE90 if inline else CALL)
    pollfd = s.sp+s.bv(48) if inline else s.sp-s.bv(24)
    timeout = s.sp-s.bv(16 if inline else 48)
    s.args("poll arguments", pollfd, 1, 0)
    s.until(POLL)
    trap = SVC[mode]
    s.until(trap)
    if s.static(trap, 4, 5) != bytes.fromhex("010000d4"):
        raise ValueError("changed Linux SVC instruction")
    s.add("ppoll syscall number", s.word("x8"), 73)
    s.args("ppoll arguments", pollfd, 1, timeout, 0, 8, 0)
    s.bytes_at("pollfd initialized with captured descriptor", pollfd, little(s, fd)+[0, 32, 0, 0])
    s.bytes_at("zero timeout", timeout, bytes(16))

    # A normal Linux syscall return preserves userspace registers except x0.
    # ppoll may set the supplied revents. The zero timeout cannot lose time.
    revents = s.symbol("kernel_revents", 1 if outcome == "no_event" else 0x2000, 16)
    relevant = s.a.distinct(revents & s.bv(MASK, 16), s.bv(0, 16))
    if outcome in ("no_event", "event"):
        s.domain.append(relevant if outcome == "event" else s.a.lnot(relevant))
    succeeded = outcome in ("success", "no_event", "event")
    s.write(pollfd+s.bv(6), little(s, revents))
    if succeeded:
        raw = s.symbol("poll_ready_count", 1)
        s.domain.append(s.a.bvule(raw, s.bv(1)))
        errno_after = errno_before
    else:
        errno = s.symbol("linux_errno", 4 if outcome == "eintr" else 9)
        if outcome == "eintr":
            s.domain.append(s.a.equal(errno, s.bv(4)))
        else:
            s.domain.extend([s.a.bvuge(errno, s.bv(1)), s.a.bvule(errno, s.bv(4095)),
                             s.a.distinct(errno, s.bv(4))])
        raw = -errno
        errno_after = s.a.extract(31, 0, errno)
    s.put(x0=raw)
    s.start(trap+4)
    s.until(0xB0DE94 if inline else RETURN)
    s.add("C return from linked poll", s.word("w0"),
          s.a.extract(31, 0, raw) if succeeded else s.bv(0xffffffff, 32))
    s.bytes_at("errno after ppoll", tls+s.bv(36), little(s, errno_after))
    s.bytes_at("preserved descriptor and events", pollfd, little(s, fd)+[0, 32]+little(s, revents))
    if inline:
        end = s.until(0xB0DEA8, 0xB0DF54)
        if end != (0xB0DEA8 if outcome == "no_event" else 0xB0DF54):
            raise ValueError("wrong generation cancellation decision")
    else:
        s.until(0xB0D4D8)
        s.ins()
        s.add("callback returned to caller", s.word("pc"), saved["x30"])
        expected = s.a.ite(relevant, s.bv(1), s.bv(0)) if succeeded else s.bv(1)
        s.add("cancellation predicate", s.word("x0"), expected)
    for reg, value in saved.items():
        s.add("preserved "+reg, s.word(reg), value)
    allowed = {(tls.evaluate()+36, 4)} if not succeeded else set()
    stack_top = s.sp.evaluate()
    if inline:
        allowed.update({(stack_top+16, 8), (stack_top+48, 8)})
    for address, size in s.native_stores:
        if not stack_top-512 <= address < address+size <= stack_top and (address, size) not in allowed:
            raise ValueError(f"nonlocal userspace store in cancellation polling at {address-stack_top:+#x} size {size}")
    return s.result()


def native(work, elf, clang, lld, qemu, expected_hash):
    from embedding_vectors import build_linked_runner

    layout = json.loads((HERE/"generation-emission-layout.json").read_bytes())
    guest = build_linked_runner(elf, work, clang, lld, layout,
                                (HERE/"cancellation_poll.S").read_text(), expected_hash)
    stages = ["idle", "readable", "half_closed", "closed", "ignored_descriptor", "invalid_descriptor"]
    results = {}
    for cpu in ("max", "cortex-a53"):
        for mode in ("checked", "direct"):
            outside, inside = socket.socketpair()
            with outside, inside, subprocess.Popen([qemu, "-cpu", cpu, "-strace", guest],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                    pass_fds=(inside.fileno(),)) as proc:
                try:
                    proc.stdin.write(bytes([mode == "direct"]))
                    answers = []
                    for stage in stages:
                        if stage == "readable":
                            outside.sendall(b"x")
                        elif stage == "half_closed":
                            outside.shutdown(socket.SHUT_WR)
                        elif stage == "closed":
                            outside.close()
                        descriptor = {"ignored_descriptor": -1, "invalid_descriptor": 0x7fffffff}.get(stage, inside.fileno())
                        proc.stdin.write(struct.pack("<i", descriptor))
                        proc.stdin.flush()
                        if not select.select([proc.stdout], [], [], 15)[0]:
                            raise ValueError("cancellation poll fixture timed out")
                        answer = proc.stdout.read(1)
                        if len(answer) != 1:
                            raise ValueError("cancellation poll fixture ended early")
                        answers.append(answer[0])
                    output, trace = proc.communicate(timeout=10)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()
                if proc.returncode != 0 or output or answers != [0, 0, 1, 1, 0, 1]:
                    raise ValueError(f"wrong native cancellation sequence: {answers}")
                counts = [int(n) for n in re.findall(rb"\bppoll\([^\n]*?\) = (-?\d+)",trace)]
                if counts != [0, 0, 1, 1, 0, 1]:
                    raise ValueError(f"wrong observed Linux ppoll counts: {counts}")
                results[f"{cpu}/{mode}"] = dict(zip(stages, answers))
    return results


PREDECESSORS = {
    "generation-prefill-evidence.json": "a42cc28f27d5b44c19ae3455e93486e9a32104654d28374b51032daaaa276dc9",
    "generation-emission-evidence.json": "d6e23f3eb3f9dd6742cb946f3d69162b73c815bb26b7b5560c0766ec6a454b68",
}
CONTROLS = (
    ("wrong syscall", 0xB89F6C, "200980d2", "000980d2", "callback", "success", "ppoll syscall number"),
    ("ignore readiness after hangup", 0xB0D4C0, "09078452", "09078052", "callback", "success", "cancellation predicate"),
    ("skip cancellation in prefill", 0xB0DEA4, "88050035", "1f2003d5", "inline", "event", "wrong generation cancellation decision"),
    ("wrong timeout", 0xB0D4A8, "e2031f2a", "22008052", "callback", "success", "poll arguments"),
    ("wrong event request", 0xB0D49C, "08008452", "28008052", "callback", "success", "pollfd initialized"),
    ("wrong nfds", 0xB0DE78, "21008052", "41008052", "inline", "event", "poll arguments"),
    ("wrong sigset width", 0xB89F64, "050180d2", "850080d2", "callback", "success", "ppoll arguments"),
)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def verify(args):
    predecessors = {}
    for name, expected in PREDECESSORS.items():
        raw = (HERE/name).read_bytes()
        if sha(raw) != expected:
            raise ValueError("changed generation proof "+name)
        predecessors[name] = json.loads(raw)
    prefill, emission = predecessors.values()
    symbols = prefill["common_machine_results"]["symbols"]
    if emission["checked_result"]["bound_symbols"]["poll_cancel"] != symbols["poll_cancel"]["sha256"]:
        raise ValueError("different producer callback across generation proofs")
    profiles = {}
    for name, expected in IMAGES.items():
        elf = getattr(args, name)
        image = elf.read_bytes()
        if sha(image) != expected or any(r["images"][name]["elf_sha256"] != expected for r in predecessors.values()):
            raise ValueError("different selected service or generation proof")
        for key in ("poll_cancel", "poll", "generate"):
            row = symbols[key]
            offset = file_offset(image, int(row["pc"], 16))
            if sha(image[offset:offset+row["bytes"]]) != row["sha256"]:
                raise ValueError("different linked symbol "+key)
        paths = {}
        for site, outcomes in (("callback", ("success", "eintr", "other")),
                               ("inline", ("no_event", "event", "eintr", "other"))):
            for mode in SVC:
                for outcome in outcomes:
                    paths[f"{site}/{mode}/{outcome}"] = replay(image, mode, outcome, site)
        rejected = {}
        for label, pc, old, new, site, outcome, error in CONTROLS:
            pos = file_offset(image, pc)
            if image[pos:pos+4] != bytes.fromhex(old):
                raise ValueError("changed control source "+label)
            changed = image[:pos]+bytes.fromhex(new)+image[pos+4:]
            try:
                replay(changed, "checked", outcome, site)
            except ValueError as ex:
                if error not in str(ex):
                    raise ValueError(f"wrong failure for {label}: {ex}") from ex
            else:
                raise ValueError("accepted control "+label)
            rejected[label] = {"pc": hex(pc), "detected": error}
        with tempfile.TemporaryDirectory() as tmp:
            runtime = native(Path(tmp), elf, args.clang, args.lld, args.qemu, expected)
        profiles[name] = {"elf_sha256":expected, "paths":paths, "rejected_controls":rejected, "executed":runtime}
    sources = {Path(m.__file__).resolve() for m in sys.modules.values()
               if getattr(m, "__file__", None) and Path(m.__file__).suffix == ".py"
               and Path(m.__file__).resolve().is_relative_to(ROOT)}
    sources.update((HERE.parent/"offer-wire/machine.py", HERE/"cancellation_poll.S", HERE/"generation-emission-layout.json"))
    return {"profiles": profiles, "syscall": 73, "requested_events": 0x2000, "cancel_mask": MASK,
            "predecessor_sha256": PREDECESSORS, "triton": version("triton-library"),
            "source_sha256": {str(p.relative_to(ROOT)):sha(p.read_bytes()) for p in sorted(sources)},
            "tools_sha256": {k:sha(Path(shutil.which(v) or v).read_bytes()) for k,v in
                             (("clang",args.clang),("lld",args.lld),("qemu",args.qemu))}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--clang", default="clang")
    p.add_argument("--lld", default="ld.lld")
    p.add_argument("--qemu", default="qemu-aarch64")
    print(json.dumps(verify(p.parse_args()), sort_keys=True, indent=2))
