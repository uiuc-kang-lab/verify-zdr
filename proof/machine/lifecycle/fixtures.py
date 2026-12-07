"""Build a synthetic ARM64 guest carrying only execute and scripted leaf stubs."""

import hashlib
import struct
import subprocess
import tempfile
from pathlib import Path

from controller import CALLS, HOOK, require

BASE = 0xB00000
ENTRY = 0xB0BE7C
OP = {name: i for i, name in enumerate(CALLS.values(), 1)}
MASK = 2**64 - 1


def schedule():
    cases = []

    def event(op, result=0, x0=None, x1=None):
        mask = int(x0 is not None) + 2 * int(x1 is not None)
        return (OP[op], result & MASK, mask, x0 or 0, x1 or 0)

    def case(name, actions, status, warm=False):
        cases.append((name, actions, status, int(warm)))

    ok = [event("harden", 1)]
    probed = ok + [event("probe", 7), event("pid", 101)]
    worker = probed + [event("fork", 0)]
    ready = worker + [event("protect", 0, 1, 9), event("ppid", 101)]
    case("harden-fails", [event("harden", 0)], 1)
    case("probe-fails", ok + [event("probe", 0x200000013)], 1)
    case("guard-denied", worker + [event("protect", -1, 1, 9)], 1)
    case("parent-changed", worker + [event("protect", 0, 1, 9), event("ppid", 99)], 1)
    case("worker-success", ready + [event("session", 1)], 0)
    case("worker-error", ready + [event("session", 0)], 1)

    def teardown(result):
        return [event("reboot", result, 0x4321FEDC)] + [event("park")] * 3

    # status=2 marks intentional test cutoff at the third wake, before a
    # fourth park. A controller return must fail even if status happened to be 2.
    case(
        "fork-failed-returning-poweroff",
        probed + [event("fork", -1), event("drop")] + teardown(0),
        2,
    )
    parent = probed + [event("fork", 17), event("drop")]
    wait = lambda result: event("wait", result, 17, 0)
    stop = lambda result: event("kill", result, 17, 9)
    case("reaped", parent + [wait(17)] + teardown(-1), 2)
    case("zero-wait-failed-kill", parent + [wait(0), stop(-1)] + teardown(-1), 2)
    case("unexpected-other-pid", parent + [wait(18), stop(0)] + teardown(0), 2)
    case(
        "errno-EIO",
        parent + [wait(-1), event("errno", 5), stop(-1)] + teardown(-1),
        2,
        True,
    )
    case(
        "cold-EINTR-retry-EIO",
        parent
        + [
            wait(-1),
            event("errno", 4),
            event("sethook", 0, HOOK),
            wait(-1),
            event("errno", 5),
            stop(-1),
        ]
        + teardown(0),
        2,
    )
    case(
        "warm-repeated-EINTR",
        parent + [wait(-1), event("errno", 4)] * 4 + [wait(17)] + teardown(0),
        2,
        True,
    )
    return cases


def fixture_source(code):
    # The guest reads one public scenario letter, compares every observed call
    # with the next scripted event, and returns its result. No libc is linked.
    source = [
        '.section .text,"ax"',
        ".global _start",
        "_start:",
        """
        ldr x0, [sp, #16]
        ldrb w0, [x0]
        sub w0, w0, #65
        adr x1, index
        ldr x23, [x1, x0, lsl #3]
        ldp x24, x25, [x23], #16
        ldr x0, [x23], #8
        ldr x26, =0xbc1718
        cbz x0, 1f
        ldr x0, =0xbabef8
    1:  str x0, [x26]
        sub sp, sp, #16
        mov x0, sp
        mov w9, #2
        strb w9, [x0,#8]
        bl controller
        cmp x25, #2
        b.eq failed
        cmp x24, x23
        b.ne failed
        cmp w0, w25
        b.ne failed
        b passed
    dispatch:
        cmp x23, x24
        b.hs failed
        ldp x9, x10, [x23], #16
        ldp x11, x12, [x23], #16
        ldr x13, [x23], #8
        cmp x17, x9
        b.ne failed
        tbz x11, #0, 2f
        cmp x0, x12
        b.ne failed
    2:  tbz x11, #1, 3f
        cmp x1, x13
        b.ne failed
    3:  mov x0, x10
    """,
        f"""
        cmp x9, #{OP["sethook"]}
        b.ne 4f
        str x12, [x26]
    4:  cmp x9, #{OP["errno"]}
        b.ne 5f
        adr x0, errno_slot
        str w10, [x0]
    5:  cmp x9, #{OP["park"]}
        b.ne 6f
        cmp x23, x24
        b.ne 6f
        cmp x25, #2
        b.ne failed
        b passed
    6:  ret
    failed: mov w0, #77
        b leave
    passed: mov w0, wzr
    leave: mov x8, #94
        svc #0
        brk #0
        .ltorg
    """,
    ]
    segments = {
        ENTRY: (
            "controller:\n"
            + "\n".join(
                ".word " + hex(word[0]) for word in struct.iter_unpack("<I", code)
            )
        )
    }
    for addr, name in CALLS.items():
        segments[addr] = f"mov x17, #{OP[name]}\nb dispatch"
    for addr, body in sorted(segments.items()):
        source.extend((f".org {addr - BASE}", body))
    source.extend(
        (
            '.section .data,"aw"',
            ".org 0xa28",
            ".quad 0xbc1718",
            ".org 0x11718",
            ".quad 0",
            "errno_slot: .quad 0",
            "index:",
        )
    )
    cases = schedule()
    source.extend(f".quad script{i}" for i in range(len(cases)))
    for i, (_, events, status, warm) in enumerate(cases):
        source.extend((f"script{i}:", f".quad end{i},{status},{warm}"))
        for event in events:
            source.append(".quad " + ",".join(map(str, event)))
        source.append(f"end{i}:")
    return "\n".join(source) + "\n"


def run(code, clang, lld, qemu):
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        (work / "guest.s").write_text(fixture_source(code))
        (work / "guest.ld").write_text("""ENTRY(_start)
SECTIONS {
    . = 0xb00000; .text : { *(.text) }
    . = 0xbb0000; .data : { *(.data) }
}
""")
        subprocess.run(
            [clang, "--target=aarch64-linux-gnu", "-c", "guest.s", "-o", "guest.o"],
            cwd=work,
            check=True,
            timeout=30,
        )
        subprocess.run(
            [lld, "-m", "aarch64elf", "-T", "guest.ld", "guest.o", "-o", "guest"],
            cwd=work,
            check=True,
            timeout=30,
        )
        # Check the assembled ELF itself: exact unmodified controller, only one
        # SVC in RX (the guest exit), no foreign code or libc syscall wrappers.
        guest = (work / "guest").read_bytes()
        ph = struct.unpack_from("<Q", guest, 32)[0]
        step, count = struct.unpack_from("<HH", guest, 54)
        rx = [
            h
            for i in range(count)
            if (h := struct.unpack_from("<IIQQQQQQ", guest, ph + i * step))
            and h[:2] == (1, 5)
        ]
        require(len(rx) == 1 and rx[0][3] == BASE, "unexpected fixture mapping")
        h = rx[0]
        mapped = guest[h[2] : h[2] + h[5]]
        require(
            mapped[ENTRY - BASE : ENTRY - BASE + len(code)] == code,
            "fixture controller changed",
        )
        svc = [
            i * 4
            for i, (word,) in enumerate(struct.iter_unpack("<I", mapped))
            if word & 0xFFE0001F == 0xD4000001
        ]
        require(
            len(svc) == 1
            and mapped[svc[0] - 4 : svc[0] + 4] == bytes.fromhex("c80b80d2010000d4"),
            "unexpected guest syscall",
        )
        cases = schedule()
        for cpu in ("max", "cortex-a53"):
            for i, (name, _, _, _) in enumerate(cases):
                result = subprocess.run(
                    [qemu, "-cpu", cpu, "./guest", chr(65 + i)],
                    cwd=work,
                    timeout=15,
                    check=False,
                )
                require(result.returncode == 0, f"{cpu} fixture failed: {name}")
        return {
            "guest_sha256": hashlib.sha256(guest).hexdigest(),
            "cpus": ["max", "cortex-a53"],
            "cases": [case[0] for case in cases],
        }
