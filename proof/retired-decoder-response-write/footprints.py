"""Indirect destination checks, including all short digest copy/clear paths."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM
from routes import assignments, expect, need, reg, sequence, width


def small_leaf(c, name, n):
    """Symbolic base zero stands for destination. Loads return opaque words;
    the offset and branch arithmetic only uses public lengths and pointers.
    """
    code = c[name]
    pc = code[0].address
    r = {"x0": 0, "x1": 10000 if name == "copy" else 0, "x2": n}
    written = set()
    k = 0
    visited = set()
    cmp = None

    def value(i, a):
        if a.type == ARM64_OP_IMM:
            return a.imm
        return r.get(reg(i, a).replace("w", "x"))

    while True:
        need(k not in visited, "unexpected loop in short memory leaf")
        visited.add(k)
        i = code[k]
        op = i.mnemonic
        a = i.operands
        nxt = k + 4
        if op == "ret":
            break
        if op in ("add", "lsr"):
            x, y = value(i, a[1]), value(i, a[2])
            need(x is not None and y is not None, "unknown leaf address arithmetic")
            r[reg(i, a[0])] = x + y if op == "add" else x >> y
        elif op == "cmp":
            cmp = (value(i, a[0]), value(i, a[1]))
        elif op in ("b.lo", "b.hi", "b.hs"):
            x, y = cmp
            if {"b.lo": x < y, "b.hi": x > y, "b.hs": x >= y}[op]:
                nxt = a[-1].imm - pc
        elif op in ("tbz", "tbnz", "cbz"):
            x = value(i, a[0])
            need(x is not None, "unknown leaf test")
            test = x == 0 if op == "cbz" else (((x >> a[1].imm) & 1) == (op == "tbnz"))
            if test:
                nxt = a[-1].imm - pc
        elif op.startswith(("ld", "st")):
            mem = next(o.mem for o in a if o.type == ARM64_OP_MEM)
            dest = r.get(i.reg_name(mem.base))
            index = r.get(i.reg_name(mem.index), None) if mem.index else 0
            need(
                dest is not None and index is not None and not i.writeback,
                "unknown leaf memory address",
            )
            start = dest + index + mem.disp
            if op.startswith("st"):
                written.update(range(start, start + width(i)))
            else:
                need(name == "copy", "unexpected read in clear")
                for o in a:
                    if o.type == ARM64_OP_MEM:
                        break
                    r[reg(i, o).replace("w", "x")] = None
        elif name == "clear" and op == "dup":
            need(i.op_str == "v0.16b, w1", "unexpected clear vector input")
        elif name == "clear" and op == "mov":
            need(i.op_str == "x1, v0.d[0]", "unexpected clear scalar input")
            r["x1"] = 0
        else:
            raise ValueError(f"unclassified short leaf {name} instruction {k:#x}")
        k = nxt
    need(written == set(range(n)), "short memory leaf exceeds or misses actual extent")
    return visited


def footprints(c):
    allowed = {}

    def stores(name, mapping):
        for k, (instruction, region) in mapping.items():
            expect(c, name, k, instruction)
            allowed[(name, k)] = region

    # Incoming X8 of nix's Result is the actual socket-wrapper SP. TLS access
    # is based on the current thread pointer, independent of caller data.
    for sock, nix, flags, pc in (
        ("socket_write", "nix_send", "#0x4000", 0xB0F5AC),
        ("socket_read", "nix_recv", "wzr", 0xB0F55C),
    ):
        sequence(
            c,
            sock,
            0,
            [
                "sub sp, sp, #0x20",
                "stp x29, x30, [sp, #0x10]",
                "add x29, sp, #0x10",
                "ldr w0, [x0]",
                "mov x8, sp",
                f"mov w3, {flags}",
                f"bl #{pc:#x}",
            ],
        )
        expect(c, nix, 0xC, "mov x19, x8")
        assignments(c, nix, "x19", [0xC, 0x24, 0x44])
        # Success and error arms restore X19 only after writing this result.
        expect(c, nix, 0x18, f"b.eq #{c[nix][0x30].address:#x}")
        expect(c, nix, 0x2C, "ret")
        expect(c, nix, 0x4C, "ret")
        stores(
            nix,
            {
                0x1C: ("str x0, [x19, #8]", "socket_result"),
                0x20: ("str wzr, [x19]", "socket_result"),
                0x40: ("stp w8, w0, [x19]", "socket_result"),
            },
        )
    sequence(c, "errno", 0, ["mrs x0, tpidr_el0", "sub x0, x0, #0xa4", "ret"])
    sequence(
        c, "sysret", 0x24, ["bl #0xb86804", "mov x1, x0", "neg w19, w19", "mov x0, #-1"]
    )
    stores("sysret", {0x34: ("str w19, [x1]", "thread_errno")})
    stores("set_functions", {8: ("str x0, [x8]", "global_error_table_slot")})

    # Exact reader-result pointer and receipt-body destination join the worker
    # register-to-memory transport in the pinned receipt decision proof.
    expect(c, "read", 0, "sub sp, sp, #0x60")
    expect(c, "read", 0x18, "add x29, sp, #0x10")
    for name, expected in (
        ("x19", [0x2C, 0xF8]),
        ("x20", [0x24, 0xF8]),
        ("x26", [0x38, 0x104]),
        ("x29", [0x18, 0x108]),
    ):
        assignments(c, "read", name, expected)
    sequence(
        c,
        "read",
        0x1C,
        [
            "mov x22, x4",
            "mov x23, x3",
            "mov x20, x2",
            "mov x21, x1",
            "mov x19, x0",
            "mov x24, xzr",
            "mov w25, #4",
            "sub x26, x29, #4",
            "stur wzr, [x29, #-4]",
        ],
    )
    stores(
        "read",
        {
            0xE0: ("str x24, [x19, #8]", "worker_frame_result"),
            0xEC: ("strb w8, [x19, #1]", "worker_frame_result"),
            0xF4: ("strb w8, [x19]", "worker_frame_result"),
        },
    )
    # With the frame induction, 0 <= i <= end, the SVC writes only to the
    # initial local 4-byte header or to the original caller's 32-byte receipt.
    sequence(
        c,
        "read",
        0x54,
        [
            "add x1, x26, x24",
            "sub x2, x25, x24",
            "mov x0, x21",
            "bl #0xb0f3d8",
            "bl #0xb13870",
        ],
    )
    sequence(
        c,
        "read",
        0xB4,
        [
            "add x1, x20, x22",
            "sub x2, x24, x22",
            "mov x0, x21",
            "bl #0xb0f3d8",
            "bl #0xb13870",
        ],
    )
    sequence(
        c,
        "write",
        0x60,
        [
            "add x1, x24, x22",
            "sub x2, x23, x22",
            "mov x0, x21",
            "bl #0xb0f42c",
            "bl #0xb13870",
        ],
    )
    sequence(
        c,
        "write",
        0xA4,
        [
            "add x1, x20, x22",
            "sub x2, x19, x22",
            "mov x0, x21",
            "bl #0xb0f42c",
            "bl #0xb13870",
        ],
    )
    # Both libc sockets traverse the same cancellation dispatcher. Their first
    # three numeric arguments end up in X0..X2 at both ordinary SYScall traps.
    for entry, target, nr in (("send", "sendto", 206), ("recv", "recvfrom", 207)):
        expect(c, entry, 8, f"b #{c[target][0].address:#x}")
        sequence(
            c,
            target,
            0x10,
            ["sxtw x1, w0", "mov x29, sp", "mov x3, x2", "sxtw x4, w6", "mov x2, x8"],
        )
        expect(c, target, 0, "mov x8, x1")
        expect(c, target, 0x2C, f"mov x0, #{nr:#x}")
        expect(c, target, 0x30, "bl #0xb8dab0")
    expect(c, "cp", 0, "b #0xb8de9c")
    expect(c, "cp_c", 0x10, "mov x19, x0")
    sequence(
        c,
        "cp_c",
        0x34,
        [
            "mov x6, x5",
            "add x0, x0, #0x2c",
            "mov x5, x4",
            "mov x4, x3",
            "mov x3, x2",
            "mov x2, x1",
            "mov x1, x19",
            "bl #0xb8e068",
        ],
    )
    sequence(
        c,
        "asm",
        0,
        [
            "ldr w0, [x0]",
            "cbnz w0, #0xb8e094",
            "mov x8, x1",
            "mov x0, x2",
            "mov x1, x3",
            "mov x2, x4",
            "mov x3, x5",
            "mov x4, x6",
            "mov x5, x7",
            "svc #0",
            "ret",
            "b #0xb8dda8",
        ],
    )
    sequence(
        c,
        "cp_c",
        0x84,
        [
            "mov x0, x1",
            "mov x8, x19",
            "mov x1, x2",
            "mov x2, x3",
            "mov x3, x4",
            "mov x4, x5",
            "mov x5, x6",
            "svc #0",
        ],
    )

    # The admitted all-length receipt digest contract binds each BL
    # argument; verify the actual key address instructions and all stores.
    expect(c, "digest", 0, "sub sp, sp, #0x160")
    expect(c, "digest", 0x28, "mov x19, x0")
    expect(c, "digest", 0x30, "mov x22, sp")
    expect(c, "digest", 0xC0, "ldrb w22, [sp, #0xd8]")
    assignments(c, "digest", "x19", [0x28, 0x14C])
    assignments(c, "digest", "x20", [0x24, 0x6C, 0x9C, 0x14C])
    assignments(c, "digest", "x22", [0x30, 0xC0, 0x150])
    sequence(c, "digest", 0x58, ["add x0, x22, #0x28", "b #0xb07e94"])
    expect(c, "digest", 0x64, "mov x0, sp")
    expect(c, "digest", 0x78, "bl #0xb4787c")
    expect(c, "digest", 0x7C, "add x0, x22, #0x28")
    expect(c, "digest", 0x88, "bl #0xb8d220")
    expect(c, "digest", 0x90, "add x9, sp, #0x70")
    expect(c, "digest", 0x9C, "add x20, x9, #0x28")
    expect(c, "digest", 0xC8, "add x8, x20, x22")
    sequence(
        c,
        "digest",
        0xE0,
        ["add x0, x8, #1", "eor x2, x22, #0x3f", "mov w1, wzr", "bl #0xb8d3b0"],
    )
    for k in (0xFC, 0x128):
        expect(c, "digest", k, "add x0, sp, #0x70")
    stores(
        "digest",
        {
            0xD8: ("strb w10, [x8]", "sha_padding"),
            0x148: ("stp q0, q1, [x19]", "worker_digest"),
        },
    )
    # The compressor reloads exactly the frame word where it saved X0.
    expect(c, "compress", 0x2C, "str x0, [sp]")
    expect(c, "compress", 0x1E94, "ldr x8, [sp]")
    assignments(c, "compress", "x8", [0x1E94], start=0x1E94)
    for k, i in c["compress"].items():
        if i.mnemonic.startswith("st"):
            m = next(o.mem for o in i.operands if o.type == ARM64_OP_MEM)
            if i.reg_name(m.base) == "sp" and k != 0x2C:
                need(
                    not m.index and not i.writeback and m.disp >= 8,
                    "SHA state-pointer slot overwritten",
                )
    stores(
        "compress",
        {
            k: (v, "sha_chaining_state")
            for k, v in zip(
                (0x1EA4, 0x1EAC, 0x1EB4, 0x1EBC),
                (
                    "stp w13, w15, [x8]",
                    "stp w14, w17, [x8, #8]",
                    "stp w12, w10, [x8, #0x10]",
                    "stp w9, w16, [x8, #0x18]",
                ),
            )
        },
    )
    coverage = {
        name: len(set.union(*(small_leaf(c, name, n) for n in range(64))))
        for name in ("copy", "clear")
    }
    return allowed, coverage
