"""Domination of real response-path instructions and their byte effects at RET."""

from capstone.arm64 import ARM64_OP_MEM
from check_writes import expect, require
from kv_lifetime_machine import register
from session_lifetime import frame_register, span_sets
from chat import SUFFIX, is_branch, store_width

PCS = {
    "set": 0xB41E90,
    "serve": 0xB0E054,
    "snow": 0xB42330,
    "aead": 0xB44A84,
    "final": 0xB45184,
    "soft": 0xB451C4,
    "stream_drop": 0xB43D40,
}
PANICS = {0xB95330, 0xB944C8, 0xB90D20}


def path(code, name, start, end):
    """Dominator computation restricted to local vertices on a path to end.
    Opaque ordinary BLs return by AAPCS64. External tail branches end a path.
    """
    ins = code[name]
    work, edges = [start], {}
    while work:
        k = work.pop()
        if k in edges:
            continue
        i = ins[k]
        op = i.mnemonic
        nxt = []
        if k != end and op != "ret":
            if op == "br":
                raise ValueError("unexpected indirect tail")
            if not is_branch(op) or op == "bl":
                if op != "bl" or i.operands[-1].imm not in PANICS:
                    nxt = [k + 4]
            else:
                dst = i.operands[-1].imm - PCS[name]
                if dst in ins:
                    nxt.append(dst)
                if op != "b":
                    nxt.append(k + 4)
        edges[k] = nxt
        work.extend(nxt)
    reverse = {k: set() for k in edges}
    for k, successors in edges.items():
        for target in successors:
            reverse[target].add(k)
    live, work = set(), [end]
    while work:
        k = work.pop()
        if k not in live:
            live.add(k)
            work.extend(reverse[k])
    require(start in live, "target cutpoint unreachable")
    dom = {k: ({k} if k == start else set(live)) for k in live}
    changed = True
    while changed:
        changed = False
        for k in sorted(live - {start}):
            new = {k} | set.intersection(*(dom[p] for p in reverse[k] & live))
            if new != dom[k]:
                changed = True
                dom[k] = new
    return live, dom[end]


def lines(code, name, offset, expected):
    for n, line in enumerate(expected):
        expect(code[name], offset + 4 * n, line)


def explicit_store(i, bases):
    mem = next(op.mem for op in i.operands if op.type == ARM64_OP_MEM)
    base = i.reg_name(mem.base)
    require(
        base in bases and not mem.index and not i.writeback,
        "unexpected cleanup destination",
    )
    lo = bases[base] + mem.disp
    size = store_width(i)
    return set(range(lo, lo + size))


def stable_sp(code, name, live, changes):
    actual = {k for k in live if frame_register(code[name][k], "sp")}
    require(actual == set(changes), f"{name} stack depth changed")


def no_writes(code, name, lo, hi, regs, active=None):
    for k in range(lo, hi, 4):
        if active is not None and k not in active:
            continue
        i = code[name][k]
        if i.mnemonic == "bl":
            continue  # checked AAPCS64 callee-saved registers; FP is X29.
        written = {i.reg_name(r) for r in i.regs_access()[1]}
        require(not (regs & written), f"{name} clobbers the bound pointer at {k:#x}")


def cipher(code):
    # The parent service/vtable checker ties the ML path and selected table
    # to this call. The caller's live stack coordinate C remains unchanged.
    expect(code["serve"], 0x264, "bl #0xb0b57c")
    active, required = path(code, "serve", 0x268, 0x310)
    stable_sp(code, "serve", active, [])
    for k, s in {
        0x2C0: "lsr x10, x23, #4",
        0x2C4: "cmp x10, #0xffe",
        0x2C8: "b.hi #0xb0e398",
        0x2D8: "ldp x22, x26, [x1, #0x108]",
        0x2EC: "ldr x8, [x26, #0x28]",
        0x304: "mov x5, x23",
        0x308: "mov x6, x24",
        0x310: "blr x8",
    }.items():
        require(k in required, "response bound or dispatch does not dominate seal")
        expect(code["serve"], k, s)
    no_writes(code, "serve", 0x2C0, 0x310, {"x23", "w23"})

    snow = code["snow"]
    active, sn = path(code, "snow", 0, 0x3B8)
    stable_sp(code, "snow", active, [0, 0x1C, 0x39C, 0x3B4])
    expect(snow, 0, "stp x29, x30, [sp, #-0x60]!")
    lines(code, "snow", 0x18, ["mov x29, sp", "sub sp, sp, #0x200", "mov x19, x5"])
    expect(snow, 0x44, "mov x20, x6")
    expect(snow, 0x220, "add x0, sp, #0x80")
    expect(snow, 0x238, "mov x4, x19")
    expect(snow, 0x2D0, "sub x8, x29, #0xc0")
    expect(snow, 0x2F4, "bl #0xb44a84")
    require(
        {0, 0x18, 0x1C, 0x20, 0x44, 0x220, 0x238, 0x2D0, 0x2F4} <= sn,
        "missing Snow argument path",
    )
    no_writes(code, "snow", 0x48, 0x2F8, {"x19", "w19", "x20", "w20", "fp", "x29"})
    no_writes(code, "snow", 0x224, 0x2F4, {"x0", "w0"})
    no_writes(code, "snow", 0x23C, 0x2F4, {"x4", "w4"})
    no_writes(code, "snow", 0x2D4, 0x2F4, {"x8", "w8"})
    # No calls lie between final setup of these caller-saved arguments and BL.
    require(
        not any(snow[k].mnemonic in ("bl", "blr") for k in range(0x224, 0x2F4, 4)),
        "unbound AEAD arguments across call",
    )
    p = -0x60 - 0x200
    a = p - 0xA0
    f = a - 0x50
    obj, result = p + 0x80, -0x60 - 0xC0
    ae = code["aead"]
    active, dom = path(code, "aead", 0, 0x238)
    stable_sp(code, "aead", active, [0, 0x234])
    expect(ae, 0, "sub sp, sp, #0xa0")
    expect(ae, 0x20, "mov x9, #0x3fffff0000")
    expect(ae, 0x2C, "movk x9, #0xffbf")
    lines(code, "aead", 0x30, ["cmp x4, x9", "b.ls #0xb44b30"])
    require(
        (0xFFE << 4) + 15 < (0x3FFFFF0000 | 0xFFBF),
        "service length outside normal AEAD edge",
    )
    lines(code, "aead", 0x24, ["mov x19, x0", "mov x20, x8"])
    no_writes(code, "aead", 0x2C, 0x21C, {"x19", "w19", "x20", "w20"}, active)

    # Six mandatory save pairs and three mandatory copy stores in AEAD;
    # two frame slots are intentionally omitted from this definite write set.
    def writes(name, offsets, mandatory, bases):
        result = set()
        for k in offsets:
            i = code[name][k]
            require(
                k in mandatory and i.mnemonic.startswith("st"),
                "missing dominating store",
            )
            result.update(explicit_store(i, bases))
        return result

    preserved = writes("aead", range(4, 0x1C, 4), dom, {"sp": a})
    copied = writes("aead", (0x1BC, 0x1C4, 0x1C8), dom, {"sp": a})
    lines(
        code,
        "aead",
        0x1B0,
        [
            "mov x0, sp",
            "ldr x8, [x19, #0x30]",
            "ldr q2, [x19, #0x20]",
            "str x8, [sp, #0x30]",
            "add x8, x20, #1",
            "stp q0, q1, [sp]",
            "str q2, [sp, #0x20]",
            "bl #0xb45184",
        ],
    )
    require(0x1CC in dom, "Poly1305 finalize bypass")
    fin = code["final"]
    live, fd = path(code, "final", 0, 0x34)
    stable_sp(code, "final", live, [0, 0x30])
    expect(fin, 0, "sub sp, sp, #0x50")
    expect(fin, 0x18, "mov x0, sp")
    expect(fin, 0x28, "bl #0xb451c4")
    require({0x18, 0x28} <= fd, "soft finalize bypass")
    extra_saved = writes("final", [4], fd, {"sp": f})
    local_copy = writes("final", (0x1C, 0x20, 0x24), fd, {"sp": f})
    lines(
        code, "final", 0x2C, ["ldp x29, x30, [sp, #0x40]", "add sp, sp, #0x50", "ret"]
    )
    no_writes(code, "final", 0x1C, 0x28, {"x0", "w0"})
    # Only leaf predecessor stores write the separate tag destination.
    so = code["soft"]
    require(
        all(
            not is_branch(i.mnemonic) and i.mnemonic not in ("br", "blr", "svc")
            for i in so.values()
            if i.mnemonic != "ret"
        )
        and [k for k, i in so.items() if i.mnemonic == "ret"] == [0x120],
        "unknown soft finalize path",
    )
    no_writes(code, "soft", 0, 0x120, {"x0", "w0", "x8", "w8"})
    require(
        {k for k, i in so.items() if i.mnemonic.startswith("st") and k < 0xE8}
        == {0xD4, 0xE4},
        "unexpected pre-clear store",
    )
    expect(so, 0xD4, "stp w10, w11, [x8]")
    expect(so, 0xE4, "stp w12, w9, [x8, #8]")
    zero = set()
    for k in range(0xE8, 0x120, 4):
        i = so[k]
        require(
            i.mnemonic == "str" and register(i, i.operands[0]) == "wzr",
            "finalizer did not write zero",
        )
        zero.update(explicit_store(i, {"x0": f}))
    require(
        zero == local_copy == set(range(f, f + 56)), "incomplete Poly1305 stack clear"
    )
    # Check every subsequent memory store and call through success RET. Stores
    # after the Poly clear may subtract addresses from the final zero set.
    lines(
        code, "aead", 0x1D0, ["add x0, x19, #0x38", "strb wzr, [x20]", "bl #0xb43d40"]
    )
    after = set(range(0x1D0, 0x23C, 4))
    require(active & after == after and after <= dom, "alternate AEAD cleanup edge")
    stores = {k for k in after if ae[k].mnemonic.startswith("st")}
    require(
        stores == {0x1D4, *range(0x1DC, 0x21C, 4)}, "unknown post-finalize AEAD store"
    )
    require(
        [
            k
            for k in sorted(after)
            if is_branch(ae[k].mnemonic) or ae[k].mnemonic in ("br", "blr")
        ]
        == [0x1D8],
        "unknown post-finalize AEAD call",
    )
    later = explicit_store(ae[0x1D4], {"x20": result})
    for k in range(0x1DC, 0x21C, 4):
        later.update(explicit_store(ae[k], {"x19": obj}))
    drop = code["stream_drop"]
    require(
        [k for k in sorted(drop) if drop[k].mnemonic == "ret"] == [0x104],
        "stream drop return",
    )
    for k in range(0, 0x104, 4):
        require(drop[k].mnemonic == "strb", "unknown stream drop effect")
        later.update(explicit_store(drop[k], {"x0": obj + 0x38}))
    zero -= later
    expect(ae, 0x238, "ret")
    # Outer successful path after AEAD: actual tag output is separated from C.
    lines(
        code,
        "snow",
        0x2F8,
        [
            "ldurb w8, [x29, #-0xc0]",
            "cbnz w8, #0xb42704",
            "ldur q0, [x26, #0xc1]",
            "cmp x21, #0xf",
            "str q0, [sp, #0x80]",
        ],
    )
    expect(snow, 0x38C, "b.ls #0xb42728")
    lines(
        code,
        "snow",
        0x390,
        [
            "ldr q0, [sp, #0x80]",
            "add x0, x19, #0x10",
            "str q0, [x20, x19]",
            "add sp, sp, #0x200",
        ],
    )
    expect(snow, 0x3B4, "ldp x29, x30, [sp], #0x60")
    expect(snow, 0x3B8, "ret")
    tail = sn & set(range(0x2F8, 0x3BC, 4))
    require(
        tail == set(range(0x2F8, 0x3BC, 4))
        and {k for k in tail if snow[k].mnemonic.startswith("st")}
        == {0x308, 0x398, *range(0x30C, 0x38C, 4)},
        "different successful Snow tail",
    )
    require(
        not any(snow[k].mnemonic in ("bl", "blr", "br", "svc") for k in tail),
        "unaccounted post-clear Snow effect",
    )
    zero -= explicit_store(snow[0x308], {"sp": p})
    strided = set()
    for k in range(0x30C, 0x38C, 4):
        i = snow[k]
        require(
            i.mnemonic == "strb" and register(i, i.operands[0]) == "wzr",
            "Snow byte is not zero",
        )
        strided.update(explicit_store(i, {"sp": p}))
    require(strided == set(range(p, p + 128, 4)), "incomplete strided Snow clear")
    zero |= strided
    touched = preserved | copied | extra_saved | local_copy | strided
    require(
        len(touched) == 256
        and len(zero) == 88
        and zero <= touched <= set(range(*SUFFIX)),
        "incorrect endpoint overwrite or last-writer classification",
    )
    return {
        "snow_sp": p,
        "aead_sp": a,
        "poly_wrapper_sp": f,
        "written": len(touched),
        "zero": len(zero),
        "aead_saves": span_sets(preserved),
        "aead_copy": span_sets(copied),
        "poly_wrapper_saves": span_sets(extra_saved),
        "poly_wrapper_zero": span_sets(local_copy),
        "snow_strided_zero": {"first": p, "step": 4, "count": 32},
        "unclassified_for_overwrite": 8168 - len(touched),
        "outside_zero_certificate": 8168 - len(zero),
        "cutpoint": "0xb0e368",
        "after_poly_stack_stores": span_sets(
            later | explicit_store(snow[0x308], {"sp": p})
        ),
    }


def through_write(code, worker, table):
    """Carry the response-provider return state into the worker's call to write."""
    import struct

    require(
        struct.unpack_from("<3Q", table, 32) == (PCS["set"], PCS["snow"], 0xB41EAC),
        "different response setter or cipher dispatch",
    )
    serve = code["serve"]
    expect(serve, 0, "sub sp, sp, #0xc0")
    expect(serve, 0x1C, "add x29, sp, #0x60")
    expect(serve, 0x2E0, "ldr x27, [x26, #0x20]")
    no_writes(code, "serve", 0x2E4, 0x328, {"x27", "w27", "x22", "w22"})
    live, dom = path(code, "serve", 0x314, 0x100)
    success = set(range(0x314, 0x344, 4)) | set(range(0xE4, 0x104, 4))
    require(live == dom == success, "different ordinary service-return cleanup path")
    expect(serve, 0x324, "mov x0, x22")
    expect(serve, 0x328, "blr x27")
    expect(serve, 0x340, "b #0xb0e138")
    expect(serve, 0xFC, "add sp, sp, #0xc0")
    expect(serve, 0x100, "ret")
    stable_sp(code, "serve", live, [0xFC])
    require(
        {k for k in live if serve[k].mnemonic in ("bl", "blr", "br", "svc")} == {0x328},
        "unexpected post-seal service callee",
    )
    stores = {k for k in live if serve[k].mnemonic.startswith("st")}
    require(
        stores == {0x318, 0x330, 0x338, 0x33C}, "unexpected post-seal service write"
    )
    # Stores use the current frame or the caller-owned, separated result.
    expect(serve, 0x318, "str x0, [sp, #0x28]")
    expect(serve, 0x330, "stur x25, [x29, #-0x20]")
    expect(serve, 0x338, "str x25, [x20, #8]")
    expect(serve, 0x33C, "strb wzr, [x20]")
    require(len(code["set"]) == 3, "unclassified setter effects")
    lines(code, "set", 0, ["ldp q0, q1, [x1]", "stp q0, q1, [x0]", "ret"])
    # The real worker supplies X8=SP+0x448, then branches on the low result
    # byte from serve. On its response length guard there are no intervening
    # stack writes, frame adjustments, or helper calls.
    worker_code = {"worker": worker}
    lines(
        worker_code,
        "worker",
        0,
        [
            "bl #0xb0e054",
            "ldrb w8, [sp, #0x448]",
            "cbz w8, #0xb05d08",
            "ldrb w0, [sp, #0x449]",
            "b #0xb05d38",
            "ldr x24, [sp, #0x450]",
            "mov w8, #0xf01b",
            "cmp x24, x8",
            "b.hs #0xb05e20",
            "ldr x0, [sp, #0x138]",
            "mov x1, x23",
            "mov x2, x24",
            "mov w3, #0xf01a",
            "bl #0xb06554",
        ],
    )
    return {
        "worker_ret_pc": "0xb05cf8",
        "worker_write_bl_pc": "0xb05d28",
        "write_entry": "0xb06554",
        "written_lower_bound": 256,
        "zero_lower_bound": 88,
        "unreached_write_length_failure_pc": "0xb05e20",
        "serve_frame_bytes": 192,
    }
