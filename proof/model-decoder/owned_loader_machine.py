"""ARM64 transfer obligations for loading an owned artifact from a Linux file."""

from capstone.arm64 import ARM64_OP_IMM, ARM64_OP_MEM
from chat_format_cuts import bank, le, lt, same, stores
from first_max_machine import app, bv, eq, join
from kv_lifetime_machine import register, require
from owned_loader_errno import error_claims
from owned_loader_file import file_claims
from owned_loader_session import session_claims
from prefill_machine import Stack, narrow, plus, rd
from transport_seal_state import SealTrace, returned

LOAD, WRAPPER = 0xB0BA00, 0xB07780
ALLOC, CLEAR = 0xB414B4, 0xB41530
READ, STEP, SHA = 0xB6E970, 0xB41554, 0xB07E10
FREE = 0xB0F1D8


class LoaderTrace(SealTrace):
    def walk(self, stops, decisions=()):
        ins = self.program[self.pc]
        op, args = ins.mnemonic, ins.operands
        if op in ("ldrh", "ldurh"):
            mem = args[1]
            require(
                mem.type == ARM64_OP_MEM and not mem.mem.index and not ins.writeback,
                "halfword address",
            )
            base = ins.reg_name(mem.mem.base)
            addr = plus(self.get({"fp": "x29"}.get(base, base)), mem.mem.disp)
            self.put(
                register(ins, args[0]), app("(_ zero_extend 16)", self.read(addr, 16))
            )
        elif op == "cset":
            require(ins.op_str.endswith(", eq"), "unexpected condition for file result")
            self.put(
                register(ins, args[0]),
                app("ite", self.flags["eq"], bv(1, 32), bv(0, 32)),
            )
        elif op == "sxtw":
            self.put(
                register(ins, args[0]),
                app("(_ sign_extend 32)", self.get(register(ins, args[1]))),
            )
        elif op == "subs" and args[2].type == ARM64_OP_IMM:
            # The induction loops below use both the result and the zero flag.
            width = 64 if register(ins, args[0]).startswith("x") else 32
            left, right = self.get(register(ins, args[1])), bv(args[2].imm, width)
            self.put(register(ins, args[0]), app("bvsub", left, right))
            self.flags = {"eq": eq(left, right), "ne": app("distinct", left, right)}
        else:
            return super().walk(stops, decisions)
        require(not decisions, "unexpected conditional instruction")
        self.pc += 4
        return self


def restored(state, sp):
    return same(
        (state.sp, Stack(sp)),
        (state.ret, "r30"),
        *((state.x[i], f"r{i}") for i in range(19, 30)),
    )


def digest_byte(i):
    return narrow(f"digest_{i}", 8)


def post_bytes(state, base, size):
    """Reconstruct each public result byte from its actual little-endian stores."""
    result = {}
    # LDP/STP compute the second address relative to the first effective address.
    offsets = {
        plus(plus(base, i), step): i + step
        for i in range(size)
        for step in (0, 4, 8, 16)
    }
    for address, width, value in state.stores:
        if isinstance(address, Stack):
            continue
        where = offsets.get(address)
        require(
            where is not None and where + width // 8 <= size,
            f"store outside result: {address}/{width}",
        )
        for k in range(width // 8):
            result[where + k] = app(f"(_ extract {8 * k + 7} {8 * k})", value)
    return result


def claims(program):
    names = {
        "n",
        "maximum",
        "owner",
        "out",
        "reader",
        "expected",
        "offset",
        "count",
        "kind",
        "raw",
        "fd",
        "frame",
        "index",
    } | {f"r{i}" for i in range(31)}
    names.update(f"digest_{i}" for i in range(32))
    results = {}

    def check(label, state, pre="true", guard="true", **properties):
        names.update(state.fresh)
        path = join(*state.conditions)
        results[label + ".reachable"] = join(pre, path)
        results[label + ".route"] = join(pre, app("distinct", path, guard))
        for k, prop in properties.items():
            results[label + "." + k] = join(pre, path, app("not", prop))

    maximum = app("ite", lt("maximum", bv(2**63 - 1)), "maximum", bv(2**63 - 1))
    admitted = join(lt(bv(0), "n"), le("n", maximum))
    new = LoaderTrace(program, LOAD)
    new.sp = Stack(192)
    new.x[:4] = ["reader", "n", "maximum", "expected"]
    new.x[8] = "out"
    empty = new.at(LOAD).path({None}, [0xB0BA18])
    check(
        "empty",
        empty,
        guard=eq("n", bv(0)),
        error=stores(empty, [(plus("out", 8), 8, bv(0, 8)), ("out", 64, bv(-1))]),
        abi=restored(empty, 192),
    )
    limit = new.at(LOAD).path({None})
    check(
        "too_large",
        limit,
        guard=lt(maximum, "n"),
        error=stores(
            limit,
            [
                (plus("out", 16), 64, "n"),
                (plus("out", 24), 64, maximum),
                (plus("out", 8), 8, bv(1, 8)),
                ("out", 64, bv(-1)),
            ],
        ),
        abi=restored(limit, 192),
    )
    alloc = new.path({ALLOC}, [0xB0BA2C])
    check(
        "allocate",
        alloc,
        guard=admitted,
        args=bank(
            alloc, {0: "n", 8: Stack(8), 19: "reader", 22: "out", 23: "expected"}
        ),
    )

    # The successful zeroed allocator returns an exclusive mapped n-byte allocation.
    a = LoaderTrace(program, ALLOC)
    a.sp = Stack(48)
    a.x[0], a.x[8] = "n", "out"
    shim = a.path({0xB0F1E4})
    check("buffer.new", shim, admitted)
    request = returned(shim, 0xB414D4).path({0xB0F1E0})
    check(
        "buffer.alloc_zeroed", request, admitted, args=bank(request, {0: "n", 1: bv(1)})
    )
    success = returned(request, 0xB414E4)
    success.x[0] = "owner"
    success.path({None})
    check(
        "buffer.publish",
        success,
        admitted,
        app("distinct", "owner", bv(0)),
        fields=stores(
            success,
            [
                ("out", 64, "n"),
                (plus("out", 8), 64, "owner"),
                (plus("out", 16), 64, "n"),
            ],
        ),
        abi=restored(success, 48),
    )

    s = returned(alloc, 0xB0BA78)
    for i, v in ((8, "n"), (16, "owner"), (24, "n")):
        s.store(Stack(i), 64, v)
    head = s.path({0xB0BAA4})
    check(
        "fill.first",
        head,
        admitted,
        args=bank(head, {19: rd("reader", 64), 20: "n", 21: bv(0), 24: "owner"}),
    )
    # Induction cut at the top of every iteration. r is the count returned by
    # one Linux read. Only the returned prefix of the requested slice changes.
    start = head.at(0xB0BAA4)
    start.x[21] = "offset"
    guard = join(admitted, lt("offset", "n"))
    left = app("bvsub", "n", "offset")
    address = app("bvadd", "owner", "offset")
    syscall = start.path({READ})
    check(
        "fill.read",
        syscall,
        guard,
        args=bank(syscall, {0: rd("reader", 64), 1: address, 2: left}),
    )
    step = returned(syscall, 0xB0BAB4).path({STEP})
    check("fill.classify", step, guard, output=bank(step, {8: Stack(64)}))

    def classified(t, callsite, kind, count):
        before = returned(t, callsite)
        before.store(Stack(64), 8, bv(kind, 8))
        before.store(Stack(72), 64, count)
        return before

    progress = classified(step, 0xB0BABC, 0, "count")
    successful = join(guard, lt(bv(0), "count"), le("count", left))
    next_offset = app("bvadd", "offset", "count")
    more = progress.at(progress.pc).path({0xB0BAA4}, [0xB0BAD8])
    check(
        "fill.short",
        more,
        successful,
        lt("count", left),
        extent=join(
            eq(more.x[21], next_offset), lt("offset", more.x[21]), lt(more.x[21], "n")
        ),
        owner=bank(more, {20: "n", 24: "owner"}),
    )
    full = progress.at(progress.pc).path({0xB0BADC})
    check(
        "fill.complete", full, successful, eq("count", left), extent=eq(full.x[21], "n")
    )
    again = classified(step, 0xB0BABC, 1, "count").path({0xB0BAA4}, [0xB0BAC4])
    check(
        "fill.retry",
        again,
        guard,
        extent=bank(again, {20: "n", 21: "offset", 24: "owner"}),
    )
    eof = progress.at(progress.pc).path({CLEAR}, [0xB0BACC])
    check(
        "fill.truncated",
        eof,
        guard,
        eq("count", bv(0)),
        clear=bank(eof, {0: Stack(8), 20: bv(2)}),
    )
    failed = classified(step, 0xB0BABC, 2, "count")
    failed.store(Stack(65), 8, narrow("kind", 8))
    failed.path({CLEAR}, [0xB0BAC4, 0xB0BA98])
    check("fill.failed", failed, guard, clear=bank(failed, {0: Stack(8), 20: bv(4)}))
    probe = full.at(0xB0BADC).path({READ})
    check(
        "probe.read",
        probe,
        admitted,
        args=bank(probe, {0: rd("reader", 64), 1: Stack(32), 2: bv(1)}),
        fresh=eq(probe.read(Stack(32), 8), bv(0, 8)),
    )
    pstep = returned(probe, 0xB0BAEC).path({STEP})
    check("probe.classify", pstep, args=bank(pstep, {8: Stack(64)}))
    pretry = classified(pstep, 0xB0BAF4, 1, "count").path({0xB0BADC}, [0xB0BB04])
    check("probe.retry", pretry, wipe=eq(pretry.read(Stack(32), 8), bv(0, 8)))
    trailing = classified(pstep, 0xB0BAF4, 0, "count").path({CLEAR}, [0xB0BB0C])
    check(
        "probe.trailing",
        trailing,
        le("count", bv(1)),
        eq("count", bv(1)),
        clear=bank(trailing, {0: Stack(8), 19: bv(3)}),
    )
    error = classified(pstep, 0xB0BAF4, 2, "count")
    error.store(Stack(65), 8, narrow("kind", 8))
    error.path({CLEAR})
    check("probe.failed", error, clear=bank(error, {0: Stack(8), 19: bv(5)}))
    hash_call = classified(pstep, 0xB0BAF4, 0, "count").path(
        {SHA}, [0xB0BB0C, 0xB0BB20]
    )
    check(
        "probe.eof_hash",
        hash_call,
        le("count", bv(1)),
        eq("count", bv(0)),
        args=bank(hash_call, {0: Stack(32), 1: "owner", 2: "n"}),
        wipe=eq(hash_call.read(Stack(32), 8), bv(0, 8)),
    )

    compared = returned(hash_call, 0xB0BB88)
    expected = []
    for i in range(32):
        compared.store(Stack(32 + i), 8, digest_byte(i))
        expected.append(eq(digest_byte(i), rd(plus("expected", i), 8)))
    mismatch = [
        p
        for p in sorted(program)
        if 0xB0BB8C <= p < 0xB0BD90 and program[p].mnemonic == "b.ne"
    ]
    require(len(mismatch) == 32, "expected 32 possible digest rejection branches")
    for i, branch in enumerate(mismatch):
        reject = compared.at(compared.pc).path({CLEAR}, [branch])
        check(
            f"digest.reject_{i}",
            reject,
            guard=join(*expected[:i], app("not", expected[i])),
            args=bank(reject, {0: Stack(8), 22: "out"}),
        )
    accepted = compared.at(compared.pc).path({None})
    out = post_bytes(accepted, "out", 56)
    header = [
        app(f"(_ extract {k * 8 + 7} {k * 8})", v)
        for v in ("n", "owner", "n")
        for k in range(8)
    ]
    check(
        "digest.accept",
        accepted,
        guard=join(*expected),
        result=same(
            *zip(
                [out[i] for i in range(56)],
                header + [digest_byte(i) for i in range(32)],
            )
        ),
        abi=restored(accepted, 192),
    )
    # Every post-allocation error writes an error discriminant and wipes before release.
    reject_digest = compared.at(compared.pc).path({CLEAR}, [mismatch[0]])
    for label, state, branch, after, tag in (
        ("truncated", eof, 0xB0BB60, 0xB0BB78, 2),
        ("failed", failed, 0xB0BB60, 0xB0BB78, 4),
        ("trailing", trailing, 0xB0BB2C, 0xB0BB44, 3),
        ("probe_error", error, 0xB0BB2C, 0xB0BB44, 5),
        ("digest", reject_digest, 0xB0BDD8, None, 6),
    ):
        failed_return = returned(state, branch).path(
            {0xB0BDF4}, [after] if after else []
        )
        fields = post_bytes(failed_return, "out", 56)
        check(
            "discard." + label,
            failed_return,
            admitted,
            error=same(
                *[(fields[i], bv(255, 8)) for i in range(8)], (fields[8], bv(tag, 8))
            ),
            owned=bank(failed_return, {0: "owner", 8: "n"}),
        )

    # One generic index accounts for every iteration, including the last store before freeing.
    clear = LoaderTrace(program, CLEAR)
    clear.x[0] = Stack(8)
    clear.store(Stack(16), 64, "owner")
    clear.store(Stack(24), 64, "n")
    first = clear.path({0xB41540})
    check("wipe.clear_start", first, admitted, args=bank(first, {0: "owner", 1: "n"}))
    domain = join(admitted, lt("index", "n"))
    current = app("bvadd", "owner", "index")
    remaining = app("bvsub", "n", "index")
    additional = app("bvult", plus("index", 1), "n")
    for label, pc, counter, pointer, last_branch in (
        ("clear", 0xB41540, 1, 0, 0xB4154C),
        ("drop_length", 0xB0BDF8, 8, 9, 0xB0BE04),
    ):
        turn = LoaderTrace(program, pc)
        turn.x[counter], turn.x[pointer] = remaining, current
        for suffix, again in (("next", True), ("last", False)):
            t = turn.at(pc)
            # path() normally stops at the entry cut; execute its first instruction once.
            t.path({pc + 4})
            t.path({pc, last_branch + 4}, [last_branch] if again else [])
            check(
                "wipe." + label + "_" + suffix,
                t,
                domain,
                additional if again else app("not", additional),
                output=stores(t, [(current, 8, bv(0, 8))]),
                advances=bank(
                    t,
                    {
                        counter: app("bvsub", remaining, bv(1)),
                        pointer: plus(current, 1),
                    },
                ),
            )
    cap_loop = LoaderTrace(program, 0xB0BE18)
    cap_loop.x[0], cap_loop.x[1], cap_loop.x[8] = "owner", "n", "index"
    for label, again in (("next", True), ("last", False)):
        t = cap_loop.at(cap_loop.pc).path({0xB0BE1C})
        t.path({0xB0BE18, 0xB0BE2C}, [0xB0BE28] if again else [])
        check(
            "wipe.capacity_" + label,
            t,
            domain,
            additional if again else app("not", additional),
            output=stores(t, [(current, 8, bv(0, 8))]),
            next_index=eq(t.x[8], plus("index", 1)),
        )
    # Bridge the induction heads to the actual failure epilogue in the same frame.
    end = failed_return.at(0xB0BDF4).path({0xB0BDF8})
    check("wipe.drop_length_start", end, admitted, args=bank(end, {8: "n", 9: "owner"}))
    cap = end.at(0xB0BE08).path({0xB0BE18})
    check(
        "wipe.capacity_start",
        cap,
        admitted,
        args=bank(cap, {0: "owner", 1: "n", 8: bv(0)}),
    )
    freeing = cap.at(0xB0BE2C).path({FREE})
    check(
        "discard.free",
        freeing,
        admitted,
        args=bank(freeing, {0: "owner", 1: "n", 2: bv(1)}),
    )
    done = returned(freeing, 0xB0BE30).path({None})
    check("discard.return", done, admitted, abi=restored(done, 192))
    wrapper_claims(program, names, check)
    session_claims(program, LoaderTrace, digest_byte, names, check)
    file_claims(program, LoaderTrace, names, check)
    error_claims(program, LoaderTrace, names, check)
    return names, results


def wrapper_claims(program, names, check):
    # Public wrapper takes a File pointer and passes a reference to the same File
    # to the loader. Model the complete 56-byte Rust Result payload across the ABI.
    w = LoaderTrace(program, WRAPPER)
    w.sp = Stack(96)
    w.x[:4] = ["reader", "n", "maximum", "expected"]
    w.x[8] = "out"
    call = w.path({LOAD})
    check(
        "wrapper.load",
        call,
        args=bank(
            call, {0: Stack(88), 1: "n", 2: "maximum", 3: "expected", 8: Stack(8)}
        ),
        file=same((call.read(Stack(88), 64), "reader")),
    )
    good = returned(call, 0xB077A0)
    for i, v in ((8, "n"), (16, "owner"), (24, "n")):
        good.store(Stack(i), 64, v)
    for i in range(32):
        good.store(Stack(32 + i), 8, digest_byte(i))
    good.path({None})
    observed = post_bytes(good, "out", 56)
    value = [
        app(f"(_ extract {8 * i + 7} {8 * i})", v)
        for v in ("n", "owner", "n")
        for i in range(8)
    ]
    check(
        "wrapper.success",
        good,
        guard=app("distinct", "n", bv(-1)),
        result=same(
            *[
                (observed[i], b)
                for i, b in enumerate(value + [digest_byte(i) for i in range(32)])
            ]
        ),
        abi=restored(good, 96),
    )
    for label, input_tag, error_kind, branches, tag in (
        ("empty", 0, 0, [0xB0780C], 0),
        ("limit", 1, 0, [], 1),
        ("truncated", 2, 0, [0xB07808], 2),
        ("trailing", 3, 0, [0xB07808], 3),
        ("read_error", 4, None, [0xB077FC, 0xB07820, 0xB07838], 4),
        ("unexpected_eof", 4, 37, [0xB077FC, 0xB07820], 2),
        ("probe_error", 5, None, [0xB077FC, 0xB07828], 4),
        ("mismatch", 6, 0, [0xB077FC], 5),
    ):
        fail = returned(call, 0xB077A0)
        fail.store(Stack(8), 64, bv(-1))
        fail.store(Stack(16), 8, bv(input_tag, 8))
        fail.store(
            Stack(17), 8, narrow("kind", 8) if error_kind is None else bv(error_kind, 8)
        )
        fail.path({None}, [0xB077B4, *branches])
        obs = post_bytes(fail, "out", 56)
        expected_guard = (
            app("distinct", narrow("kind", 8), bv(37, 8))
            if label == "read_error"
            else "true"
        )
        check(
            "wrapper." + label,
            fail,
            guard=expected_guard,
            tag=eq(obs[8], bv(tag, 8)),
            discriminant=same(*[(obs[i], bv(255, 8)) for i in range(8)]),
            abi=restored(fail, 96),
        )
