"""Resolve stable attention stack words in the retired scratch using actual prefix operands."""

from check_writes import expect, local, require

# isort: split
from capstone.arm64 import ARM64_OP_IMM
from check_large_zero import solve
from kv_lifetime_machine import register, width
from session_lifetime import frame_register
from transition import bv


def head_successors(ins, pc):
    graph = {}
    for k, i in ins.items():
        op = i.mnemonic
        if op == "ret" or op == "bl" and k != 0x174:
            graph[k] = []
        elif op == "b":
            graph[k] = [i.operands[0].imm - pc]
        elif op.startswith("b.") or op in ("cbnz", "cbz", "tbz", "tbnz"):
            graph[k] = [k + 4, i.operands[-1].imm - pc]
        else:
            graph[k] = [k + 4]

    def path(start, end, blocked):
        todo = [start]
        seen = set()
        while todo:
            k = todo.pop()
            if k in seen or k in blocked:
                continue
            if k == end:
                return True
            seen.add(k)
            todo.extend(graph.get(k, []))
        return False

    for k, v in {
        0x7C: "mov x6, xzr",
        0xAC: "str x11, [sp, #0x38]",
        0x148: "lsl x0, x6, #7",
        0x158: "str x0, [sp, #0x50]",
        0x170: "mov x21, x6",
        0x194: "mov x6, x21",
        0x1C4: "add x6, x6, #1",
        0x710: "ldr x8, [sp, #0x38]",
        0x714: "cmp x6, #0x10",
        0x71C: "mov w0, #0xff",
        0x720: "add x8, x8, #0x200",
        0x724: "str x8, [sp, #0x38]",
        0x728: f"b.ne #{hex(pc + 0x148)}",
    }.items():
        expect(ins, k, v)
    require(path(0x148, 0x728, set()), "normal head edge missing")
    for k in (0x158, 0x170, 0x174, 0x194, 0x1C4, 0x710, 0x714, 0x71C, 0x720, 0x724):
        require(
            not path(0x148, 0x728, {k}) and not path(k + 4, k, {0x148}),
            "rank/metadata transfer skipped or repeated within a head",
        )
    # Inspect every predecessor of the sole epilogue. All returns that
    # bypass the completed-head edge explicitly return 0, 2 or 3.
    require(
        {k for k, dests in graph.items() if 0x83C in dests}
        == {0x72C, 0x744, 0x770, 0x838},
        "unexpected final attention status predecessor",
    )
    for k, v in {
        0x72C: f"b #{hex(pc + 0x83C)}",
        0x740: "mov w0, #3",
        0x76C: "mov w0, wzr",
        0x838: "mov w0, #2",
        0x868: "ret",
    }.items():
        expect(ins, k, v)
    require(
        not any(
            frame_register(ins[k], "x0") or frame_register(ins[k], "w0")
            for k in range(0x83C, 0x868, 4)
        ),
        "restored status changed",
    )
    normal = {k for k in ins if path(0x148, k, {0x728}) and path(k, 0x728, {0x148})}
    writers = {
        k
        for k in normal
        if ins[k].mnemonic != "cmp"
        and (frame_register(ins[k], "x6") or frame_register(ins[k], "w6"))
    }
    require(
        writers == {0x194, 0x1C4},
        f"unaccounted head counter producer {sorted(writers)}",
    )
    require(
        {k for k in normal if ins[k].mnemonic == "bl"} == {0x174}
        and not any(frame_register(ins[k], "x21") for k in range(0x174, 0x194, 4)),
        "counter lost across sqrt",
    )
    require(
        {
            k
            for k in normal
            if ins[k].mnemonic.startswith("st") and "[sp, #0x38]" in ins[k].op_str
        }
        == {0x724},
        "overwritten pointer rank",
    )
    require(
        not any(frame_register(ins[k], "nzcv") for k in range(0x718, 0x728, 4)),
        "head loop flags clobbered",
    )
    return 16


def compare_final_bytes(post, solver):
    """Two potentially different inference runs, observed at an arbitrary byte."""
    import re

    vars_ = ("pos", "cap", "cache", "query", *(f"d{i}" for i in range(10, 16)))
    query = "(set-logic QF_BV)\n(declare-const b (_ BitVec 9))\n"
    for run in ("A", "B"):
        for n in vars_:
            query += f"(declare-const {n}{run} (_ BitVec 64))\n"
        query += (
            f"(assert (and (bvult pos{run} cap{run})(bvule cap{run} {bv(2048)})))\n"
        )
        words = {336 + k: (4 if k in (40, 44) else 8, v) for k, v in post.items()}
        for k, i in enumerate(range(15, 9, -1)):
            words[464 + 8 * k] = (8, f"d{i}")
        specs = {}
        for k, (n, v) in words.items():
            v = re.sub(
                r"\b(" + "|".join(vars_) + r")\b", lambda m, run=run: m[1] + run, v
            )
            for j in range(n):
                require(k + j not in specs, "duplicate final byte")
                specs[k + j] = f"((_ extract {8 * j + 7} {8 * j}) {v})"
        require(
            set(specs) == set(range(336, 456)) | set(range(464, 512)),
            "incomplete terminal byte sources",
        )
        total = "#x00"
        for k, v in specs.items():
            total = f"(ite (= b {bv(k, 9)}) {v} {total})"
        query += f"(define-fun final{run} () (_ BitVec 8) {total})\n"
    query += "(assert (distinct finalA finalB))\n"

    def group(omit):
        eqs = "".join(f"(assert (= {n}A {n}B))" for n in vars_ if n != omit)
        return f"(push){eqs}(check-sat)(pop)\n"

    answer = solve(solver, query + group(None) + group("d15") + group("pos"))
    require(answer == ["unsat", "sat", "sat"], "unsupported two-run byte dependence")
    return {
        "all_512_bytes_equal": answer[0],
        "allowed_inputs": list(vars_),
        "drop_original_d15_equality": answer[1],
        "drop_position_equality": answer[2],
    }


def metadata(raw, pc, solver):
    ins = local(raw, pc)
    s = {
        f"x{i}": v
        for i, v in enumerate(
            ("owner", bv(27), "pos", "query", bv(2048), "scores", bv(2048), "attention")
        )
    }
    words = {}

    def get(name):
        if name in ("xzr", "wzr"):
            return bv(0)
        return s["x" + name[1:] if name.startswith("w") else name]

    def op(arg, i):
        v = bv(arg.imm) if arg.type == ARM64_OP_IMM else get(register(i, arg))
        return f"(bvshl {v} {bv(arg.shift.value)})" if arg.shift.value else v

    def put(n, x):
        if n.startswith("w"):
            s["x" + n[1:]] = f"((_ zero_extend 32) ((_ extract 31 0) {x}))"
        else:
            s[n] = x

    header = {
        (0, 8): bv(28),
        (8, 8): "cap",
        (32, 8): bv(2048),
        (40, 8): "cache",
        (48, 8): f"(bvmul cap {bv(57344)})",
        (56, 8): f"(bvmul (bvadd pos {bv(1)}) {bv(57344)})",
        (64, 1): bv(1),
    }
    for k in range(0x30, 0x15C, 4):
        i = ins[k]
        m = i.mnemonic
        a = i.operands
        if m.startswith("b.") or m in ("tbz", "cmp", "fmov", "movi"):
            continue
        if m in ("ldr", "ldrb", "ldp", "str", "stur", "stp"):
            count = 2 if m in ("ldp", "stp") else 1
            mem = a[count].mem
            base = i.reg_name(mem.base)
            require(
                not mem.index and not i.writeback,
                "unexpected attention stack/metadata addressing",
            )
            for j in range(count):
                rn = register(i, a[j])
                n = 1 if m == "ldrb" else width(rn)
                d = mem.disp + j * n
                if m.startswith("ld"):
                    if base in ("fp", "x29"):
                        require((d, n) == (96, 8), "unknown caller argument")
                        v = bv(2048)
                    else:
                        require(
                            base == "x0" and get(base) == "owner",
                            "load outside public header",
                        )
                        v = header[d, n]
                    put(rn, v)
                else:
                    require(base in ("sp", "fp", "x29"), "prefix writes to non-stack")
                    words[d + (192 if base != "sp" else 0), n] = get(rn)
        elif m == "mov":
            put(register(i, a[0]), op(a[1], i))
        elif m == "movk":
            mask = bv(~(65535 << a[1].shift.value))
            n = register(i, a[0])
            put(n, f"(bvor (bvand {get(n)} {mask}) {op(a[1], i)})")
        elif m in ("add", "and", "mul", "lsl", "lsr"):
            cmd = {
                "add": "bvadd",
                "and": "bvand",
                "mul": "bvmul",
                "lsl": "bvshl",
                "lsr": "bvlshr",
            }[m]
            put(register(i, a[0]), f"({cmd} {op(a[1], i)} {op(a[2], i)})")
        else:
            raise ValueError(
                f"unmodelled successful attention header operation {k:#x} {m}"
            )
    # The only stack stores reachable later are the two changing head-loop
    # temporaries. Other stores target the separated score/output slices.
    for k, i in ins.items():
        if k <= 0x158 or not i.mnemonic.startswith("st"):
            continue
        count = 2 if i.mnemonic == "stp" else 1
        m = i.operands[count].mem
        if i.reg_name(m.base) in ("fp", "x29", "sp"):
            require(
                k == 0x724 and i.op_str == "x8, [sp, #0x38]", "new later stack store"
            )
    count = head_successors(ins, pc)
    # The successful attention result from the checked numerical leaf executes
    # all sixteen query heads. Its only normal loop update supplies these
    # last-write values, with the position- and data-dependent inner branches
    # already covered by the dominance and write-footprint checks above.
    words[80, 8] = bv((count - 1) * 128)
    words[56, 8] = f"(bvadd {words[56, 8]} {bv(count * 512)})"
    post = {
        0: bv(2176),
        8: bv(2048),
        16: f"(bvand (bvadd pos {bv(1)}) {bv(-8)})",
        24: f"(bvadd pos {bv(1)})",
        32: "cache",
        40: bv(0xBF317200),
        44: bv(0x3FB8AA3B),
        48: bv(229376),
        56: f"(bvadd query {bv(16 + 16 * 512)})",
        80: bv(1920),
        64: f"(bvmul cap {bv(57344)})",
        72: f"(bvadd cache {bv(27 * 2048 * 4 + 16)})",
        88: bv(27),
        96: f"(bvmul (bvadd pos {bv(1)}) {bv(57344)})",
        104: bv(16),
        112: bv(2048),
    }
    prefix = "(set-logic QF_BV)\n" + "".join(
        f"(declare-const {k} (_ BitVec 64))\n" for k in ("pos", "cap", "cache", "query")
    )
    prefix += f"(assert (and (bvult pos cap)(bvule cap {bv(2048)})))\n"
    goals = []
    bytepos = []
    for at, v in post.items():
        size = 4 if at in (40, 44) else 8
        stored = words[at, size]
        goals.append(
            f"(= ((_ extract {8 * size - 1} 0) {stored}) ((_ extract {8 * size - 1} 0) {v}))"
        )
        # Skip pointer representation: its architectural/allocator placement is unspecified.
        if at in (32, 56, 72):
            continue
        for j in range(size):
            bytepos.append(
                (336 + at + j, f"(= ((_ extract {8 * j + 7} {8 * j}) {v}) #x00)")
            )
    query = (
        prefix
        + "(check-sat)"
        + "".join(f"(push)(assert (not {t}))(check-sat)(pop)" for t in goals)
    )
    require(
        solve(solver, query) == ["sat"] + ["unsat"] * len(goals),
        "wrong stable attention word",
    )
    pairs = solve(
        solver,
        prefix
        + "(check-sat)"
        + "".join(
            f"(push)(assert (not {t}))(check-sat)(pop)(push)(assert {t})(check-sat)(pop)"
            for _, t in bytepos
        ),
    )
    require(
        pairs[0] == "sat" and len(pairs) == 1 + 2 * len(bytepos),
        "incomplete byte classification",
    )
    zeroes = []
    nonzero = []
    for i, (pos, _) in enumerate(bytepos):
        can_nonzero, can_zero = pairs[1 + 2 * i : 3 + 2 * i]
        require(
            can_nonzero in ("sat", "unsat")
            and can_zero in ("sat", "unsat")
            and "sat" in (can_nonzero, can_zero),
            "unresolved public metadata byte",
        )
        if can_nonzero == "unsat":
            zeroes.append(pos)
        if can_zero == "unsat":
            nonzero.append(pos)
    from session_lifetime import span_sets

    return {
        "stable_word_slices": len(post),
        "two_run_memory_observation": compare_final_bytes(post, solver),
        "fixed_zero_metadata_bytes": len(zeroes),
        "fixed_nonzero_metadata_bytes": len(nonzero),
        "zero_intervals": span_sets(zeroes),
        "nonzero_intervals": span_sets(nonzero),
        "guaranteed_zero_bytes_including_untouched": 344 + len(zeroes),
    }
