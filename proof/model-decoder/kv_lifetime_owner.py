"""Native reset and the seven normal workspace wipe loops, including their tails."""

import re

from check_large_zero import solve
from kv_lifetime_machine import A, MEMSET, RESET, Machine, Opaque, decoded, require

DROP = 0xB0C41C
DEALLOCATE = 0xB0F1D8
RETURN = 0x12345678
WIDTHS = (4, 4, 1, 4, 1, 4, 4)


def reset(raw):
    code = decoded(raw, RESET)
    # The incoming reset SP is the former decoder entry SP; translation to any
    # disjoint private frame is immediate, since the code never receives the old frame.
    stack, decoder, cache = A("stack", 8576), A("decoder"), A("cache")
    for cap in range(1, 2049):
        n = 4 * 57344 * cap
        s = Machine({"stack": (8544, 8576), "decoder": (0, 69736), "cache": (0, n)})
        s.put("sp", stack)
        s.put("x30", RETURN)
        s.put("x0", decoder)
        s.cells[decoder.plus(64), 8] = cache
        s.cells[decoder.plus(72), 8] = n // 4
        s.go(code, RESET, RESET + 36)
        require(
            code[RESET + 36].mnemonic == "bl"
            and code[RESET + 36].operands[0].imm == MEMSET,
            "cache zero call target",
        )
        require(
            [s.value("x0"), s.value("x1"), s.value("x2")] == [cache, 0, n],
            "cache zero span",
        )
        s.abi_return(RESET + 36)
        s.go(code, RESET + 40, MEMSET)
        require(
            [s.value("x0"), s.value("x1"), s.value("x2"), s.value("x30"), s.value("sp")]
            == [decoder.plus(104), 0, 69632, RETURN, stack],
            "activation zero span or tail ABI",
        )
        require(
            s.value("x19") == Opaque("initial x19")
            and s.value("x29") == Opaque("initial x29"),
            "reset restore",
        )
        meta = [(40, 8, 0), (48, 8, 0), (80, 8, 0), (88, 1, 1)]
        require(
            all(s.read(decoder.plus(o), l) == v for o, l, v in meta), "reset metadata"
        )
        expect = {("decoder", o, l) for o, l, _ in meta} | {
            ("stack", o, 8) for o in (8544, 8552, 8560)
        }
        require(
            set(s.stores) == expect and all(n == 1 for n in s.stores.values()),
            "reset direct stores",
        )
    return {
        "checked_capacities": [1, 2048],
        "cache_bytes_per_capacity": 229376,
        "activation_bytes": 69632,
        "private_frame_bytes": 32,
    }


def workspace(raw, solver):
    # Compare the entire decoded destructor to the generic Vec wipe below.
    # Both ways into the next field (previous capacity zero / dealloc return)
    # and the final tail call are checked, including the exact branch labels.
    code = decoded(raw, DROP)
    ops = []
    labels = {}

    def label(name):
        labels[name] = DROP + 4 * len(ops)

    def emit(*instructions):
        ops.extend(instructions)

    def ptr(base, off):
        return f"[{base}, #{off}]" if off else f"[{base}]"

    def restore():
        emit("ldr x19, [sp, #16]", "ldp x29, x30, [sp], #32")

    emit(
        "stp x29, x30, [sp, #-32]!", "str x19, [sp, #16]", "mov x29, sp", "mov x19, x0"
    )
    for i, width in enumerate(WIDTHS):
        base = 24 * i
        load = f"ldp x0, x8, {ptr('x19' if i else 'x0', base + 8)}"
        if i:
            emit(load, f"cbnz x8, @length{i}", f"b @meta{i}")
        label(f"field{i}")
        emit(load, f"cbz x8, @meta{i}")
        label(f"length{i}")
        if width == 4:
            emit("lsl x8, x8, #2")
        emit("mov x9, x0")
        label(f"init{i}")
        store = "str" if width == 4 else "strb"
        emit(
            f"subs x8, x8, #{width}",
            f"{store} wzr, [x9]",
            f"add x9, x9, #{width}",
            f"b.ne @init{i}",
        )
        label(f"meta{i}")
        count = "x8" if width == 4 else "x1"
        emit(
            f"ldr {count}, {ptr('x19', base)}",
            f"str xzr, {ptr('x19', base + 16)}",
            f"cbz {count}, @field{i + 1}",
        )
        if width == 4:
            emit("lsl x1, x8, #2")
        emit("mov x8, xzr")
        label(f"allocation{i}")
        emit(
            "mov x9, x8",
            "add x8, x8, #1",
            "cmp x1, x8",
            "strb wzr, [x0, x9]",
            f"b.ne @allocation{i}",
            f"mov w2, #{width}",
        )
        if i == len(WIDTHS) - 1:
            restore()
            emit(f"b #{DEALLOCATE}")
        else:
            emit(f"bl #{DEALLOCATE}")
    label("field7")
    restore()
    emit("ret")
    require(len(code) == len(ops), "workspace destructor size")
    for ins, want in zip(code.values(), ops, strict=True):
        actual = (ins.mnemonic + " " + ins.op_str).strip()
        actual = re.sub(r"-?0x[0-9a-f]+", lambda m: str(int(m[0], 0)), actual)
        want = re.sub(r"@(\w+)", lambda m: "#" + str(labels[m[1]]), want)
        require(
            actual == want,
            f"workspace wipe instruction {ins.address:#x}: {actual} != {want}",
        )
    # A successful allocation of cap elements has cap*width bytes and its
    # pointer range and counters do not wrap. For each iteration, establish the
    # exact next store lies inside, strict decrease, and exit iff it is the last.
    q = "(set-logic QF_LIA)(declare-const p Int)(declare-const n Int)(declare-const i Int)"
    checks = []
    for width in (1, 4):
        n = f"(* {width} n)"
        offset = f"(* {width} i)"
        left = f"(- {n} {offset})"
        checks.append(f"""(push)(assert (and (<= 0 p) (< 0 n) (<= 0 i) (< i n)
                   (<= (+ p {n}) 18446744073709551615)))(check-sat)
          (assert (not (and (<= p (+ p {offset})) (<= (+ p {offset} {width}) (+ p {n}))
            (<= 0 (- {left} {width})) (< (- {left} {width}) {left})
            (= (= (- {left} {width}) 0) (= (+ i 1) n))
            (= (+ {offset} {width}) (* {width} (+ i 1))))))(check-sat)(pop)""")
    require(
        solve(solver, q + "".join(checks)) == ["sat", "unsat"] * 2,
        "workspace wipe loop induction",
    )
    return {
        "instructions": len(code),
        "vector_element_bytes": list(WIDTHS),
        "private_frame_bytes": 32,
        "deallocator_calls": 7,
        "allocator_effects": "separate callee premise",
    }
