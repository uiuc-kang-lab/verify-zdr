#!/usr/bin/env python3
"""Discharge the native generation branches after publication of a selected token."""

import argparse
import hashlib
import json
import re
import struct
import tempfile
from copy import deepcopy
from dataclasses import dataclass, field
from pathlib import Path

from capstone import CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN, Cs
from check_decoder import HERE, IMAGES, ROOT, integration
from check_large_zero import solve
from embedding_paths import op, plus
from transition import bv

BASE = 0xB0DD10
SETUP = 0xB0DF70
HEADER = 0xB0DF90
PUBLISHED = 0xB0DFB8
RESET = 0xB0DE20
CLEAR_OUTPUT = 0xB0DE10
POLL = 0xB0D48C
STEP = 0xB3DCFC


def narrow(x, n):
    return op(f"(_ extract {n - 1} 0)", x)


def widen(x, n):
    return op(f"(_ zero_extend {64 - n})", x)


def value(registers, name):
    if name.startswith("#"):
        return bv(int(name[1:], 0))
    if name in ("xzr", "wzr"):
        return bv(0)
    x = registers[name.replace("w", "x", 1)]
    return widen(narrow(x, 32), 32) if name.startswith("w") else x


def assign(registers, name, x):
    registers[name.replace("w", "x", 1)] = (
        widen(narrow(x, 32), 32) if name.startswith("w") else x
    )


@dataclass
class State:
    pc: int
    registers: dict
    slots: dict
    conditions: list = field(default_factory=list)
    stores: list = field(default_factory=list)
    calls: list = field(default_factory=list)
    equal: str | None = None


def initial():
    regs = {f"x{i}": f"x{i}" for i in range(31)}
    regs.update(
        x19="i",
        x20=bv(151936),
        x21="owner",
        x22="cap",
        x23="result",
        x24="out",
        x25="outlen",
        x27="token",
        x28="prompt",
        x29="fp",
    )
    return State(
        SETUP,
        regs,
        {
            ("sp", 8): op("bvsub", "cap", "prompt"),
            ("sp", 16): "logits",
            ("sp", 32): "budget",
            ("fp", -24): bv(607744),
        },
    )


def address(s, text):
    m = re.fullmatch(r"\[(sp|x\d+)(?:, #(-?(?:0x[0-9a-f]+|\d+)))?\]", text)
    if not m:
        raise ValueError(f"unsupported address {text}")
    base = m[1] if m[1] == "sp" else value(s.registers, m[1])
    return base, int(m[2] or "0", 0)


def advance(s, ins):
    pc = s.pc
    s.pc += 4
    name, args = ins.mnemonic, ins.op_str
    parts = args.split(", ")
    reg = s.registers
    if name in ("mov", "mvn"):
        x = value(reg, parts[1])
        assign(reg, parts[0], op("bvnot", x) if name == "mvn" else x)
    elif name == "movk":
        shift = int(parts[2].split("#")[1], 0) if len(parts) == 3 else 0
        mask = 0xFFFF << shift
        assign(
            reg,
            parts[0],
            op(
                "bvor",
                op("bvand", value(reg, parts[0]), bv(~mask)),
                bv(int(parts[1][1:], 0) << shift),
            ),
        )
    elif name in ("add", "sub"):
        assign(
            reg,
            parts[0],
            op(
                "bvadd" if name == "add" else "bvsub",
                value(reg, parts[1]),
                value(reg, parts[2]),
            ),
        )
    elif name == "cmp":
        s.equal = op("=", value(reg, parts[0]), value(reg, parts[1]))
    elif name in ("ldr", "ldur", "str", "strb"):
        dst, mem = args.split(", ", 1)
        where = address(s, mem)
        if name in ("ldr", "ldur"):
            assign(reg, dst, s.slots[where])
        else:
            width = 1 if name == "strb" else (4 if dst.startswith("w") else 8)
            x = value(reg, dst)
            s.stores.append((where, width, narrow(x, width * 8) if width < 8 else x))
            s.slots[where] = x
    elif name == "b":
        s.pc = int(args[1:], 0)
    elif name in ("b.eq", "b.ne", "tbz", "tbnz", "cbz", "cbnz"):
        if name.startswith("b."):
            cond = s.equal
        elif name in ("cbz", "cbnz"):
            cond = op("=", value(reg, parts[0]), bv(0))
        else:
            bit = int(parts[1][1:], 0)
            cond = op("=", op(f"(_ extract {bit} {bit})", value(reg, parts[0])), "#b0")
        if name in ("b.ne", "tbnz", "cbnz"):
            cond = op("not", cond)
        taken = deepcopy(s)
        taken.pc = int(parts[-1][1:], 0)
        taken.conditions.append(cond)
        s.conditions.append(op("not", cond))
        return [taken, s]
    elif name == "bl":
        dest = int(args[1:], 0)
        if dest not in (POLL, STEP):
            raise ValueError(f"unexpected call {dest:#x}")
        s.calls.append((dest, tuple(reg[f"x{i}"] for i in range(4))))
        call = len(s.calls)
        for i in range(19):
            reg[f"x{i}"] = f"clobber_{call}_{i}"
        reg["x30"] = bv(pc + 4)
        if dest == POLL:
            decision = "pre_cancel" if call == 1 else "post_cancel"
            reg["x0"] = op("ite", decision, bv(1), bv(0))
        else:
            reg["x0"] = bv(255)
        s.equal = None
    else:
        raise ValueError(f"unmodeled instruction at {pc:#x}: {name} {args}")
    return [s]


def paths(code):
    ins = {
        i.address: i
        for i in Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN).disasm(code, BASE)
    }
    start = initial()
    while start.pc != HEADER:
        states = advance(start, ins[start.pc])
        if len(states) != 1:
            raise ValueError("unexpected header initialization branch")
    setup = start
    # Higher-level loop invariant gives the current emitted position. The
    # selector/store proof gives the zero-extended token and the saved budget in X9.
    s = deepcopy(setup)
    s.pc = PUBLISHED
    s.registers.update(x19="i", x27="token", x9="budget")
    s.stores.clear()
    work = [s]
    result = []
    for _ in range(100):
        if not work:
            break
        work_next = []
        for s in work:
            if s.pc in (HEADER, RESET, CLEAR_OUTPUT):
                result.append(s)
            else:
                work_next.extend(advance(s, ins[s.pc]))
        work = work_next
    if work:
        raise ValueError("unbounded generation transition")
    return setup, result


def both(*a):
    return op("and", *a) if a else "true"


def equals(a, b):
    return op("=", a, b)


def queries(code, solver):
    setup, states = paths(code)
    ids = [
        "i",
        "cap",
        "prompt",
        "budget",
        "outlen",
        "token",
        "owner",
        "logits",
        "out",
        "result",
        "fp",
        *[f"x{i}" for i in range(31)],
        *[f"clobber_{c}_{i}" for c in range(1, 4) for i in range(19)],
    ]
    dec = "(set-logic QF_BV)\n" + "".join(
        f"(declare-const {name} (_ BitVec 64))\n" for name in ids
    )
    dec += "(declare-const pre_cancel Bool)\n(declare-const post_cancel Bool)\n"
    room = op("bvsub", "cap", "prompt")
    n = plus("i", 1)
    legal = both(
        op("bvugt", "prompt", bv(0)),
        op("bvule", "cap", bv(2048)),
        op("bvult", "prompt", "cap"),
        op("bvult", "i", room),
        op("bvult", "i", "budget"),
        op("bvule", "budget", "outlen"),
        op("bvult", "token", bv(151936)),
    )
    eos = op("or", equals("token", bv(151643)), equals("token", bv(151645)))
    budget = equals(n, "budget")
    context = equals(n, room)
    advance_case = both(op("not", eos), op("not", budget), op("not", context))
    request = op("bvadd", "fp", bv(96))
    claim = []
    feasible = []
    setup_ok = both(
        str([(a, n) for a, n, _ in setup.stores] == [(("sp", 24), 8)]).lower(),
        equals(setup.registers["x19"], bv(0)),
        equals(setup.registers["x28"], bv(151643)),
        equals(setup.registers["x22"], op("bvsub", room, bv(1))),
        equals(setup.slots[("sp", 24)], op("bvsub", "budget", bv(1))),
    )
    claim.append(("loop_entry", op("not", setup_ok)))
    all_paths = []
    expected_reason = op("ite", eos, bv(0, 8), op("ite", budget, bv(1, 8), bv(2, 8)))
    for index, s in enumerate(states):
        domain = both(*s.conditions)
        all_paths.append(domain)
        if s.pc == HEADER:
            ok = both(
                advance_case,
                op("not", "pre_cancel"),
                op("not", "post_cancel"),
                equals(s.registers["x19"], n),
            )
            expected_calls = [POLL, STEP, POLL]
            expected_stores = []
        elif s.pc == RESET:
            ok = op("or", eos, budget, context)
            expected_calls = []
            expected_stores = [
                (("result", 0), 8, n),
                (("result", 8), 1, expected_reason),
            ]
        else:
            ok = both(
                advance_case,
                "pre_cancel"
                if len(s.calls) == 1
                else both(op("not", "pre_cancel"), "post_cancel"),
            )
            expected_calls = [POLL] if len(s.calls) == 1 else [POLL, STEP, POLL]
            expected_stores = [(("result", 0), 8, bv(0)), (("result", 8), 1, bv(3, 8))]
        tests = [
            ok,
            str([v for v, _ in s.calls] == expected_calls).lower(),
            str(len(s.stores) == len(expected_stores)).lower(),
        ]
        if s.pc == HEADER:
            for reg, expected in {
                "x20": bv(151936),
                "x21": "owner",
                "x22": op("bvsub", room, bv(1)),
                "x23": "result",
                "x24": "out",
                "x25": "outlen",
                "x28": bv(151643),
                "x29": "fp",
            }.items():
                tests.append(equals(s.registers[reg], expected))
        else:
            tests.extend(
                [
                    equals(s.registers["x19"], "logits"),
                    equals(s.registers["x22"], bv(607744)),
                ]
            )
        for (address_, width, v), (want, size, w) in zip(s.stores, expected_stores):
            tests.extend(
                [
                    str(address_ == want and width == size).lower(),
                    equals(v, w) if width == size else "false",
                ]
            )
        for dest, args in s.calls:
            expected = (
                [request] if dest == POLL else ["owner", "token", "logits", bv(151936)]
            )
            tests.extend(equals(a, b) for a, b in zip(args, expected))
        claim.append((f"branch_{index}", both(domain, op("not", both(*tests)))))
        feasible.append((f"branch_{index}", domain))
    claim.append(("total", op("not", op("or", *all_paths))))
    for name, cond in [
        ("eos_budget_context", both(eos, budget, context)),
        ("budget_context", both(op("not", eos), budget, context)),
        ("cancel_before", both(advance_case, "pre_cancel")),
        ("cancel_after", both(advance_case, op("not", "pre_cancel"), "post_cancel")),
    ]:
        feasible.append((name, cond))
    checks = [*claim, *feasible]
    script = (
        dec
        + "(assert "
        + legal
        + ")\n"
        + "".join(f"(push)(assert {expr})(check-sat)(pop)\n" for _, expr in checks)
    )
    answers = solve(solver, script)
    return dict(zip([k for k, _ in claim], answers[: len(claim)], strict=True)), dict(
        zip([k for k, _ in feasible], answers[len(claim) :], strict=True)
    )


def change_target(pc, target, original):
    return (original & ~0x00FFFFE0) | ((((target - pc) // 4) & 0x7FFFF) << 5)


def controls(code, solver):
    items = [
        ("skip_first_eos", 0xB0DFBC, lambda x: change_target(0xB0DFBC, 0xB0DFC0, x)),
        ("wrong_second_eos", 0xB0DFC0, lambda x: x ^ 32),
        (
            "give_context_priority",
            0xB0DFD8,
            lambda x: change_target(0xB0DFD8, 0xB0E034, x),
        ),
        ("omit_final_token_count", 0xB0E020, lambda x: x ^ (1 << 10)),
        (
            "pass_index_as_the_next_token",
            0xB0DFFC,
            lambda x: (x & ~(31 << 16)) | (19 << 16),
        ),
        ("invert_first_cancellation", 0xB0DFEC, lambda x: x ^ (1 << 24)),
        (
            "advance_generated_twice",
            0xB0E010,
            lambda x: (x & ~(0xFFF << 10)) | (2 << 10),
        ),
        ("overwrite_next_result_byte", 0xB0DEE0, lambda x: x ^ (1 << 10)),
    ]
    found = {}
    for label, pc, mutate in items:
        copy = bytearray(code)
        word = struct.unpack_from("<I", copy, pc - BASE)[0]
        new = mutate(word)
        if word == new:
            raise ValueError(f"no change for {label}")
        struct.pack_into("<I", copy, pc - BASE, new)
        answer, _ = queries(bytes(copy), solver)
        failures = [name for name, result in answer.items() if result == "sat"]
        if not failures:
            raise ValueError(f"accepted {label}")
        found[label] = failures
    return found


def layouts():
    entries = json.loads((HERE / "first-max-layout.json").read_text())
    entries.update(json.loads((HERE / "generation-emission-layout.json").read_text()))
    entries["model_step"] = json.loads((HERE / "embedding-layout.json").read_text())[
        "model_step"
    ]
    return entries


def run(elf, solver, negative):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    if digest not in IMAGES:
        raise ValueError("unexpected service ELF")
    entries = layouts()
    selector_record = HERE / "first-max-evidence.json"
    decoder_record = HERE / "decoder-composition-evidence.json"
    selector = json.loads(selector_record.read_text())
    decoder = json.loads(decoder_record.read_text())
    component = selector["components"]
    if (
        digest not in {v["elf_sha256"] for v in selector["images"].values()}
        or digest not in {v["elf_sha256"] for v in decoder["selected_images"].values()}
        or component["symbols"] != {k: entries[k] for k in ("generate", "first_max")}
        or component["success_x0"] != "(index << 32) | 0xa00"
        or component["machine_cuts"]["caller_success"]
        != dict.fromkeys(
            ("takes_returned_tag", "selected", "only_selected_word"), "unsat"
        )
        or decoder["common_machine_results"]["symbols_sha256"]["model_step"]
        != entries["model_step"]["sha256"]
        or not decoder["common_machine_results"]["checked_normal_bf16_step"]
    ):
        raise ValueError("inconsistent selector or decoder return contract")
    with tempfile.TemporaryDirectory() as tmp:
        w = Path(tmp)
        integration.bind_code(elf, w, digest, entries)
        code = (w / "generate.bin").read_bytes()
    claims, feasibility = queries(code, solver)
    if (
        set(claims.values()) != {"unsat"}
        or sum(x == "sat" for k, x in feasibility.items() if k.startswith("branch_"))
        != 7
    ):
        raise ValueError("unproved transition or infeasible legal outcome")
    if any(
        feasibility[k] != "sat"
        for k in (
            "eos_budget_context",
            "budget_context",
            "cancel_before",
            "cancel_after",
        )
    ):
        raise ValueError("missing tie or cancellation witness")
    return {
        "elf_sha256": digest,
        "bound_symbols": {n: e["sha256"] for n, e in entries.items()},
        "claims": claims,
        "feasible": feasibility,
        "controls": controls(code, solver) if negative else {},
        "selector_record_sha256": hashlib.sha256(
            selector_record.read_bytes()
        ).hexdigest(),
        "decoder_record_sha256": hashlib.sha256(
            decoder_record.read_bytes()
        ).hexdigest(),
        "cut_after_selected_token_store": hex(PUBLISHED),
        "next_selection": hex(HEADER),
        "entry_to_decoder_reset": hex(RESET),
        "entry_to_output_clear": hex(CLEAR_OUTPUT),
        "maximum_capacity": 2048,
        "calls_assume_normal_abi": True,
        "entire_generation_proved": False,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.solver.resolve(), args.controls), indent=2))
