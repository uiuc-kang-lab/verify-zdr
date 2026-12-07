#!/usr/bin/env python3
"""Compose the original ARM64 controller and harden in one pre-NSM execution."""

import argparse
import hashlib
import json
import struct
import tempfile
from copy import deepcopy
from pathlib import Path

from check_hardening import HERE, bind, require
from check_decoder import integration
from check_large_zero import solve
from first_max_machine import app, bv, decode, eq, join
from harden_machine import (
    ACTION,
    CLOSE,
    DUMP,
    DUP,
    EMPTY,
    ERR,
    HARDEN,
    INSTALL,
    OPEN,
    SETLIMIT,
    SYSCALL,
    HardenTrace,
)
from chat_format_cuts import bank, same, stores
from prefill_machine import Stack, declarations, narrow, rd, uf_declarations, widen
from transport_seal_state import returned

ROOT = HERE.parents[1]
HARDEN_RECEIPT = "proof/native-lifecycle/hardening-evidence.json"
LIFECYCLE_RECEIPT = "proof/machine/lifecycle/receipt.json"
START, PROBE = 0xB0BE7C, 0xB13728
OPERATIONS = (
    "core",
    "dump",
    "signal_mask",
    "child_action",
    "close_range",
    "open",
    "dup0",
    "dup1",
    "dup2",
)
CALLS = {
    0xB0C8AC: (SETLIMIT, "core"),
    0xB0C8C8: (DUMP, "dump"),
    0xB0C8F4: (EMPTY, "signal_mask"),
    0xB0C908: (ACTION, "child_action"),
    0xB0C920: (SYSCALL, "close_range"),
    0xB0C96C: (OPEN, "open"),
    0xB0C97C: (DUP, "dup0"),
    0xB0C98C: (DUP, "dup1"),
    0xB0C99C: (DUP, "dup2"),
    0xB0C9B0: (CLOSE, "close_temp"),
    0xB0C9F4: (CLOSE, "close_temp"),
    0xB0C928: (ERR, "errno_addr"),
    0xB0C9C8: (ERR, "errno_addr"),
    0xB0CA28: (INSTALL, "error_hook"),
    0xB0CA48: (INSTALL, "error_hook"),
}


def endpoint_rows(program):
    state = HardenTrace(program, START)
    state.sp = Stack(272)  # 64-byte controller frame above the 208-byte harden frame
    names = (
        {"frame", "tls"}
        | {f"r{i}" for i in range(31)}
        | {"rc_" + k for k in OPERATIONS}
    )

    def scalar(label):
        if label == "signal_mask":
            return bv(0)  # proved ordinary sigemptyset result
        if label == "errno_addr":
            return app("bvsub", "tls", bv(164))
        return (
            "rc_" + label if label in OPERATIONS else "r17"
        )  # arbitrary ignored status

    def good(label):
        rc = scalar(label)
        if label == "close_range":
            return eq(rc, bv(0))
        if label in ("open", "dup0", "dup1", "dup2"):
            return app("bvsge", narrow(rc, 32), bv(0, 32))
        return eq(narrow(rc, 32), bv(0, 32))

    success = join(*(good(op) for op in OPERATIONS))
    small = app("bvule", narrow(scalar("open"), 32), bv(2, 32))

    def operands(label, s):
        opened = widen(narrow(scalar("open"), 32), 32)
        if label == "core":
            return join(
                bank(s, {0: bv(4), 1: Stack(0)}),
                same((s.read(Stack(0), 64), bv(0)), (s.read(Stack(8), 64), bv(0))),
            )
        if label == "dump":
            return bank(s, {0: bv(4), **{i: bv(0) for i in range(1, 5)}})
        if label == "child_action":
            return join(
                bank(s, {0: bv(17), 1: Stack(16), 2: bv(0)}),
                *(eq(s.read(Stack(i), 8), bv(0, 8)) for i in range(16, 168)),
            )
        if label == "close_range":
            return bank(s, {0: bv(436), 1: bv(3), 2: bv(0xFFFFFFFF), 3: bv(0)})
        if label == "open":
            return bank(s, {0: bv(0x202BC7), 1: bv(0x80002)})
        if label.startswith("dup"):
            return join(
                eq(s.get("w0"), narrow(scalar("open"), 32)),
                bank(s, {1: bv(int(label[-1])), 19: opened}),
            )
        if label == "close_temp":
            return bank(s, {0: opened})
        return "true"

    pending = [(state, (), (), False)]
    rows = {}
    counts = {}
    endpoints = {"probe": [], "reject": []}
    while pending:
        s, events, links, inside = pending.pop()
        for _ in range(180):
            pc = s.pc
            if pc == PROBE or pc is None:
                kind = "probe" if pc == PROBE else "reject"
                base_path = join(*s.conditions)
                endpoints[kind].append(base_path)
                count = counts.get(kind, 0)
                counts[kind] = count + 1
                key = f"{kind}.{count}"
                # A failed check may invoke the error hook and may close the
                # temporary null descriptor. Only true can reach the NSM call.
                checked = tuple(k for k in events if k in OPERATIONS)
                prefix = OPERATIONS[: len(checked)]
                if kind == "probe":
                    expected = join(
                        success,
                        small if "close_temp" not in events else app("not", small),
                    )
                    sequence = checked == OPERATIONS and events in (
                        OPERATIONS,
                        OPERATIONS + ("close_temp",),
                    )
                    abi = join(
                        bank(s, {19: "r0", 30: bv(0xB0BEA0)}), same((s.sp, Stack(208)))
                    )
                else:
                    require(checked, "return before calling harden")
                    expected = join(
                        *(good(k) for k in checked[:-1]), app("not", good(checked[-1]))
                    )
                    sequence = checked == prefix and "errno_addr" in events
                    abi = same(
                        (s.x[0], bv(1)),
                        (s.ret, "r30"),
                        (s.sp, Stack(272)),
                        *((s.x[i], f"r{i}") for i in range(19, 30)),
                    )
                rows[key + ".feasible"] = base_path
                rows[key + ".contract"] = join(
                    base_path,
                    app(
                        "not",
                        join(
                            expected, abi, stores(s, []), *links, str(sequence).lower()
                        ),
                    ),
                )
                names.update(s.fresh)
                break
            ins = program[pc]
            op = ins.mnemonic
            if op == "bl":
                target = ins.operands[0].imm
                s.path({target})
                if target == HARDEN:
                    require(
                        pc == 0xB0BE94 and not inside and not events,
                        "unexpected controller harden call",
                    )
                    inside = True
                elif target == PROBE:
                    require(not inside, "NSM call from inside harden")
                else:
                    require(
                        inside and pc in CALLS and CALLS[pc][0] == target,
                        f"unexpected bootstrap call at {pc:#x}",
                    )
                    label = CALLS[pc][1]
                    links += (eq(s.x[30], bv(pc + 4)), operands(label, s))
                    c = returned(s, pc)
                    c.conditions = s.conditions.copy()
                    c.stores = s.stores.copy()
                    c.x[0] = scalar(label)
                    # sigemptyset's only store writes zero to the mask that
                    # harden has already cleared. Bind its actual pointer here.
                    if label == "signal_mask":
                        links += (
                            same((s.x[0], Stack(24)), (s.read(Stack(24), 64), bv(0))),
                        )
                        c.store(Stack(24), 64, bv(0))
                    events += (label,)
                    s = c
            elif op == "ret":
                s.path({None})
                if inside:
                    links += (eq(s.ret, bv(0xB0BE98)),)
                    s.pc = 0xB0BE98
                    inside = False
            elif op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"):
                target = ins.operands[-1].imm
                taken = deepcopy(s, {id(program): program})
                taken.path({pc + 4, target}, [pc])
                pending.append((taken, events, links, inside))
                s.path({pc + 4, target})
            else:
                nxt = ins.operands[0].imm if op == "b" else pc + 4
                s.path({nxt})
        else:
            raise ValueError("cycle before NSM in compiled bootstrap")
    # Check both directions and that every assignment reaches an endpoint.
    probe = app("or", *endpoints["probe"])
    reject = app("or", *endpoints["reject"])
    rows["probe_iff_success"] = app("distinct", probe, success)
    rows["reject_iff_failure"] = app("distinct", reject, app("not", success))
    rows["every_path_classified"] = app("not", app("or", probe, reject))
    rows["disjoint_endpoints"] = join(probe, reject)
    rows["probe.reachable"] = probe
    rows["reject.reachable"] = reject
    return names, rows, counts


def check(elf, solver, controls):
    digest, raw, layout, hook = bind(elf)
    receipt_files = [ROOT / HARDEN_RECEIPT, ROOT / LIFECYCLE_RECEIPT]
    harden, controller = [json.loads(p.read_bytes()) for p in receipt_files]
    (profile,) = [k for k, v in harden["images"].items() if v["elf_sha256"] == digest]
    require(
        controller["elf_sha256"][profile] == digest,
        "different controller and harden images",
    )
    d = controller["each_image"]["symbols"]
    require(
        d["harden"]["pc"] == layout["harden"]["pc"]
        and d["harden"]["size"] == layout["harden"]["bytes"]
        and d["harden"]["sha256"]
        == harden["linked_code_sha256"]["harden"]
        == layout["harden"]["sha256"],
        "different native harden identity",
    )
    for p in ("tee/boundary/src/lifecycle.rs", "tee/nitro/src/bin/service.rs"):
        require(
            harden["repository_inputs"][p] == controller["sources"][p],
            "different lifecycle source",
        )
    spec = dict(d["controller"])
    spec["bytes"] = spec.pop("size")
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        integration.bind_code(elf, out, digest, {"controller": spec})
        controller_bytes = (out / "controller.bin").read_bytes()

    def run(cb, hb):
        prog = decode(cb, START) | decode(hb, HARDEN)
        names, rows, counts = endpoint_rows(prog)
        smt = (
            uf_declarations()
            + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
            + declarations(names)
        )
        for prop in (
            eq(rd(bv(0xBB0A28), 64), bv(hook)),
            eq(app("bvand", "frame", bv(15)), bv(0)),
            app("bvuge", "frame", bv(65536)),
            app("bvule", "frame", bv(2**63 - 1)),
        ):
            smt += "(assert " + prop + ")\n"
        smt += "".join(
            "(push)(assert " + p + ")(check-sat)(pop)\n" for p in rows.values()
        )
        return dict(zip(rows, solve(solver, smt), strict=True)), counts

    verified, counts = run(controller_bytes, raw["harden"])
    feasible = {
        kind: sum(
            v == "sat"
            for k, v in verified.items()
            if k.startswith(kind + ".") and k.endswith(".feasible")
        )
        for kind in ("probe", "reject")
    }
    require(
        feasible["probe"] == 2 and feasible["reject"] > 0,
        "missing kernel outcome class",
    )
    require(
        all(
            v == ("sat" if k.endswith(".reachable") else "unsat")
            for k, v in verified.items()
            if not k.endswith(".feasible")
        ),
        "bootstrap composition failed",
    )
    bad = []
    for name, part, pc, opcode, property_name in (
        (
            (
                "reverse_controller_guard",
                "controller",
                0xB0BE98,
                0x350001C0,
                "probe_iff_success",
            ),
            (
                "false_open_error_success",
                "harden",
                0xB0C948,
                0x52800020,
                "probe_iff_success",
            ),
            (
                "false_reject_after_dup",
                "harden",
                0xB0C9B4,
                0x52800000,
                "reject_iff_failure",
            ),
        )
        if controls
        else ()
    ):
        cb, hb = bytearray(controller_bytes), bytearray(raw["harden"])
        buf, base = (cb, START) if part == "controller" else (hb, HARDEN)
        off = pc - base
        require(struct.unpack_from("<I", buf, off)[0] != opcode, "noop substitution")
        struct.pack_into("<I", buf, off, opcode)
        observed, _ = run(bytes(cb), bytes(hb))
        require(observed[property_name] == "sat", "missing counterexample for " + name)
        bad.append(name)
    return {
        "service_sha256": digest,
        "service_profile": profile,
        "predecessors_sha256": {
            str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in receipt_files
        },
        "controller": d["controller"],
        "harden": d["harden"],
        "syntactic_paths": counts,
        "feasible_paths": feasible,
        "checks": verified,
        "mutations": bad,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path, nargs="+")
    p.add_argument("--solver", default="z3")
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps([check(f, a.solver, a.controls) for f in a.elf], indent=2))
