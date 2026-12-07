#!/usr/bin/env python3
"""Check the linked normalization transitions and their source-level value equations."""

import argparse
import hashlib
import json
import struct
import tempfile
from collections import defaultdict
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration
from check_encode_driver import query as predecessor_query
from check_utf8_byte_step import solve
from encode_decomposition import decomposition
from encode_unicode_search import search as single
from first_max_machine import decode, eq, join
from kv_lifetime_machine import require
from nfc_compose import composition
from nfc_controls import CONTROLS
from nfc_input import hangul, input_cuts
from nfc_machine import NORM, either, negate
from nfc_order import insertions
from nfc_output import output
from nfc_pipeline import geometry, pipeline
from nfc_search import search
from nfc_vectors import tables
from prefill_machine import declarations, uf_declarations


class Checks:
    def __init__(self):
        self.questions = defaultdict(list)
        self.feasible = defaultdict(list)

    def add(self, name, domain, guard, *post):
        self.questions[name].append(join(domain, guard, negate(join(*post))))

    def reach(self, name, *formula):
        self.feasible[name].append(join(*formula))

    def case(self, name, t, dom, guard, *checks):
        native = join(*t.conditions)
        self.add(name + "_branch", dom, "true", eq(native, guard))
        self.add(name + "_value", dom, native, *checks)
        self.reach(name, dom, native)

    def prove(self, solver, target=None):
        names = {f"r{i}" for i in range(31)} | {
            "frame",
            "input",
            "n",
            "scratch",
            "sc",
            "out",
            "oc",
            "result",
            "len",
            "i",
            "used",
            "width",
            "parts",
            "cp",
            "textptr",
            "sindex",
            "row",
            "class",
            "base",
            "previous",
            "written",
            "starter",
            "active",
            "cached",
            "pending2",
            "cursor",
            "left",
            "right",
            "lo",
            "hi",
        }
        prefix = uf_declarations() + declarations(names)
        whole = {}
        ranges = {}
        for key, group in self.questions.items():
            if target and key != target:
                continue
            whole.update(solve(solver, prefix, {key: either(*group)}))
        if not target:
            ranges = solve(
                solver, prefix, {k: either(*v) for k, v in self.feasible.items()}
            )
        return whole, ranges


def run(elf, solver, negative=False):
    blob = elf.read_bytes()
    digest = hashlib.sha256(blob).hexdigest()
    require(digest in IMAGES, "unknown service ELF")
    layout = json.loads((HERE / "nfc-layout.json").read_text())
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)
        integration.bind_code(elf, path, digest, layout)
        raw = {k: (path / (k + ".bin")).read_bytes() for k in layout}
    program = {key: decode(v, int(layout[key]["pc"], 16)) for key, v in raw.items()}
    _table_values, binding = tables(blob)
    call = program["token_encode"][0xB3C4D8]
    require(
        call.mnemonic == "bl" and call.operands[0].imm == NORM, "outer encoder dispatch"
    )
    c = Checks()
    for fn in (output, input_cuts, hangul, insertions, composition, pipeline):
        fn(program["normalize"], c)
    search(program["pair_record"], c)
    previous = decomposition(program["normalize"])
    for name, stride in [("combining", 2), ("decompositions", 6)]:
        info = binding[name]
        previous.update(
            single(
                program["single_record"],
                name,
                int(info["address"], 16),
                info["bytes"],
                stride,
                False,
            )
        )
    prior = predecessor_query(previous, solver)
    require(
        all(
            v == ("sat" if k.endswith(".feasible") else "unsat")
            for k, v in prior.items()
        ),
        "NFC predecessor proof failed",
    )
    geo = geometry(solver)
    require(set(geo.values()) == {"unsat"}, "invalid NFC ranges")
    proof, feasible = c.prove(solver)
    bad = [k for k, v in proof.items() if v != "unsat"] + [
        k for k, v in feasible.items() if v != "sat"
    ]
    require(not bad, f"unproved NFC transitions: {bad}")
    controls = {}
    if negative:
        for label, sym, address, word, build, target in CONTROLS:
            start = int(layout[sym]["pc"], 16)
            b = bytearray(raw[sym])
            before = struct.unpack_from("<I", b, address - start)[0]
            require(before != word, "ineffective NFC mutation")
            struct.pack_into("<I", b, address - start, word)
            mutant = Checks()
            build(decode(b, start), mutant)
            answer, _ = mutant.prove(solver, target)
            require(
                answer == {target: "sat"},
                f"NFC negative did not fail semantically: {label} {answer}",
            )
            controls[label] = target
    return {
        "elf_sha256": digest,
        "tables": binding,
        "proof": proof,
        "feasible": feasible,
        "geometry": geo,
        "imported": prior,
        "semantic_controls": controls,
    }


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("elf", type=Path)
    a.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    a.add_argument("--controls", action="store_true")
    o = a.parse_args()
    print(json.dumps(run(o.elf, o.solver.resolve(), o.controls), indent=2))
