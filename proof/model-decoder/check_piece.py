#!/usr/bin/env python3
"""Check the linked pretokenizer and its UTF-8 lookahead on both pinned services."""

import argparse
import hashlib
import json
import re
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, ROOT, IMAGES, integration
from check_encode_driver import query as range_query, tables as bound_tables
from check_large_zero import solve
from encode_unicode_search import search
from first_max_machine import app, decode, join
from kv_lifetime_machine import require
from piece_cuts import groups
from piece_machine import PIECE
from prefill_machine import declarations, uf_declarations


def check(cases, solver, only=None):
    base = uf_declarations() + declarations(
        "frame base len off ch width first idx skip third punct prev lastnl answer".split()
        + [f"r{i}" for i in range(31)]
    )
    all_names = ("letter", "number", "space")
    base += "".join(f"(declare-fun {key} ((_ BitVec 32)) Bool)\n" for key in all_names)
    results = {}
    for name, (pre, paths) in cases.items():
        if only is not None and name != only:
            continue
        viable = []
        violations = []
        for guard, post, _ in paths:
            viable.append(join(pre, guard))
            violations.append(join(pre, guard, app("not", post)))
        names = set(re.findall(r"ext_[a-zA-Z0-9_]+", " ".join(violations)))
        prefix = base + declarations(names)
        qs = violations if only else viable + violations
        rs = []
        for i in range(0, len(qs), 24):
            batch = qs[i : i + 24]
            rs.extend(
                solve(
                    solver,
                    prefix
                    + "".join(f"(push)(assert {v})(check-sat)(pop)\n" for v in batch),
                )
            )
        require(len(rs) == len(qs), "missing piece SMT query")
        if only:
            return [i for i, v in enumerate(rs) if v == "sat"]
        n = len(paths)
        require(
            all(v == "unsat" for v in rs[n:]),
            f"{name} native counterexample paths "
            + str([i for i, v in enumerate(rs[n:]) if v != "unsat"]),
        )
        live = [i for i, v in enumerate(rs[:n]) if v == "sat"]
        require(live, "infeasible piece stage " + name)
        results[name] = {"paths": n, "violations": 0, "feasible_paths": live}
    return results


MUTANTS = (
    ("lose_lookahead_high_bit", "at", 0xB3CFC4, 0x331A0C08, "third_value"),
    ("drop_ascii_contraction", "piece_len", 0xB3D164, 0x5280102A, "short_contraction"),
    ("change_third_character", "piece_len", 0xB3D1C8, 0x7101991F, "long_contraction"),
    (
        "reverse_optional_prefix",
        "piece_len",
        0xB3D21C,
        0x2A0003F9,
        "optional_letter_prefix",
    ),
    ("miscount_letter_bytes", "piece_len", 0xB3D24C, 0x8B080116, "letter_scan_step"),
    (
        "pass_wrong_number_table",
        "piece_len",
        0xB3D440,
        0xAA1703E0,
        "punctuation_scan_step",
    ),
    ("omit_trailing_cr", "piece_len", 0xB3D53C, 0x7100395F, "append_trailing_newlines"),
    (
        "forget_previous_newline",
        "piece_len",
        0xB3D6DC,
        0xAA1F03F6,
        "whitespace_scan_step",
    ),
    (
        "include_last_leading_space",
        "piece_len",
        0xB3D718,
        0x9A881116,
        "whitespace_result",
    ),
    (
        "return_count_instead_of_bytes",
        "piece_len",
        0xB3D72C,
        0xAA1B03E0,
        "caller_return",
    ),
)


def run(elf, solver, negative):
    sha = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(sha in IMAGES, "unknown service image")
    pred = (HERE / "encode-driver-evidence.json").read_bytes()
    rec = json.loads(pred)
    require(
        any(sha == i["elf_sha256"] for i in rec["images"].values()),
        "public encoder image",
    )
    prior = rec["common_machine_results"]
    layout = prior["symbols"] | {
        "at": json.loads((HERE / "piece-at-layout.json").read_bytes())
    }
    with tempfile.TemporaryDirectory() as d:
        image = integration.bind_code(elf, Path(d), sha, layout)
        raw = {k: (Path(d) / (k + ".bin")).read_bytes() for k in layout}
    programs = {k: decode(b, int(layout[k]["pc"], 16)) for k, b in raw.items()}
    site = programs["token_encode"][0xB3C760]
    require(
        site.mnemonic == "bl" and site.operands[0].imm == PIECE,
        "actual encoder piece BL",
    )
    vocabulary = bound_tables(image, programs)
    require(vocabulary == prior["tables"], "pinned Unicode bytes")
    table_checks = {}
    for table in ("letters", "numbers", "spaces"):
        desc = vocabulary[table + ".bin"]
        result = range_query(
            search(
                programs["range_search"],
                table,
                int(desc["address"], 16),
                desc["bytes"],
                2,
                True,
            ),
            solver,
        )
        require(
            result
            == {k: v for k, v in prior["cuts"].items() if k.startswith(table + "_")},
            "native range lookup replay",
        )
        table_checks[table] = len(result)

    cases = groups(programs["piece_len"], programs["at"])
    goals = check(cases, solver)
    coverage = {
        pc for _, paths in cases.values() for _, _, seen in paths for pc in seen
    }
    panic = {0xB3D750, 0xB3D754, 0xB3D758}
    require(
        coverage == (programs["piece_len"].keys() | programs["at"].keys()) - panic,
        "incomplete syntactic path exploration",
    )
    controls = {}
    if negative:
        for label, name, pc, word, tag in MUTANTS:
            code = bytearray(raw[name])
            start = int(layout[name]["pc"], 16)
            require(
                struct.unpack_from("<I", code, pc - start)[0] != word,
                "unchanged native control",
            )
            struct.pack_into("<I", code, pc - start, word)
            p = programs | {name: decode(bytes(code), start)}
            counterexamples = check(groups(p["piece_len"], p["at"]), solver, tag)
            require(counterexamples, "missing native semantic mutation " + label)
            controls[label] = dict(stage=tag, witness_path=counterexamples[0])
    return dict(
        elf_sha256=sha,
        common_machine_results=dict(
            predecessor_sha256=hashlib.sha256(pred).hexdigest(),
            symbols={
                k: layout[k]
                for k in ("piece_len", "at", "range_search", "token_encode")
            },
            table_queries=table_checks,
            syntactic_instruction_addresses=len(coverage),
            nonempty_precondition_panic=[hex(pc) for pc in sorted(panic)],
            stages=goals,
            controls=controls,
        ),
    )


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("elf", type=Path)
    arg.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    arg.add_argument("--controls", action="store_true")
    args = arg.parse_args()
    print(json.dumps(run(args.elf, args.solver, args.controls), indent=2))
