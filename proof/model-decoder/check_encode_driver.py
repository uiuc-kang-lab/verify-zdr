#!/usr/bin/env python3
"""Check the selected Qwen encoder's linked driver, table bindings and callee boundaries."""

import argparse
import hashlib
import json
import re
import struct
import tempfile
from pathlib import Path
from check_decoder import HERE, ROOT, IMAGES, integration
from check_bpe import run as check_bpe
from check_large_zero import solve
from encode_driver_cuts import ENC
from encode_plain_cuts import all_cuts
from encode_unicode_search import search
from encode_decomposition import decomposition
from first_max_machine import app, bv, decode, join
from kv_lifetime_machine import require
from prefill_machine import declarations, uf_declarations
from text_token_table import actual_tables

TABLES = {
    "decompositions": (0xAC4659, 0xB3FC34),
    "compositions": (0xAD0779, 0xB402F8),
    "combining": (0xAD3389, 0xB3FDE0),
    "letters": (0x9404D4, 0xB3D1E8),
    "numbers": (0x941A4C, 0xB3D208),
    "spaces": (0x9419FC, 0xB3D358),
}


def tables(image, programs):
    data = actual_tables(image)
    model = ROOT / "models/tokenizer"
    manifest = json.loads((model / "manifest.json").read_bytes())
    for name, (addr, site) in TABLES.items():
        file = name + ".bin"
        raw = (model / file).read_bytes()
        linked = integration.native.elf._linked_data(image, addr, len(raw), 4)
        digest = hashlib.sha256(linked).hexdigest()
        require(
            raw == linked and manifest["files"][file] == digest,
            "Unicode table mismatch",
        )
        segment = (
            "normalize"
            if name in ("decompositions", "compositions", "combining")
            else "piece_len"
        )
        ins = programs[segment][site]
        if ins.mnemonic == "adr":
            require(ins.operands[1].imm == addr, "ADR Unicode table")
        else:
            add = programs[segment][site + 4]
            require(
                ins.mnemonic == "adrp"
                and add.mnemonic == "add"
                and ins.reg_name(ins.operands[0].reg)
                == add.reg_name(add.operands[0].reg)
                == add.reg_name(add.operands[1].reg)
                and not add.operands[2].shift.value
                and ins.operands[1].imm + add.operands[2].imm == addr,
                "ADRP/ADD Unicode table",
            )
        stride = 6 if name == "decompositions" else 3 if name == "compositions" else 2
        rows = list(struct.iter_unpack("<" + "I" * stride, linked))
        if name in ("letters", "numbers", "spaces"):
            require(
                all(a <= b for a, b in rows)
                and all(a[1] < b[0] for a, b in zip(rows, rows[1:])),
                "invalid range partition",
            )
        elif name == "compositions":
            require(
                all(a[:2] < b[:2] for a, b in zip(rows, rows[1:])),
                "unordered composition keys",
            )
        else:
            require(
                all(a[0] < b[0] for a, b in zip(rows, rows[1:])),
                "unordered scalar keys",
            )
            if name == "decompositions":
                require(
                    all(
                        1 <= r[1] <= 4
                        and all(
                            c <= 0x10FFFF and not 0xD800 <= c < 0xE000
                            for c in r[2 : 2 + r[1]]
                        )
                        for r in rows
                    ),
                    "invalid decomposition row",
                )
        data[file] = dict(
            address=hex(addr),
            bytes=len(raw),
            sha256=digest,
            reference_pc=hex(site),
            records=len(rows),
        )
    offsets = struct.unpack("<151670I", (model / "offsets.bin").read_bytes())
    raw = (model / "bytes.bin").read_bytes()
    words = [raw[offsets[i] : offsets[i + 1]] for i in range(151643, 151669)]
    require(
        all(w.startswith(b"<") and w.isascii() for w in words)
        and len(set(words)) == 26,
        "added table domain",
    )
    data["added_tokens"] = [w.decode("ascii") for w in words]
    return data


def query(cases, solver, only=None):
    names = set(
        "frame text text_n out cap scratch sc norm nc res total at used i j idn error span inner piece count lo hi cp occupied".split()
    ) | {f"r{i}" for i in range(31)}
    for pre, path, guard, effects in cases.values():
        names.update(
            re.findall(
                r"(?:call|ret)_\w+", " ".join((pre, path, guard, *effects.values()))
            )
        )
    # Actual normal-chat maxima. Bounding the word indices also makes the
    # nonwrapping progress checks small without restricting text contents.
    limits = {
        "cap": 2048,
        "total": 131072,
        "nc": 131072,
        "sc": 131072,
        "used": 2048,
        "inner": 2048,
        "count": 2048,
        "at": 131072,
        "span": 131072,
        "i": 131072,
        "piece": 131072,
    }
    prefix = uf_declarations() + declarations(names)
    loop_domain = join(*(app("bvule", k, bv(v)) for k, v in limits.items()))
    goals = {}
    for label, (pre, path, guard, effects) in cases.items():
        if label.startswith(
            ("plain_backedge", "complete_plain_segment", "segment_next_")
        ):
            pre = join(pre, loop_domain)
        goals[label + ".feasible"] = join(pre, guard)
        goals[label + ".route"] = join(pre, app("distinct", path, guard))
        for key, val in effects.items():
            goals[label + "." + key] = join(pre, path, app("not", val))
    if only:
        goals = {only: goals[only]}
    # Split by count to retain the repository's per-Z3-invocation wall limit.
    answers = {}
    items = list(goals.items())
    for a in range(0, len(items), 36):
        batch = items[a : a + 36]
        rows = solve(
            solver,
            prefix + "".join(f"(push)(assert {v})(check-sat)(pop)\n" for _, v in batch),
        )
        answers.update(zip((k for k, _ in batch), rows, strict=True))
    return answers


MUTATIONS = [
    ("shift_bpe_output_by_bytes", 0xB3C778, 0x8B1A0324, "bpe_slice_call.args"),
    ("pass_input_capacity_as_scratch", 0xB3C78C, 0xAA1603E3, "bpe_slice_call.args"),
    ("drop_last_added_id", 0xB3C5C0, 0x91006629, "leading_last_candidate.route"),
    ("skip_second_prefix_byte", 0xB3C608, 0x3840254E, "leading_compare_next_byte.reg"),
    ("bpe_success_skips_byte", 0xB3C7A0, 0x8B160295, "plain_backedge.regs"),
    ("retain_incomplete_output", 0xB3C864, 0x52800021, "cleanup_1_1_1_1.clears"),
    ("report_wrong_utf8_error", 0xB3C520, 0x52800048, "invalid_normalized_utf8.writes"),
    ("count_partial_added_twice", 0xB3C648, 0x9100094A, "publish_added_id.count"),
]


def predecessors(image, sha, layout, elf, solver, negative):
    reports = {}
    hashes = {}
    for name in ("chat-input-pipeline", "chat-input", "generation-cleanup", "bpe"):
        raw = (HERE / (name + "-evidence.json")).read_bytes()
        rec = json.loads(raw)
        require(
            any(x["elf_sha256"] == sha for x in rec["images"].values()),
            "incompatible predecessor image",
        )
        reports[name] = rec
        hashes[name] = hashlib.sha256(raw).hexdigest()
    prompt = reports["chat-input-pipeline"]["common_machine_results"]
    require(
        prompt["predecessors"]["chat-input"] == hashes["chat-input"]
        and prompt["core_symbol"] == layout["core_utf8"],
        "UTF-8 handoff",
    )
    caller = reports["chat-input"]["common_machine_results"]
    require(
        caller["symbols"]["token_encode"] == layout["token_encode"]["sha256"]
        and caller["caller_cuts"]["encode_call.args"] == "unsat"
        and caller["caller_feasible"]["encode_call"] == "sat",
        "encoder slice ABI",
    )
    at = int(prompt["encode_call"], 16)
    site = decode(integration.native.elf._linked_data(image, at, 4, 5), at)[at]
    require(
        site.mnemonic == "bl" and site.operands[0].imm == ENC,
        "normal chat calls another encoder",
    )
    zero = reports["generation-cleanup"]["common_native_results"]["symbol_sha256"][
        "memset"
    ]
    require(zero == layout["memset"]["sha256"], "all-length memset binding")
    bpe = reports["bpe"]["common_machine_results"].copy()
    if not negative:
        bpe["semantic_controls"] = {}
    require(
        bpe["symbols"]["bpe"] == layout["bpe"]
        and bpe["symbols"]["token_encode"] == layout["token_encode"],
        "BPE caller/callee mismatch",
    )
    replay = check_bpe(elf, solver, negative)
    require(
        replay.pop("elf_sha256") == sha and replay == bpe,
        "BPE replay differs from pinned evidence",
    )
    return hashes


def run(elf, solver, negative):
    sha = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(sha in IMAGES, "unrecognized service image")
    layout = json.loads((HERE / "encode-driver-layout.json").read_bytes())
    with tempfile.TemporaryDirectory() as d:
        image = integration.bind_code(elf, Path(d), sha, layout)
        codes = {k: (Path(d) / (k + ".bin")).read_bytes() for k in layout}
    programs = {k: decode(raw, int(layout[k]["pc"], 16)) for k, raw in codes.items()}
    data = tables(image, programs)
    deps = predecessors(image, sha, layout, elf, solver, negative)
    cuts = all_cuts(programs["token_encode"])
    searches = {}
    for name, stride in [
        ("letters", 2),
        ("numbers", 2),
        ("spaces", 2),
        ("combining", 2),
        ("decompositions", 6),
    ]:
        interval = name in ("letters", "numbers", "spaces")
        key = "range_search" if interval else "single_record"
        args = (name, TABLES[name][0], data[name + ".bin"]["bytes"], stride, interval)
        searches[name] = (key, args)
        cuts.update(search(programs[key], *args))
    cuts.update(decomposition(programs["normalize"]))
    answers = query(cuts, solver)
    wrong = {
        k: v
        for k, v in answers.items()
        if v != ("sat" if k.endswith(".feasible") else "unsat")
    }
    require(not wrong, f"outer encoder cut failed: {wrong}")
    controls = {}
    if negative:
        for label, site, word, key in MUTATIONS:
            raw = bytearray(codes["token_encode"])
            require(
                struct.unpack_from("<I", raw, site - ENC)[0] != word,
                "ineffective mutation",
            )
            struct.pack_into("<I", raw, site - ENC, word)
            result = query(all_cuts(decode(bytes(raw), ENC)), solver, key)[key]
            require(result == "sat", "mutation failed: " + label)
            controls[label] = result
    if negative:
        for label, site, ins, key in [
            (
                "read_wrong_decomposition_tail",
                0xB40008,
                0xB81F43A8,
                "decomposition_row_4.parts",
            ),
            (
                "reject_exact_scratch_fit",
                0xB3FD0C,
                0x54003EE2,
                "decomposition_available.route",
            ),
        ]:
            raw = bytearray(codes["normalize"])
            struct.pack_into("<I", raw, site - 0xB3FAB0, ins)
            mutation = decomposition(decode(bytes(raw), 0xB3FAB0))
            controls[label] = query(mutation, solver, key)[key]
            require(controls[label] == "sat", "missing decomposition counterexample")
        for label, name, pc, word, goal in [
            (
                "exclusive_interval_upper",
                "letters",
                0xB3C360,
                0x540000E3,
                "letters_found.route",
            ),
            (
                "return_key_instead_of_record",
                "decompositions",
                0xB3C198,
                0xAA1003E1,
                "decompositions_found.result",
            ),
        ]:
            key, args = searches[name]
            raw = bytearray(codes[key])
            off = pc - int(layout[key]["pc"], 16)
            require(
                struct.unpack_from("<I", raw, off)[0] != word,
                "ineffective lookup mutation",
            )
            struct.pack_into("<I", raw, off, word)
            alt = search(decode(bytes(raw), int(layout[key]["pc"], 16)), *args)
            controls[label] = query(alt, solver, goal)[goal]
            require(controls[label] == "sat", "missing lookup counterexample")
    return {
        "elf_sha256": sha,
        "common_machine_results": {
            "symbols": layout,
            "predecessors": deps,
            "tables": data,
            "cuts": answers,
            "controls": controls,
        },
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    print(json.dumps(run(args.elf, args.solver, args.controls), indent=2))
