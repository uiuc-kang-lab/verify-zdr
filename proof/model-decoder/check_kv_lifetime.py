#!/usr/bin/env python3
"""Check which decoder and workspace writes cover the temporary K/V record."""

import argparse
import hashlib
import json
import re
import struct
import tempfile
from importlib.metadata import version
from pathlib import Path

import check_attention_scores as attention
import check_large_zero as zero
import check_matvec as matvec
import check_norm_body as norm
import check_norm_sqrt as sqrt
from check_decoder import HERE, IMAGES, ROOT, integration, source_dimensions
from kv_lifetime_machine import RESET, SILU, STEP, decoded, require
from kv_lifetime_owner import DROP, reset, workspace
from kv_lifetime_return import last_layer, silu_frame
from softmax_frame import exp_paths, frame_cuts


def native_callsites(raw, start, target):
    return [
        hex(i.address)
        for i in decoded(raw, start).values()
        if i.mnemonic == "bl" and i.operands[0].imm == target
    ]


def all_unsat(groups):
    require(groups and all(group for group in groups.values()), "missing proof group")
    require(
        all(v == "unsat" for g in groups.values() for v in g.values()),
        "native frame counterexample",
    )
    return sum(len(g) for g in groups.values())


def dependencies(raw, solver):
    groups = attention.controls(raw["attention"])
    groups["softmax_frame"] = frame_cuts(raw["attention"])
    gr = attention.discharge(groups, solver)
    norms, _ = norm.prove(raw["norm"])
    require(all(norms.values()) and norms["complete_write_footprint"], "norm frame")
    require(zero.product_sizes(solver), "reset bulk span")
    return {
        "attention_machine_obligations": all_unsat(gr),
        "attention_geometry": list(attention.shape(solver)),
        "attention_exp_paths": exp_paths(raw["attention"])["acyclic_paths"],
        "attention_sqrt_instructions": attention.square_root(raw["sqrtf"], solver),
        "matvec_machine_obligations": all_unsat(
            matvec.discharge(raw["matvec"], solver)
        ),
        "matvec_geometry": list(matvec.loop_geometry(solver)),
        "norm_obligations": list(norms),
        "sqrt_checked": list(
            sqrt.verify(raw["sqrtf"], solver, False)["bitvector_queries"]
        ),
        "memset_machine_obligations": all_unsat(zero.verify(raw["memset"], solver)),
    }


def negative(raw, solver):
    # Change an instruction in a private bytearray and replay the affected claim.
    # Check the semantic diagnostic so unrelated parser failures cannot pass.
    calls = [
        (
            "widen-last-descriptor",
            "model_step",
            STEP,
            0xB3F414,
            0xF90097E8,
            last_layer,
            "store overlaps retained",
        ),
        (
            "redirect-final-output",
            "model_step",
            STEP,
            0xB3F40C,
            0xAA1303E3,
            last_layer,
            "matrix projection arguments",
        ),
        (
            "shorten-output-stride",
            "model_step",
            STEP,
            0xB3F43C,
            0x91004108,
            last_layer,
            "logits loop induction",
        ),
        (
            "restore-short-stack",
            "model_step",
            STEP,
            0xB3F318,
            0x914007FF,
            last_layer,
            "unexpected path|success ABI",
        ),
        (
            "corrupt-silu-loop-cursor",
            "silu",
            SILU,
            0xB3AC94,
            0x1E260308,
            silu_frame,
            "changes address state",
        ),
        (
            "shorten-cache-clear",
            "decoder_reset",
            RESET,
            RESET + 28,
            0xD37FF902,
            reset,
            "cache zero span",
        ),
        (
            "shorten-activation-clear",
            "decoder_reset",
            RESET,
            RESET + 44,
            0x52810002,
            reset,
            "activation zero span",
        ),
        (
            "skip-owner-capacity-byte",
            "workspace_drop",
            DROP,
            DROP + 72,
            0x91000908,
            lambda c: workspace(c, solver),
            "workspace wipe instruction",
        ),
    ]
    out = {}
    for name, part, base, pc, word, check, diagnostic in calls:
        data = bytearray(raw[part])
        require(struct.unpack_from("<I", data, pc - base)[0] != word, "inert control")
        struct.pack_into("<I", data, pc - base, word)
        try:
            check(data)
        except ValueError as exc:
            if not re.search(diagnostic, str(exc)):
                raise ValueError(
                    f"{name} produced unrelated diagnostic: {exc}"
                ) from exc
            out[name] = str(exc)
        else:
            raise ValueError(f"control survived: {name}")
    return out


def run(elf, solver, controls):
    require(version("capstone") == "5.0.6", "use capstone 5.0.6")
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service executable")
    source_dimensions()
    layout = json.loads((HERE / "kv-lifetime-layout.json").read_text())
    for filename, names in [
        ("embedding-layout.json", ["model_step"]),
        ("attention-layout.json", ["attention"]),
        ("matvec-layout.json", ["matvec"]),
        ("norm-call-layout.json", ["norm"]),
        ("norm-sqrt-layout.json", ["sqrtf"]),
        ("layout.json", ["session"]),
    ]:
        fields = json.loads((HERE / filename).read_text())
        layout.update({n: fields[n] for n in names})
    layout["memset"] = json.loads(integration.LAYOUT.read_text())["memset"]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        integration.bind_code(elf, work, digest, layout)
        raw = {key: (work / (key + ".bin")).read_bytes() for key in layout}
    reset_calls = native_callsites(
        raw["chat_bounded"], int(layout["chat_bounded"]["pc"], 16), RESET
    )
    require(
        reset_calls == ["0xb0b5bc", "0xb0b73c", "0xb0b998"], "missing chat reset calls"
    )
    drops = native_callsites(raw["session"], int(layout["session"]["pc"], 16), DROP)
    require(drops == ["0xb0d408", "0xb0d440"], "missing session owner drop")
    fp = """(set-logic QF_BV)(declare-const x (_ BitVec 32))
    (assert (not (= (bvugt (bvand x #x7fffffff) #x7f800000)
      (and (= ((_ extract 30 23) x) #xff) (distinct ((_ extract 22 0) x) (_ bv0 23))))))
    (check-sat)"""
    require(zero.solve(solver, fp) == ["unsat"], "logit classification")
    return {
        "elf_sha256": digest,
        "capstone": version("capstone"),
        "dependencies": dependencies(raw, solver),
        "return": last_layer(raw["model_step"]),
        "silu": silu_frame(raw["silu"]),
        "reset": reset(raw["decoder_reset"]),
        "workspace": workspace(raw["workspace_drop"], solver),
        "callsites": {"chat_to_reset": reset_calls, "session_to_workspace_drop": drops},
        "controls": negative(raw, solver) if controls else {},
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    print(json.dumps(run(a.elf, a.solver, a.controls), indent=2))
