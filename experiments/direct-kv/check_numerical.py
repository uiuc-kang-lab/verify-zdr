#!/usr/bin/env python3
"""Replay callee numerical proofs on the bound direct-publication service."""

import argparse
import json
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DECODER = ROOT / "proof/model-decoder"
sys.path.insert(0, str(DECODER))

import attention_lanes
import numerical_caller
import check_embedding
import check_matvec
import check_norm_body as norm
import check_norm_sqrt
from check_decoder import integration
from check_large_zero import solve
from kv_lifetime_machine import decoded
from norm_body import NormLayout
from silu_control import loops
from silu_lane import values
from softmax_exp_value import exp_integer_goals


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def bind(elf, directory):
    identity = json.loads((HERE / "layout.json").read_text())["sha256"]
    entries = json.loads((HERE / "numerical-layout.json").read_text())
    integration.bind_code(elf, directory, identity, entries)
    return (
        identity,
        entries,
        {k: (directory / (k + ".bin")).read_bytes() for k in entries},
    )


def changed(raw, offset, new):
    altered = bytearray(raw)
    require(struct.unpack_from("<I", raw, offset)[0] != new, "inert mutation")
    struct.pack_into("<I", altered, offset, new)
    return altered


def fp_bridge(solver):
    fp = (DECODER / "norm_fp.smt2").read_text()
    formula = "(assert (not (= (canonical (add a #x00000000)) (canonical (add #x00000000 a)))))(check-sat)"
    require(solve(solver, fp + formula) == ["unsat"], "first fold")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = Path(tmp) / "fp.json"
        subprocess.run(
            [
                sys.executable,
                DECODER / "check_exp_fp_laws.py",
                "--z3",
                solver,
                "--receipt",
                receipt,
            ],
            stdout=sys.stderr,
            check=True,
        )
        laws = {
            row["case"]: row["result"]
            for row in json.loads(receipt.read_text())["results"]
        }
    for file in ("silu_guard.smt2", "softmax_exp_range.smt2"):
        require(
            solve(solver, (DECODER / file).read_text())
            == ["sat", "unsat", "sat", "unsat"],
            file,
        )
    definitions, goals = exp_integer_goals()
    queries = "".join(
        f"(push)(assert (not {g}))(check-sat)(pop)\n" for g in goals.values()
    )
    require(
        solve(solver, definitions + "(check-sat)\n" + queries)
        == ["sat"] + ["unsat"] * len(goals),
        "exp scale",
    )
    return {
        "norm": norm.fp_laws(solver),
        "fold_positive_zero": "unsat",
        "exp": laws,
        "conversion_and_guards": ["silu_guard", "softmax_exp_range"],
        "integer_exp": list(goals),
    }


def relative_control(entries, raw):
    """The successful offset-based interpreters use no absolute code/data reference."""
    from native_profile import relative

    out = {}
    for name in ("embedding", "matvec", "sqrtf", "silu"):
        pc = int(entries[name]["pc"], 16)
        code = raw[name]
        refs = relative(code, pc)
        if name == "embedding":
            written = {
                ins.reg_name(r)
                for ins in decoded(code, pc).values()
                for r in ins.regs_access()[1]
            }
            require(
                not written
                & {f"{prefix}{i}" for i in range(19, 29) for prefix in ("w", "x")},
                "embedding modifies a caller live register",
            )
        if name == "sqrtf":
            require(
                all(
                    kind == "branch" and pc <= target < pc + len(code)
                    for _, kind, target in refs.values()
                ),
                "non-local reference in integer sqrt",
            )
        # The accepted matvec transitions can be enumerated directly. All their
        # control transfers are local, and RET uses the incoming saved LR.
        if name == "matvec":
            groups = check_matvec.cuts(code)
            executed = {
                i - check_matvec.ENTRY
                for name, (s, _, _) in groups.items()
                if name != "slice_failure"
                for i in s.pcs
            }
            failure_pc = int(entries["slice_fail"]["pc"], 16)
            require(
                refs[0x288] == ("bl", "branch", failure_pc)
                and failure_pc - pc == 0xB95330 - check_matvec.ENTRY,
                "wrong native bounds helper",
            )
            for off in executed & refs.keys():
                _, kind, target = refs[off]
                require(
                    kind == "branch" and pc <= target < pc + len(code),
                    "non-local matrix transition",
                )
        # The embedding model supports no PC-derived data or BL and rejects any
        # such instruction when executed. SiLU's only data/BL relocations are
        # after its successful RET, in the shape-failure handler.
        if name == "silu":
            require(
                all(
                    off >= 1020
                    for off, (_, kind, target) in refs.items()
                    if kind != "branch" or not pc <= target < pc + len(code)
                ),
                "external successful SiLU reference",
            )
        out[name] = {
            "entry": hex(pc),
            "direct_local_branches": sum(
                k == "branch" and pc <= t < pc + len(code) for _, k, t in refs.values()
            ),
        }
    return out


def native_rms(raw, entries, solver, negative):
    body = raw["norm"]
    step = int(entries["model_step"]["pc"], 16)
    entry = int(entries["norm"]["pc"], 16)
    sqrt = int(entries["sqrtf"]["pc"], 16)
    layout = NormLayout(entry, sqrt, entry + 0xDC, entry + 0x68, entry + 0x1A8)
    caller = decoded(raw["model_step"], step)
    widths = {}
    for width, call in [(128, step + 0x988), (1024, step + 0x6F4)]:
        require(
            caller[call].mnemonic == "bl" and caller[call].operands[0].imm == entry,
            "wrong linked norm call",
        )
        checks, counts = norm.prove(body, width, call + 4, layout)
        require(all(checks.values()), f"wrong candidate RMSNorm state: {checks}")
        widths[width] = {
            "return": hex(call + 4),
            "claims": list(checks),
            "trace": counts,
            "dataflow": norm.full_trace_queries(body, solver, width, call + 4, layout),
        }
    controls = {}
    if negative:
        for name, off, word, goal, witness in [
            (
                "drop_second_squared_lane",
                0x8C,
                0x1E242800,
                "positive_zero_serial_fold",
                1,
            ),
            (
                "incorrect_epsilon",
                0xE0,
                0x5286F788,
                "regularized_argument",
                "signed_zero",
            ),
            (
                "incorrect_weight_high_shift",
                0x1E0,
                0x5309218C,
                "all_bf16_output_words",
                "rounding",
            ),
            (
                "restore_wrong_register",
                0x2A0,
                0xA94353F3,
                "preserved_registers",
                "rounding",
            ),
        ]:
            bad = changed(body, off, word)
            require(not norm.prove(bad, layout=layout)[0][goal], name)
            require(
                norm.concrete_witness(bad, goal, witness, layout=layout),
                name + " lacks a value witness",
            )
            controls[name] = goal
    return {"widths": widths, "controls": controls}


def run(elf, solver, negative):
    with tempfile.TemporaryDirectory() as path:
        digest, entries, raw = bind(elf, Path(path))
    routing = relative_control(entries, raw)
    em = check_embedding.check(raw["embedding"], solver)
    mv = check_matvec.discharge(raw["matvec"], solver)
    for checks in (em, mv):
        require(
            all(v == "unsat" for group in checks.values() for v in group.values()),
            "native arithmetic cut",
        )
    geometry = check_matvec.loop_geometry(solver)
    group_conv = """(set-logic QF_BV)(declare-const g (_ BitVec 64))
(assert (bvult g #x1000000000000000))
(define-fun cols () (_ BitVec 64) (bvmul g #x0000000000000008))
(assert (not (and (= (bvlshr cols #x0000000000000003) g)
 (= (bvshl cols #x0000000000000001) (bvmul g #x0000000000000010)))))(check-sat)"""
    require(solve(solver, group_conv) == ["unsat"], "matrix width to byte stride")
    step = int(entries["model_step"]["pc"], 16)
    caller = numerical_caller.run(decoded(raw["model_step"], step), entries, solver)
    require(
        all(v == "unsat" for g in caller.values() for v in g.values()),
        f"caller counterexample: {caller}",
    )
    attention = attention_lanes.run(
        raw["attention"],
        raw["sqrtf"],
        int(entries["attention"]["pc"], 16),
        solver,
        negative,
        changed,
    )

    silu = {"lanes": values(raw["silu"]), "loop_and_frame": loops(raw["silu"], solver)}
    controls = {}
    if negative:
        controls["embedding"] = check_embedding.controls(raw["embedding"], solver)
        group, goal = "group_last", "lane_0"
        changed_mat = changed(raw["matvec"], 0x1E8, 0x6E23DCC4)
        require(
            check_matvec.discharge(changed_mat, solver, (group, goal))[group][goal]
            == "sat",
            "wrong matvec product survived",
        )
        controls["matvec_wrong_operand"] = f"{group}.{goal}"
        try:
            values(changed(raw["silu"], 0x194, 0x4E35D58C))
        except ValueError as e:
            require("simd SiLU value differs" in str(e), str(e))
        else:
            raise ValueError("wrong SiLU coefficient survived")
        controls["silu_wrong_coefficient"] = "SIMD value mismatch"
        for name, offset, word, group, claim in [
            (
                "embedding_destination_shift",
                0xCC,
                0x9101A662,
                "entry_embedding",
                "complete_arguments",
            ),
            ("query_receives_half_width", 0x708, 0x52804002, "query", "arguments"),
            ("key_reuses_normalized_vector", 0x748, 0x52820D08, "key", "arguments"),
        ]:
            altered = changed(raw["model_step"], offset, word)
            result = numerical_caller.run(
                decoded(altered, step), entries, solver, (group, claim)
            )
            require(
                result[group][claim] == "sat",
                name + " lacked a concrete counterexample",
            )
            controls[name] = group + "." + claim

    return {
        "elf_sha256": digest,
        "symbols": entries,
        "relative_control": routing,
        "embedding": em,
        "matvec": mv,
        "matrix_geometry": geometry,
        "matrix_width_conversion": "unsat",
        "silu": silu,
        "caller": caller,
        "caller_geometry": numerical_caller.geometry(solver),
        "attention": attention,
        "sqrt": check_norm_sqrt.verify(raw["sqrtf"], solver, negative),
        "rmsnorm": native_rms(raw, entries, solver, negative),
        "fp": fp_bridge(solver),
        "controls": controls,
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
