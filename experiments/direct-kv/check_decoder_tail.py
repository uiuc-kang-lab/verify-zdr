#!/usr/bin/env python3
"""Check the direct-candidate feed-forward calls and final BF16 output boundary."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_numerical import ROOT, bind, changed, require
from decoder_tail import run as calls
from tail_arithmetic import canonical, geometry, residual
from check_terminal_logits import SOURCE_DIGESTS
from check_large_zero import solve
from check_matvec import discharge, loop_geometry
from check_norm_body import prove, full_trace_queries
from norm_body import NormLayout
from kv_lifetime_machine import decoded
from silu_control import loops
from silu_lane import values


def controls(blob, e, solver):
    results = {}
    entry = int(e["model_step"]["pc"], 16)

    def alter(off, mask, value):
        w = struct.unpack_from("<I", blob, off)[0]
        return changed(blob, off, (w & ~mask) | value)

    for name, off, mask, value, cut, claim in [
        (
            "gate_output_is_up_vector",
            0x1480,
            0xFFFF << 5,
            0xC068 << 5,
            "gate_matrix",
            "actual_arguments",
        ),
        (
            "down_reads_up",
            0x14F0,
            31 << 16,
            22 << 16,
            "down_matrix",
            "actual_arguments",
        ),
        ("skip_last_layer", 0x1550, 0xFFF << 10, 27 << 10, "final_layer", "edge"),
        (
            "use_short_weight_tail",
            0x1634,
            0xFFFF << 5,
            0x470C << 5,
            "final_norm",
            "packed_slice",
        ),
        (
            "truncate_tied_rows",
            0x16D0,
            0xFFFF << 5,
            1 << 5,
            "tied_vocabulary",
            "actual_arguments",
        ),
        ("return_wrong_tag", 0x16F8, 0xFFFF << 5, 1 << 5, "logit_setup", "success"),
        (
            "skip_eight_outputs",
            0x1704,
            0xFFF << 10,
            64 << 10,
            "logit_next_group",
            "next_address",
        ),
        (
            "restore_alternate_gpr",
            0x15E8,
            31 | (31 << 10),
            19 | (20 << 10),
            "public_return",
            "nonvolatile_registers",
        ),
    ]:
        alt = alter(off, mask, value)
        r = calls(decoded(alt, entry), e, solver, (cut, claim))
        require(r == {cut: {claim: "sat"}}, f"surviving {name}: {r}")
        results[name] = cut + "." + claim
    for name, start, end, off in [
        ("first_residual_repeats_low_half", 0x133C, 0x1364, 0x1350),
        ("last_residual_repeats_low_half", 0x1518, 0x1540, 0x152C),
    ]:
        r = residual(
            alter(off, 31 << 16, 1 << 16),
            start,
            end,
            solver,
            "eight_rounded_words_and_all_other_bytes",
        )
        require(list(r.values()) == ["sat"], f"surviving {name}: {r}")
        results[name] = "eight_rounded_words_and_all_other_bytes"
    for name, off, w, reason in [
        ("keep_signed_nan_payload", 0x1710, 0xD503201F, "different source NaN test"),
        ("copy_wrong_public_lane", 0x1724, 0x0E143C0B, "wrong public output"),
    ]:
        try:
            canonical(changed(blob, off, w))
        except ValueError as exc:
            require(reason in str(exc), str(exc))
        else:
            raise ValueError("surviving " + name)
        results[name] = reason
    return results


def run(elf, solver, negative):
    with tempfile.TemporaryDirectory() as tmp:
        digest, e, raw = bind(elf, Path(tmp))
    for f, h in SOURCE_DIGESTS.items():
        require(
            hashlib.sha256((ROOT / f).read_bytes()).hexdigest() == h,
            "different source " + f,
        )
    step = int(e["model_step"]["pc"], 16)
    norm = int(e["norm"]["pc"], 16)
    layout = NormLayout(
        norm, int(e["sqrtf"]["pc"], 16), norm + 0xDC, norm + 0x68, norm + 0x1A8
    )
    code = raw["model_step"]
    results = calls(decoded(code, step), e, solver)
    for k, start, end in [
        ("projected_residual", 0x133C, 0x1364),
        ("feed_forward_residual", 0x1518, 0x1540),
    ]:
        results[k] = residual(code, start, end, solver)
    matrix = discharge(raw["matvec"], solver)
    for d in [results, matrix]:
        require(
            all(x == "unsat" for v in d.values() for x in v.values()), f"native cut {d}"
        )
    norms = {}
    for name, offset in [("after_attention", 0x1450), ("after_last_layer", 0x1670)]:
        checks, counts = prove(raw["norm"], 1024, step + offset, layout)
        require(all(checks.values()), "normalization return at " + name)
        norms[name] = {
            "post": list(checks),
            "machine_replay": counts,
            "dataflow": full_trace_queries(
                raw["norm"], solver, 1024, step + offset, layout
            ),
        }
    classes = solve(
        solver,
        """(set-logic QF_BV)(declare-const b (_ BitVec 32))
(define-fun test () Bool (bvugt (bvand b #x7fffffff) #x7f800000))
(define-fun nan () Bool (and (= ((_ extract 30 23) b) #xff) (distinct ((_ extract 22 0) b) (_ bv0 23))))
(push)(assert test)(check-sat)(pop)(push)(assert (not test))(check-sat)(pop)
(assert (distinct test nan))(check-sat)""",
    )
    require(classes == ["sat", "sat", "unsat"], "binary32 NaN predicate")
    return {
        "elf_sha256": digest,
        "source_sha256": SOURCE_DIGESTS,
        "model_step_sha256": e["model_step"]["sha256"],
        "caller_and_residual": results,
        "geometry": geometry(solver),
        "canonical": canonical(code),
        "raw_class_partition": classes,
        "norms": norms,
        "matrix": {k: len(v) for k, v in matrix.items()},
        "matrix_geometry": loop_geometry(solver),
        "silu_loops": loops(raw["silu"], solver),
        "silu_lanes": values(raw["silu"]),
        "mutations": controls(code, e, solver) if negative else {},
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
