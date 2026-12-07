#!/usr/bin/env python3
"""Verify the production BF16 decoder from its terminal layer exit through public logits."""

import argparse
import hashlib
import json
import struct
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, ROOT, integration, source_dimensions
from check_large_zero import solve
from check_matvec import discharge, loop_geometry
from check_norm_body import fp_laws, full_trace_queries, prove
from check_norm_sqrt import verify as sqrt_proof
from logit_calls import LAYER_EXIT, NORM_RETURN, check_calls
from logit_return import read_word, replay, require
from norm_call_path import STEP

SOURCE_DIGESTS = {
    "src/decoder.rs": "7ec47a5e014790b473c972e62366d4076cc47b0e1c62a07a7314ae9ec801432c",
    "src/decoder_model.rs": "49b5de63157d5de8675b2b8f1c4e76458d7c6c01d3773d52778f0df6b0a708ff",
    "src/native_float.rs": "8a45fddd8e7299ec3c8dd381894c62ae6f58aaae055788c054c64dae5ece5228",
    "src/output.rs": "0b2e6f8be55e917558c731ee097bb4ee8cd2b65f0202ee6d31658869e2b0e89d",
    "src/qwen3.rs": "3dfabfd28188ec49ccb6c13a33c9dc32a44a3fb4190d635c1f0ef2d33948254f",
    "src/transformer.rs": "71bfb151b8cbde3c19460eebf27058928aeec480b23d891f7abb911bc7ef5a22",
    "src/weights.rs": "d047851ee4feea44cc409b0e2559d8b9283f28a82344a5160a923eca0d62f7bc",
}


def mutants(code, solver):
    controls = {}
    for label, pc, word, cause in [
        ("omit_sign_mask", 0xB3F448, 0xD503201F, "different source NaN test"),
        ("copy_other_lane", 0xB3F45C, 0x0E143C0B, "wrong public output"),
        ("reverse_nan_condition", 0xB3F454, 0x540003A8, "wrong public output"),
        ("store_wrong_lane", 0xB3F458, 0xB81F410A, "wrong public output"),
        ("retain_payload", 0xB3F428, 0x52AFF00A, "wrong public output"),
        ("wrong_width", 0xB3F42C, 0x72A0002C, "wrong buffer or count"),
        ("skip_another_group", 0xB3F43C, 0x91010108, "wrong 32-byte advance"),
        ("return_error_tag", 0xB3F430, 0x52800020, "incorrect success tag"),
        ("restore_x19_from_x20", 0xB3F320, 0xA94553F3, "incorrect restored caller"),
    ]:
        alt = bytearray(code)
        require(read_word(alt, pc) != word, "vacuous instruction control")
        struct.pack_into("<I", alt, pc - STEP, word)
        try:
            replay(alt)
        except ValueError as e:
            require(cause in str(e), f"{label}: unexpected rejection {e}")
        else:
            raise ValueError(f"accepted {label}")
        controls[label] = cause
    for label, pc, word, section, goal in [
        ("short_norm_slice", 0xB3F36C, 0x72A8E1CA, "norm", "descriptor"),
        ("norm_output_into_hidden", 0xB3F390, 0x9101A263, "norm", "abi_and_link"),
        ("short_tied_weights", 0xB3F3F0, 0x52A251AA, "matvec", "descriptor"),
        ("omit_vocabulary_rows", 0xB3F408, 0x72A00024, "matvec", "abi_and_link"),
    ]:
        alt = bytearray(code)
        require(read_word(alt, pc) != word, "vacuous call control")
        struct.pack_into("<I", alt, pc - STEP, word)
        require(
            check_calls(alt, solver)[section][goal] == "sat",
            f"{label} lacks counterexample",
        )
        controls[label] = goal
    return controls


def run(elf, solver, controls):
    source_dimensions()
    for path, h in SOURCE_DIGESTS.items():
        require(
            hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == h,
            f"source equations changed: {path}",
        )
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unrecognized service image")
    layouts = {}
    for file, name in [
        ("embedding-layout", "model_step"),
        ("matvec-layout", "matvec"),
        ("norm-call-layout", "norm"),
        ("norm-sqrt-layout", "sqrtf"),
    ]:
        layouts[name] = json.loads((HERE / (file + ".json")).read_text())[name]
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)
        integration.bind_code(elf, p, digest, layouts)
        step, mat, norm, sqrt = [
            (p / (n + ".bin")).read_bytes()
            for n in ("model_step", "matvec", "norm", "sqrtf")
        ]
    calls = check_calls(step, solver)
    matrix = discharge(mat, solver)
    require(
        all(
            v == "unsat"
            for group in [*calls.values(), *matrix.values()]
            for v in group.values()
        ),
        "failed native obligation",
    )
    result, trace = prove(norm, 1024, NORM_RETURN)
    require(all(result.values()), "wrong final normalization")
    geometry = solve(solver, (HERE / "logit_geometry.smt2").read_text())
    require(
        geometry == ["sat"] + ["unsat"] * 6, "infeasible extent or incorrect bounds"
    )
    # NaN iff exponent bits are all-one and the fraction has a nonzero bit. Both
    # branch domains are inhabited, regardless of sign or signaling/quiet bit.
    classes = solve(
        solver,
        """(set-logic QF_BV)(declare-const b (_ BitVec 32))
(define-fun test () Bool (bvugt (bvand b #x7fffffff) #x7f800000))
(define-fun nan () Bool (and (= ((_ extract 30 23) b) #xff) (distinct ((_ extract 22 0) b) (_ bv0 23))))
(push)(assert test)(check-sat)(pop)(push)(assert (not test))(check-sat)(pop)
(assert (distinct test nan))(check-sat)""",
    )
    require(classes == ["sat", "sat", "unsat"], "wrong binary32 partition")
    return {
        "elf_sha256": digest,
        "source_sha256": SOURCE_DIGESTS,
        "symbols_sha256": {n: d["sha256"] for n, d in layouts.items()},
        "terminal_entry": hex(LAYER_EXIT),
        "calls": calls,
        "norm": result,
        "norm_execution": trace,
        "norm_arithmetic": fp_laws(solver),
        "norm_trace": full_trace_queries(norm, solver, 1024, NORM_RETURN),
        "sqrt": sqrt_proof(sqrt, solver, False),
        "matrix": {k: len(v) for k, v in matrix.items()},
        "matrix_induction": loop_geometry(solver),
        "terminal_geometry": geometry,
        "raw_binary32_classes": classes,
        "public_return": replay(step),
        "instruction_controls": mutants(step, solver) if controls else {},
        "previous_28_layers_proved_here": False,
        "whole_application": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(json.dumps(run(args.elf, args.solver, args.controls), indent=2))
