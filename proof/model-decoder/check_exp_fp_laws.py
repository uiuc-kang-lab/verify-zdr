#!/usr/bin/env python3
"""Replay the binary32 queries in isolated SMT contexts and validate their results."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

LAWS = (
    "canonical_encoding", "mul_commutes", "add_commutes",
    "negative_product_right", "negative_product_left", "subtract_as_add_neg",
    "negative_coefficient",
    "double_by_addition", "high_coefficient", "low_coefficient",
    "compiled_remainder", "boundary_encodings",
)
CONTROLS = (
    "changed_coefficient", "incorrect_zero_negation", "changed_rounding",
    "fused_rounding",
)
EXPECTED = {**dict.fromkeys(LAWS, "unsat"), **dict.fromkeys(CONTROLS, "sat")}
MARKER = re.compile(r"^; @case (\w+) (sat|unsat)$", re.MULTILINE)
SOURCE = Path(__file__).with_name("exp_fp_laws.smt2")
PREMISES = {
    "negative_coefficient": ("(assert (rightSign y c))", "(assert (subNeg x (mul y c)))"),
    "compiled_remainder": (
        "(assert (addComm (mul y negHi) x))",
        "(assert (hiStep x y))",
        "(assert (addComm (mul y negLo) (add (mul y negHi) x)))",
        "(assert (loStep (sub x (mul y hi)) y))",
    ),
}
GENERAL_LAWS = {
    "negative_product_right": "(assert (not (rightSign x y)))",
    "subtract_as_add_neg": "(assert (not (subNeg x y)))",
    "add_commutes": "(assert (not (addComm x y)))",
    "high_coefficient": "(assert (not (hiStep x y)))",
    "low_coefficient": "(assert (not (loStep x y)))",
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def queries():
    source = SOURCE.read_text()
    parts = MARKER.split(source)
    prelude = parts[0]
    goals = list(zip(parts[1::3], parts[2::3], parts[3::3]))
    if [(name, expected) for name, expected, _ in goals] != list(EXPECTED.items()):
        raise ValueError("missing, duplicate, reordered or unexpected case")
    for name, expected, body in goals:
        # In the joint source push/pop isolate successive obligations. Each
        # subprocess uses a fresh solver, so remove the redundant scope here.
        lines = [line for line in body.splitlines() if not line.startswith(";")]
        block = "\n".join(lines).strip()
        check = "(check-sat-using smt)" if name in PREMISES else "(check-sat)"
        if (not block.startswith("(push 1)\n") or not block.endswith(check + "\n(pop 1)")
                or block.count("(check-sat") != 1):
            raise ValueError(f"{name}: malformed case")
        body = block[len("(push 1)\n"):-len("\n(pop 1)")]
        if name in GENERAL_LAWS and body != GENERAL_LAWS[name] + "\n(check-sat)":
            raise ValueError(f"{name}: the composition needs the unconditional general law")
        if name in PREMISES:
            premises = PREMISES[name]
            if (not body.startswith("\n".join(premises) + "\n(assert (distinct ")
                    or body.count("(assert ") != len(premises) + 1):
                raise ValueError(f"{name}: unexpected premise")
        elif name in LAWS and body.count("(assert ") != 1:
            raise ValueError(f"{name}: unexpected extra assumptions")
        yield name, expected, prelude + body + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", default="z3", help="Z3 executable (default: z3 on PATH)")
    parser.add_argument("--receipt", type=Path, help="write JSON after the entire replay succeeds")
    parser.add_argument("--timeout", type=int, default=300, help="wall seconds per query")
    args = parser.parse_args()
    solver = shutil.which(args.z3)
    if not solver:
        parser.error(f"cannot locate solver {args.z3}")
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    version = subprocess.check_output([solver, "--version"], text=True).strip()
    records = []
    for name, expected, script in queries():
        run = subprocess.run([solver, "-in", "-smt2"], input=script, capture_output=True,
                             text=True, timeout=args.timeout)
        result = run.stdout.strip()
        if run.returncode or run.stderr.strip() or result != expected:
            raise RuntimeError(f"{name}: expected {expected}; got {result!r}, exit {run.returncode}, {run.stderr!r}")
        records.append({"case": name, "result": result, "query_sha256": sha256(script.encode())})
        print(f"{name} {result}", flush=True)
    receipt = {
        "schema": "binary32-exp-laws-v1",
        "solver_version": version,
        "solver_sha256": sha256(Path(solver).read_bytes()),
        "source_sha256": sha256(SOURCE.read_bytes()),
        "checker_sha256": sha256(Path(__file__).read_bytes()),
        "results": records,
    }
    if args.receipt:
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"PASS {len(LAWS)} UNSAT obligations and {len(CONTROLS)} SAT controls")


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.SubprocessError, RuntimeError, ValueError) as exc:
        sys.exit(str(exc))
