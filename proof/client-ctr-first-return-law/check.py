#!/usr/bin/env python3
"""Replay the first-success refinement with all source-measure parents in the crate."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAF = Path("proof/client-ctr-first-return-law")
BASE = Path("proof/client-ctr-rekey-law")
PARENT = BASE / "evidence.json"
PIN = "f2fd8006a2228d2fa6b119cb0f295a441a82343115ba42168503c7f0a0aec8b2"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def replay(source, baseline, verus, work):
    receipt = baseline / PARENT
    require(sha(receipt) == PIN, "unexpected native source law")
    broad = json.loads(receipt.read_bytes())
    inputs = {}
    for name, digest in broad["inputs_sha256"].items():
        if Path(name).suffix != ".rs" and name not in (str(BASE / "check.py"), str(BASE / "finite.py")):
            continue
        path = (baseline if Path(name).parent == BASE else source) / name
        require(sha(path) == digest, "changed parent input " + name)
        inputs[name] = digest
        if path.suffix == ".rs":
            (work / path.name).write_bytes(path.read_bytes())
    sys.path.insert(0, str(baseline / BASE))
    parent = runpy.run_path(str(baseline / BASE / "check.py"))
    tools = {name: sha(verus if name == "verus" else verus.parent / name) for name in broad["tools_sha256"]}
    require(tools == broad["tools_sha256"], "changed verification tools")
    sharp = (HERE / "sharp.rs").read_text()
    local = work / "sharp.rs"
    local.write_text(sharp)
    sequence = (*parent["EXTERNAL"], *parent["LOCAL"], "sharp")
    (work / "main.rs").write_text("".join("mod " + module + ";\n" for module in sequence) + "fn main() {}\n")
    obligations = parent["verify"](verus, work)
    controls = {}
    for name, fn, old, new in (
        ("make_over_range_first_draw_terminal", "threshold_rows", "support::decode(accepted())) is Waiting",
         "support::decode(accepted())) is Scale"),
        ("undercount_first_over_row", "threshold_rows", "(j-accepted()) as nat", "(j-accepted()-1) as nat"),
        ("claim_a_stronger_numeric_bound", "hundred_bits", hex(1 << 531) + "nat", hex(1 << 532) + "nat"),
    ):
        require(sharp.count(old) == 1, "ambiguous control " + name)
        local.write_text(sharp.replace(old, new))
        parent["verify"](verus, work, ("sharp", fn))
        controls[name] = "sharp::" + fn
    inputs.update({str(LEAF / name): sha(HERE / name) for name in ("sharp.rs", "check.py", "README.md")})
    return {
        "schema": "client-ctr-first-return-law-v1", "parents_sha256": {str(PARENT): PIN}, "inputs_sha256": inputs,
        "tools_sha256": tools, "client_sha256": broad["client_sha256"], "source_revision": broad["source_revision"],
        "strict_verus_obligations": obligations, "semantic_controls": controls, "experiment": broad["experiment"],
        "result": {"events": broad["result"]["source_events"], "positive_returning_horizon": [1, 100],
                   "first_over_rows": 2**96-2**32-1, "total_first_rows": (2**128)*(2**128-1)*(2**128-2),
                   "per_row_pair_choices": broad["result"]["per_row_pair_choices"],
                   "absolute_joint_source_error": "(O/T)*(n*(F+1)+n*(n-1)/2)/H",
                   "hundred_zero_reserved_strict_bits": 531, "applies_to_first_rekey_collision_probability": False},
        "scope": broad["scope"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=HERE.parents[1])
    parser.add_argument("--baseline", type=Path, default=HERE.parents[1])
    parser.add_argument("--verus", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", type=Path)
    mode.add_argument("--output", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="zdr-ctr-first-return-") as directory:
        result = replay(args.source.resolve(), args.baseline.resolve(), args.verus.resolve(), Path(directory))
    raw = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    if args.output:
        args.output.write_bytes(raw)
    else:
        require(args.check.read_bytes() == raw, "different frozen receipt")
    print(f"{result['strict_verus_obligations']} strict obligations; {len(result['semantic_controls'])} semantic controls")
