#!/usr/bin/env python3
"""Replay the restricted ideal-cipher reduction over the frozen native source model."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from finite import replay

HERE = Path(__file__).resolve().parent
LEAF = Path("proof/client-ctr-rekey-law")
PARENT = "proof/client-ctr-block-state/evidence.json"
PIN = "f13c60c0106fb8b769027792d3a9036c007d3f2640417e959ac3a96eaf96bc9a"
EXTERNAL = {
    "history": "proof/client-p384-native-blinding/history.rs",
    "law": "proof/client-p384-retained-draw/law.rs",
    "support": "proof/client-ctr-block-state/support.rs",
    "sampling": "proof/client-ctr-block-state/sampling.rs",
}
LOCAL = ("permutation", "coupling", "mass", "transfer")
MUTATIONS = (
    ("assign_counter_from_block_five", "coupling", "fresh_response", "v:get(e,v,5)", "v:get(e,v,4)"),
    ("resample_when_revisiting_key", "coupling", "reused",
     "if s.db.contains_key(s.k) {s.db}", "if false {s.db}"),
    ("omit_rekey_second_half", "permutation", "layout",
     "==(six(t).f)(3)*b()+(six(t).f)(4)", "==(six(t).f)(3)*b()+(six(t).f)(3)"),
    ("lose_a_first_collision", "mass", "hundred", "==100*f+5050", "==100*f+5049"),
    ("double_count_zero_horizon", "transfer", "reference_mass",
     "ensures integral(n,w)==exact(n,o,e)", "ensures integral(n,w)==1+exact(n,o,e)"),
)


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(verus, work, control=None):
    options = ["--no-cheating"] if control is None else [
        "--verify-only-module", control[0], "--verify-function", "*" + control[1]]
    run = subprocess.run([verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "20",
                          "--triggers-mode", "silent", *options, "main.rs"],
                         cwd=work, text=True, capture_output=True, timeout=360)
    log = run.stdout + run.stderr
    match = re.search(r"verification results:: (\d+) verified, (\d+) errors?", log)
    require(match is not None, "missing verifier result\n" + log[-1800:])
    count, errors = map(int, match.groups())
    if control is None:
        require(run.returncode == errors == 0 and count > 90 and "partial verification" not in log,
                "strict verification failed\n" + log[-1900:])
    else:
        require(run.returncode != 0 and errors > 0 and control[0] + ".rs:" in log
                and ("postcondition not satisfied" in log or "assertion failed" in log)
                and "resource limit" not in log and "timed out" not in log,
                "unexpected negative diagnostic " + str(control) + "\n" + log[-1900:])
    return count


def check(source, verus, work):
    require(sha(source / PARENT) == PIN, "different native private CTR state parent")
    parent = json.loads((source / PARENT).read_bytes())
    selected = parent["result"]
    require(selected["output_blocks"] == [1, 2, 3] and selected["next_key_blocks"] == [4, 5]
            and selected["next_counter_block"] == 6 and selected["maximum_returning_attempts_without_uniformity"] == 100,
            "different six-block layout or caller bound")
    paths = {name: source / path for name, path in EXTERNAL.items()}
    for name, path in EXTERNAL.items():
        require(sha(paths[name]) == parent["inputs_sha256"][path], "different native source " + path)
    paths.update({name: HERE / (name + ".rs") for name in LOCAL})
    for name, path in paths.items():
        (work / (name + ".rs")).write_bytes(path.read_bytes())
    (work / "main.rs").write_text("".join("mod " + name + ";\n" for name in paths) + "fn main() {}\n")
    tools = {name: sha(verus if name == "verus" else verus.parent / name)
             for name in ("verus", "rust_verify", "vstd.vir", "z3")}
    require(all(value == parent["tools_sha256"][name] for name, value in tools.items()), "changed verifier")
    obligations = verify(verus, work)
    controls = {}
    for label, module, function, old, new in MUTATIONS:
        original = paths[module].read_text()
        require(original.count(old) == 1, "ambiguous mutation " + label)
        target = work / (module + ".rs")
        target.write_text(original.replace(old, new))
        verify(verus, work, (module, function))
        target.write_text(original)
        controls[label] = module + "::" + function
    inputs = {path: sha(source / path) for path in EXTERNAL.values()}
    inputs.update({str(LEAF / path.name): sha(path) for path in
                   [*(paths[name] for name in LOCAL), HERE / "README.md", HERE / "check.py", HERE / "finite.py"]})
    return {
        "schema": "client-ctr-rekey-law-v1", "parents_sha256": {PARENT: PIN}, "inputs_sha256": inputs,
        "client_sha256": parent["client_sha256"], "source_revision": parent["source_revision"],
        "tools_sha256": tools, "strict_verus_obligations": obligations, "semantic_controls": controls,
        "finite_permutation_test": replay(),
        "result": {
            "first_rekey_collision_numerator": "n*(F+1)+n*(n-1)/2",
            "per_row_pair_choices": (2**128-3)*(2**128-4), "horizon": 100,
            "hundred_numerator": "100*F+5050", "no_reserved_labels_strict_bits": 243,
            "source_score": "two-sided additive joint-event error against sampling::mass",
            "source_events": ["supported scalar rank interval", "waiting", "exhaustion"],
            "conditioned_on_all_reference_output_triples": True, "reused_key_uses_installed_table": True,
            "output_blocks": [1, 2, 3], "next_key_blocks": [4, 5], "next_counter_block": 6,
        },
        "experiment": {"seed": "fixed independently of unused ideal tables", "seed_key_fresh": True,
                       "reserved_labels_fixed": True, "per_key_uniform_independent_permutation": True,
                       "other_cipher_queries": 0, "additional_input_bytes": 0, "reseeds": 0,
                       "returning_successful_provider_and_import_only": True},
        "scope": {"real_AES_replacement": False, "seed_quality": False, "operator_release": False,
                  "wall_clock_termination": False, "conditional_uniform_scalar_on_actual_keyed_run": False},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--source", type=Path, default=HERE.parents[1])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", type=Path)
    mode.add_argument("--output", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="zdr-ideal-rekey-") as directory:
        evidence = check(args.source.resolve(), args.verus.resolve(), Path(directory))
    raw = (json.dumps(evidence, sort_keys=True, indent=2) + "\n").encode()
    if args.check:
        require(args.check.read_bytes() == raw, "different frozen receipt")
    else:
        args.output.write_bytes(raw)
    print(f"{evidence['strict_verus_obligations']} strict obligations; {len(MUTATIONS)} semantic controls")


if __name__ == "__main__":
    main()
