"""Verify exact terminal-view distance over the original stopped laws."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import tempfile


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
PREDECESSOR = PROOF / "padded-v2-terminal-view-bound"
PREDECESSOR_PIN = "c6456f0828c60b26e62e0377dbc83d63d7dedf9c70545510c6be8c2be4720470"
LOCAL = {"distance": "distance", "mixture": "mixture", "application": "distance_application"}
CONTROLS = (
    ("distance", "positive_selected", "choose_the_negative_excess_as_the_positive_event",
     "&& signed_at(bins[i],left_total(bins),right_total(bins)) > 0",
     "&& signed_at(bins[i],left_total(bins),right_total(bins)) < 0"),
    ("distance", "qualified_common", "credit_the_larger_certified_mass_as_common",
     "if left(view) <= right(view) { left(view) } else { right(view) }",
     "if left(view) >= right(view) { left(view) } else { right(view) }"),
    ("distance_application", "bin_scores", "discard_the_original_right_view_mass",
     "distance::Bin { view: v, left: left(v), right: right(v) }",
     "distance::Bin { view: v, left: left(v), right: 0nat }"),
    ("distance_application", "mixture_scores", "discard_original_setup_weights_in_view_masses",
     "row.1 * mass((m.source)(row.0),m.width,m.depth,view)",
     "mass((m.source)(row.0),m.width,m.depth,view)"),
    ("mixture", "accumulate", "complement_the_tape_conditioned_maximizing_test",
     "|c:C,v:V| d::best(law(c))(v)", "|c:C,v:V| !d::best(law(c))(v)"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_predecessor():
    path = PREDECESSOR / "evidence.json"
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PREDECESSOR_PIN:
        raise ValueError("changed predecessor terminal-view receipt")
    receipt = json.loads(raw)
    if receipt["strict_flags"] != ["--no-cheating", "--compile"] or receipt["verified"] <= 0:
        raise ValueError("predecessor terminal-view receipt lacks strict verification")
    return receipt, {str(path.relative_to(ROOT)): PREDECESSOR_PIN, **receipt["inputs_sha256"]}


def check(work, focus):
    receipt, pins = read_predecessor()
    selected = ("distance",)
    if focus is None:
        selected = tuple(LOCAL)
    elif focus != "distance":
        selected += (focus,)
    for path in (HERE / "check.py", *(HERE / (name + ".rs") for name in selected)):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("terminal_view_distance_boundary", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    if receipt["toolchain"] != identity:
        raise ValueError("changed predecessor verifier identity")
    original = runpy.run_path(str(PREDECESSOR / "check.py"))
    lib = original["stage"](work, pins, original["LOCAL"])
    with lib.open("a") as crate:
        for name in selected:
            module = LOCAL[name]
            source = original["staged_bytes"](HERE / (name + ".rs"), pins)
            (work / (module + ".rs")).write_bytes(source)
            crate.write(f"pub mod {module};\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", LOCAL[focus], lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()

    strict = ["--no-cheating", "--compile"]
    verified = verifier.strict([*flags, *strict, lib], work)
    rejected = [original["rejected_control"](verifier, flags, work, lib, control) for control in CONTROLS]
    authenticate()
    return {"verified": verified, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", choices=LOCAL)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="terminal-view-distance-") as directory:
        result = check(Path(directory), options.focus)
        print(result if options.focus else json.dumps(result, indent=2, sort_keys=True))
