"""Verify typed host decision feed-through over the authenticated raw packet graph."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
SCORED = PROOF / "padded-auxiliary-scored-driver"
AUX = PROOF / "padded-auxiliary-packet-cuts"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("override_an_unrelated_view", "override_scope",
     "host: |view, signal| if view == where_ && signal == action.signal {",
     "host: |view, signal| if signal == action.signal {"),
    ("admit_a_different_environment_signal", "input_and_choice",
     "matches Some((_, signal)) && signal == action.signal", "matches Some((_, _))"),
    ("reuse_the_old_host_choice_at_the_cut", "input_and_choice",
     "            (action.choice, work)\n        } else {\n            (old.host)",
     "            (old.host)(view, signal)\n        } else {\n            (old.host)"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("typed_raw_choice", rank["BOUNDARY_CHECK"])
    native = rank["load"]("typed_raw_choice_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = SCORED / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("the typed decision feed requires its qualified toolchain")
    pins = dict(previous["inputs_sha256"])
    for path in (HERE / "check.py", HERE / "feed.rs", receipt):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in previous["exports_sha256"].items():
            location = boundary if "confined_boundary" in name else roster
            if sha(location / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    authenticate()
    stage = runpy.run_path(str(STAGE))["stage"]
    with native.checkout_reads() as reads:
        lib, parents = stage(work, native)
    for path in {*parents, *reads, STAGE, RANK, REJECT}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")

    modules = (AUX / "auxiliary.rs", SCORED / "scored.rs", HERE / "feed.rs")
    for source in modules:
        shutil.copyfile(source, lib.with_name(source.name))
    with lib.open("a") as out:
        out.writelines(f"pub mod {source.stem};\n" for source in modules)

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "2"
    partial = [*flags, "--verify-only-module", "feed"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, lib.with_name("feed.rs"), label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 2,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins,
            "exports_sha256": previous["exports_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-typed-raw-choice-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
