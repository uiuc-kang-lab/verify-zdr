"""Check the complete V2 experiment and the roster separately, then import both exports."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
ROSTER = PROOF / "padded-worker-population"
GAME = PROOF / "ideal-attestation"
V2_SOURCES = [GAME / f for f in ("joint_game.rs", "joint_environment.rs", "joint_routing.rs")]
V2_SOURCES.append(ROOT / "tee/boundary/src/finite_oracle.rs")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def authenticate(receipt):
    data = json.loads(receipt.read_bytes())
    for name, expected in data["inputs_sha256"].items():
        if digest(ROOT / name) != expected:
            raise ValueError(name)
    return data


def check(exports, work, cache=None):
    receipt = ROSTER / "evidence.json"
    recorded = authenticate(receipt)
    v2 = GAME / "joint_game_evidence.json"
    previous = GAME / "joint_environment_evidence.json"
    # The V2 proof source is unchanged. Rebuild it against the roster's
    # authenticated current boundary, whose unrelated attestation files evolved.
    v2_record = json.loads(v2.read_bytes())
    previous_record = json.loads(previous.read_bytes())
    history = {**v2_record["inputs_sha256"], **previous_record["inputs_sha256"]}
    for path in [previous, *V2_SOURCES]:
        if history[str(path.relative_to(ROOT))] != digest(path):
            raise ValueError(str(path))
    checkpoint = HERE / "roster-exports.json"
    paths = [receipt, checkpoint, v2, previous, *V2_SOURCES, HERE / "join.rs", HERE / "check.py"]
    pins = {str(p.relative_to(ROOT)): digest(p) for p in paths}
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if any(digest(verus.parent / name) != pin for name, pin in v2_record["tools_sha256"].items()):
        raise ValueError("V2 verifier")
    flags = [verus, "--no-cheating", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    def verify(args):
        proc = subprocess.run([*flags, *args], cwd=work, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=1800)
        tally = re.search(r"^verification results:: (\d+) verified, 0 errors", proc.stdout, re.M)
        if proc.returncode or tally is None:
            raise ValueError(proc.stdout[-4000:])
        return int(tally[1])

    if cache:
        captured = json.loads(checkpoint.read_bytes())
        if captured["parent"] != digest(receipt):
            raise ValueError("different cached roster receipt")
        for filename, expected in captured["exports"].items():
            path = (exports if "confined_boundary" in filename else cache) / filename
            if digest(path) != expected:
                raise ValueError(filename)
            if path.parent == cache:
                shutil.copyfile(path, work / filename)
        base, n = recorded["verified"]["primitive_base"], recorded["verified"]["joined"]
    else:
        spec = importlib.util.spec_from_file_location("worker_roster", ROSTER / "check.py")
        parent = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parent)
        _, full_deps, base, _, _ = parent.stage(exports, work)
        n = verify([*full_deps, "--crate-name", "roster", "--compile", "--export", "roster.vir", "src/lib.rs"])
        if n != recorded["verified"]["joined"] or base != recorded["verified"]["primitive_base"]:
            raise ValueError("different roster graph")
    manifests = {p.name: digest(p) for p in [work / "roster.vir", work / "libroster.rlib",
                work / "base.vir", work / "libprivacy_base.rlib",
                exports / "confined_boundary.vir", exports / "libconfined_boundary.rlib"]}
    (work / "roster-manifest.json").write_text(json.dumps({"parent": digest(receipt), "exports": manifests}))
    boundary = ["--extern", f"confined_boundary={exports}/libconfined_boundary.rlib",
                "--import", f"confined_boundary={exports}/confined_boundary.vir"]
    v = verify([*boundary, "--compile", "--crate-name", "joint_game", "--export", "joint.vir", str(V2_SOURCES[0])])
    if v != v2_record["strict_combined_article"]:
        raise ValueError("different V2 graph")
    local_deps = [*boundary, "--extern", f"privacy_base={work}/libprivacy_base.rlib",
                  "--import", f"privacy_base={work}/base.vir", "-L", f"dependency={work}", "-L", f"dependency={exports}",
                  "--extern", f"roster={work}/libroster.rlib", "--import", f"roster={work}/roster.vir",
                  "--extern", f"joint_game={work}/libjoint_game.rlib", "--import", f"joint_game={work}/joint.vir"]
    entry = work / "application.rs"
    entry.write_text("pub use roster::{mixture,noise,routing,traffic,two,workers};\npub mod join;\n")
    source = work / "join.rs"
    original = (HERE / "join.rs").read_text()
    source.write_text(original)
    j = verify([*local_deps, "--compile", str(entry)])
    controls = [
        ("drop_private_or_public_exterior_on_ideal_arm", "add_cost", "{e+k*(l+r)}", "{e+k*l}"),
        ("advance_router_twice", "replay", "r::next(s.1,q,a)),(q,a)", "r::next(r::next(s.1,q,a),q,a)),(q,a)"),
        ("replace_full_trial_marginal_with_total_weight", "swapped_test",
         "forall|test:spec_fn(Trial)->bool| #[trigger] b::passes(rows,test)==selection::<P>(s,d,arm,test)",
         "b::passes(rows,|_|true)==selection::<P>(s,d,arm,|_|true)"),
    ]
    for label, target, old, new in controls:
        if original.count(old) != 1:
            raise ValueError(label)
        source.write_text(original.replace(old, new))
        cmd = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent", "--rlimit", "40",
               *local_deps, "--verify-only-module", "join", "--verify-function", target, entry]
        proc = subprocess.run(cmd, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        if (proc.returncode != 1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)", proc.stdout, re.M)
                 or re.search(r"error\[E|reached the resource limit|timed out|internal error", proc.stdout, re.I)):
            raise ValueError(label + "\n" + proc.stdout[-3500:])
    source.write_text(original)
    if any(digest(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("inputs changed during replay")
    return {"verified": {"primitive_base": base, "roster": n, "joint_game": v, "application": j},
            "roster_exports_sha256": manifests, "rejected_changes": [r[0] for r in controls], "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("exports", type=Path)
    parser.add_argument("--work", type=Path)
    parser.add_argument("--cache", type=Path, help="reuse the exact roster export identified by roster-exports.json")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = (args.work or Path(tmp)).resolve()
        work.mkdir(parents=True, exist_ok=True)
        if any(work.iterdir()):
            raise ValueError("replay requires an empty working directory")
        print(json.dumps(check(args.exports.resolve(), work, args.cache.resolve() if args.cache else None), indent=2, sort_keys=True))
