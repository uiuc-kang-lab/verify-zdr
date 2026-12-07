"""Construct the weighted V2 population from the actual finite worker rows."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    spec = importlib.util.spec_from_file_location(path.parent.name.replace("-", "_") + "_stage", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(exports, cache, work, focus=False):
    evidence = [PROOF / d / "evidence.json" for d in ("padded-roster-v2", "padded-roster-delivery")]
    evidence.extend([HERE / "evidence.json", HERE / "application-evidence.json"])
    for path in evidence:
        for name, pin in json.loads(path.read_bytes())["inputs_sha256"].items():
            if sha(ROOT / name) != pin:
                raise ValueError(name)
    parent = PROOF / "padded-worker-population/evidence.json"
    deps, inputs, files = load(HERE / "check.py").stage(exports, cache, work)
    src = work / "src"
    lib = src / "lib.rs"
    game = PROOF / "ideal-attestation/joint_game.rs"
    env = PROOF / "ideal-attestation/joint_environment.rs"
    text = lib.read_text()
    if text.count(str(env)) != 1:
        raise ValueError("joint kernel module")
    lib.write_text(text.replace(str(env), str(game)))
    inputs += [game, PROOF / "ideal-attestation/joint_routing.rs", parent, *evidence,
               HERE / "application.rs", HERE / "population.rs", Path(__file__).resolve()]
    with lib.open("a") as sink:
        sink.write("pub mod application;pub mod population;\n")
    shutil.copyfile(HERE / "application.rs", src / "application.rs")
    shutil.copyfile(HERE / "population.rs", src / "population.rs")
    pins = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolpins = json.loads((PROOF / "ideal-attestation/joint_game_evidence.json").read_bytes())["tools_sha256"]
    if any(sha(verus.parent / name) != pin for name, pin in toolpins.items()):
        raise ValueError("verifier")
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40", "--triggers-mode", "silent", *deps]
    opts = ["--verify-only-module", "population"] if focus else ["--no-cheating", "--compile"]
    good = subprocess.run([*flags, *opts, lib], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    result = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not result:
        raise ValueError(good.stdout[-5000:])
    if focus:
        return int(result[1])
    changes = [
        ("drop_parent_row_weight", "children", "h*r::weight(p,j)", "r::weight(p,j)"),
        ("zero_empty_roster_mass", "integrate", "seq![(Seq::empty(),1nat)]", "seq![(Seq::empty(),0nat)]"),
        ("reuse_external_coin_zero", "projection", "(x.coin)(u,i as nat),t.tape[i]", "(x.coin)(u,0),t.tape[i]"),
    ]
    target = src / "population.rs"
    original = target.read_text()
    for label, function, old, new in changes:
        if original.count(old) != 1:
            raise ValueError(label)
        target.write_text(original.replace(old, new))
        bad = subprocess.run([*flags, "--verify-only-module", "population", "--verify-function", function, lib],
                             cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
        if (bad.returncode != 1 or not re.search(r"^error: (postcondition not satisfied|assertion failed|requires not satisfied)", bad.stdout, re.M)
                or re.search(r"error\[E|timed out|resource limit|internal error", bad.stdout, re.I)):
            raise ValueError(label + "\n" + bad.stdout[-3500:])
        target.write_text(original)
    if any(sha(ROOT / path) != pin for path, pin in pins.items()) or any(sha(p) != pin for p, pin in files.items()):
        raise ValueError("inputs changed")
    return {"verified": {"joint_population_graph": int(result[1]),
                         "imported_roster": json.loads(parent.read_bytes())["verified"]},
            "rejected_changes": [x[0] for x in changes], "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp)), indent=2, sort_keys=True))
