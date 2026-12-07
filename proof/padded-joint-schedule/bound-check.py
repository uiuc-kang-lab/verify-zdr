"""Verify the explicit weighted application bound and its first-read loss."""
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
    if not focus:
        evidence += [HERE / "evidence.json", HERE / "ideal-evidence.json", HERE / "application-evidence.json",
                     HERE / "network-ideal-evidence.json", HERE / "population-evidence.json"]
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
               HERE / "application.rs", Path(__file__).resolve()]
    with lib.open("a") as sink:
        sink.write("pub mod application;pub mod ideal;pub mod forward;pub mod network_ideal;pub mod population;pub mod bound;\n")
    shutil.copyfile(HERE / "application.rs", src / "application.rs")
    for name in ["ideal.rs","network_ideal.rs","population.rs","bound.rs"]:
        shutil.copyfile(HERE/name,src/name)
        inputs.append(HERE/name)
    port=PROOF/"shared-responder-v2/forward.rs"
    shutil.copyfile(port,src/"forward.rs")
    inputs.append(port)
    pins = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolpins = json.loads((PROOF / "ideal-attestation/joint_game_evidence.json").read_bytes())["tools_sha256"]
    if any(sha(verus.parent / name) != pin for name, pin in toolpins.items()):
        raise ValueError("verifier")
    flags = [verus, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40", "--triggers-mode", "silent", *deps]
    opts = ["--verify-only-module", "bound"] if focus else ["--no-cheating", "--compile"]
    good = subprocess.run([*flags, *opts, lib], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    result = re.search(r"^verification results:: (\d+) verified, 0 errors", good.stdout, re.M)
    if good.returncode or not result:
        raise ValueError(good.stdout[-5000:])
    if focus:
        return int(result[1])
    changes = [
        ("omit_ideal_loss_from_triangle", "triangle", "<=charge+k*(l+r)", "<=charge+k*l"),
        ("discard_missing_worker_read", "missing_worker", "|u:w::Rows|witness::<N,P,D>(ws,idx,q,z,n,y,gen,u).is_some()",
         "|u:w::Rows|match witness::<N,P,D>(ws,idx,q,z,n,y,gen,u) {Some(w)=>!(w.source is MissingWorker),None=>false}"),
    ]
    target = src / "bound.rs"
    original = target.read_text()
    for label, function, old, new in changes:
        if original.count(old) != 1:
            raise ValueError(label)
        target.write_text(original.replace(old, new))
        bad = subprocess.run([*flags, "--verify-only-module", "bound", "--verify-function", function, lib],
                             cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
        if (bad.returncode != 1 or not re.search(r"^error: (postcondition not satisfied|assertion failed|requires not satisfied|precondition not satisfied)", bad.stdout, re.M)
                or re.search(r"error\[E|timed out|resource limit|internal error", bad.stdout, re.I)):
            raise ValueError(label + "\n" + bad.stdout[-3500:])
        target.write_text(original)
    if any(sha(ROOT / path) != pin for path, pin in pins.items()) or any(sha(p) != pin for p, pin in files.items()):
        raise ValueError("inputs changed")
    return {"verified": {"joint_weighted_bound_graph": int(result[1]),
                         "imported_roster": json.loads(parent.read_bytes())["verified"]},
            "rejected_changes": [x[0] for x in changes], "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp), "--focus" in sys.argv), indent=2, sort_keys=True))
