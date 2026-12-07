"""Replay a fixed public calibration histogram on independently enrolled Qwen/Snow sessions."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import weighted_local as parent

HERE = Path(__file__).resolve().parent
PARENT = HERE / "weighted_local-evidence.json"
PARENT_SHA = "4608baf63282de3ffadac14976e9ec4c948138fe24b2773aba358fc417517ab9"
CALIBRATED = HERE / "calibrated.rs"
CALIBRATED_SHA = "0047296a90bf6b21d8e2773fa52d0a32d2ffcbaf266238abeb2c28976e3eb5f2"
FIXTURE = HERE / "calibrated_local.rs.in"
MARK = "Public histogram replay completed on both enrolled Qwen dispatchers"
PROFILE = "public_histogram=[(0, 1), (5, 2)] eligible=93 rank0_words=21845 rank5_words=43691 words_by_socket=[21845, 0]"
sha = parent.sha


def require_files(root, pins):
    for name, pin in pins.items():
        if sha(root / name) != pin:
            raise ValueError(f"different input {name}")


def stage(work, weights):
    require_files(HERE, {PARENT.name: PARENT_SHA, CALIBRATED.name: CALIBRATED_SHA})
    prior = json.loads(PARENT.read_bytes())
    require_files(HERE, prior["source_sha256"])
    cargo, enrolled = parent.stage(work, weights)
    require_files(cargo, prior["generated_sha256"])
    for name in ("selected_model_sha256", "arm_trees_sha256", "socket_to_context", "request_id_hex",
                 "registry_packages", "registry_sha256"):
        if enrolled[name] != prior[name]:
            raise ValueError(f"different enrolled {name}")
    package = cargo / "response_token_budget"
    shutil.copyfile(CALIBRATED, package / CALIBRATED.name)
    with (package / "lib.rs").open("a") as stream:
        stream.write("pub mod calibrated;\n")

    # Retain both earlier fixed-schedule arm bodies and all their byte, receipt
    # and private-recipient assertions. Only the public policy setup changes.
    shutil.copyfile(FIXTURE, cargo / "calibrated_local.rs")
    sessions = cargo / "profiled_sessions.rs"
    edit = parent.local.profiled.vectors.checked_once
    text = edit(sessions.read_text(), 'const EXPECTED_BODY: u32=5;', 'include!("calibrated_local.rs");\nconst EXPECTED_BODY: u32=5;')
    text = edit(text, "    const SCHEDULES:[(bool,[u16;2]);2]=[(false,[1,0]),(true,[2,0])];\n", "")
    text = edit(text, "Policy::install(&support,61440,vec![0,5,5]).unwrap()", "calibrated_policy(&support)")
    text = edit(text, "[21846,43690,0]", "[21845,43691,0]")
    sessions.write_text(edit(text, "    adaptive_trials(weights,model,d,&support,&policy);\n", ""))
    main = cargo / "main.rs"
    main.write_text(edit(main.read_text(), parent.MARK, MARK))
    return cargo, prior


def replay(work, weights):
    paths = (Path(__file__).resolve(), FIXTURE, CALIBRATED)
    inputs = {p.name: sha(p) for p in paths}
    cargo, prior = stage(work, weights)
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    packages = parent.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(packages), separators=(",", ":")).encode()).hexdigest()
    if (len(packages), digest) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different offline package inventory")
    output = subprocess.check_output(["cargo", "build", "--release", "--locked", "--offline", "--quiet",
                                      "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    binary, = [r["executable"] for r in map(json.loads, output.splitlines())
               if r.get("reason") == "compiler-artifact" and r["target"]["name"] == prior["cargo_target"]
               and r.get("executable")]
    lines = subprocess.check_output([binary, weights], cwd=cargo, timeout=600, text=True).splitlines()
    normal, quiet = prior["executions"][:2]
    if lines != [PROFILE, normal.replace("words=[1, 0]", "words=[21845, 0]", 1),
                 quiet.replace("words=[2, 0]", "words=[21845, 0]", 1), MARK]:
        raise ValueError(f"different calibrated session observations {lines!r}")
    require_files(HERE, inputs)
    require_files(cargo, {"calibrated_local.rs": inputs[FIXTURE.name]})
    require_files(cargo / "response_token_budget", {CALIBRATED.name: CALIBRATED_SHA})
    return {
        "schema": "selected-one-token-calibrated-sessions/v1", "weighted_local_evidence_sha256": PARENT_SHA,
        "source_sha256": inputs, "selected_model_sha256": prior["selected_model_sha256"],
        "arm_trees_sha256": prior["arm_trees_sha256"], "socket_to_context": prior["socket_to_context"],
        "request_id_hex": prior["request_id_hex"], "registry_packages": len(packages), "registry_sha256": digest,
        "cargo_target": prior["cargo_target"], "token_ceiling": 1, "response_cap": 61440, "eligible_ranks": 93,
        "nonzero_public_counts": {"0": 1, "5": 2}, "exact_word_totals": {"0": 21845, "5": 43691},
        "fixed_words_by_socket": [21845, 0], "selected_ranks_by_socket": [5, 0],
        "sessions_per_arm": 4, "withheld_calls_per_arm": 4, "executions": lines,
        "generated_sha256": {name: sha(cargo / name) for name in (*prior["generated_sha256"], "calibrated_local.rs")},
        "scope": "Both arms use the same public histogram and predeclared words in two shared schedules. "
                 "Each seat withholds its first sampling call. After activation, the stock game response is "
                 "published in the first schedule and Quiet in the second. The other seat delivers the "
                 "selected worker's cancellation to its own private recipient. The histogram is a fixture input.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=parent.local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="calibrated-sessions-") as root:
        result = replay(Path(root), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
