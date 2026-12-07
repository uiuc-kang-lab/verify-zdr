"""Replay the cancellation and public-histogram branches of one causal proposal policy."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import poll_local as polls

HERE = Path(__file__).resolve().parent
POLL_PIN = "3189059243be33a6ca9781b697b1a0881ddd6f0396f662b74588d39108ed40c6"
CALIBRATION_PIN = "7a08b866db39344ab7f33bc49289b5b7487d284b010142cba5442ddf34e8c3b5"
PROPOSAL_PIN = "70c6e62c1ddecc5b0c5836aa5e0e975fa0d73e4cb6335a877f9d3e1dbe087e00"
FIXTURE = HERE / "proposal_local.rs.in"
MARK = "Both registered seats completed the causal proposal replay"
LINE = "socket_order=[1, 0] proposal_draws=[0, 1] word=21845 ciphertexts=[26, 31] receipts=2 private_statuses=[2, 0]"
sha = polls.sha


def receipt(name, pin):
    polls.require_files(HERE, {name: pin})
    record = json.loads((HERE / name).read_bytes())
    polls.require_files(HERE, record["source_sha256"])
    return record


def stage(work, weights):
    poll = receipt("poll_local-evidence.json", POLL_PIN)
    calibration = receipt("calibrated_local-evidence.json", CALIBRATION_PIN)
    weighted = receipt("weighted_local-evidence.json", calibration["weighted_local_evidence_sha256"])
    cargo, _ = polls.stage(work, weights)
    polls.require_files(cargo, poll["generated_sha256"])
    for key in ("arm_trees_sha256", "selected_model_sha256", "socket_to_context", "request_id_hex",
                "registry_packages", "registry_sha256"):
        if len({json.dumps(r[key], sort_keys=True) for r in (poll, calibration, weighted)}) != 1:
            raise ValueError(f"inconsistent predecessor {key}")
    package = cargo / "response_token_budget"
    modules = {
        "weighted.rs": weighted["source_sha256"]["weighted.rs"],
        "calibrated.rs": calibration["source_sha256"]["calibrated.rs"],
        "causal_proposal.rs": PROPOSAL_PIN,
    }
    polls.require_files(HERE, modules)
    with (package / "lib.rs").open("a") as f:
        for name in modules:
            shutil.copyfile(HERE / name, package / name)
            f.write("pub mod " + Path(name).stem + ";\n")
    shutil.copyfile(FIXTURE, cargo / "profiled_sessions.rs")
    edit = polls.local.profiled.vectors.checked_once
    for mode in ("real", "comparison"):
        arm = cargo / f"profiled_{mode}_arm.rs"
        text = edit(arm.read_text(), "    mut d: Deployment,",
                    "    mut d: Deployment,\n    proposal_policy: &Policy,\n    tape: &mut Tape,")
        old = f"exercise_poll!({mode},app,journal,deadlines,watches,audit,sinks,flights,requests)"
        new = f"exercise_proposal!({mode},app,journal,deadlines,watches,audit,sinks,flights,requests,proposal_policy,tape)"
        arm.write_text(edit(text, old, new))
    main = cargo / "main.rs"
    main.write_text(edit(main.read_text(), polls.MARK, MARK))
    return cargo, poll, modules


def replay(work, weights):
    files = (Path(__file__).resolve(), FIXTURE, HERE / "causal_proposal.rs")
    inputs = {p.name: sha(p) for p in files}
    cargo, prior, modules = stage(work, weights)
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    registry = polls.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(registry), separators=(",", ":")).encode()).hexdigest()
    if (len(registry), digest) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different offline package inventory")
    output = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
                                      "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    binary, = [row["executable"] for row in map(json.loads, output.splitlines())
               if row.get("reason") == "compiler-artifact" and row["target"]["name"] == prior["cargo_target"]
               and row.get("executable")]
    lines = subprocess.check_output([binary, weights], cwd=cargo, text=True, timeout=600).splitlines()
    if lines != [LINE, MARK]:
        raise ValueError(f"different causal proposal observations {lines!r}")
    polls.require_files(HERE, inputs)
    polls.require_files(cargo, {"profiled_sessions.rs": inputs[FIXTURE.name]})
    polls.require_files(cargo / "response_token_budget", modules)
    return {
        "schema": "selected-causal-proposal-sessions/v1",
        "poll_local_evidence_sha256": POLL_PIN, "calibrated_local_evidence_sha256": CALIBRATION_PIN,
        "source_sha256": inputs, "selected_model_sha256": prior["selected_model_sha256"],
        "arm_trees_sha256": prior["arm_trees_sha256"], "socket_to_context": prior["socket_to_context"],
        "request_id_hex": prior["request_id_hex"], "registry_packages": len(registry), "registry_sha256": digest,
        "cargo_target": prior["cargo_target"], "token_ceiling": 1, "response_cap": 61440,
        "preinstalled_nonzero_rank_counts": {"0": 1, "5": 2}, "eligible_ranks": 93,
        "predeclared_fallback_word": 21845, "socket_order": [1, 0], "committed_draws_per_call": [0,1],
        "sessions_per_arm": 2, "private_poll_sockets": [None,1], "response_submissions_per_arm": 2,
        "executions": lines, "generated_sha256": {name: sha(cargo / name) for name in polls.local.SOURCES},
        "scope": "Both calls in the committed application use the same causal proposal entry points, immutable policy "
                 "and one-word fixture tape. The covered cancellation consumes zero words. The successful request "
                 "consumes the public fallback word. The real application independently submits each selected "
                 "handler's actual record. This finite functional case supplies a predetermined word, with no "
                 "deployment frequency or randomness claim.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=polls.local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="proposal-selected-") as tmp:
        record = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(record, indent=2, sort_keys=True))
