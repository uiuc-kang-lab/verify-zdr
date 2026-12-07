"""Run the independently addressed local response preparation and publication with the selected model."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

import check_causal_response_sessions as previous

HERE = Path(__file__).resolve().parent
TEST = HERE / "handoff_sessions.rs.in"
ARM = HERE / "handoff_arm.rs.in"
PRIOR = Path(previous.__file__).resolve().with_name("causal-response-sessions.json")
PRIOR_SHA = "d910c429189ec5358a16c6cd41d66f6c0b31016fe3bbb5a2656fa6eb3d8948a6"
ROOT = previous.matched.ROOT
SERVICE = ROOT / "tee/nitro/src/bin/service.rs"
SERVICE_SHA = "b94c6c109ab6c0ca61aaf663dc58be0d056a706c1a13ea5c0531e1389d3b7969"
PROOF = HERE / "response-handoff-evidence.json"
PROOF_SHA = "a0d1f64cd05c9ff24c7e6e1e29ce64051fd2c684962569d0848fd2c4ee2137d3"
MARK = "Selected model response handoffs matched the ordinary responder and preserved both parked requests until addressed submission"
sha, once = previous.sha, previous.once


def prepare(cargo, prior):
    generated = ("main.rs", "legacy.rs", "old_traffic.rs", "causal_session_io.rs",
                 "causal_real_arm.rs", "causal_comparison_arm.rs")
    for name in generated:
        if sha(cargo / name) != prior["source_sha256"][name]:
            raise ValueError("different prior test source "+name)
    arm = (cargo / "causal_real_arm.rs").read_text()
    common = arm[:arm.index("pub(super) fn trial(")]
    (cargo / "handoff_inbox.rs").write_text(common)
    (cargo / "handoff_sessions.rs").write_bytes(TEST.read_bytes())
    body = ARM.read_text()
    for mode in ("real", "comparison"):
        article = re.sub(r"\bMODE\b", mode, body).replace("mode_declines!()", str(mode == "comparison").lower())
        (cargo / f"handoff_{mode}_arm.rs").write_text(article)
    if SERVICE_SHA != sha(SERVICE):
        raise ValueError("different selected service callback")
    service = SERVICE.read_text()
    start = service.index("        let mut pfd=libc::pollfd")
    stop = service.index("\n    }).map_err", start)
    poll = service[start:stop]
    source, final = poll.rsplit("\n", 1)
    (cargo / "observed_service_poll.rs").write_text("{\n"+source+"\n(result,pfd.revents,"+final.strip()+")\n}\n")
    main = cargo / "main.rs"
    code = main.read_text()
    code = once(code, "    response_calls:Vec<(usize,usize)>,", "    raw_calls:usize,\n    response_calls:Vec<(usize,usize)>,")
    code = once(code, "        Some(match (arg.port,arg.address,arg.fields){",
                "        self.audit.borrow_mut().raw_calls+=1;\n        Some(match (arg.port,arg.address,arg.fields){")
    code = once(code, "fn main() {", 'mod handoff {use super::*; include!("handoff_sessions.rs");}\n\nfn main() {')
    code = once(code, "    causal_experiment::causal_trials(&bytes, &model, d);", "    handoff::trials(&bytes, &model, d);")
    main.write_text(once(code, previous.MARK, MARK))
    manifest = cargo / "Cargo.toml"
    manifest.write_text(once(manifest.read_text(), '[dependencies]\n', '[dependencies]\nlibc="=0.2.191"\n'))


def execute(cargo, weights, prior):
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    registry = previous.matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(registry), separators=(",", ":")).encode()).hexdigest()
    if (len(registry), digest) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different native registry")
    build = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
                                     "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    binaries = [row["executable"] for row in map(json.loads, build.splitlines())
                if row.get("reason") == "compiler-artifact" and row["target"]["name"] == "late-recipient"
                and row.get("executable")]
    if len(binaries) != 1:
        raise ValueError("unexpected native target")
    lines = subprocess.check_output([binaries[0], weights], cwd=cargo, text=True, timeout=600).splitlines()
    if len(lines) != 3 or lines[-1] != MARK:
        raise ValueError("different handoff test result")
    results = {}
    for name, line in zip(("real", "committed"), lines):
        words = line.split()
        if len(words) != 10 or words[0] != name:
            raise ValueError("different measured responder")
        (calls, sent, completed, normal_polls, cancelled_polls, fallback_sent, fallback_completed,
         no_guess_sent, no_guess_completed) = map(int, words[1:])
        expected = 2 if name == "real" else 1
        if ((calls, sent, completed) != (2, 2, 2) or normal_polls < 1 or cancelled_polls < 1
                or (fallback_sent, fallback_completed) != (expected, expected)
                or (no_guess_sent, no_guess_completed) != (expected, expected)):
            raise ValueError("different independently scheduled response observation")
        results[name] = {
            "prepared_handler_activations": calls, "parked_game_rows_per_prepare": [0, 0],
            "parked_returned_header_bytes": [0, 0], "parked_private_deliveries": [0, 0],
            "normal_model_polls": normal_polls, "cancelled_model_polls": cancelled_polls,
            "no_normal_fixture_guess": {"response_submissions": no_guess_sent, "private_deliveries": no_guess_completed},
            "cancel_disclosed": {"response_submissions": sent, "private_deliveries": completed},
            "result_class_only": {"response_submissions": fallback_sent, "private_deliveries": fallback_completed},
        }
    return results


def replay(work, weights):
    import check_response_handoff as formal
    if sha(PRIOR) != PRIOR_SHA:
        raise ValueError("different causal response native record")
    parent = json.loads(PRIOR.read_bytes())
    if parent["native_predecessor_sha256"] != previous.NATIVE_PIN or sha(previous.NATIVE) != previous.NATIVE_PIN:
        raise ValueError("different prior native inputs")
    evidence = formal.route.receipt(PROOF, PROOF_SHA)
    src = work / "handoff"
    src.mkdir()
    _, nodes, counts, rebuilt, _, files = formal.stage(src)
    trees = formal.identity.tree_manifest(nodes, rebuilt)
    if (evidence["predecessor_sha256"] != parent["proof_sha256"] or evidence["native_poll_sha256"] != formal.MACHINE_SHA
            or evidence["poll_registry_sha256"] != formal.REGISTRY_SHA or evidence["verified"] != counts
            or evidence["qualified_affected"] != {n: counts[n] for n in rebuilt}
            or evidence["new_trees_sha256"] != trees or evidence["source_sha256"] != formal.source_hashes(files)
            or evidence["ordinary_cargo_targets"] != ["authenticated_receipt_route", "committed_application"]
            or evidence["dependency_closure"] != formal.route.previous.joint.inputs(nodes)):
        raise ValueError("different response handoff sources")
    if parent["selected_model_sha256"] != evidence["public_checkpoint_sha256"] or sha(weights) != parent["selected_model_sha256"]:
        raise ValueError("different selected model weights")
    tcp = previous.previous
    cargo = tcp.previous.fixture(work, nodes)
    tcp.exercise(cargo, json.loads(tcp.PRIOR.read_bytes()))
    previous.prepare(cargo, nodes)
    prepare(cargo, parent)
    result = execute(cargo, weights, parent)
    files = (Path(__file__), TEST, ARM, SERVICE, *(cargo / name for name in (
        "main.rs", "handoff_inbox.rs", "handoff_real_arm.rs", "handoff_comparison_arm.rs",
        "observed_service_poll.rs", "causal_session_io.rs", "legacy.rs", "old_traffic.rs",
    )))
    return {
        "native_predecessor_sha256": PRIOR_SHA, "proof_sha256": PROOF_SHA,
        "selected_arm64_poll_evidence_sha256": evidence["native_poll_sha256"],
        "poll_registry_sha256": evidence["poll_registry_sha256"], "cases": result,
        "selected_model_sha256": parent["selected_model_sha256"], "issued_game_sha256": parent["issued_game_sha256"],
        "request_id_hex": "0000000000000000", "request_body_bytes": [13, 13],
        "initial_request_body_prediction": 13, "returned_request_ciphertext_bytes": [38, 38],
        "request_header_response_predictions": [None, None], "socket_to_context": [1, 0],
        "normal_response_policy": {"socket": 0, "preselected_fixture_body_bytes": 5,
                                   "observed_cancellation": False, "handler_status": "complete"},
        "half_closed_response_policy": {"socket": 1, "synchronous_control_body_bytes": 0,
                                        "disclosed_same_worker_cancellation_body_bytes": 0,
                                        "positive_poll_result_class_only_body_bytes": None,
                                        "handler_status": "cancelled"},
        "selected_callback_test_transport": "local Unix socketpair with its live peer half-closed for writing",
        "positive_poll_cancellation_disclosure": "explicit scheduling observation on the registered worker",
        "ordinary_entry_wire_and_private_records_reproduced": True,
        "registry_packages": parent["registry_packages"], "registry_sha256": parent["registry_sha256"],
        "application_trees_sha256": {n: trees[n] for n in ("owned_application", "committed_application")},
        "source_sha256": {p.name: sha(p) for p in files},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
