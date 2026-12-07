"""Run the verified public sizing decisions and addressed response rounds with Snow and the selected Qwen model."""
import argparse
import json
import re
from pathlib import Path
import tempfile

import check_stopped_response_composition as stopped
import profiled_response_vectors as vectors

apps = stopped.apps
native = vectors.handoff
sha = apps.sha


def replay(work, weights):
    proof = apps.handoff.route.receipt(stopped.APPLICATIONS, stopped.APPLICATIONS_SHA)
    if sha(vectors.PARENT) != vectors.PARENT_SHA or sha(native.PRIOR) != native.PRIOR_SHA:
        raise ValueError("different original two-socket native evidence")
    prior = json.loads(vectors.PARENT.read_bytes())
    if (prior["proof_sha256"] != proof["handoff_sha256"]
            or sha(weights) != proof["public_checkpoint_sha256"]
            or prior["selected_model_sha256"] != proof["public_checkpoint_sha256"]):
        raise ValueError("different model or application predecessor")
    src = work / "initial-writer-applications"
    src.mkdir()
    _, nodes, counts, affected = apps.stage(src)
    trees = apps.handoff.identity.tree_manifest(nodes, affected)
    if (trees != proof["new_trees_sha256"] or counts != proof["verified"]
            or proof["dependency_closure"] != apps.handoff.route.previous.joint.inputs(nodes)):
        raise ValueError("different immediate response applications")
    article, _ = stopped.stage(work / "verified-response-rounds")
    tcp = native.previous.previous
    cargo = tcp.previous.fixture(work, nodes)
    tcp.exercise(cargo, json.loads(tcp.PRIOR.read_bytes()))
    native.previous.prepare(cargo, nodes)
    native.prepare(cargo, json.loads(native.PRIOR.read_bytes()))
    vectors.attach(cargo, article)
    results = vectors.execute(cargo, weights, prior)
    outcomes = re.fullmatch(r"one_ticket_each=(\d+) first_three=(\d+),(\d+) full_header_31=(\d+),(\d+)", results[-2])
    if outcomes is None:
        raise ValueError("missing single-world observation counts")
    tickets, prefix_real, prefix_committed, word_real, word_committed = map(int, outcomes.groups())
    files = [Path(__file__), *(stopped.HERE / p for p in vectors.INPUTS)]
    generated = ["main.rs", "profiled_common.rs", "profiled_sessions.rs", "profiled_real_arm.rs",
                 "profiled_comparison_arm.rs", "causal_session_io.rs", "handoff_inbox.rs", "observed_service_poll.rs"]
    return {
        "immediate_application_sha256": stopped.APPLICATIONS_SHA, "public_calibration_sha256": stopped.PROFILE_SHA,
        "native_predecessor_sha256": vectors.PARENT_SHA, "selected_model_sha256": sha(weights),
        "issued_game_sha256": proof["issued_game_sha256"], "registry_packages": prior["registry_packages"],
        "registry_sha256": prior["registry_sha256"], "reference_ciphertext_bytes": list(vectors.public_words()),
        "request_id_hex": prior["request_id_hex"], "socket_to_context": prior["socket_to_context"],
        "arm_trees_sha256": {n: trees[n] for n in (apps.handoff.OWNED, apps.handoff.COMMITTED)},
        "executions": results[:-2], "source_sha256": apps.handoff.source_hashes(files),
        "public_tests": {"tickets_per_arm": tickets, "one_ticket_per_profile": True,
                         "first_three_zero_bytes": {"real": prefix_real, "committed": prefix_committed},
                         "four_byte_header_31": {"real": word_real, "committed": word_committed}},
        "generated_sha256": {name: sha(cargo / name) for name in generated},
        "deadline_record_sha256": sha(article.with_name("response_deadline_record.rs")),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=apps.handoff.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
