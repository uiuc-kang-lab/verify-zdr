"""Exercise both registered-poll sample methods on two independently enrolled local Qwen/Snow seats."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import local

HERE = Path(__file__).resolve().parent
PARENT = HERE / "local-evidence.json"
PARENT_SHA = "eaee0c81b380476da7d6b780a299e5fcf6195e05e1cc192b1514d450e1b9ae1b"
ARTICLE = HERE / "disclosed_poll.rs"
ARTICLE_SHA = "5e77fb2c2a46a3c14213968a4253a7a65c5e7c5031e029dfea33b567fcf495a6"
FIXTURE = HERE / "poll_local.rs.in"
MARK = "Registered poll sample completed on both selected Qwen dispatchers"
LINE = ("cancel_socket=1 context=0 request_ciphertext=38 response_record=10 ciphertext=26 "
        "returned_header=3+1 receipt_bytes=36 private_polls=1:0 private_status=2")
sha = local.profiled.sha


def require_files(directory, pins):
    for name, digest in pins.items():
        if sha(directory / name) != digest:
            raise ValueError(f"different input {name}")


def stage(work, weights):
    require_files(HERE, {PARENT.name: PARENT_SHA, ARTICLE.name: ARTICLE_SHA})
    parent = json.loads(PARENT.read_bytes())
    require_files(HERE, parent["source_sha256"])
    cargo, enrolled = local.fixture(work, weights)
    local.attach(cargo)
    require_files(cargo, parent["generated_sha256"])
    for field in ("selected_model_sha256", "arm_trees_sha256", "socket_to_context", "request_id_hex",
                  "registry_packages", "registry_sha256"):
        if parent[field] != enrolled[field]:
            raise ValueError(f"different enrollment {field}")
    package = cargo / "response_token_budget"
    shutil.copyfile(ARTICLE, package / ARTICLE.name)
    with (package / "lib.rs").open("a") as stream:
        stream.write("pub mod disclosed_poll;\n")
    shutil.copyfile(FIXTURE, cargo / "profiled_sessions.rs")
    edit = local.profiled.vectors.checked_once
    for mode in ("real", "comparison"):
        arm = cargo / f"profiled_{mode}_arm.rs"
        setup, _ = arm.read_text().split("        use response_token_budget::header_test::accepts;")
        setup = edit(setup, "    quiet: bool, words: Option<[u16; 2]>, support: &Support,\n", "")
        setup = edit(setup, "Observed { quiet, dummy:", "Observed { quiet: false, dummy:")
        # A positive syscall result class alone does not disclose cancellation.
        setup = edit(setup, "let disclosure = Disclosure::ResultClass;",
                     "let disclosure = Disclosure::Cancellation;")
        arm.write_text(setup + f"        exercise_poll!({mode},app,journal,deadlines,watches,audit,sinks,flights,requests)\n    }})\n}}\n")
    main = cargo / "main.rs"
    main.write_text(edit(main.read_text(), local.MARK, MARK))
    return cargo, parent


def replay(work, weights):
    inputs = {p.name: sha(p) for p in (Path(__file__).resolve(), ARTICLE, FIXTURE)}
    cargo, parent = stage(work, weights)
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    packages = local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(packages), separators=(",", ":")).encode()).hexdigest()
    if (len(packages), digest) != (parent["registry_packages"], parent["registry_sha256"]):
        raise ValueError("different offline package inventory")
    out = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
                                   "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    exe, = [r["executable"] for r in map(json.loads, out.splitlines()) if r.get("reason") == "compiler-artifact"
            and r["target"]["name"] == "late-recipient" and r.get("executable")]
    lines = subprocess.check_output([exe, weights], cwd=cargo, text=True, timeout=600).splitlines()
    if lines != [LINE, MARK]:
        raise ValueError(f"different registered poll observations {lines!r}")
    require_files(HERE, inputs)
    require_files(cargo / "response_token_budget", {ARTICLE.name: ARTICLE_SHA})
    require_files(cargo, {"profiled_sessions.rs": inputs[FIXTURE.name]})
    return {
        "schema": "selected-registered-poll-sessions/v1", "local_policy_evidence_sha256": PARENT_SHA,
        "source_sha256": inputs, "selected_model_sha256": parent["selected_model_sha256"],
        "arm_trees_sha256": parent["arm_trees_sha256"], "socket_to_context": parent["socket_to_context"],
        "request_id_hex": parent["request_id_hex"], "registry_packages": len(packages), "registry_sha256": digest,
        "cargo_target": "late-recipient", "sessions_per_arm": 2, "response_submissions_per_arm": 1,
        "calls_per_arm": 4, "poll_disclosure": "Cancellation", "cancelled_socket": 1, "cancelled_worker": 21,
        "response_header_cuts": [3, 1], "private_poll_socket": 1, "other_response_socket": 0,
        "private_deliveries_on_withheld_other_socket": [True, False], "executions": lines,
        "generated_sha256": {n: sha(cargo / n) for n in local.SOURCES},
        "scope": "The permitted cancellation result comes from the selected worker's actual poll of a local "
                 "half-closed Unix stream. Each arm uses its own watch, established handshake, Snow session, "
                 "and private recipient. The local game seals its fixed-bit dummy response. Worker attribution "
                 "and timely delivery by a production observer remain release premises.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="poll-selected-") as root:
        record = replay(Path(root), args.weights.resolve())
    print(json.dumps(record, indent=2, sort_keys=True))
