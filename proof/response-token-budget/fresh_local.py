"""Run the fresh one-seat dispatcher on a published header, a quiet send and a rejected offer."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import deferred_local as base
from submission_binding import strengthen

HERE = Path(__file__).resolve().parent
PARENT_SHA = "54bbe29c4d3feee33a2a4a44aafc3cdafa355f21382dd431ab52c296cb0c084e"
MODULES = ("interval_policy", "fair_word", "fair_cursor", "public_sizing_driver", "signaled_sizing",
           "recorded_world", "mixed_sizing", "lazy_sizing", "source_publication", "retained_request",
           "retained_publication", "fresh_request", "fresh_publication")
RESULTS = [
    "fresh published stage=issued prompt_reads=2 raw_response_queries=1 header=00000020 response=Hello! receipt_bytes=36 private_completions=1 vote=true",
    "fresh quiet stage=issued prompt_reads=2 raw_response_queries=1 header_bytes=0 private_completions=0 vote=false",
    "fresh denied stage=connection prompt_reads=0 worker_polls=0 raw_response_queries=0 vote=false",
]
MARK = "Fresh one-seat source returned all three public test decisions"


def check(work, weights):
    parent = HERE / "deferred_local-evidence.json"
    if base.sha(parent) != PARENT_SHA:
        raise ValueError("different deferred application receipt")
    enrolled = json.loads(parent.read_bytes())
    for name, expected in enrolled["source_sha256"].items():
        if base.sha(HERE / name) != expected:
            raise ValueError(f"different deferred source {name}")
    cargo, prior = base.stage(work, weights)
    main = cargo / "main.rs"
    if base.sha(main) != enrolled["generated_main_sha256"]:
        raise ValueError("different enrolled application fixture")
    fixture = HERE / "fresh_local.rs.in"
    package = cargo / "response_token_budget"
    files = [HERE / (name + ".rs") for name in MODULES]
    inputs = [Path(__file__).resolve(), fixture, HERE / "submission_binding.py", *files]
    pinned = {p.name: base.sha(p) for p in inputs}
    edit = base.local.profiled.vectors.checked_once
    updated = edit(main.read_text(), "if audit.quiet && c==2 {return None;}", "if audit.quiet && c==1 {return None;}")
    main.write_text(edit(updated, base.MARK, MARK))
    shutil.copyfile(fixture, cargo / "deferred_local.rs")
    for f in files:
        shutil.copyfile(f, package / f.name)
    strengthen(package / "submission.rs")
    with (package / "lib.rs").open("a") as stream:
        stream.write("".join(f"pub mod {m};\n" for m in MODULES))
    with (package / "Cargo.toml").open("a") as stream:
        for name in ("joint_environment", "ideal_port_boundary", "application_scheduler", "client_stream_io"):
            stream.write(f'{name}={{path="../{name}"}}\n')
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True, stdout=subprocess.DEVNULL)
    inventory = base.local.profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    registry_sha = hashlib.sha256(json.dumps(sorted(inventory), separators=(",", ":")).encode()).hexdigest()
    if (len(inventory), registry_sha) != (enrolled["registry_packages"], enrolled["registry_sha256"]):
        raise ValueError("different dependency inventory")
    artifacts = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet", "--bin",
                                         "late-recipient", "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    executable, = [r["executable"] for r in map(json.loads, artifacts.splitlines()) if r.get("reason") == "compiler-artifact"
                   and r["target"]["name"] == "late-recipient" and r["executable"]]
    result = subprocess.check_output([executable, weights], cwd=cargo, text=True, timeout=600).splitlines()
    if result != [*RESULTS, MARK]:
        raise ValueError(f"different fresh source execution {result}")
    if (any(base.sha(p) != pinned[p.name] for p in inputs)
            or any(base.sha(package / f.name) != pinned[f.name] for f in files)
            or base.sha(cargo / "deferred_local.rs") != pinned[fixture.name]):
        raise ValueError("fresh source changed during execution")
    return {"schema": "fresh-two-token-source/v1", "deferred_evidence_sha256": PARENT_SHA,
            "model_sha256": prior["selected_model_sha256"], "registry_sha256": registry_sha,
            "arm_trees_sha256": prior["arm_trees_sha256"], "generated_main_sha256": base.sha(main),
            "strengthened_submission_sha256": base.sha(package / "submission.rs"),
            "source_sha256": pinned, "executions": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=base.local.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fresh-local-") as tmp:
        print(json.dumps(check(Path(tmp), args.weights.resolve()), sort_keys=True, indent=2))
