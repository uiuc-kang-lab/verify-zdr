"""Exercise real session drivers with interrupted and partial TCP send returns and a separate local completion."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import check_general_schedule_sessions as previous
import check_tcp_receipt_projection as formal

HERE = Path(__file__).resolve().parent
PRIOR = Path(previous.__file__).resolve().with_name("general-schedule-sessions.json")
PRIOR_PIN = "a9dd4803102422adbc885db28ddcc1654da7687404008af788147fd8abac5ddd"
PROOF = HERE / "tcp-receipt-projection-evidence.json"
PROOF_PIN = "8b5df5a1c3157c6b7402aa2d0a68f6b514eb4e50e63dbc82e02fcea9b09d6104"
EXERCISE = HERE / "tcp_receipt_sessions.rs.in"
MARK = "TCP receipt drivers matched both real servers, 25 public rounds, and two independently retired receipts in both execution orders"


def exercise(cargo, parent):
    main = cargo / "main.rs"
    for name in ("main.rs", "legacy.rs", "old_traffic.rs"):
        if previous.prior.sha(cargo / name) != parent["source_sha256"][name]:
            raise ValueError("different general receipt fixture " + name)
    text = previous.replace(main.read_text(), previous.EXERCISE.read_text(), EXERCISE.read_text())
    text = previous.replace(text, "for cut in [Cut::Unregistered, Cut::Header, Cut::BeforeFlush, Cut::Complete] { "
                                  "exercise(&d, &model, original_first, cut); }", "tcp_cases(&d, &model, original_first);")
    main.write_text(previous.replace(text, previous.MARK, MARK))


def execute(cargo, weights, parent):
    matched = previous.prior.previous.matched.previous.base.matched
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    packages = matched.selected.registry(cargo / "Cargo.lock")
    package_hash = hashlib.sha256(json.dumps(sorted(packages), separators=(",", ":")).encode()).hexdigest()
    if len(packages) != parent["registry_packages"] or package_hash != parent["registry_sha256"]:
        raise ValueError("different qualified native registry packages")
    built = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
                                    "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    binaries = [e["executable"] for e in map(json.loads, built.splitlines())
                if e.get("reason") == "compiler-artifact" and e["target"]["name"] == "late-recipient"
                and e.get("executable")]
    if len(binaries) != 1:
        raise ValueError("different TCP receipt executable")
    output = subprocess.check_output([binaries[0], weights], cwd=cargo, text=True, timeout=120)
    if output.splitlines() != [MARK]:
        raise ValueError("different TCP receipt session result")


def replay(work, weights):
    if previous.prior.sha(PRIOR) != PRIOR_PIN:
        raise ValueError("different general receipt session record")
    prior = json.loads(PRIOR.read_bytes())
    receipt = formal.previous.route.receipt(PROOF, PROOF_PIN)
    source = work / "tcp"
    source.mkdir()
    _, nodes, counts, changed, _, files = formal.stage(source)
    trees = formal.previous.identity.tree_manifest(nodes, changed)
    if (receipt["predecessor_sha256"] != formal.PRIOR_SHA or receipt["native_elf_cut_sha256"] != formal.NATIVE_SHA
            or receipt["verified"] != counts or receipt["new_trees_sha256"] != trees
            or receipt["qualified_affected"] != {n: counts[n] for n in changed}
            or receipt["source_sha256"] != formal.source_hashes(files)
            or receipt["dependency_closure"] != formal.previous.route.previous.joint.inputs(nodes)):
        raise ValueError("different TCP receipt proof sources")
    cargo = previous.fixture(work, nodes)
    exercise(cargo, prior)
    execute(cargo, weights, prior)
    inputs = (Path(__file__), EXERCISE, cargo / "main.rs", cargo / "legacy.rs", cargo / "old_traffic.rs")
    return {
        "native_predecessor_sha256": PRIOR_PIN, "proof_sha256": PROOF_PIN,
        "native_elf_cut_sha256": receipt["native_elf_cut_sha256"],
        "execution_orders": prior["execution_orders"], "original_registrar_rows": [1, 0], "public_labels": [0, 1],
        "complete_rounds_per_experiment": 25, "completed_receipt_lengths": [36, 36],
        "returned_send_calls_per_receipt": 9, "send_interruptions_per_receipt": 2,
        "returned_host_flushes": 0, "successful_local_completions_per_complete_experiment": 2,
        "paired_stop_prefixes_in_rounds": {"unregistered": 1, "header": 5, "before_local": 13, "after_local": 13},
        "private_records_at_matched_full_frame_cut": {"before_local": 0, "after_local": 1},
        "registry_packages": prior["registry_packages"], "registry_sha256": prior["registry_sha256"],
        "verified_source_trees": trees, "source_sha256": {p.name: previous.prior.sha(p) for p in inputs},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path,
                        default=previous.prior.previous.matched.previous.base.matched.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        record = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(record, indent=2, sort_keys=True))
