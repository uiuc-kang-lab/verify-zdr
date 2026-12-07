"""Exercise normalized, signal-dependent receipt scheduling on independently constructed client sessions."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import tomllib

import check_general_receipt as formal
import check_independent_schedule_sessions as prior

HERE = Path(__file__).resolve().parent
PRIOR = Path(prior.__file__).resolve().with_name("independent-schedule-sessions.json")
PARENT_PIN = "b10e919e6e9765627e52c81bf09eb112cc1b6962321b63167b06e0125c48eeea"
PROOF = HERE / "general-receipt-evidence.json"
PROOF_PIN = "685b8da45148a301340cffc1d4baed376baa80552f679eafcccca15a34b17abb"
EXERCISE = HERE / "general_schedule_sessions.rs.in"
OLD_MARK = prior.EXPECTED
MARK = "Signal-aware receipt schedules matched 3 actual stops and 23 complete public rounds in both execution orders"


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError("different qualified receipt fixture around " + old)
    return text.replace(old, new)


def fixture(work, nodes):
    if prior.sha(PRIOR) != PARENT_PIN:
        raise ValueError("different independent native replay")
    cargo = prior.fixture(work, nodes)
    return exercise(cargo, json.loads(PRIOR.read_bytes()))


def exercise(cargo, parent):
    main = cargo / "main.rs"
    for name in ("main.rs", "legacy.rs", "old_traffic.rs"):
        if prior.sha(cargo / name) != parent["source_sha256"][name]:
            raise ValueError("different independent session implementation " + name)
    # The application already uses this pinned path dependency. The ordinary test
    # binary names Ghost to carry the proof-erased trace between calls.
    manifest = cargo / "Cargo.toml"
    top = tomllib.loads((cargo / "authenticated_receipt_route/Cargo.toml").read_text())
    vstd = top["dependencies"]["vstd"]["path"]
    manifest.write_text(replace(manifest.read_text(), "[dependencies]\n",
                                "[dependencies]\nvstd={path=" + json.dumps(vstd) + "}\n"))
    text = replace(main.read_text(), prior.EXERCISE.read_text(), EXERCISE.read_text())
    text = replace(text, "exercise(&d, &model, original_first);",
                   "for cut in [Cut::Unregistered, Cut::Header, Cut::BeforeFlush, Cut::Complete] { "
                   "exercise(&d, &model, original_first, cut); }")
    main.write_text(replace(text, OLD_MARK, MARK))
    return cargo


def execute(cargo, weights):
    matched = prior.previous.matched.previous.base.matched
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    packages = matched.selected.registry(cargo / "Cargo.lock")
    if not packages or not packages <= matched.selected.registry(matched.ROOT / "tee/Cargo.lock"):
        raise ValueError("different production registry inventory")
    build = subprocess.check_output(
        ["cargo", "build", "--release", "--offline", "--locked", "--quiet", "--message-format=json-render-diagnostics"],
        cwd=cargo, text=True,
    )
    binaries = [m["executable"] for m in map(json.loads, build.splitlines())
                if m.get("reason") == "compiler-artifact" and m["target"]["name"] == "late-recipient"
                and m.get("executable")]
    if len(binaries) != 1:
        raise ValueError("expected the single receipt-session executable")
    result = subprocess.check_output([binaries[0], weights], cwd=cargo, text=True, timeout=120)
    if result.splitlines() != [MARK]:
        raise ValueError("different signal-aware receipt session result")
    encoded = json.dumps(sorted(packages), separators=(",", ":")).encode()
    return len(packages), hashlib.sha256(encoded).hexdigest()


def replay(work, weights):
    proof = formal.route.receipt(PROOF, PROOF_PIN)
    source = work / "general"
    source.mkdir()
    _, nodes, counts, changed, _, files = formal.stage(source)
    trees = formal.identity.tree_manifest(nodes, changed)
    if (proof["predecessor_sha256"] != formal.PIN or proof["verified"] != counts
            or proof["qualified_affected"] != {n: counts[n] for n in changed}
            or proof["new_trees_sha256"] != trees
            or proof["source_sha256"] != formal.previous.prior.source_hashes(files)
            or proof["dependency_closure"] != formal.route.previous.joint.inputs(nodes)):
        raise ValueError("different authenticated general receipt sources")
    cargo = fixture(work, nodes)
    count, packages = execute(cargo, weights)
    parent = json.loads(PRIOR.read_bytes())
    if count != parent["registry_packages"]:
        raise ValueError("different registry package count")
    inputs = (Path(__file__), EXERCISE, cargo / "main.rs", cargo / "legacy.rs", cargo / "old_traffic.rs")
    return {
        "native_predecessor_sha256": PARENT_PIN, "proof_sha256": PROOF_PIN,
        "execution_orders": parent["execution_orders"], "public_labels": [0, 1], "original_registrar_rows": [1, 0],
        "public_signals_hex": [b"\x80run\0".hex(), b"\x81cut\0".hex(), b"\xffidle".hex()],
        "actual_stop_prefixes_in_rounds": [1, 4, 10], "complete_rounds_per_experiment": 23,
        "successful_flushes_per_complete_experiment": 2, "retried_writes_per_complete_experiment": 2,
        "completed_receipt_lengths": [36, 36], "private_records_compared": 2,
        "registry_packages": count, "registry_sha256": packages, "verified_source_trees": trees,
        "source_sha256": {path.name: prior.sha(path) for path in inputs},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path,
                        default=prior.previous.matched.previous.base.matched.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        record = replay(Path(directory), args.weights.resolve())
    print(json.dumps(record, indent=2, sort_keys=True))
