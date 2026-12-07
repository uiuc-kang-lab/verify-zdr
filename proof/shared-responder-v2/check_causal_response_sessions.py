"""Exercise the addressed public response-size decision with the selected model and real Noise sessions."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

import check_tcp_receipt_sessions as previous

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / "causal_response_sessions.rs.in"
ARM = HERE / "causal_response_arm.rs.in"
NATIVE = Path(previous.__file__).resolve().with_name("tcp-receipt-sessions.json")
NATIVE_PIN = "aa4be63c55fc17a89a5c5889b0cedd6157ceced18f99b2717d78b6feeaf50d19"
PROOF = HERE / "causal-response-evidence.json"
PROOF_PIN = "33c88b88fc287950029d49b4b21b706cde33488cfd29520d93ad14f77afe062b"
MAIN_PIN = "ec067efbb25b944ee9cb489a71bc0917701194a56b8052ddf39e303a86d3f377"
MARK = ("Selected Qwen response emitted despite a missing public size, and the separately addressed "
        "short request completed its verified receipt in both responders")
once = previous.previous.replace
sha = previous.previous.prior.sha
matched = previous.previous.prior.previous.matched.previous.base.matched


def package(cargo, nodes):
    manifest = cargo / "Cargo.toml"
    anchor = 'owned_application={path="owned_application"}'
    manifest.write_text(once(manifest.read_text(), anchor, anchor+'\ncommitted_application={path="committed_application"}'))
    source, dependencies = nodes["committed_application"]
    original, original_dependencies = nodes["owned_application"]
    if set(dependencies) != set(original_dependencies) | {"owned_application"}:
        raise ValueError("different committed package dependency set")
    target = cargo / "committed_application"
    target.mkdir()
    cargo_toml = (cargo / "owned_application" / "Cargo.toml").read_text()
    cargo_toml = once(cargo_toml, 'name="owned_application"', 'name="committed_application"')
    cargo_toml = once(cargo_toml, "path="+json.dumps(str(original)), "path="+json.dumps(str(source)))
    (target / "Cargo.toml").write_text(cargo_toml+'\nowned_application={path="../owned_application"}\n')


def prepare(cargo, nodes):
    main = cargo / "main.rs"
    if sha(main) != MAIN_PIN:
        raise ValueError("different native predecessor main")
    source = main.read_text()
    # Both arms execute the previous receipt fixture's original handshake and physical frame operations.
    methods = []
    for name in ("read", "put", "flush", "connect_local", "wire", "receive"):
        start = source.index("fn "+name+"<")
        stop = source.index("\n}", start) + 2
        methods.append(source[start:stop])
    helpers = "\n".join(methods).replace("owned_application::", "app::")
    helpers, count = re.subn(r"App<'_,\s*'_,\s*'_,\s*'_,\s*H>", "Node<'_, '_, '_, H>", helpers)
    if count != len(methods):
        raise ValueError("different session helper signatures")
    (cargo / "causal_session_io.rs").write_text("use app::{Output,Outcome};\n"+helpers+"\n")
    (cargo / "causal_response_sessions.rs").write_bytes(ARTICLE.read_bytes())
    arm = ARM.read_text()
    if arm.count("!(MODE,") != 3:
        raise ValueError("unexpected dispatcher hooks")
    for mode in ("real", "comparison"):
        (cargo / f"causal_{mode}_arm.rs").write_text(arm.replace("!(MODE,", f"!({mode},"))

    fields = "    dummy:bool,malformed_digest:bool,false_receipt:bool,"
    source = once(source, fields, "    response_calls:Vec<(usize,usize)>,\n"+fields)
    packet = "let p=if audit.dummy {dummy(true,m.len())}else{m.to_vec()};"
    source = once(source, packet, "audit.response_calls.push((c as usize-1,m.len()));\n                "+packet)
    source = once(source, "fn main() {",
                  'mod causal_experiment { use super::*; include!("causal_response_sessions.rs"); }\n\nfn main() {')
    source = once(source, "    for original_first in [true, false] { tcp_cases(&d, &model, original_first); }",
                  "    causal_experiment::causal_trials(&bytes, &model, d);")
    main.write_text(once(source, previous.MARK, MARK))
    package(cargo, nodes)


def execute(cargo, weights, prior):
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo, check=True,
                   stdout=subprocess.DEVNULL)
    registry = matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(registry), separators=(",", ":")).encode()).hexdigest()
    if (len(registry), digest) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different native packages")
    result = subprocess.check_output(["cargo", "build", "--release", "--locked", "--offline", "--quiet",
                                      "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    artifacts = [row["executable"] for row in map(json.loads, result.splitlines())
                 if row.get("reason") == "compiler-artifact" and row["target"]["name"] == "late-recipient"
                 and row.get("executable")]
    if len(artifacts) != 1:
        raise ValueError("missing causal response fixture")
    lines = subprocess.check_output([artifacts[0], weights], cwd=cargo, text=True, timeout=600).splitlines()
    if len(lines) != 3 or lines[2] != MARK or lines[1] != "short 26 10 30 36":
        raise ValueError("different causal response result")
    fields = lines[0].split()
    if len(fields) != 5 or fields[0] != "stock":
        raise ValueError("different stock response measurement")
    header, record, frame, receipt = map(int, fields[1:])
    if header != 38 or record <= 10 or frame != record+20 or receipt != 36:
        raise ValueError("different honest addressed response length")
    return {
        "stock_prompt": {
            "socket": 0, "context": 1, "request_id_hex": "0000000000000000",
            "initial_request_body_prediction": 13, "request_ciphertext_bytes": header,
            "selected_response_body_bytes": record-10, "predicted_body_bytes": None,
            "response_frame_bytes": frame, "receipt_frame_bytes": receipt,
            "source_response_submissions": 1, "committed_response_submissions": 0,
            "source_private_deliveries": 1, "committed_private_deliveries": 0,
        },
        "short_request": {
            "socket": 1, "context": 0, "initial_request_body_prediction": 1, "request_ciphertext_bytes": 26,
            "selected_response_body_bytes": 0, "predicted_body_bytes": 0,
            "response_frame_bytes": 30, "receipt_frame_bytes": 36,
            "source_response_submissions": 1, "committed_response_submissions": 1,
            "source_private_deliveries": 1, "committed_private_deliveries": 1,
        },
    }


def replay(work, weights):
    import check_causal_response as formal
    if sha(NATIVE) != NATIVE_PIN:
        raise ValueError("different two-session TCP native replay")
    parent = json.loads(NATIVE.read_bytes())
    if sha(previous.PRIOR) != previous.PRIOR_PIN or parent["native_predecessor_sha256"] != previous.PRIOR_PIN:
        raise ValueError("different normal TCP native fixture history")
    proof = formal.route.receipt(PROOF, PROOF_PIN)
    src = work / "causal"
    src.mkdir()
    _, nodes, counts, rebuilt, _, files = formal.stage(src)
    trees = formal.identity.tree_manifest(nodes, rebuilt)
    if (proof["predecessor_sha256"] != parent["proof_sha256"]
            or proof["committed_source_receipt_sha256"] != formal.COMPARATIVE_SHA
            or proof["qualified_affected"] != {n: counts[n] for n in rebuilt}
            or proof["new_trees_sha256"] != trees or proof["verified"] != counts
            or proof["source_sha256"] != formal.previous.source_hashes(files)
            or proof["ordinary_cargo_targets"] != [formal.previous.TOP, formal.COMMITTED]
            or proof["dependency_closure"] != formal.route.previous.joint.inputs(nodes)):
        raise ValueError("different causal response application inputs")
    if sha(weights) != proof["public_checkpoint_sha256"]:
        raise ValueError("different model weights")
    cargo = previous.previous.fixture(work, nodes)
    previous.exercise(cargo, json.loads(previous.PRIOR.read_bytes()))
    for name in ("main.rs", "legacy.rs", "old_traffic.rs"):
        if sha(cargo / name) != parent["source_sha256"][name]:
            raise ValueError("different previous fixture "+name)
    prepare(cargo, nodes)
    result = execute(cargo, weights, parent)
    generated = ("main.rs", "causal_session_io.rs", "causal_real_arm.rs", "causal_comparison_arm.rs",
                 "legacy.rs", "old_traffic.rs")
    sources = [Path(__file__), ARTICLE, ARM, *(cargo / name for name in generated)]
    return {
        "native_predecessor_sha256": NATIVE_PIN, "proof_sha256": PROOF_PIN,
        "selected_model_sha256": proof["public_checkpoint_sha256"], "issued_game_sha256": proof["issued_game_sha256"],
        "registry_packages": parent["registry_packages"], "registry_sha256": parent["registry_sha256"],
        "run_contexts_per_application": [1, 0], "cases": result,
        "application_trees_sha256": {n: trees[n] for n in ("owned_application", "committed_application")},
        "source_sha256": {p.name: sha(p) for p in sources},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=matched.ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        record = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(record, indent=2, sort_keys=True))
