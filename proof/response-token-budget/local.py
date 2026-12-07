"""Replay the ordinary one-token policy rounds using the authenticated two-socket Qwen fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SHARED = ROOT / "proof/shared-responder-v2"
sys.path.insert(0, str(SHARED))
import check_profiled_response_sessions as profiled

PRIOR = SHARED / "profiled-response-sessions.json"
PRIOR_SHA = "31d65eaad633d0d09ffe6605f15880f392a264e88594596cc59d4d96195cea7a"
MARK = "One-token policy rounds passed on both selected Qwen dispatchers"
MODULES = ("policy", "buckets", "coins", "singleton", "full_record", "header_test")
FILES = tuple(name + ".rs" for name in MODULES) + ("local_sessions.rs.in", "local_rounds.rs.in", "local.py")
SOURCES = ("main.rs", "profiled_sessions.rs", "profiled_real_arm.rs", "profiled_comparison_arm.rs")


def fixture(work, weights):
    apps, native = profiled.apps, profiled.native
    proof = apps.handoff.route.receipt(profiled.stopped.APPLICATIONS, profiled.stopped.APPLICATIONS_SHA)
    if profiled.sha(PRIOR) != PRIOR_SHA:
        raise ValueError("different profiled session record")
    prior = json.loads(PRIOR.read_bytes())
    if profiled.sha(weights) != prior["selected_model_sha256"] or prior["selected_model_sha256"] != proof["public_checkpoint_sha256"]:
        raise ValueError("different selected model")
    root = work / "initial-writer-applications"
    root.mkdir()
    _, nodes, counts, affected = apps.stage(root)
    trees = apps.handoff.identity.tree_manifest(nodes, affected)
    if (trees != proof["new_trees_sha256"] or counts != proof["verified"]
            or proof["dependency_closure"] != apps.handoff.route.previous.joint.inputs(nodes)
            or any(trees[name] != pin for name, pin in prior["arm_trees_sha256"].items())):
        raise ValueError("different application sources")
    article, _ = profiled.stopped.stage(work / "verified-response-rounds")
    tcp = native.previous.previous
    cargo = tcp.previous.fixture(work, nodes)
    tcp.exercise(cargo, json.loads(tcp.PRIOR.read_bytes()))
    native.previous.prepare(cargo, nodes)
    native.prepare(cargo, json.loads(native.PRIOR.read_bytes()))
    profiled.vectors.attach(cargo, article)
    if any(profiled.sha(cargo / name) != pin for name, pin in prior["generated_sha256"].items()):
        raise ValueError("different two-arm fixture")
    return cargo, prior


def attach(cargo):
    edit = profiled.vectors.checked_once
    # Compile the unchanged executable modules under ordinary Cargo erasure.
    package = cargo / "response_token_budget"
    package.mkdir()
    for name in MODULES:
        shutil.copyfile(HERE / f"{name}.rs", package / f"{name}.rs")
    (package / "lib.rs").write_text("".join(f"pub mod {name};\n" for name in MODULES))
    vstd = tomllib.loads((cargo / "owned_application/Cargo.toml").read_text())["dependencies"]["vstd"]["path"]
    deps = ("owned_application", "committed_application", "confined_boundary", "issued_outputs",
            "run_custody", "handoff_calibration", "confined_inference", "wire_origin")
    (package / "Cargo.toml").write_text(
        '[package]\nname="response_token_budget"\nversion="0.1.0"\nedition="2021"\n'
        '[lib]\npath="lib.rs"\n[dependencies]\n' + f'vstd={{path={json.dumps(vstd)}}}\n'
        + ''.join(f'{name}={{path="../{name}"}}\n' for name in deps))
    manifest = cargo / "Cargo.toml"
    manifest.write_text(manifest.read_text() + 'response_token_budget={path="response_token_budget"}\n')
    shutil.copyfile(HERE / "local_sessions.rs.in", cargo / "profiled_sessions.rs")
    for mode in ("real", "comparison"):
        path = cargo / f"profiled_{mode}_arm.rs"
        source = path.read_text()
        # Keep the enrolled sessions and original worker callback; pass Selected itself.
        source = source[source.index("pub(super) fn run("):source.index("        let mut journal =")]
        source = edit(source, "case: ProfileCase,", "quiet: bool, words: Option<[u16; 2]>, support: &Support,")
        source = edit(source, "    let decisions = public_decisions(case);\n", "")
        source = edit(source, "        let calls = Rc::new(RefCell::new(Vec::new()));\n", "")
        source = edit(source, "Observed { dummy: true,", "Observed { quiet, dummy: true,")
        source = edit(source, "Meter {\n                handler: selected,\n                calls: calls.clone()\n            }", "selected")
        steps = (HERE / "local_rounds.rs.in").read_text()
        path.write_text(source + steps.replace("MODE", mode).replace("COMPARISON", str(mode == "comparison").lower()))

    main = cargo / "main.rs"
    source = edit(main.read_text(), "    response_rows:Vec", "    quiet:bool, response_inputs:Vec<(usize,Vec<u8>)>, seals:Vec<Vec<u8>>,\n    response_rows:Vec")
    anchor = "                audit.response_calls.push((c as usize-1,m.len()));"
    source = edit(source, anchor, anchor + """
                audit.response_inputs.push((c as usize-1,m.to_vec()));
                if audit.quiet && c==2 {return None;}""")
    seal = "                let p=if audit.dummy {dummy(true,m.len())}else{m.to_vec()};"
    source = edit(source, seal, seal + "\n                audit.seals.push(p.clone());")
    main.write_text(edit(source, profiled.vectors.MARK, MARK))


def check(work, weights):
    cargo, prior = fixture(work, weights)
    source_hashes = {name: profiled.sha(HERE / name) for name in FILES}
    attach(cargo)
    if any(profiled.sha(cargo / "response_token_budget" / (m + ".rs")) != source_hashes[m + ".rs"] for m in MODULES):
        raise ValueError("staged policy source differs")
    subprocess.run(["cargo", "metadata", "--offline", "--format-version=1"], cwd=cargo,
                   stdout=subprocess.DEVNULL, check=True)
    packages = profiled.native.previous.matched.selected.registry(cargo / "Cargo.lock")
    digest = hashlib.sha256(json.dumps(sorted(packages), separators=(",", ":")).encode()).hexdigest()
    if (len(packages), digest) != (prior["registry_packages"], prior["registry_sha256"]):
        raise ValueError("different registry packages")
    output = subprocess.check_output(["cargo", "build", "--release", "--offline", "--locked", "--quiet",
        "--message-format=json-render-diagnostics"], cwd=cargo, text=True)
    executable, = [row["executable"] for row in map(json.loads, output.splitlines())
                   if row.get("reason") == "compiler-artifact" and row["target"]["name"] == "late-recipient" and row["executable"]]
    lines = subprocess.check_output([executable, weights], cwd=cargo, timeout=600, text=True).splitlines()
    if lines != [
        "expected_body=5 quiet=false full_word=false selected_accepts=true:false cancelled_accepts=false:false",
        "quiet=false selected_operands=15:10 cancelled_operands=10:10 selected_headers=[0, 0, 0, 31]:[0, 0, 0, 26] records_per_arm=2",
        "expected_body=5 quiet=true full_word=false selected_accepts=false:false cancelled_accepts=false:false",
        "quiet=true selected_operands=15:10 cancelled_operands=10:10 selected_headers=[]:[] records_per_arm=1",
        "expected_body=5 quiet=false full_word=true selected_accepts=true:true cancelled_accepts=false:false",
        "fixed_words=[5,0] eligible=93 selected_operands=15:15 selected_headers=[0, 0, 0, 31]:[0, 0, 0, 31] equal_complete_frames=2 equal_receipts=2 equal_private_records=2",
        MARK,
    ]:
        raise ValueError("different policy round observations " + repr(lines))
    if source_hashes != {name: profiled.sha(HERE / name) for name in FILES}:
        raise ValueError("source changed during replay")
    return {
        "schema": "selected-one-token-local-policy-rounds/v3",
        "profiled_sessions_sha256": PRIOR_SHA, "selected_model_sha256": prior["selected_model_sha256"],
        "arm_trees_sha256": prior["arm_trees_sha256"], "request_id_hex": prior["request_id_hex"],
        "socket_to_context": prior["socket_to_context"], "registry_packages": len(packages), "registry_sha256": digest,
        "campaign": {"token_ceiling": 1, "request_tokens_per_socket": [1, 1], "response_cap": 61440, "public_slot": 0,
                     "fixed_full_header_words_by_socket": [5, 0], "eligible_body_lengths": 93,
                     "observer_expected_body_length": 5},
        "executions": lines, "disabled_calls_with_zero_queries": 12,
        "fixture": "Three independent two-socket schedules per arm with the selected worker, Snow, and addressed private recipients. The local game adapter returns Quiet on the designated admitted Response in the second schedule. The last schedule fixes both words before starting either arm.",
        "source_sha256": source_hashes,
        "generated_sha256": {name: profiled.sha(cargo / name) for name in SOURCES},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights", type=Path, default=ROOT / ".tools/qwen3/weights.bf16")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="token-budget-local-") as tmp:
        result = check(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
