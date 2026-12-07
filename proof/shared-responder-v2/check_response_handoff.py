"""Verify response preparation, public scheduling evidence and the observer's returned application history."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_causal_response as prior
import stage_response_handoff as handoff
import stage_pending_custody as custody
import stage_handoff_poll as poll
import stage_response_cut_observer as observer

HERE = Path(__file__).resolve().parent
ROOT = prior.previous.SOURCE
PRIOR = Path(prior.__file__).resolve().with_name("causal-response-evidence.json")
PIN = "33c88b88fc287950029d49b4b21b706cde33488cfd29520d93ad14f77afe062b"
MACHINE = ROOT / "proof/model-decoder/cancellation_poll_evidence.json"
MACHINE_SHA = "bfae14bfaf57b63d64fb1d6d28839b0d3cb8cc716996e8182a88ef2fb08ffa36"
REGISTRY = ROOT / "proof/noise-packets/poll_observations_evidence.json"
REGISTRY_SHA = "8152b0a8a6d330190fe460aacb01c52d2975dafddff99dca61f57cd91a95c2b6"
BOUND = HERE / "response_observation_bound.rs"
OWNED, COMMITTED = prior.OWNED, prior.COMMITTED
identity, route = prior.identity, prior.route
source_hashes = prior.previous.source_hashes


def stage(work):
    parent = route.receipt(PRIOR, PIN)
    ancestor, nodes, counts, old_rebuilt, pins, files = prior.stage(work)
    if (parent["predecessor_sha256"] != prior.PRIOR_SHA or parent["verified"] != counts
            or parent["committed_source_receipt_sha256"] != prior.COMPARATIVE_SHA
            or parent["issued_game_sha256"] != ancestor["issued_game_sha256"]
            or parent["qualified_affected"] != {n: counts[n] for n in old_rebuilt}
            or parent["new_trees_sha256"] != identity.tree_manifest(nodes, old_rebuilt)
            or parent["source_sha256"] != source_hashes(files)
            or parent["dependency_closure"] != route.previous.joint.inputs(nodes)):
        raise ValueError("different response submission proof predecessor")
    machine = route.receipt(MACHINE, MACHINE_SHA)
    registry = route.receipt(REGISTRY, REGISTRY_SHA)
    for name, digest in {**machine["source_sha256"], **registry["inputs_sha256"]}.items():
        if route.sha(ROOT / name) != digest:
            raise ValueError("different input to the selected cancellation observer " + name)
    if (registry["inputs_sha256"][str(MACHINE.relative_to(ROOT))] != MACHINE_SHA
            or registry["selected_service_sha256"] != machine["profiles"]["framed"]["elf_sha256"]
            or registry["public_checkpoint_sha256"] != parent["public_checkpoint_sha256"]):
        raise ValueError("poll registry and the application use different release inputs")
    for name, digest in machine["predecessor_sha256"].items():
        if route.sha(MACHINE.parent / name) != digest:
            raise ValueError("different selected generation predecessor " + name)
    if (machine["syscall"] != 73 or machine["requested_events"] != 0x2000 or machine["cancel_mask"] != 0x2038
            or machine["profiles"]["original"]["elf_sha256"] != "dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d"
            or machine["profiles"]["framed"]["elf_sha256"] != "d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded"):
        raise ValueError("different selected poll result contract")
    before = identity.tree_manifest(nodes, nodes)
    for name in (OWNED, COMMITTED):
        root = nodes[name][0]
        handoff.attach(root, committed=name == COMMITTED)
        custody.attach(root, committed=name == COMMITTED)
        poll.attach(root, committed=name == COMMITTED)
        observer.attach(root)
        counts[name] += handoff.DELTAS[name] + custody.DELTAS[name] + poll.DELTAS[name] + 4
    comparison = nodes[COMMITTED][0]
    if comparison.with_name(BOUND.name).exists():
        raise ValueError("response observation bound already installed")
    shutil.copyfile(BOUND, comparison.with_name(BOUND.name))
    with comparison.open("a") as stream:
        stream.write("\n#[cfg(verus_keep_ghost)] pub mod response_observation_bound;\n")
    counts[COMMITTED] += 8
    dirty = {name for name, digest in identity.tree_manifest(nodes, nodes).items() if before[name] != digest}
    rebuilt = []
    for name, (_, deps) in nodes.items():
        if name in dirty or any(dep in rebuilt for dep in deps):
            rebuilt.append(name)
    if not set(old_rebuilt) <= set(rebuilt):
        raise ValueError("the changed handoff did not reach the previous application dependents")
    files = [Path(__file__), PRIOR, MACHINE, REGISTRY, BOUND, *handoff.INPUTS, *custody.INPUTS, *poll.INPUTS, *observer.INPUTS]
    return parent, nodes, counts, rebuilt, pins, files


def controls(work, nodes, verus):
    cases = [
        ("consume_result_during_disabled_submit", OWNED, "Sessions::submit_prepared_real",
         "if !enabled {return None;}\n    Some(self.finish_prepared(socket))",
         "if !enabled {let _=self.finish_prepared(socket);return None;}\n    Some(self.finish_prepared(socket))"),
        ("replace_selected_size_at_resolution", COMMITTED, "Sessions::submit_prepared_causal",
         "Some(self.finish_prepared(decision.address(),Some(size)))", "Some(self.finish_prepared(decision.address(),Some(0)))"),
    ]
    checked = []
    for label, name, function, before, after in cases:
        root, deps = nodes[name]
        dest = work / label
        shutil.copytree(root.parent, dest)
        source = dest / "application_steps.rs.in"
        source.write_text(handoff.once(source.read_text(), before, after))
        flags = identity.tools.returned.parent.tools.verify_flags(verus, work / "exports", name, deps)
        result = subprocess.run([*flags, "--verify-root", "--verify-function", function, dest / root.name],
                                cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        output = result.stdout
        (work / (label + ".log")).write_text(output)
        if (result.returncode != 1 or "error: postcondition not satisfied" not in output or str(source) + ":" not in output
                or not re.search(r"verification results:: \d+ verified, 1 errors? \(partial verification", output)
                or re.search(r"resource limit|timed out|internal error|error\[E", output, re.I)):
            raise ValueError("unexpected handoff control result for " + label + "\n" + output[-2200:])
        checked.append(label)
    return checked


def replay(work, imports):
    parent, nodes, counts, rebuilt, pins, files = stage(work)
    trees = identity.tree_manifest(nodes, rebuilt)
    inputs = source_hashes(files)
    verus = route.qualified_tools(parent)
    with ThreadPoolExecutor(max_workers=2) as pool:
        cargo = pool.submit(prior.ordinary, work, nodes, parent["ordinary_cargo_check_registry"])
        identity.verify(work, nodes, counts, rebuilt, verus, imports, pins)
        packages = cargo.result()
    rejected = controls(work, nodes, verus)
    if identity.tree_manifest(nodes, rebuilt) != trees or source_hashes(files) != inputs:
        raise ValueError("a response handoff source changed during qualification")
    return {"predecessor_sha256": PIN, "native_poll_sha256": MACHINE_SHA, "poll_registry_sha256": REGISTRY_SHA, "verified": counts,
            "qualified_affected": {n: counts[n] for n in rebuilt}, "new_trees_sha256": trees,
            "source_sha256": inputs, "dependency_closure": route.previous.joint.inputs(nodes),
            "ordinary_cargo_targets": parent["ordinary_cargo_targets"], "ordinary_cargo_check_registry": packages,
            "rejected_changes": rejected,
            **{k: parent[k] for k in ("tools_sha256", "rustc_sha256", "public_checkpoint_sha256", "issued_game_sha256")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exports", type=Path, help="reuse authenticated compiler imports for unchanged dependencies")
    parser.add_argument("--work", type=Path, help="create and retain the staged sources, logs and exports")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        receipt = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            receipt = replay(Path(tmp), args.exports)
    print(json.dumps(receipt, sort_keys=True, indent=2))
