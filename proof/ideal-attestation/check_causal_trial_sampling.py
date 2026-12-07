#!/usr/bin/env python3
"""Check causal coin sampling and its specialization of the shared-bit application bound."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import causal_packet_replay
from check_joint_game import BOUNDARY, HERE, ROOT, capture, sha, strict

PARENT = HERE / "joint_game_evidence.json"
MAIN = HERE / "causal_trial_sampling.rs"
TREE = HERE / "causal_coin_tree.rs"
SUPPORT = (HERE / "joint_game.rs", HERE / "joint_environment.rs", HERE / "joint_routing.rs",
           ROOT / "tee/boundary/src/finite_oracle.rs")
MUTATIONS = (
    (TREE, "causal_coin_tree", "transform_extension", "let_mask_read_current_bit",
     "raw.last() != mask(prior)", "raw.last() != mask(raw)"),
    (TREE, "causal_coin_tree", "branch_expectation", "duplicate_false_child",
     ".push((tape.push(true), w))", ".push((tape.push(false), w))"),
    (MAIN, "trial_sampling", "online_columns", "reveal_unused_future_bits",
     "raw.take((i+1)*h.bits_per_round as int)", "raw"),
    (MAIN, "trial_sampling", "columns", "move_game_coins_too",
     "let y=sample(r,obs,h,z,raw);", "let y=sample(r,obs,h,z,transform(mask(z),raw));"),
    (MAIN, "trial_sampling", "ticket_sum", "discard_setup_weight",
     "copies(pushforward(fair(n),|raw:Tape| (z,raw)),w)",
     "copies(pushforward(fair(n),|raw:Tape| (z,raw)),1)"),
    (MAIN, "trial_sampling", "sampled_application_bound", "omit_source_discrepancy",
     "let cost=loss(deployed,driver(prepare,finish,real_oracle),left)+eps",
     "let cost=eps"),
    (MAIN, "trial_sampling", "sampled_application_bound", "omit_ideal_discrepancy",
     "+loss(ideal,driver(prepare,finish,dummy_oracle),right);", ";"),
    (MAIN, "trial_sampling", "sampled_application_bound", "suppress_game_advantage",
     "let cost=loss(deployed,driver(prepare,finish,real_oracle),left)+eps",
     "let cost=loss(deployed,driver(prepare,finish,real_oracle),left)"),
)


def inputs():
    if sha(PARENT) != "2f53583720454890682e3726bd58b05328c716314e2529ca6039316b301b2bea":
        raise ValueError("unexpected shared-bit proof receipt")
    parent = json.loads(PARENT.read_bytes())
    for name, expected in parent["inputs_sha256"].items():
        if sha(ROOT / name) != expected:
            raise ValueError("shared-bit proof input changed: " + name)
    return parent


def verify(work, verus):
    parent = inputs()
    if any(sha(verus.parent / name) != pin for name, pin in parent["tools_sha256"].items()):
        raise ValueError("toolchain differs from the shared-bit proof")
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--triggers-mode", "silent", "--out-dir", work]
    boundary = strict([*flags, "--no-cheating", "--compile", "--export", work / "boundary.vir",
                       "--crate-name", "confined_boundary", BOUNDARY], work)
    flags += ["--import", f"confined_boundary={work}/boundary.vir",
              "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    staged = {}
    for source in (MAIN, TREE, *SUPPORT):
        dest = work / source.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        staged[source] = dest
    count = strict([*flags, "--no-cheating", staged[MAIN]], work)
    rejected = {}
    for source, module, function, name, old, new in MUTATIONS:
        text = source.read_text()
        if text.count(old) != 1:
            raise ValueError("changed proof mutation site: " + name)
        staged[source].write_text(text.replace(old, new))
        try:
            code, output = capture([*flags, "--verify-only-module", module, "--verify-function", function,
                                    staged[MAIN]], work, ok=False)
        finally:
            staged[source].write_text(text)
        diagnostic = re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$",
                               output, re.M)
        if (not code or not diagnostic or source.name + ":" not in output
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?", output, re.M)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", output, re.I)):
            raise ValueError("expected a semantic proof failure for " + name + "\n" + output)
        rejected[name] = {"function": function, "diagnostic": diagnostic[1]}
    rustc = shutil.which("rustc")
    if not rustc:
        raise ValueError("source scripts/env.sh to select the pinned Rust compiler")
    rust_version = capture([rustc, "--version"], work)[1].strip()
    if rust_version != json.loads(causal_packet_replay.PARENT.read_bytes())["rustc"]:
        raise ValueError("different Rust compiler for the packet replay")
    packet = causal_packet_replay.run(work / "packet", verus, rustc, work)
    files = (Path(__file__).resolve(), MAIN, TREE, *SUPPORT, HERE / "check_joint_game.py",
             Path(causal_packet_replay.__file__), causal_packet_replay.ORACLE, causal_packet_replay.VECTORS,
             HERE / "check_packet_environment.py",
             ROOT / "proof/noise-packets/check_executable_observer.py")
    return {"strict_boundary": boundary, "strict_joint_game_and_sampling": count, "semantic_controls": rejected,
            "tools_sha256": parent["tools_sha256"],
            "packet_replay": packet, "rustc": rust_version,
            "parents_sha256": {str(p.relative_to(ROOT)): sha(p) for p in (PARENT, causal_packet_replay.PARENT)},
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in files}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="causal-trial-sampling-") as path:
        report = verify(Path(path), args.verus.resolve())
    print(json.dumps(report, sort_keys=True, indent=2))
