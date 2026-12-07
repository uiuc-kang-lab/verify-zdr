#!/usr/bin/env python3
"""Replay the selected registry's delivery projection in the finite joint environment."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKETS = ROOT / "proof/noise-packets"
sys.path.insert(0, str(PACKETS))
import check_selected_private_delivery as selected

cp = selected.cp
ARTICLE = HERE / "selected_delivery_observation.rs"
JOINT = HERE / "joint_environment.rs"
DELIVERY = HERE / "joint_port_delivery.rs"
PARENTS = {
    PACKETS / "selected_private_delivery_evidence.json": "e6b7e3cdf118451db0c0e34983e77952257f7905fe6682359e0c0afa92c7aa13",
    HERE / "joint_environment_evidence.json": "e3d2f927009d18b7c79a14045dc516ec3ce16e904fab1a254cbb46deee237729",
    HERE / "joint_port_delivery_evidence.json": "add191e6b1bc6372e325cbabee2211521f210a784cb357952b7e7fc6f3e4a896",
    HERE / "packet_environment_evidence.json": "c71668c3cace4b854262d9f3d526e0bc900fd3e924b7e9f16ed989bb9cf03670",
}
POST = "&&& trace.len()==3 && explains(row,trace[2],selected)"
APPEND = "&&& final(r).log()==old(r).log().push(final(r).log().last())"
MOD = "checkpoint_port::registered_checkpoint::selected_delivery_observation"


def prerequisites(v):
    for path, digest in PARENTS.items():
        data = selected.parent(path, digest)
        if any(cp.sha(v.parent / name) != expected for name, expected in data["tools_sha256"].items()):
            raise ValueError("changed toolchain for " + path.name)


def stage(work, verus):
    b, s, r = selected.stage(work, verus)
    parent = json.loads(next(iter(PARENTS)).read_bytes())
    for key, path in [("staged_boundary", b), ("staged_scheduler", s), ("staged_producer", r)]:
        if cp.tree(path.parent) != parent[key]:
            raise ValueError("different selected-registry source: " + key)
    leaf = r.with_name("checkpoint_port") / "registered_checkpoint/selected_private_delivery.rs"
    # The selected facade forwards this assertion from its one actual Client::deliver call.
    leaf.write_text(selected.once(leaf.read_text(), POST, POST + "\n                " + APPEND))
    extend(r)
    return b, s, r


def extend(root):
    if ARTICLE.read_text().count("selected_private_delivery::deliver(") != 1:
        raise ValueError("the observation must invoke the selected delivery capability once")
    with root.open("a") as src:
        src.write("\n#[cfg(verus_keep_ghost)] extern crate event_scheduler as application_scheduler;\n")
        src.write("#[cfg(verus_keep_ghost)] pub mod joint_port_delivery;\n")
    # Keep the original projections, type signatures and theorem bodies intact.
    shutil.copyfile(DELIVERY, root.with_name("joint_port_delivery.rs"))
    parent = root.with_name("checkpoint_port") / "registered_checkpoint.rs"
    with parent.open("a") as src:
        src.write("\npub mod selected_delivery_observation;\n")
    dest = parent.with_suffix("") / ARTICLE.name
    shutil.copyfile(ARTICLE, dest)
    return dest


def joint(work, verus):
    return cp.strict([verus, "--crate-type", "lib", "--crate-name", "joint_environment", "--no-cheating",
                      "--compile", "--export", work/"joint.vir", "--out-dir", work, "--num-threads", "4",
                      "--triggers-mode", "silent", JOINT], work)


def flags(work, verus):
    return [*cp.producer(work, verus), "--import", f"joint_environment={work}/joint.vir",
            "--extern", f"joint_environment={work}/libjoint_environment.rlib"]


CASES = {
    "suppress the unmatched client record": ("deliver", "Some(Delivered::Unmatched(p))=>Some(p)", "Some(Delivered::Unmatched(_))=>None"),
    "promote an unmatched record to qualified": ("deliver", "let outcome=selected_private_delivery::deliver(port,r,Ghost(selected));",
        "let outcome=match selected_private_delivery::deliver(port,r,Ghost(selected)) "
        "{Some(Delivered::Unmatched(p))=>Some(Delivered::Qualified(p)),other=>other};"),
    "replay a prior completion on a retry": ("deliver", "let ghost step=Step{grant:g,before,after:r.log()",
        "let ghost step=Step{grant:g,before:if value.is_none() && before.len()>0 {before.drop_last()} else {before},after:r.log()"),
    "attribute the failure to the post-state": ("deliver", "shared::delivery_failure(before,g)", "shared::delivery_failure(after,g)"),
    "explain another event under selected weights": ("deliver", "explains(row,step.after.last(),selected)", "explains(row,step.before.last(),selected)"),
    "expose the authorization instead of the real return": ("finite_observation", "if actual {steps[i].actual()}", "if actual {steps[i].authorized()}"),
    "repeat the first private return in all feedback rows": ("finite_observation", "if actual {steps[i].actual()}", "if actual {steps[0].actual()}"),
}


def controls(work, verus, producer):
    target = producer.with_name("checkpoint_port") / "registered_checkpoint" / ARTICLE.name
    original = target.read_text()
    base = [f for f in flags(work, verus) if f != "--no-cheating"]
    result = {}
    for name, (func, old, new) in CASES.items():
        target.write_text(selected.once(original, old, new))
        try:
            rc, output = cp.capture([*base, "--verify-only-module", MOD, "--verify-function", func, producer], work, ok=False)
        finally:
            target.write_text(original)
        failure = re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$", output, re.M)
        if (rc == 0 or not failure or not re.search(r"selected_delivery_observation\.rs:\d+:\d+", output)
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?", output, re.M)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", output, re.I)):
            raise ValueError("missing semantic failure for " + name + "\n" + output)
        result[name] = {"function": func, "diagnostic": failure[1]}
    return result


def verify(work, verus):
    prerequisites(verus)
    b, s, r = stage(work, verus)
    counts = cp.events.model_export(work, verus)
    counts["boundary"] = cp.boundary(work, verus, b)
    counts["scheduler"] = cp.strict([*cp.events.flags(work, verus), "--no-cheating", "--compile",
                                     "--export", work/"events.vir", s], work)
    counts["joint_environment"] = joint(work, verus)
    counts["producer_with_joint_observation"] = cp.strict([*flags(work, verus), "--compile", r], work)
    return report(verus, r, counts, controls(work, verus, r))


def report(verus, producer, counts, negative):
    inputs = [Path(__file__).resolve(), ARTICLE, JOINT, DELIVERY, Path(selected.__file__)]
    return {
        "schema": 1,
        "parents_sha256": {str(p.relative_to(ROOT)): h for p, h in PARENTS.items()},
        "inputs_sha256": {str(p.relative_to(ROOT)): cp.sha(p) for p in inputs},
        "staged_producer_sha256": cp.tree(producer.parent),
        "tools_sha256": {n: cp.sha(verus.parent/n) for n in ("verus", "rust_verify", "vstd.vir", "z3")},
        "verified": counts,
        "semantic_controls": negative,
        "scope": "Source-level finite deliveries under resident primitive laws and a fixed selected checkpoint digest. "
                 "Actual joint records retain the capability address and released bytes. Every discrepancy on equal "
                 "public feedback is an actual unmatched return with a pre-delivery origin failure. A qualified return "
                 "is a fresh checkpoint-permitted Complete or supplies distinct bytes with the same model hash. "
                 "Feedback coupling, computational probability, native refinement and deployed attestation remain separate.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="selected-observation-") as tmp:
        report_data = verify(Path(tmp), args.verus.resolve())
    text = json.dumps(report_data, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
