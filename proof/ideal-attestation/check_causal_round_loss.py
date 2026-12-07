#!/usr/bin/env python3
"""Replay the per-round loss and sampled application bound."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_causal_trial_sampling as parent
from causal_round_loss_vectors import vectors

HERE, ROOT = parent.HERE, parent.ROOT
ARTICLE = HERE / "causal_round_loss.rs"
PARENT = HERE / "causal_trial_sampling_evidence.json"
PIN = "26848d51a685e8a13306a1c878795661906e3b75a12cd6350be4414a68e7dfd7"
MUTATIONS = (
    ("original_first", "hide_wrong_private_recipient", "else if x.private!=y.private {Cursor::Different(Difference::Private)}",
     "else if false {Cursor::Different(Difference::Private)}"),
    ("original_first", "give_private_difference_priority",
     "if x.public!=y.public {Cursor::Different(Difference::Public)}",
     "if x.public!=y.public {Cursor::Different(Difference::Private)}"),
    ("block_sum", "drop_fresh_block", "f(p+b))),\n    decreases w", "f(p))),\n    decreases w"),
    ("class_bound", "discard_failed_prefix_multiplicity",
     "weight(fair(self.width))*self.cap(budget,z,prev,d)+", "self.cap(budget,z,prev,d)+"),
    ("class_bound", "charge_no_private_branch", "if self.live(z,k,p) {budget(z,k,p,d)}",
     "if self.live(z,k,p) && d==Difference::Public {budget(z,k,p,d)}"),
    ("local_loss", "omit_private_loss", "expectation(setup,|z:Z| self.cap(budget,z,k,Difference::Public)+self.cap(budget,z,k,Difference::Private))",
     "expectation(setup,|z:Z| self.cap(budget,z,k,Difference::Public))"),
    ("application_budget", "drop_ideal_arm_cost", "a<=b+lc+eps+rc", "a<=b+lc+eps"),
)


def verify(work, verus):
    if parent.sha(PARENT) != PIN:
        raise ValueError("unexpected causal sampling proof receipt")
    receipt = json.loads(PARENT.read_bytes())
    for group in ("inputs_sha256", "parents_sha256"):
        for name, digest in receipt[group].items():
            if parent.sha(ROOT / name) != digest:
                raise ValueError("changed sampling prerequisite: " + name)
    for name, digest in receipt["tools_sha256"].items():
        if parent.sha(verus.parent / name) != digest:
            raise ValueError("changed tool: " + name)
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--triggers-mode", "silent", "--out-dir", work]
    boundary = parent.strict([*flags, "--no-cheating", "--compile", "--export", work / "boundary.vir",
                              "--crate-name", "confined_boundary", parent.BOUNDARY], work)
    flags += ["--import", f"confined_boundary={work}/boundary.vir",
              "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
    support = (parent.MAIN, parent.TREE, *parent.SUPPORT)
    for source in (ARTICLE, *support):
        dest = work / source.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
    staged = work / ARTICLE.relative_to(ROOT)
    verified = parent.strict([*flags, "--no-cheating", staged], work)
    rejected = {}
    source = ARTICLE.read_text()
    for function, name, old, new in MUTATIONS:
        if source.count(old) != 1:
            raise ValueError("changed mutation site: " + name)
        staged.write_text(source.replace(old, new))
        try:
            code, log = parent.capture([*flags, "--verify-only-module", "round_loss", "--verify-function",
                                        "*" + function, staged], work, ok=False)
        finally:
            staged.write_text(source)
        diag = re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$", log, re.M)
        if (not code or not diag or ARTICLE.name + ":" not in log
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?", log, re.M)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError("missing semantic proof failure for " + name + "\n" + log)
        rejected[name] = {"function": function, "diagnostic": diag[1]}
    files = (Path(__file__).resolve(), ARTICLE, HERE / "causal_round_loss_vectors.py", Path(parent.__file__), *support)
    return {"strict_boundary": boundary, "strict_conditional_loss_and_application": verified,
            "semantic_controls": rejected, "finite_schedule_examples": vectors(),
            "tools_sha256": receipt["tools_sha256"], "parents_sha256": {str(PARENT.relative_to(ROOT)): PIN},
            "inputs_sha256": {str(p.relative_to(ROOT)): parent.sha(p) for p in files}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="causal-round-loss-") as path:
        result = verify(Path(path), args.verus.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
