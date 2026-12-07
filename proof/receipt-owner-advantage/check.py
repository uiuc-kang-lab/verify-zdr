#!/usr/bin/env python3
"""Prove first-hit ownership accounting and its independent registry-law bound."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OWNER = ROOT / "proof/receipt-owner-signing"
STAGER = ROOT / "proof/offer-qualification/check.py"
PARENTS = {
    "proof/receipt-owner-signing/evidence.json": "924a728a123f3670749a7f3eebc414be42ca7848bb2db6ee6053a096e7e14952",
    "proof/certified-signing-game/evidence.json": "c648880745b0fc772899801cbb1e341ecba60dd182dc455cd407e12d377980ec",
}
ARTICLES = {
    "receipt_owner_advantage": HERE / "advantage.rs",
    "receipt_registry_law": HERE / "registry_law.rs",
}
CONTROLS = (
    (
        "replace the selected receipt epoch snapshot",
        "receipt_owner_advantage",
        "first_charge",
        "&&& c.log==owner::epochs(self.rows,q.decision)",
        "&&& true",
    ),
    (
        "count a registry miss twice per weighted run",
        "receipt_owner_advantage",
        "adaptive_owner_bound",
        "registry_runs:self.registry_runs+if missing{w}",
        "registry_runs:self.registry_runs+if missing{w+w}",
    ),
    (
        "replace the cryptographic verification answer",
        "receipt_registry_law",
        "monitor_projection",
        "c.signature,signing::checked(p,c)",
        "c.signature,false",
    ),
    (
        "discard the earlier miss after a later issuance",
        "receipt_registry_law",
        "weighted_replays",
        "missing:t.missing || (ok &&",
        "missing:(ok &&",
    ),
    (
        "discard the independent law discrepancy",
        "receipt_registry_law",
        "independent_registry_bound",
        "m.exceptional*w<=c.other()*w+signed*m.total+delta",
        "m.exceptional*w<=c.other()*w+signed*m.total",
    ),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    lib = runpy.run_path(str(OWNER / "check.py"))["stage"](work)
    for name, article in ARTICLES.items():
        shutil.copyfile(article, lib.with_name(name + ".rs"))
        with lib.open("a") as out:
            out.write("\npub mod " + name + ";\n")
    return lib


def suite(verus, work, parts):
    common = runpy.run_path(str(STAGER))
    known_tools = json.loads((STAGER.parent / "evidence.json").read_bytes())[
        "tools_sha256"
    ]
    for name, value in known_tools.items():
        if sha(verus.parent / name) != value:
            raise ValueError("unexpected verifier tool " + name)
    lib = stage(work)
    staged = {p.name: sha(p) for p in sorted(lib.parent.glob("*.rs"))}
    args = [
        verus,
        "--crate-type",
        "lib",
        "--num-threads",
        "1",
        "--triggers-mode",
        "silent",
        "--rlimit",
        "60",
    ]
    out = dict(staged_modules_sha256=staged, tools_sha256=known_tools)
    if "positive" in parts:
        out["strict_verus_obligations"] = common["strict"](
            [*args, "--no-cheating", lib], work
        )
    if "negative" not in parts:
        return out
    controls = {}
    for name, module, function, old, new in CONTROLS:
        file = lib.with_name(module + ".rs")
        original = file.read_text()
        file.write_text(common["once"](original, old, new))
        try:
            rc, log = common["capture"](
                [
                    *args,
                    "--verify-only-module",
                    module,
                    "--verify-function",
                    "*" + function,
                    lib,
                ],
                work,
                ok=False,
            )
        finally:
            file.write_text(original)
        if (
            not rc
            or not re.search(
                r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",
                log,
                re.M,
            )
            or module + ".rs:" not in log
            or not re.search(r"verification results:: \d+ verified, 1 errors?", log)
            or re.search(r"timed out|timeout|rlimit|error\[E", log, re.I)
        ):
            raise ValueError(f"unexpected semantic control {name}\n" + log)
        controls[name] = module + "::" + function
    out["semantic_controls"] = controls
    return out


def metadata():
    for name, value in PARENTS.items():
        path = ROOT / name
        if sha(path) != value:
            raise ValueError("different predecessor " + name)
        receipt = json.loads(path.read_bytes())
        for f, h in receipt["inputs_sha256"].items():
            if sha(ROOT / f) != h:
                raise ValueError("changed predecessor source " + f)
    inputs = [Path(__file__).resolve(), *ARTICLES.values(), OWNER / "check.py", STAGER]
    inputs.extend(
        ROOT / "tee/boundary/src" / f
        for f in (
            "binding_experiment.rs",
            "receipt_attempts.rs",
            "receipt_experiment.rs",
            "receipt_public_law.rs",
            "finite_oracle.rs",
        )
    )
    return dict(
        schema=1,
        parents_sha256=PARENTS,
        inputs_sha256={str(p.relative_to(ROOT)): sha(p) for p in inputs},
        adaptive_observer="binding_experiment::score",
        adaptive_theorem="adaptive_owner_bound",
        registry_theorem="independent_registry_bound",
        per_approval="receipt_owner_signing::owner_from_approval",
        registry_game="registry: event(missing_signed_input) ==> false",
        source_registry_online_adapter_required=True,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory(prefix="receipt-owner-advantage-") as temp:
        result = {
            **metadata(),
            **suite(args.verus.resolve(), Path(temp), ("positive", "negative")),
        }
    print(json.dumps(result, indent=2, sort_keys=True))
