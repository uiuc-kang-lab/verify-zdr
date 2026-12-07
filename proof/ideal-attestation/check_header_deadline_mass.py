#!/usr/bin/env python3
"""Verify the best pre-write public header offer for a finite conditional profile."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_public_response_header as parent
from check_scheduled_external import rejection

HERE = parent.HERE
ROOT = parent.ROOT
RECEIPT = HERE / "public_response_header_evidence.json"
MASS = HERE / "header_deadline_mass.rs"
PROFILE = HERE / "header_deadline_profile.rs"
VECTORS = HERE / "header_deadline_vectors.rs"

# Each mutation must leave a well-typed program and fail a real obligation.
CONTROLS = [
    ("choose_the_least_weight", MASS, "publish",
     "bins[i].weight > bins[best].weight", "bins[i].weight < bins[best].weight"),
    ("wait_matches_an_accepted_transfer", MASS, "partition",
     "None => false,\n        Some(bytes)", "None => true,\n        Some(bytes)"),
    ("claim_an_extra_unit_of_unavoidable_loss", MASS, "optimal",
     "weight(coins) * miss(rows,winner)\n            <=", "1 + weight(coins) * miss(rows,winner)\n            <="),
    ("discard_one_acknowledged_byte", MASS, "accept_with_limit",
     "w.advance(Transfer::Progress(count))", "w.advance(Transfer::Progress(count - 1))"),
    ("compare_the_whole_offer_to_a_partial_write", PROFILE, "profile_mass",
     "starts(offer,obs[i].chunk@)==matches(a,Some(offer))", "(offer==obs[i].chunk@)==matches(a,Some(offer))"),
    ("score_a_miss_as_a_match", PROFILE, "score_offer",
     "if begins(offer, &obs[i].chunk)", "if !begins(offer, &obs[i].chunk)"),
    ("skip_the_last_permitted_body", PROFILE, "prepare",
     "while body<=cap", "while body<cap"),
    ("omit_tickets_from_the_profile_sum", PROFILE, "fits",
     "sum+=obs[i].tickets;", "sum+=0;"),
]


def verify(work, verus, rustc):
    if parent.sha(RECEIPT) != "5d010951f8ac745daaaabc309b717f06d265451a506dfe40abfc3932b58a6c20":
        raise ValueError("public header prerequisite changed")
    pin = json.loads(RECEIPT.read_bytes())
    for name, digest in pin["tools_sha256"].items():
        if parent.sha(verus.parent / name) != digest:
            raise ValueError(f"tool changed: {name}")
    for group in ("inputs_sha256", "parents_sha256"):
        for name, digest in pin[group].items():
            if parent.sha(ROOT / name) != digest:
                raise ValueError(f"parent input changed: {name}")

    for source in (parent.CODEC, parent.LAW):
        dst = work / source.relative_to(ROOT)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dst)
    article = work / parent.FRAME.relative_to(ROOT)
    article.parent.mkdir(parents=True, exist_ok=True)
    article.write_text("\n".join(source.read_text() for source in (parent.FRAME, parent.EXTENSION, MASS)))
    profile = article.with_name(PROFILE.name)
    shutil.copyfile(PROFILE, profile)
    flags = [verus, "--crate-type", "lib", "--crate-name", "header_deadline_mass",
             "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]
    count = parent.strict([*flags, "--no-cheating", "--compile", article], work)
    binary = work / "vectors"
    parent.capture([rustc, "--edition=2021", "-C", "opt-level=2", "-L", f"dependency={verus.parent}",
                    "--extern", f"header_deadline_mass={work}/libheader_deadline_mass.rlib",
                    VECTORS, "-o", binary], work)
    vectors = parent.capture([binary], work)[1].strip()
    if not re.fullmatch(r"[1-9]\d* fixed-cut groups plus mixed acknowledgements: 6 of 13 miss at optimum; all admissible offers scored", vectors):
        raise ValueError(f"unexpected runtime evidence: {vectors}")

    negative = {}
    for name, source, function, before, after in CONTROLS:
        target = article if source == MASS else profile
        negative[name] = rejection(work, article, target,
                                   [*flags, "--verify-only-module", "header_deadline",
                                    "--verify-function", "*" + function], before, after)
    sources = (Path(__file__).resolve(), MASS, PROFILE, VECTORS, Path(parent.__file__),
               parent.PACKETS / "check_scheduled_external.py", parent.FRAME, parent.CODEC, parent.LAW, parent.EXTENSION)
    return {"verified": count, "vectors": vectors, "semantic_controls": negative,
            "parents_sha256": {str(RECEIPT.relative_to(ROOT)): parent.sha(RECEIPT)},
            "inputs_sha256": {str(src.relative_to(ROOT)): parent.sha(src) for src in sources},
            "tools_sha256": pin["tools_sha256"], "rustc": parent.capture([rustc, "--version"], work)[1].strip()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = parser.parse_args()
    rustc = shutil.which("rustc")
    if not args.verus or not rustc:
        parser.error("source scripts/env.sh or supply --verus and rustc")
    with tempfile.TemporaryDirectory(prefix="header-deadline-") as tmp:
        evidence = verify(Path(tmp), args.verus.resolve(), rustc)
    print(json.dumps(evidence, indent=2, sort_keys=True))
