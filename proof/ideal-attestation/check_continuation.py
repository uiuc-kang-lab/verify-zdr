#!/usr/bin/env python3
"""Replay the protected-state prelude and global Noise continuation bound."""

import argparse
import json
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

from continuation_vectors import examples

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NOISE = ROOT / "proof/noise-packets"
sys.path.insert(0, str(NOISE))
import check_dummy_game as noise

ARTICLE = HERE / "continuation.rs"
PRIOR = {
    "proof/ideal-attestation/coupling-evidence.json": "d461abfb80d79fd0fa5cb45bebcaecdb0258990632bbb5d0bf19ebbf7efa137f",
    "proof/noise-packets/length-dummy-evidence.json": "170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150",
}
CONTROL = {
    "discard_prior_public_history": (
        "full_transcript",
        "side:(h,v.side)",
        "side:(Seq::empty(),v.side)",
    ),
    "omit_unused_prefix_tickets": (
        "normalized_terminal",
        "None=>power(w,n)*leaf(s,h)",
        "None=>leaf(s,h)",
    ),
    "omit_suffix_ticket_multiplier": (
        "measured_noise",
        "<=weight(coins)*prefix_cost(starts,plans,policy,k,w,n)",
        "<=prefix_cost(starts,plans,policy,k,w,n)",
    ),
    "omit_left_view_mismatch": (
        "measured_noise",
        "+packet_hop::mis(left)+eps+packet_hop::mis(right),",
        "+eps+packet_hop::mis(right),",
    ),
    "omit_right_view_mismatch": (
        "measured_noise",
        "+packet_hop::mis(left)+eps+packet_hop::mis(right),",
        "+packet_hop::mis(left)+eps,",
    ),
    "omit_global_game_gap": (
        "measured_noise",
        "+packet_hop::mis(left)+eps+packet_hop::mis(right),",
        "+packet_hop::mis(left)+packet_hop::mis(right),",
    ),
    "use_same_game_arm_twice": (
        "measured_noise",
        "game_marginal(right,game(false))",
        "game_marginal(right,game(true))",
    ),
    "erase_private_state_before_suffix": (
        "retained_state_counterexample",
        "seq![secret],side:()",
        "seq![false],side:()",
    ),
    "claim_secrecy_after_conditioning": (
        "conditioning_counterexample",
        "expectation(fixed,|k:bool| if !k {1nat} else {0})==1",
        "expectation(fixed,|k:bool| if !k {1nat} else {0})==0",
    ),
}


def require_inputs(verus):
    prefix, packet = (json.loads((ROOT / p).read_bytes()) for p in PRIOR)
    for paths in (
        PRIOR,
        prefix["inputs_sha256"],
        packet["source"]["inputs_sha256"],
        packet["packet"]["input_sha256"],
    ):
        for path, digest in paths.items():
            if noise.base.sha(ROOT / path) != digest:
                raise ValueError("changed predecessor input: " + path)
    for name, digest in packet["source"]["tools_sha256"].items():
        if noise.base.sha(verus.parent / name) != digest:
            raise ValueError("changed tool: " + name)
    return packet


def verify(verus, work):
    prior = require_inputs(verus)
    # Import the same proven seal_once contract as the prior length-only sender.
    boundary = work / "boundary"
    shutil.copytree(ROOT / "tee/boundary/src", boundary)
    seal = boundary / "noise_nk.rs"
    seal.write_text(noise.strengthen(seal.read_text()))
    flags = [
        verus,
        "--crate-type",
        "lib",
        "--num-threads",
        "1",
        "--triggers-mode",
        "silent",
        "--no-cheating",
        "--out-dir",
        work,
    ]
    count = noise.base.strict(
        [
            *flags,
            "--compile",
            "--crate-name",
            "confined_boundary",
            "--export",
            work / "boundary.vir",
            boundary / "lib.rs",
        ],
        work,
    )
    if count != prior["source"]["strict_boundary"]:
        raise ValueError("different complete boundary result")
    verify = [
        *flags,
        "--crate-name",
        "protected_continuation",
        "--import",
        f"confined_boundary={work}/boundary.vir",
        "--extern",
        f"confined_boundary={work}/libconfined_boundary.rlib",
    ]
    passed = noise.base.strict([*verify, ARTICLE], work)
    selected = (
        HERE / "coupling.rs",
        NOISE / "length_dummy.rs",
        ROOT / "tee/boundary/src/finite_oracle.rs",
    )
    for p in selected:
        out = work / p.relative_to(ROOT)
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, out)
    out = work / ARTICLE.relative_to(ROOT)
    # Verus disallows --no-cheating together with function selection. The
    # positive above verifies the entire unchanged article under --no-cheating.
    control_flags = [flag for flag in verify if flag != "--no-cheating"]
    source = ARTICLE.read_text()
    rejected = {}
    for name, (function, before, after) in CONTROL.items():
        if source.count(before) != 1:
            raise ValueError("ambiguous control: " + name)
        out.write_text(source.replace(before, after))
        rc, log = noise.base.capture(
            [*control_flags, "--verify-root", "--verify-function", function, out],
            work,
            ok=False,
        )
        diagnostic = re.search(
            r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied|requires not satisfied)$",
            log,
            re.MULTILINE,
        )
        if (
            not rc
            or not diagnostic
            or not re.search(r"continuation\.rs:\d+:\d+", log)
            or not re.search(
                r"verification results:: \d+ verified, [1-9]\d* errors?", log
            )
            or re.search(
                r"rlimit|timed? ?out|timeout|resource limit|error\[E",
                log,
                re.IGNORECASE,
            )
        ):
            raise ValueError(
                f"{name} did not produce its semantic failure\n{log[-2200:]}"
            )
        rejected[name] = {"function": function, "diagnostic": diagnostic[1]}
    inputs = (
        ARTICLE,
        HERE / "continuation_vectors.py",
        Path(__file__).resolve(),
        *selected,
    )
    return {
        "schema": 1,
        "predecessor_receipts": PRIOR,
        "inputs_sha256": {str(p.relative_to(ROOT)): noise.base.sha(p) for p in inputs},
        "tools_sha256": prior["source"]["tools_sha256"],
        "strict_boundary": count,
        "strict_combined_article": passed,
        "semantic_controls": rejected,
        "finite_example": examples(),
        "packet_game_sha256": prior["packet"]["game_sha256"],
        "theorems": {
            "application": "measured_noise",
            "randomized_continuation": "with_continuation",
            "packet_hop": "packet_hop::computational_hop",
            "per_transition_cap": "cap_over_initial_laws",
            "public_special_case": "public_special_case",
        },
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--verus",
        type=Path,
        default=os.environ.get(
            "ZDR_VERUS", ROOT / ".tools/verus/verus-x86-linux/verus"
        ),
    )
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = verify(args.verus.resolve(), Path(tmp))
    result = json.dumps(data, sort_keys=True, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
