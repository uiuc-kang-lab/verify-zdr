#!/usr/bin/env python3
"""Verify exact byte coverage and run the archived interval's ordinary boundary cases."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HANDOFF = "proof/retired-epoch-handoff/evidence.json"
CLEAR = "proof/guest-worker-reused-frame-clear/evidence.json"
CUSTODY = "proof/interleaved-epoch-custody/evidence.json"
PARENTS = {
    HANDOFF: "a925fefa107ec93ab10005f674edfb643c6863f1e0a0b29c2f598474b4203430",
    CLEAR: "0ccfa7e740ee3007282c9d54f5234bb1a91117f7541fd840876e2fe243506cbe",
    CUSTODY: "36d6910050e9d9cb61289ddcc3d17ee2c255a2ce192224424c7e09ffadc20a00",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check(root, verus):
    parents = {}
    for name, digest in PARENTS.items():
        require(sha(root / name) == digest, "different parent " + name)
        parents[name] = json.loads((root / name).read_bytes())
    handoff, clear, custody = (parents[p] for p in (HANDOFF, CLEAR, CUSTODY))
    require(handoff["kernel_sha256"] == clear["kernel_sha256"] == custody["kernel_sha256"],
            "different selected kernel")
    require(custody["parents_sha256"][HANDOFF] == PARENTS[HANDOFF], "different handoff")
    profiles = handoff["profiles"]
    require(set(profiles) == {"original", "framed"}, "different release profile pair")
    for name, source in profiles.items():
        require(source["retired_interval_relative_to_close_sp"] == [-11016, -2848]
                and source["exit_syscall"] == [94, 0]
                and all(clear["profiles"][name][k] == v for k, v in source.items()),
                "different native interval or worker")
    blocks = [row["block_bytes"] for row in clear["per_block"]]
    require(blocks == [4 << n for n in range(10)], "different cleared-block scope")
    ledger = root / "proof/retired-epoch-handoff/ledger.rs"
    digest = sha(ledger)
    require(digest == handoff["article_sha256"]["ledger.rs"], "different retirement checker")
    tools = {k: sha(verus.parent/k) for k in handoff["tools_sha256"]}
    require(tools == custody["tools_sha256"] == handoff["tools_sha256"], "different proof tools")
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        shutil.copyfile(ledger, work/"ledger.rs")
        for name in ("interval.rs", "vectors.rs"):
            shutil.copyfile(HERE/name, work/name)
        args = [str(verus), "--no-cheating", "--num-threads", "1", "--edition", "2021",
                "--rlimit", "30", "--triggers-mode", "silent", "--compile", "vectors.rs",
                "-o", "vectors"]
        proof = subprocess.run(args, cwd=work, capture_output=True, text=True)
        if proof.returncode:
            raise RuntimeError(proof.stdout + proof.stderr)
        matched = re.search(r"(\d+) verified, 0 errors", proof.stdout)
        require(matched and int(matched[1]) > 0, "missing strict proof result")
        out = subprocess.check_output([str(work/"vectors")], cwd=work, text=True)
        two, three, earlier, cases = map(int, out.split())
    require(two + three == 256 and earlier == 255 and two > 0 and three > 0, "missing edge case")
    return {
        "schema": "retired-interval-coverage-v1", "parents_sha256": PARENTS,
        "kernel_sha256": clear["kernel_sha256"], "profiles": profiles,
        "parent_modules_sha256": {"proof/retired-epoch-handoff/ledger.rs": digest},
        "article_sha256": {n: sha(HERE/n) for n in ("interval.rs", "vectors.rs", "check.py")},
        "tools_sha256": tools, "verified": int(matched[1]), "zva_block_bytes": blocks,
        "theorems": ["frame_slice", "exact_full", "zero_at", "entire_interval_zero",
                     "from_retirement", "piece", "coverage"],
        "vectors": {"two_page_alignments":two, "three_page_alignments":three,
                    "full_interval_before_whole_last_page":earlier,
                    "unqualified_page_checks":cases},
        "scope": {"exact_stopped_virtual_byte_count":True, "interval_bytes":8168,
                  "frame_bytes":4096, "requires_complete_original_page_inventory":True,
                  "requires_authenticated_incarnations_and_current_exclusive_ownership":True,
                  "requires_per_frame_zeroing_and_no_intervening_writes":True,
                  "partial_last_frame_can_cover_all_retired_bytes":True,
                  "native_successor_publication":False, "observed_cancellation_interleaving":False,
                  "safe_reassignment_of_whole_frames":False, "physical_erasure":False}
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=HERE.parents[1])
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if not args.verus:
        parser.error("supply --verus or ZDR_VERUS")
    result = json.dumps(check(args.sources.resolve(), args.verus.resolve()),
                        indent=2, sort_keys=True) + "\n"
    if args.out:
        args.out.write_text(result)
    else:
        require(result == (HERE/"evidence.json").read_text(), "different frozen receipt")


if __name__ == "__main__":
    main()
