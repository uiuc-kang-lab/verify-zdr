#!/usr/bin/env python3
"""Check the deterministic public word retained at the first cancellation exit request."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import capstone
from native import image_check, require, sha

HERE = Path(__file__).resolve().parent
SEAL = "proof/retired-decoder-boundary/evidence.json"
IO = "proof/retired-decoder-response-write/evidence.json"
DROP = "proof/worker-lifetime-continuation/evidence.json"
CANCEL = "proof/cancelled-worker-lifetime/evidence.json"
CUSTODY = "proof/interleaved-epoch-custody/evidence.json"
PARENTS = {
    SEAL: "eee1a521bf78279fdcf3c146a0a7f7535cc5f79e64fc7fc245f08f9a2ca8e035",
    IO: "048d6cd2c4d834b075fe3d6f915eba290e6805d1489e06d2b232e743d5bb8668",
    DROP: "45442adc37b7bc022508f843a43addd81aae09678ef4d95f29873d56d2bfd294",
    CANCEL: "999d72c3d740efb7b75e69ed881d4380b01b85f7bb13b51c64c8c130399dbab1",
    CUSTODY: "36d6910050e9d9cb61289ddcc3d17ee2c255a2ce192224424c7e09ffadc20a00",
}


def pinned(path, digest):
    data = path.read_bytes()
    require(sha(data) == digest, f"digest differs for {path.name}")
    return data


def profile(name, elf, parents):
    seal, io = (parents[key]["images"][name] for key in (SEAL, IO))
    drop, cancel, custody = (parents[key]["profiles"][name] for key in (DROP, CANCEL, CUSTODY))
    digest = custody["service_sha256"]
    require(digest == seal["elf_sha256"] == io["elf_sha256"] == drop["service_sha256"]
            == cancel["elf_sha256"], "different selected service")
    at_chat, word, frame = image_check(pinned(elf, digest), seal)
    at_io = at_chat - frame
    io_span = io["retired_interval_worker_sp"]
    scope = cancel["retired_snapshot"]
    at_close = at_io + scope["half_open_interval"][0] - io_span[0]
    require([v - frame for v in seal["retired_interval"]] == io_span, "different service frame")
    require(custody["retired_interval_relative_to_close_sp"] == scope["half_open_interval"]
            and scope["preserved_bytes"] == io["retired_bytes_preserved"] == 8168
            and io_span[1] - io_span[0] == scope["half_open_interval"][1] - scope["half_open_interval"][0] == 8168
            and io_span[0] <= at_io < at_io + len(word) <= io_span[1],
            "different response or cancellation snapshot")
    require(all(row["exit_syscall"] == custody["exit_syscall"] == [94, 0] for row in cancel["cases"])
            and {row["site"] for row in cancel["cases"]} == {"0xb0d414", "0xb0d448"},
            "different exit or close arm")

    # The two earlier zero regions are disjoint from the newly classified word.
    geometry = drop["earlier_zero_geometry"]
    old_zero = set(range(*geometry["interval"])) | {
        geometry["first"] + i * geometry["stride"] for i in range(geometry["count"])}
    require(len(old_zero) == io["zero_bytes_preserved"] == 88
            and old_zero.isdisjoint(range(at_io, at_io + len(word))), "overlapping zero credit")
    outcomes = {}
    for size, paths in drop["pages"].items():
        outcomes[size] = {}
        for outcome, row in paths.items():
            lo, hi = row["preserved_worker_relative_interval"]
            inherited = sum(lo <= b < hi for b in old_zero)
            require([hi - lo, inherited] == cancel["receipt_decision_equality_and_known_zeros"][size][outcome],
                    "different cancellation preservation geometry")
            credited = [value for j, value in enumerate(word) if lo <= at_io + j < hi]
            outcomes[size][outcome] = {
                "complete_word_preserved": len(credited) == len(word),
                "known_nonzero_bytes": len(credited) - credited.count(0),
                "known_zero_bytes_lower_bound": inherited + credited.count(0),
            }
    return {"service_sha256": digest, "little_endian_hex": word.hex(),
            "word_relative_to_close_sp": [at_close, at_close + len(word)],
            "word_relative_to_response_io_sp": [at_io, at_io + len(word)],
            "retired_interval_relative_to_close_sp": scope["half_open_interval"],
            "exit_syscall": custody["exit_syscall"], "by_allocator_page_bytes": outcomes}


def verify(root, verus, parent, below_sp):
    tool_pins = parent["tools_sha256"]
    for name, digest in tool_pins.items():
        pinned(verus.parent / name, digest)
    module_pins = dict(parent["parent_modules_sha256"])
    module_pins["proof/interleaved-epoch-custody/book.rs"] = parent["article_sha256"]["book.rs"]
    with tempfile.TemporaryDirectory(prefix="public-return-word-") as temp:
        work = Path(temp)
        for name, digest in module_pins.items():
            (work / Path(name).name).write_bytes(pinned(root / name, digest))
        (work / "native.rs").write_text(f"use vstd::prelude::*; verus! {{ pub const BELOW_SP: u64 = {below_sp}; }}\n")
        (work / "lib.rs").write_text("pub mod translations; pub mod alias; pub mod ledger; "
                                    "pub mod book; pub mod native; pub mod slot;\n")
        original = (HERE / "slot.rs").read_text()

        def run(source, strict):
            (work / "slot.rs").write_text(source)
            cmd = [verus, "--num-threads", "1", "--rlimit", "30", "--edition", "2021", "--crate-type", "lib"]
            flags = ["--no-cheating"] if strict else ["--verify-only-module", "slot"]
            cmd.extend([*flags, "lib.rs"])
            return subprocess.run(cmd, cwd=work, capture_output=True, text=True)

        result = run(original, strict=True)
        output = result.stdout + result.stderr
        count = re.search(r"verification results:: (\d+) verified, 0 errors", output)
        require(result.returncode == 0 and count and int(count[1]) >= 26, output)
        wrong = "b.tape[row.clear as int].e.kind == Kind::ClearReturned"
        require(original.count(wrong) == 1, "stale cleared-page mutation")
        result = run(original.replace(wrong, "b.tape[row.clear as int].e.kind == Kind::BeginClear"), strict=False)
        output = result.stdout + result.stderr
        require(result.returncode and "postcondition not satisfied" in output and "resource limit" not in output,
                "clear-entry control did not fail on its conclusion: " + output)
    return tool_pins, int(count[1])


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--original", required=True, type=Path)
    args.add_argument("--framed", required=True, type=Path)
    args.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args.add_argument("--sources", type=Path, default=HERE.parents[1])
    args.add_argument("--out", type=Path)
    options = args.parse_args()
    if not options.verus:
        args.error("supply --verus or ZDR_VERUS")
    root = options.sources.resolve()
    parents = {key: json.loads(pinned(root / key, digest)) for key, digest in PARENTS.items()}
    require(parents[IO]["parents_sha256"][SEAL] == PARENTS[SEAL]
            and parents[DROP]["parents_sha256"][IO] == PARENTS[IO]
            and parents[CANCEL]["parents_sha256"][DROP] == PARENTS[DROP], "different native predecessor")
    old = parents[SEAL]
    for name, digest in old["support_sha256"].items():
        pinned(root / name, digest)
    for name, digest in old["article_sha256"].items():
        pinned(root / Path(SEAL).parent / name, digest)
    require(capstone.__version__ == old["tools"]["Capstone"], "different Capstone decoder")
    sys.path[:0] = [str(root / Path(SEAL).parent), str(root / "experiments/head-scratch-wipe")]
    profiles = {k: profile(k, getattr(options, k), parents) for k in ("original", "framed")}
    offsets = {row["word_relative_to_close_sp"][0] for row in profiles.values()}
    require(len(offsets) == 1, "the selected words use different coordinates")
    tools, joint_count = verify(root, options.verus.resolve(), parents[CUSTODY], -offsets.pop())
    result = {
        "schema": "cancelled-worker-public-return-word-v1", "parents_sha256": PARENTS,
        "article_sha256": {name: sha((HERE / name).read_bytes()) for name in ("check.py", "native.py", "slot.rs")},
        "profiles": profiles, "kernel_sha256": parents[CUSTODY]["kernel_sha256"],
        "capstone": capstone.__version__, "verifier_sha256": tools, "verified_new_lemmas": 2,
        "verified_joint_items": joint_count,
        "controls": ["wrong_saved_register", "subsequent_overwrite_of_saved_word", "clear_entry_is_not_return"],
        "scope": {"value_class": "public linked return address", "horizon": "first exit_group(0) entry",
                  "requires_ordinary_model_response_seal": True, "requires_qualified_pending_close": True,
                  "retained_secret_established": False, "live_worker_observed": False,
                  "physical_erasure": False, "deployment_reassignment": False,
                  "custody_clear_requires_faithful_observations_and_inventory": True,
                  "custody_grant": "slot::release_of_word_byte", "first_exit_hold": "slot::cannot_transfer_at_first_exit"},
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if options.out:
        options.out.write_text(output)
    else:
        require(output == (HERE / "evidence.json").read_text(), "changed frozen receipt")


if __name__ == "__main__":
    main()
