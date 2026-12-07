"""Verify reached-environment transfer for the original alternate packet driver."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
COMMON = PROOF / "padded-raw-common-simulator/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENTS = {
    "padded-v2-reached-environment": ("d3784e45655f9a9eb1071070690ca02eb3302d41bf6f4d07b1e56bc8a75fd797",
                                    "verified_joined_graph"),
    "padded-v2-response-continuation": ("1b81c35b20ef355ec8f605542fa6707357e79ea9c7f5665009acb08f24fd925b",
                                      "verified_joined_graph"),
    "padded-v2-middle-vote-intervals": ("9525fce1b6022dcef9cfa16772ceeb588874908e391036014773dc46c8899acb",
                                      "verified"),
}
STRICT = ["--no-cheating", "--compile"]
MODULE = "source_transfer"
SOURCE = HERE / "transfer.rs"
MODULES = {
    "reached_environment": PROOF / "padded-v2-reached-environment/substitution.rs",
    "bridge": PROOF / "padded-v2-response-continuation/bridge.rs",
    "intervals": PROOF / "padded-v2-middle-vote-intervals/intervals.rs",
    "completed": PROOF / "padded-v2-middle-vote-intervals/completed.rs",
    MODULE: SOURCE,
}
CONTROLS = (
    ("uncredited_trial", "drop_uncredited_original_source_weight", "workers::value(!row.1)", "0nat"),
    ("alternate_allowance", "detach_the_original_alternate_ballot", "&&& t.alternate == original_alternate", "&&& true"),
    ("close_consultation", "accept_arbitrary_reached_consult_answers",
     "k is Consult ==> reached::agree(p,q,k)", "k is Consult ==> true"),
)


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("source_transfer_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("source_transfer_roster", rank["ROSTER_BUILD"])
    launcher = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](launcher)
    sha = rank["sha"]
    pins = {}
    exports = None

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting verified input: {name}")

    for folder, (digest, count_field) in PARENTS.items():
        receipt = PROOF / folder / "evidence.json"
        if sha(receipt) != digest:
            raise ValueError(f"changed verified predecessor receipt: {folder}")
        previous = json.loads(receipt.read_bytes())
        if (previous["strict_flags"] != STRICT or previous[count_field] <= 0
                or previous["toolchain"] != toolchain):
            raise ValueError(f"unexpected predecessor toolchain: {folder}")
        if "exports_sha256" in previous:
            if exports is None:
                exports = previous["exports_sha256"]
            elif exports != previous["exports_sha256"]:
                raise ValueError("predecessors used different exports")
        for name, hash_value in previous["inputs_sha256"].items():
            pin(name, hash_value)
        pin(str(receipt.relative_to(ROOT)), digest)
    for path in (HERE / "check.py", SOURCE):
        pin(str(path.relative_to(ROOT)), sha(path))

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof dependency: {name}")
        for name, digest in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed proof export: {name}")

    authenticate()
    with native.checkout_reads() as reads:
        lib, staged = runpy.run_path(str(COMMON))["stage"](work, vars(native))
    for path in {COMMON, RANK, REJECT, *MODULES.values(), *staged, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staged proof dependency: {path}")
    target = lib.with_name(MODULE + ".rs")
    with lib.open("a") as out:
        for name, source in MODULES.items():
            shutil.copyfile(source, lib.with_name(name + ".rs"))
            out.write(f"pub mod {name};\n")
    flags = rank["flags"](launcher, boundary, roster)
    if focus:
        flags[flags.index("--rlimit") + 1] = "3"
        method = [] if focus == "all" else ["--verify-function", focus]
        code, output = verifier.run([*flags, "--verify-only-module", MODULE,
                                     *method, "--multiple-errors", "8", lib], work)
        if code:
            raise ValueError(output[-18000:])
        authenticate()
        return output.strip()
    control_flags = list(flags)
    control_flags[control_flags.index("--rlimit") + 1] = "5"
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*control_flags, "--verify-only-module", MODULE, "--verify-function", function, lib],
               work, target, label, function, old, new)
        for function, label, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *STRICT, lib], work)
    authenticate()
    return {"verified_joined_graph": count, "strict_flags": STRICT, "article_threads": 1,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", nargs="?", const="all")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-source-environment-transfer-") as directory:
        result = check(Path(directory), args.boundary.resolve(), args.roster.resolve(), args.focus)
        print(result if args.focus else json.dumps(result, indent=2, sort_keys=True))
