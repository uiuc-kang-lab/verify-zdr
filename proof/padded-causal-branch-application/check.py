"""Strictly replay the causal packet realization with the branch-specific exterior bound."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
CAUSAL = PROOF / "padded-causal-packet-guide"
PACKET = PROOF / "padded-packet-roster-bridge"
SENSITIVE = PROOF / "padded-sensitive-worker-cost"
COMPOSITION = PROOF / "padded-host-envelope-composition"
BRANCH = PROOF / "padded-branch-reply-envelope"
REUSE = PROOF / "padded-causal-prompt-request" / "evidence.json"
CONTROLS = (
    ("discard_the_packet_bit_orientation", "retains_orientation",
     "let cs = hybrid::channels::<N>(roster, row, bit) + seq![];",
     "let cs = hybrid::channels::<N>(roster, row, false) + seq![];"),
    ("allow_an_unrelated_packet_start", "retains_orientation",
     "remaining: fuel } }", "remaining: 0 } }"),
)


def stage(work, native):
    causal_check = CAUSAL / "check.py"
    lib, paths = runpy.run_path(str(causal_check))["stage"](work, native)
    packet_work = work / "packet_source"
    packet_work.mkdir()
    packet_stage = SENSITIVE / "stage.py"
    packet_lib, packet_paths = runpy.run_path(str(packet_stage))["stage"](packet_work, vars(native))
    extras = ("byte_cuts", "exterior", "feedback", "feedback_monitor", "raw_application")
    with lib.open("a") as out:
        for name in extras:
            path = packet_lib.with_name(name + ".rs")
            shutil.copyfile(path, lib.with_name(path.name))
            out.write(f"pub mod {name};\n")
        sources = {
            "supported": PROOF / "padded-supported-reply-envelope" / "supported.rs",
            "host_composition": COMPOSITION / "composition.rs",
            "branch": BRANCH / "branch.rs",
            "causal_join": HERE / "join.rs",
        }
        for name, path in sources.items():
            shutil.copyfile(path, lib.with_name(path.name))
            out.write(f'#[path="{path.name}"] pub mod {name};\n')
    for owner, module in (("hybrid", SENSITIVE / "sensitive.rs"),
                          ("raw_application", PACKET / "packet_rate.rs")):
        shutil.copyfile(module, lib.with_name(module.name))
        with lib.with_name(owner + ".rs").open("a") as out:
            out.write(f'\n#[path="{module.name}"] pub mod {module.stem};\n')
    return lib, [*paths, *packet_paths, *sources.values(), causal_check, packet_stage,
                 SENSITIVE / "sensitive.rs", PACKET / "packet_rate.rs"]


def check(work, exports=None, focus=False, threads=1):
    rank_path = PROOF / "padded-rank-joint-law" / "check.py"
    rank = runpy.run_path(str(rank_path))
    verifier = rank["load"]("causal_branch_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("causal_branch_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    counts = {}
    export_hashes = {}

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest or sha(ROOT / name) != digest:
            raise ValueError(f"proof dependency changed: {name}")

    def receipt(path):
        pin(str(path.relative_to(ROOT)), sha(path))
        data = json.loads(path.read_bytes())
        for name, digest in data["inputs_sha256"].items():
            pin(name, digest)
        return data

    for parent in (CAUSAL, PACKET, BRANCH, COMPOSITION):
        receipt(parent / "evidence.json")

    if exports:
        previous = receipt(REUSE)
        if previous["toolchain"] != identity:
            raise ValueError("reused exports were verified with a different toolchain")
        boundary, roster = (Path(x).resolve() for x in exports)
        export_hashes = previous["exports_sha256"]
        counts = {key: previous["verified"][key] for key in ("boundary", "primitive_base", "joined")}
    else:
        run_strict = verifier.strict

        def strict_boundary(args, path):
            limited = list(args)
            limited[limited.index("--num-threads") + 1] = "2"
            return run_strict(limited, path)

        with patch.object(verifier, "strict", strict_boundary):
            boundary, count = verifier.boundary(work, verus)
        roster, closure = native.exports(work, boundary, verus)
        for name, digest in closure["inputs_sha256"].items():
            pin(name, digest)
        counts = {"boundary": count, **closure["verified"]}
        export_hashes = {**closure["exports_sha256"],
                         **{n: sha(boundary / n) for n in ("confined_boundary.vir", "libconfined_boundary.rlib")}}

    def validate_exports():
        for name, digest in export_hashes.items():
            location = boundary if "confined_boundary" in name else roster
            if sha(location / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    validate_exports()
    with native.checkout_reads() as reads:
        lib, paths = stage(work, native)
    reject_path = PROOF / "padded-prompt-acceptance" / "check.py"
    for path in {*paths, *reads, HERE / "check.py", rank_path, reject_path}:
        if path.is_file():
            pin(str(path.relative_to(ROOT)), sha(path))
    args = rank["flags"](verus, boundary, roster)
    args[args.index("--num-threads") + 1] = str(threads)
    if focus:
        code, log = verifier.run([*args, "--verify-only-module", "causal_join", lib], work)
        if code:
            raise ValueError(log[-18000:])
        return log.strip()
    source = lib.with_name("join.rs")
    original = source.read_text()
    for label, _, old, _ in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
    mode = ["--no-cheating", "--compile"]
    counts["causal_branch_application"] = verifier.strict([*args, *mode, lib], work)
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    rejected = [
        reject(verifier, [*args, "--verify-only-module", "causal_join", "--verify-function", target, lib],
               work, source, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    for name, digest in pins.items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"dependency changed during replay: {name}")
    validate_exports()
    return {"verified": counts, "rejected": rejected, "strict_flags": mode, "toolchain": identity,
            "article_threads": threads, "exports_sha256": export_hashes, "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--exports", nargs=2, metavar=("BOUNDARY", "ROSTER"))
    parser.add_argument("--focus", action="store_true")
    parser.add_argument("--threads", type=int, choices=(1, 2, 3), default=1)
    args = parser.parse_args()
    if args.focus and not args.exports:
        parser.error("--focus requires the verified --exports")
    with tempfile.TemporaryDirectory(prefix="padded-causal-branch-application-") as temporary:
        print(json.dumps(check(Path(temporary), args.exports, args.focus, args.threads),
                         indent=2, sort_keys=True))
