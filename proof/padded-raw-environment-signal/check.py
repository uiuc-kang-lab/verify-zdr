"""Replay the authorized environment signal against the original raw packet observer."""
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
JOIN = PROOF / "padded-causal-branch-application"
SIGNAL = PROOF / "padded-environment-signal-cut"
REUSE = PROOF / "padded-causal-prompt-request" / "evidence.json"
CONTROLS = (
    ("publish_a_new_signal_on_a_held_turn", "held_uses_original_choice",
     " || s.held.is_some() { None }", " { None }"),
    ("replace_the_environment_signal", "signal_before_original_choice",
     "Some(Prepared { input, signal })", "Some(Prepared { input, signal: seq![] })"),
)


def stage(work, native):
    parent = JOIN / "check.py"
    lib, paths = runpy.run_path(str(parent))["stage"](work, native)
    sources = (SIGNAL / "signal.rs", HERE / "raw_signal.rs")
    with lib.open("a") as out:
        for path in sources:
            shutil.copyfile(path, lib.with_name(path.name))
            out.write(f"pub mod {path.stem};\n")
    return lib, [*paths, *sources, parent]


def check(work, exports=None, focus=False, threads=1):
    rank_path = PROOF / "padded-rank-joint-law" / "check.py"
    rank = runpy.run_path(str(rank_path))
    verifier = rank["load"]("raw_signal_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("raw_signal_native", rank["ROSTER_BUILD"])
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

    for parent in (JOIN, SIGNAL):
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
        code, log = verifier.run([*args, "--verify-only-module", "raw_signal", lib], work)
        if code:
            raise ValueError(log[-18000:])
        return log.strip()
    source = lib.with_name("raw_signal.rs")
    original = source.read_text()
    for label, _, old, _ in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
    mode = ["--no-cheating", "--compile"]
    counts["raw_environment_signal"] = verifier.strict([*args, *mode, lib], work)
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    rejected = [
        reject(verifier, [*args, "--verify-only-module", "raw_signal", "--verify-function", target, lib],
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
    with tempfile.TemporaryDirectory(prefix="padded-raw-environment-signal-") as temporary:
        print(json.dumps(check(Path(temporary), args.exports, args.focus, args.threads),
                         indent=2, sort_keys=True))
