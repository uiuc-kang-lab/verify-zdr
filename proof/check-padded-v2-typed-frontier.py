"""Replay the typed V2 application checks in one authenticated Verus graph."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

PROOF = Path(__file__).resolve().parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
STAGE = PROOF / "padded-causal-branch-application/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
ARTICLES = (
    ("padded-session-typed-application", "session_application"),
    ("padded-explicit-pending-session", "pending_cut"),
    ("padded-pending-typed-application", "pending_application"),
)
NATIVE_ARTICLES = (
    ("padded-session-typed-application", "session_application"),
    ("padded-native-pending-invocation", "invocation"),
    ("padded-native-pending-scored", "native_scored"),
    ("padded-native-pending-application", "native_application"),
    ("padded-native-scored-timed-return", "timed_return"),
    ("padded-native-pending-repoll", "repoll"),
    ("padded-native-timing-aware-session", "timing_session"),
)
COMMON_MODULES = (
    "padded-auxiliary-packet-cuts/auxiliary.rs",
    "padded-auxiliary-scored-driver/scored.rs",
    "padded-typed-raw-choice/feed.rs",
    "padded-held-scored-observations/held.rs",
    "padded-session-typed-driver/session.rs",
    "padded-generic-scored-application/typed_application.rs",
)
NATIVE_MODULES = (
    "padded-native-typed-stop-rows/rows.rs",
    "padded-native-stop-successor/successor.rs",
)
STRICT = ("--no-cheating", "--compile")


def replay(work, boundary, roster, threads, suite="typed"):
    articles = ARTICLES if suite == "typed" else NATIVE_ARTICLES
    modules = (
        *COMMON_MODULES,
        *(NATIVE_MODULES if suite == "native" else ()),
        *(f"{article}/{module}.rs" for article, module in articles),
    )
    rank = runpy.run_path(str(RANK))
    sha = rank["sha"]
    verifier = rank["load"]("typed_frontier_verifier", rank["BOUNDARY_CHECK"])
    native = rank["load"]("typed_frontier_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    pins = {}
    exports = None
    for article, _ in articles:
        receipt = PROOF / article / "evidence.json"
        source = json.loads(receipt.read_bytes())
        if source["toolchain"] != toolchain:
            raise ValueError(f"wrong qualified toolchain for {article}")
        if exports is not None and exports != source["exports_sha256"]:
            raise ValueError(f"qualified imports differ for {article}")
        exports = source["exports_sha256"]
        for name, digest in source["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting proof input {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    pins[str(Path(__file__).resolve().relative_to(ROOT))] = sha(Path(__file__))

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input {name}")
        for name, digest in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed qualified import {name}")

    authenticate()
    stage = runpy.run_path(str(STAGE))["stage"]
    with native.checkout_reads() as reads:
        lib, staged = stage(work, native)
    sources = [PROOF / module for module in modules]
    checkers = [PROOF / article / "check.py" for article, _ in articles]
    for path in {*staged, *reads, *sources, *checkers, STAGE, RANK, REJECT}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified proof input {path}")
    with lib.open("a") as out:
        for source in sources:
            dest = lib.with_name(source.name)
            if dest.exists():
                raise ValueError(f"duplicate proof module {source.name}")
            shutil.copyfile(source, dest)
            out.write(f"pub mod {source.stem};\n")

    args = rank["flags"](verus, boundary, roster)
    args[args.index("--num-threads") + 1] = str(threads)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = {}
    for (article, module), checker in zip(articles, checkers, strict=True):
        controls[article] = [
            reject(verifier, [*args, "--verify-only-module", module,
                              "--verify-function", target, lib], work,
                   lib.with_name(f"{module}.rs"), label, target, old, new)
            for label, target, old, new in runpy.run_path(str(checker))["CONTROLS"]
        ]
    count = verifier.strict([*args, *STRICT, lib], work)
    authenticate()
    return {"verified_shared_graph": count, "rejected": controls,
            "strict_flags": STRICT, "toolchain": toolchain,
            "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--suite", choices=("typed", "native"), default="typed")
    parser.add_argument("--threads", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-typed-frontier-") as directory:
        print(json.dumps(replay(Path(directory), args.boundary.resolve(), args.roster.resolve(),
                                args.threads, args.suite), indent=2, sort_keys=True))
