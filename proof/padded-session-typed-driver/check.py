"""Verify session-wide typed choices over the authenticated raw and held driver graph."""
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
SCORED = PROOF / "padded-auxiliary-scored-driver"
AUX = PROOF / "padded-auxiliary-packet-cuts"
FEED = PROOF / "padded-typed-raw-choice"
HELD = PROOF / "padded-held-scored-observations"
STAGE = PROOF / "padded-causal-branch-application/check.py"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("reuse_ordinary_choice_at_a_fresh_cut", "fresh_packet",
     "Some(action) if feed::eligible(p.raw, s.raw, action) => Some(feed::for_scored(\n"
     "                p, s.raw.history, action, work(p.tape, host::host_view(s.history), action),\n"
     "            )),",
     "Some(action) if feed::eligible(p.raw, s.raw, action) => Some(p),"),
    ("ignore_optional_held_pacing", "base_step",
     "Some(pacing) => held::decision(pacing, tape, s),",
     "Some(_) => held::Decision::Resume,"),
    ("use_ordinary_fallback_on_an_unavailable_packet_cut", "unavailable_packet_stops",
     "Some(_) => None,\n            None => Some(p),",
     "Some(_) => Some(p),\n            None => Some(p),"),
)


def check(work, boundary, roster, focus=False):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("session_typed_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("session_typed_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    exports = None
    for predecessor in (FEED, HELD):
        receipt = predecessor / "evidence.json"
        previous = json.loads(receipt.read_bytes())
        if previous["toolchain"] != identity:
            raise ValueError(f"wrong qualified toolchain for {predecessor.name}")
        if exports is not None and exports != previous["exports_sha256"]:
            raise ValueError("predecessor receipts disagree on their warm exports")
        exports = previous["exports_sha256"]
        for name, digest in previous["inputs_sha256"].items():
            if pins.get(name, digest) != digest:
                raise ValueError(f"conflicting predecessor input: {name}")
            pins[name] = digest
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    for path in (HERE / "check.py", HERE / "session.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in exports.items():
            location = boundary if "confined_boundary" in name else roster
            if sha(location / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    authenticate()
    stage = runpy.run_path(str(STAGE))["stage"]
    with native.checkout_reads() as reads:
        lib, parents = stage(work, native)
    for path in {*parents, *reads, STAGE, RANK, REJECT}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")

    modules = (AUX / "auxiliary.rs", SCORED / "scored.rs", FEED / "feed.rs", HELD / "held.rs", HERE / "session.rs")
    for source in modules:
        shutil.copyfile(source, lib.with_name(source.name))
    with lib.open("a") as out:
        out.writelines(f"pub mod {source.stem};\n" for source in modules)

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "2"
    partial = [*flags, "--verify-only-module", "session"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        authenticate()
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, lib.with_name("session.rs"), label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 2,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins,
            "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-session-typed-driver-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
