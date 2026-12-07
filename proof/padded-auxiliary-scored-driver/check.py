"""Strict replay of the typed auxiliary driver over the original packet graph."""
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
AUX = PROOF / "padded-auxiliary-packet-cuts"
STAGE = PROOF / "padded-causal-branch-application/check.py"
CONTROLS = (
    ("charge_auxiliary_observation_as_a_packet_step", "auxiliary_step",
     "auxiliary: state, history: s.history.push(auxiliary_row(request, value)), ..s",
     "auxiliary: state, history: s.history.push(auxiliary_row(request, value)), packet_steps: s.packet_steps + 1, ..s"),
    ("substitute_raw_test_for_typed_vote", "scored_auxiliary_stop",
     "(p.test)(p.tape, s.history),", "ordinary::vote(p.raw, s.raw),"),
    ("discard_original_packet_transition", "packet_step",
     "record_packet(s, a, ordinary::take::<D, _, _, _, _>(p.raw, s.raw, event))",
     "record_packet(s, a, s.raw)"),
)


def check(work, boundary, roster, focus=False):
    rank_path = PROOF / "padded-rank-joint-law/check.py"
    rank = runpy.run_path(str(rank_path))
    verifier = rank["load"]("auxiliary_scored_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("auxiliary_scored_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = AUX / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("the auxiliary proof requires its qualified toolchain")
    pins = dict(previous["inputs_sha256"])
    reject_path = PROOF / "padded-prompt-acceptance/check.py"
    for path in (HERE / "check.py", HERE / "scored.rs", rank_path, receipt, reject_path):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in previous["exports_sha256"].items():
            location = boundary if "confined_boundary" in name else roster
            if sha(location / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    authenticate()
    stage = runpy.run_path(str(STAGE))["stage"]
    with native.checkout_reads() as reads:
        lib, parents = stage(work, native)
    for path in {*parents, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")
    article = lib.with_name("scored.rs")
    shutil.copyfile(HERE / article.name, article)
    shutil.copyfile(AUX / "auxiliary.rs", lib.with_name("auxiliary.rs"))
    with lib.open("a") as out:
        out.write("pub mod auxiliary;\npub mod scored;\n")

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "2"
    partial = [*flags, "--verify-only-module", "scored"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, article, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": 2,
            "strict_flags": strict, "toolchain": identity, "inputs_sha256": pins,
            "exports_sha256": previous["exports_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-auxiliary-scored-driver-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
