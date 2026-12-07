"""Strict replay of the weighted auxiliary-scored application theorem."""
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
SCORED = PROOF / "padded-auxiliary-scored-driver"
STAGE = PROOF / "padded-causal-branch-application/check.py"
CONTROLS = (
    ("replace_exact_stop_with_arbitrary_outer_depth", "exact_cuts",
     "at.remaining == 0 || (driver.choose)(at.state.local).is_none()", "true"),
    ("score_ideal_arm_with_real_packet_orientation", "application",
     "roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, false, ideal_arm);",
     "roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, true, ideal_arm);"),
)


def check(work, boundary, roster, focus=False):
    rank_path = PROOF / "padded-rank-joint-law/check.py"
    rank = runpy.run_path(str(rank_path))
    verifier = rank["load"]("auxiliary_scored_application", rank["BOUNDARY_CHECK"])
    native = rank["load"]("auxiliary_scored_application_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = SCORED / "evidence.json"
    previous = json.loads(receipt.read_bytes())
    if previous["toolchain"] != identity:
        raise ValueError("the auxiliary proof requires its qualified toolchain")
    pins = dict(previous["inputs_sha256"])
    reject_path = PROOF / "padded-prompt-acceptance/check.py"
    for path in (HERE / "check.py", HERE / "scored_application.rs", rank_path, receipt, reject_path):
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
    predecessors = (AUX / "auxiliary.rs", SCORED / "scored.rs")
    for path in {*parents, *reads, *predecessors}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")
    article = lib.with_name("scored_application.rs")
    shutil.copyfile(HERE / article.name, article)
    shutil.copyfile(AUX / "auxiliary.rs", lib.with_name("auxiliary.rs"))
    shutil.copyfile(SCORED / "scored.rs", lib.with_name("scored.rs"))
    with lib.open("a") as out:
        out.write("pub mod auxiliary;\npub mod scored;\npub mod scored_application;\n")

    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = "2"
    partial = [*flags, "--verify-only-module", "scored_application"]
    if focus:
        code, output = verifier.run([*partial, lib], work)
        if code:
            raise ValueError(output[-16000:])
        return output.strip()
    strict = ["--no-cheating", "--compile"]
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    rejected = [
        reject(verifier, [*partial, "--verify-function", target, lib],
               work, article, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    count = verifier.strict([*flags, *strict, lib], work)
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
    with tempfile.TemporaryDirectory(prefix="padded-auxiliary-scored-application-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
