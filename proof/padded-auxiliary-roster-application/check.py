"""Verify the augmented cut, original roster and branch composition together."""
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
CAUSAL = PROOF / "padded-causal-branch-application"
AUXILIARY = PROOF / "padded-auxiliary-packet-cuts"
CONTROLS = (
    ("treat_a_live_raw_cursor_as_the_scored_endpoint", "an_unexecuted_packet_step_can_change_the_vote",
     "cursor.remaining == 0 || (driver.choose)(cursor.state.local).is_none()", "true"),
    ("price_the_ideal_arm_with_the_real_packet_orientation", "application",
     "roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, false, ideal_arm, policy, test);",
     "roster_rate::<N, D, _, _, _, _, _, _, _, _, _, _>(game, right, true, ideal_arm, policy, test);"),
)


def stage(work, native):
    lib, paths = runpy.run_path(str(CAUSAL / "check.py"))["stage"](work, native)
    with lib.open("a") as out:
        for module, source in (("auxiliary", AUXILIARY / "auxiliary.rs"), ("aux_roster", HERE / "roster.rs")):
            shutil.copyfile(source, lib.with_name(source.name))
            out.write(f'#[path="{source.name}"] pub mod {module};\n')
    return lib, [*paths, CAUSAL / "check.py", AUXILIARY / "auxiliary.rs"]


def check(work, boundary, roster, focus=False, threads=1):
    rank_path = PROOF / "padded-rank-joint-law" / "check.py"
    rank = runpy.run_path(str(rank_path))
    verifier = rank["load"]("auxiliary_roster_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("auxiliary_roster_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = AUXILIARY / "evidence.json"
    prior = json.loads(receipt.read_bytes())
    pins = dict(prior["inputs_sha256"])
    if prior["toolchain"] != identity:
        raise ValueError("unqualified toolchain")

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in prior["exports_sha256"].items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    for path in (receipt, HERE / "check.py", HERE / "roster.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    authenticate()
    with native.checkout_reads() as reads:
        lib, paths = stage(work, native)
    for path in {*paths, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")
    article = lib.with_name("roster.rs")
    original = article.read_text()
    for label, _, old, _ in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = str(threads)
    only = [*flags, "--verify-only-module", "aux_roster"]
    if focus:
        code, log = verifier.run([*only, lib], work)
        if code:
            raise ValueError(log[-18000:])
        return log.strip()
    strict_flags = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict_flags, lib], work)
    reject_path = PROOF / "padded-prompt-acceptance" / "check.py"
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    rejected = [
        reject(verifier, [*only, "--verify-function", target, lib], work, article, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    authenticate()
    return {"verified_joined_graph": count, "article_threads": threads, "rejected": rejected,
            "strict_flags": strict_flags, "reused_imports": prior["reused_imports"],
            "inputs_sha256": pins, "exports_sha256": prior["exports_sha256"], "toolchain": identity}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary", type=lambda value: Path(value).resolve())
    parser.add_argument("roster", type=lambda value: Path(value).resolve())
    parser.add_argument("--focus", action="store_true")
    parser.add_argument("--threads", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-auxiliary-roster-application-") as path:
        print(json.dumps(check(Path(path), args.boundary, args.roster, args.focus, args.threads),
                         indent=2, sort_keys=True))
