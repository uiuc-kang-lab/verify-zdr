"""Verify new auxiliary cuts against the authenticated causal packet proof graph."""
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
PREDECESSOR = PROOF / "padded-causal-branch-application"
CONTROLS = (
    ("drop_packet_fuel_on_an_auxiliary_cut", "auxiliary_cut",
     "State { auxiliary, ..s },",
     "State { auxiliary, packet: base::Model { cursor: chunks::Cursor { remaining: 0, ..s.packet.cursor }, ..s.packet } },"),
    ("fabricate_a_private_auxiliary_reply", "auxiliary_cut",
     "host: Public::Auxiliary(notice), environment: Seq::empty()",
     "host: Public::Auxiliary(notice), environment: seq![arbitrary::<joint::PrivateReply>()]"),
)


def check(work, exports, focus=False, threads=1):
    rank_path = PROOF / "padded-rank-joint-law" / "check.py"
    rank = runpy.run_path(str(rank_path))
    verifier = rank["load"]("auxiliary_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("auxiliary_native", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PREDECESSOR / "evidence.json"
    before = json.loads(receipt.read_bytes())
    pins = dict(before["inputs_sha256"])
    if before["toolchain"] != identity:
        raise ValueError("the packet proof requires its qualified toolchain")
    boundary, roster = (Path(x).resolve() for x in exports)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in before["exports_sha256"].items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != digest:
                raise ValueError(f"changed qualified export: {name}")

    for path in (receipt, HERE / "check.py", HERE / "auxiliary.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)
    authenticate()
    stage = runpy.run_path(str(PREDECESSOR / "check.py"))["stage"]
    with native.checkout_reads() as reads:
        lib, paths = stage(work, native)
    for path in {*paths, *reads}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unverified staged predecessor input: {path}")
    article = lib.with_name("auxiliary.rs")
    shutil.copyfile(HERE / article.name, article)
    with lib.open("a") as out:
        out.write("pub mod auxiliary;\n")
    reject_path = PROOF / "padded-prompt-acceptance" / "check.py"
    reject = runpy.run_path(str(reject_path))["require_rejection"]
    original = article.read_text()
    for label, _, old, _ in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
    flags = rank["flags"](verus, boundary, roster)
    flags[flags.index("--num-threads") + 1] = str(threads)
    focused = [*flags, "--verify-only-module", "auxiliary"]
    if focus:
        code, log = verifier.run([*focused, lib], work)
        if code:
            raise ValueError(log[-18000:])
        return log.strip()
    strict_flags = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict_flags, lib], work)
    rejected = [
        reject(verifier, [*focused, "--verify-function", target, lib], work, article, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    authenticate()
    return {"verified_joined_graph": count, "rejected": rejected, "article_threads": threads,
            "strict_flags": strict_flags, "reused_imports": before["verified"],
            "toolchain": identity, "inputs_sha256": pins, "exports_sha256": before["exports_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary")
    parser.add_argument("roster")
    parser.add_argument("--focus", action="store_true")
    parser.add_argument("--threads", type=int, choices=(1, 2, 3), default=1)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-auxiliary-packet-cuts-") as directory:
        print(json.dumps(check(Path(directory), (args.boundary, args.roster), args.focus, args.threads),
                         indent=2, sort_keys=True))
