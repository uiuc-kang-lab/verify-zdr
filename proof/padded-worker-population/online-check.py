"""Check on-demand launches against the pinned compiled worker roster."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(boundary, roster, work):
    receipt = HERE / "evidence.json"
    checkpoint = HERE.parent / "padded-roster-v2/roster-exports.json"
    expected = json.loads(checkpoint.read_bytes())
    previous = json.loads(receipt.read_bytes())
    if expected["parent"] != digest(receipt):
        raise ValueError("different parent roster receipt")
    for name, pin in previous["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    interfaces = [("confined_boundary", "confined_boundary", boundary),
                  ("privacy_base", "base", roster), ("roster", "roster", roster)]
    deps = ["-L", f"dependency={roster}", "-L", f"dependency={boundary}"]
    observed = {}
    for crate, spec, directory in interfaces:
        for flag, filename in (("--import", spec + ".vir"), ("--extern", "lib" + crate + ".rlib")):
            file = directory / filename
            observed[filename] = digest(file)
            deps.extend([flag, f"{crate}={file}"])
    if observed != expected["exports"]:
        raise ValueError("different compiled roster, primitive or boundary exports")

    tool = Path(os.environ["ZDR_VERUS"]).resolve()
    tool_record = HERE.parent / "padded-packet-submission/evidence.json"
    for filename, pin in json.loads(tool_record.read_bytes())["tools_sha256"].items():
        if digest(tool.parent / filename) != pin:
            raise ValueError(filename)
    entry = work / "lib.rs"
    entry.write_text("pub use roster::{noise,probability,routing,traffic,two,workers};\npub mod online;\n")
    target = work / "online.rs"
    module = HERE / target.name
    shutil.copyfile(module, target)
    flags = [tool, "--crate-type", "lib", "--num-threads", "1", "--rlimit", "30",
             "--triggers-mode", "silent", *deps]
    def run(options):
        return subprocess.run([*flags, *options, entry], cwd=work, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
    positive = run(["--no-cheating", "--compile"])
    count = re.search(r"^verification results:: (\d+) verified, 0 errors$", positive.stdout, re.M)
    if positive.returncode or not count:
        raise ValueError(positive.stdout[-4000:])
    controls = [
        ("read_future_worker", "read_step", "let seen=v.take(s.cursors.len() as int);", "let seen=v;"),
        ("lose_cursors_on_launch", "launch_step", "cursors:s.cursors.push(r::origin())", "cursors:r::initial(s.cursors.len()+1)"),
        ("forget_launch_history", "agrees", "(worker.choose)(prev.cut.state.log)", "(worker.choose)(seq![])"),
    ]
    original = module.read_text()
    rejection = {}
    for name, function, old, new in controls:
        if original.count(old) != 1:
            raise ValueError(name)
        target.write_text(original.replace(old, new))
        trial = run(["--verify-only-module", "online", "--verify-function", function])
        failed = re.search(r"^error: (assertion failed|postcondition not satisfied)$", trial.stdout, re.M)
        if (trial.returncode != 1 or not failed or not re.search(r"online\.rs:\d+:\d+", trial.stdout)
            or re.search(r"error\[E|resource limit|timed out|internal error", trial.stdout, re.I)):
            raise ValueError(name + "\n" + trial.stdout[-4000:])
        rejection[name] = failed[1]
    files = [receipt, checkpoint, tool_record, module, HERE / "online-check.py"]
    return {"verified":{"online":int(count[1]),"imported_roster":previous["verified"]["joined"]},
            "roster_exports_sha256":observed, "rejected_changes":rejection,
            "inputs_sha256":{str(path.relative_to(ROOT)):digest(path) for path in files}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary", type=Path, help="qualified confined-boundary exports")
    parser.add_argument("roster", type=Path, help="qualified roster and privacy-base exports")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(check(args.boundary.resolve(), args.roster.resolve(), Path(scratch)), indent=2, sort_keys=True))
