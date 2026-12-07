"""Verify adaptive reads across retained sessions, including the endpoint implementations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = HERE.parent / "padded-session-port"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extend(path, marker, contract):
    body = path.read_text()
    if body.count(marker) != 1:
        raise ValueError(f"unexpected contract in {path}")
    path.write_text(body.replace(marker, marker + contract))


def check(boundary, roster, work, focus):
    parent = PARENT / "evidence.json"
    for name, pin in json.loads(parent.read_bytes())["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    deps, inputs, assets = runpy.run_path(str(PARENT / "check.py"))["stage"](boundary, roster, work)
    src = work / "src"
    extend(src / "port.rs", "&&& hit ==> result(k,Some(out))==Some(slice(old(b).wire(),k))",
           "\n        &&& out matches Reply::Fragment(key,_) && key==k\n        &&& !hit ==> out==Reply::Fragment(k,Part::Pending)")
    extend(src / "flights/session/lane.rs", "ensures final(self).valid(),final(self).owner()==old(self).owner(),",
           "\n            out matches Reply::Fragment(key,_) && key==k,\n            port::result(k,Some(out)).is_none() ==> out==Reply::Fragment(k,Part::Pending),")
    extend(src / "session_row.rs", "ensures final(lane).valid(),final(lane).owner()==old(lane).owner(),aligned(*final(lane),worker,h,j),\n",
           "\n        out matches Reply::Fragment(key,_) && key==k,\n        port::result(k,Some(out)).is_none() ==> out==Reply::Fragment(k,port::Part::Pending),\n        old(lane).current(k) ==> port::result(k,Some(out)).is_some(),")
    article = src / "session_routing.rs"
    shutil.copyfile(HERE / "routing.rs", article)
    shutil.copyfile(HERE / "comparison.rs", src / "read_comparison.rs")
    shutil.copyfile(HERE / "joint.rs", src / "joint_reads.rs")
    lib = src / "lib.rs"
    with lib.open("a") as out:
        out.write("pub mod session_routing; pub mod read_comparison; pub mod joint_reads;\n")
    inputs.extend([parent, HERE / "routing.rs", HERE / "comparison.rs", HERE / "joint.rs", Path(__file__).resolve()])
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    flags = [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--num-threads", "1",
             "--triggers-mode", "silent", "--rlimit", "40", *deps]

    def run(options):
        return subprocess.run([*flags, *options, lib], cwd=work, text=True, capture_output=True, timeout=650)

    options = ["--verify-only-module", "session_routing", "--verify-only-module", "read_comparison", "--verify-only-module", "joint_reads"] if focus else ["--no-cheating", "--compile"]
    good = run(options)
    messages = good.stdout + good.stderr
    count = re.search(r"^verification results:: (\d+) verified, 0 errors", messages, re.M)
    if good.returncode or not count:
        raise ValueError(messages[-8000:])
    if focus:
        return int(count[1])
    controls = [
        ("session_routing", "wrong_socket", "dispatch", "let i = cmd.socket;", "let i = 0usize;"),
        ("session_routing", "hide_prior_replies", "run", "reader.next(&log)", "reader.next(&[])"),
        ("read_comparison", "discard_readiness_loss", "acceptance", "let loss = b::passes(law,|p:Pair|mismatch(p.left,p.right));", "let loss = 0nat;"),
        ("joint_reads", "lose_private_delivery", "exact", "Some(Charge::Private) }", "None }"),
        ("joint_reads", "reverse_pending_socket", "pending", "Some(Charge::LeftPending)\n", "Some(Charge::RightPending)\n"),
    ]
    for module, name, function, before, after in controls:
        article = src / (module + ".rs")
        original = article.read_text()
        if original.count(before) != 1:
            raise ValueError(name)
        article.write_text(original.replace(before, after))
        bad = run(["--verify-only-module", module, "--verify-function", function])
        messages = bad.stdout + bad.stderr
        if (bad.returncode != 1 or not re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied)", messages, re.M)
                or re.search(r"resource limit|timed out|internal error|error\[E", messages, re.I)):
            raise ValueError(name + "\n" + messages[-4000:])
        article.write_text(original)
    if any(digest(ROOT / n) != h for n,h in pins.items()) or any(digest(p) != h for p,h in assets.items()):
        raise ValueError("qualification inputs changed during replay")
    return {"verified": int(count[1]), "rejected_changes": [c[1] for c in controls], "inputs_sha256": pins}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(args.boundary.resolve(), args.roster.resolve(), Path(tmp), args.focus), indent=2, sort_keys=True))
