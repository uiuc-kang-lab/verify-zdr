"""Replay the two independent launch populations with a suspended first response."""
import importlib.util
import json
import os
import re
import subprocess
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = HERE.parent / "padded-two-starts"


def check(exports, work):
    spec = importlib.util.spec_from_file_location("two_starts", PARENT / "check.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    verify, deps, base, inputs, digest = parent.stage(exports, work)
    receipt = PARENT / "evidence.json"
    for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    module = HERE / "interleave.rs"
    article = work / "src" / module.name
    shutil.copyfile(module, article)
    with (work / "src/lib.rs").open("a") as lib:
        lib.write("\npub mod interleave;\n")
    pins = {str(p.relative_to(ROOT)): digest(p) for p in [*inputs, receipt, module, HERE / "check.py"]}
    count = verify([*deps, "--compile", "src/lib.rs"])
    controls = [
        ("resume_despite_denial", "prefix_and_response", "if !(z.respond)(prefix,b) {None}", "if false {None}"),
        ("resume_with_first_direction_key", "prefix_and_response", "ctx.1,keys.1)", "ctx.1,keys.0)"),
        ("expose_response_as_request", "prefix_and_response", "Some((req,_))=>Some(req)", "Some((_,resp))=>Some(resp)"),
        ("drop_second_launch_charge", "comparison", "<=left+right", "<=left"),
    ]
    source = article.read_text()
    flags = [os.environ["ZDR_VERUS"],"--crate-type","lib","--num-threads","1",
             "--rlimit","40","--triggers-mode","silent",*deps,"--verify-only-module","interleave"]
    for name, method, before, after in controls:
        if source.count(before) != 1:
            raise ValueError(name)
        article.write_text(source.replace(before, after))
        failed = subprocess.run([*flags,"--verify-function",method,"src/lib.rs"], cwd=work,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        if failed.returncode!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied)", failed.stdout, re.M):
            raise ValueError(name + "\n" + failed.stdout[-4000:])
    if any(digest(ROOT / name) != pin for name, pin in pins.items()):
        raise ValueError("changed input")
    return {"verified":{"primitive_base":base, "joined":count},
            "rejected_changes":[row[0] for row in controls], "inputs_sha256":pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(directory)), sort_keys=True, indent=2))
