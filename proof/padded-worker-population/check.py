"""Replay roster composition, byte routing, and normalization from the single-start bound."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-two-starts"
ROOT = HERE.parents[1]


def stage(exports, work):
    spec = importlib.util.spec_from_file_location("two_starts", PARENT / "check.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    verify, deps, base, inputs, digest = parent.stage(exports, work)
    receipt = PARENT / "evidence.json"
    for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    src = work / "src"
    modules = ["workers", "routing", "support", "mixture", "driver"]
    additions = [HERE / (name + ".rs") for name in [*modules, "integrals"]]
    with (src / "lib.rs").open("a") as lib:
        for name in modules:
            lib.write(f"pub mod {name};\n")
    for path in additions:
        shutil.copyfile(path, src / path.name)
    return verify, deps, base, [*inputs, receipt, *additions, HERE / "check.py"], digest


def check(exports, work):
    verify, deps, base, inputs, digest = stage(exports, work)
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    joined = verify([*deps, "--compile", "src/lib.rs"])
    controls = [
        ("drop_last_worker_charge", "workers", "comparison",
         "integrate(p,|u:Rows|price::<P>(w,views::<P>(p,u,true),finish(test,views::<P>(p,u,true))))", "0nat"),
        ("rewind_resumed_phase", "routing", "resumed", "offset:c[i].offset+bytes.len()", "offset:bytes.len()"),
        ("expose_unread_suffix", "routing", "same_prefix", "remain.take(q.budget as int)", "remain"),
        ("bias_smaller_rosters", "mixture", "compare", "{x.weight*(common/mass(x))}", "{x.weight}"),
        ("reset_executable_offset", "driver", "Driver::read", "offset:end", "offset:size"),
        ("add_spurious_mass", "support", "normalization", "==mass(s),", "==mass(s)+1,"),
    ]
    flags = [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "30", "--triggers-mode", "silent", *deps]
    for label, module, function, old, new in controls:
        target = work / "src" / (module + ".rs")
        original = target.read_text()
        if original.count(old) != 1:
            raise ValueError(label)
        target.write_text(original.replace(old, new))
        failure = subprocess.run([*flags, "--verify-only-module", module, "--verify-function", function, "src/lib.rs"],
                                 cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        target.write_text(original)
        if failure.returncode != 1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)", failure.stdout, re.M):
            raise ValueError(label + "\n" + failure.stdout[-3500:])
    if any(digest(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("input changed")
    return {"verified": {"primitive_base": base, "joined": joined}, "rejected_changes": [row[0] for row in controls],
            "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(scratch)), indent=2, sort_keys=True))
