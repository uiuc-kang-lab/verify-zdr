"""Recompile the native raw-lane successor and its public header qualification on x86."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-native-stop-successor/evidence.json"
NATIVE = PROOF / "padded-v2-enrolled-controller/x86/evidence.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(work, boundary, roster):
    if sha(PARENT) != "6a21e967fc0c9f687026c961361dcf72308b5a0f4cad9d12eefee444e5dd3788" or (
            sha(NATIVE) != "0b742774f1d1355e55f271d749f46e8c946056d16cb0bfa5ae2d21ce0d086a79"):
        raise ValueError("changed native successor or x86 toolchain receipt")
    parent = json.loads(PARENT.read_bytes())
    native = json.loads(NATIVE.read_bytes())
    pins = parent["inputs_sha256"].copy()
    for file in (PARENT, NATIVE, HERE / "check.py", HERE / "header.rs"):
        pins[str(file.relative_to(ROOT))] = sha(file)
    for name, pin in pins.items():
        if sha(ROOT / name) != pin:
            raise ValueError(f"changed native successor input: {name}")
    for name, pin in native["exports_sha256"].items():
        path = (boundary if "confined_boundary" in name else roster) / name
        if sha(path) != pin:
            raise ValueError(f"changed x86 export: {name}")
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("header_driver", rank["BOUNDARY_CHECK"])
    builder = rank["load"]("header_builder", rank["ROSTER_BUILD"])
    tool = Path(os.environ["ZDR_VERUS"]).resolve()
    if rank["tools_identity"](tool) != native["toolchain"]:
        raise ValueError("different native x86 toolchain")
    stage = runpy.run_path(str(PROOF / "padded-causal-packet-guide/check.py"))["stage"]
    with builder.checkout_reads() as reads:
        lib, parents = stage(work, builder)
    modules = [PROOF / "padded-supported-reply-envelope/supported.rs",
               PROOF / "padded-native-typed-stop-rows/rows.rs", PARENT.with_name("successor.rs"), HERE / "header.rs"]
    for path in {*parents, *reads, *modules}:
        if path.is_file() and pins.get(str(path.relative_to(ROOT))) != sha(path):
            raise ValueError(f"unqualified staging dependency: {path}")
    with lib.open("a") as crate:
        for source in modules:
            shutil.copyfile(source, lib.with_name(source.name))
            crate.write(f"pub mod {source.stem};\n")
    flags = rank["flags"](tool, boundary, roster)
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    control = reject(driver, [*flags, "--verify-only-module", "header", "--verify-function", "header_agreement", lib],
                     work, lib.with_name("header.rs"), "ignore_frame_header", "header_agreement",
                     "frame.take(4) == header(), at_header", "at_header")
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *strict, lib], work)
    if count != parent["verified"] + 2:
        raise ValueError(f"unexpected joined verification count: {count}")
    return {"verified": count, "strict_flags": strict, "rejected_control": control, "inputs_sha256": pins,
            "toolchain": native["toolchain"], "exports_sha256": native["exports_sha256"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        print(json.dumps(check(Path(folder), args.boundary.resolve(), args.roster.resolve()), sort_keys=True, indent=2))
