"""Join the native VM2 reader and address-bound confirmation to the eager ideal world."""
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
CUTOFF = PROOF / "padded-cutoff-schedule"
EAGER = PROOF / "padded-eager-simulator"
VM2 = PROOF / "padded-vm2-interruption-proof"


def check(work):
    sys.path.insert(0, str(CUTOFF))
    try:
        prior = runpy.run_path(str(CUTOFF / "check.py"))
        native = prior["native"]
    finally:
        sys.path.pop(0)
    vm2 = native.load("native_socket_checker", VM2 / "check.py")
    eager = native.load("exact_fill_checker", EAGER / "check.py")
    sha = prior["sha"]
    pins = {}
    parent = prior["receipt_inputs"](pins, VM2 / "evidence.json")
    prior["receipt_inputs"](pins, EAGER / "evidence.json")
    prior["add_inputs"](pins, [CUTOFF / "check.py", HERE / "check.py", HERE / "delivery.rs"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    tool_dir = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    tools = {name: sha(tool_dir/name) for name in parent["tools_sha256"]}

    boundary, boundary_count = vm2.boundary(work, verus)
    roster, exports = native.exports(work, boundary, verus)
    for key, expected in exports["inputs_sha256"].items():
        prior["add_inputs"](pins, [ROOT/key])
        if pins[key] != expected:
            raise ValueError(key)
    source = work / "socket"
    source.mkdir()
    source_lib, files = vm2.stage(source, boundary)
    prior["add_inputs"](pins, files)
    count = vm2.strict([*prior["params"](verus, boundary, "vm2_source"),
                        "--no-cheating", "--compile", "--export", "source.vir", source_lib], source)
    if count != parent["strict_socket_and_queue_verified"]:
        raise ValueError("changed VM2 article")

    joined = work / "delivery"
    joined.mkdir()
    lib, files = eager.stage(joined, vars(native))
    prior["add_inputs"](pins, files)
    target = lib.with_name("source_delivery.rs")
    original = (HERE / "delivery.rs").read_text()
    target.write_text(original)
    with lib.open("a") as file:
        file.write("pub mod source_delivery;\n")
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--rlimit", "50", "--triggers-mode", "silent",
             *native.import_flags(roster, boundary), "-L", f"dependency={source}",
             "--extern", f"vm2_source={source}/libvm2_source.rlib", "--import", f"vm2_source={source}/source.vir"]
    application = vm2.strict([*flags, "--no-cheating", "--compile", lib], joined)
    controls = [
        ("erase_authenticated_private_result", "release", "(stage,record,BoundConfirmation", "(stage,None,BoundConfirmation"),
        ("bind_confirmation_to_next_attempt", "release", "inner,owner:Ghost(a)",
         "inner,owner:Ghost(Address{attempt:if a.attempt==0 {1} else {0},..a})"),
        ("confirm_before_observing_eof", "confirm", "let ended=(st.0,(ideal::ingest(st.1.0,read),st.1.1));",
         "let ended=st;"),
    ]
    rejected = []
    for name, fn, old, new in controls:
        if original.count(old) != 1:
            raise ValueError(f"changed control {name}")
        target.write_text(original.replace(old, new))
        try:
            code, output = vm2.run([*flags, "--verify-only-module", "source_delivery", "--verify-function", fn, lib], joined)
        finally:
            target.write_text(original)
        error = re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)", output, re.M)
        if code != 1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error", output, re.M | re.I):
            raise ValueError(f"{name}: {output[-4000:]}")
        rejected.append({"name":name,"target":fn,"error":error[1]})
    if any(sha(ROOT/p) != h for p,h in pins.items()):
        raise ValueError("input changed during verification")
    return {"verified":{"boundary":boundary_count,**exports["verified"],"vm2_source":count,
                        "eager_source_delivery":application},
            "inputs_sha256":pins, "tools_sha256":tools, "strict_flags":["--no-cheating","--compile"],
            "rejected_changes":rejected, "exports_sha256":{**exports["exports_sha256"], **{
                f.name:sha(f) for f in (source/"source.vir",source/"libvm2_source.rlib",
                                       boundary/"confined_boundary.vir",boundary/"libconfined_boundary.rlib")}}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="eager-source-") as tmp:
        print(json.dumps(check(Path(tmp)),sort_keys=True,indent=2))
