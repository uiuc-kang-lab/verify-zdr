"""Check exact-fill confirmation on the native source, both worlds and the retry bound."""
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
VM2 = PROOF / "padded-vm2-interruption-proof"

CONTROLS = [
    ("wait_for_eof_after_writer", "confirmation", "transition",
     "if available(m,a)=>", "if false=>"),
    ("keep_consumed_service_receipt", "confirmation", "transition",
     "next:i::Memory{cursors:m.cursors,..p.next}", "next:i::Memory{pending:m.pending,cursors:m.cursors,..p.next}"),
    ("accept_any_returned_service_receipt", "native_confirm", "before_eof",
     "    result\n}", "    (true,result.1)\n}"),
]


def check(work):
    sys.path.insert(0, str(CUTOFF))
    try:
        prior = runpy.run_path(str(CUTOFF / "check.py"))
    finally:
        sys.path.pop(0)
    native, sha = prior["native"], prior["sha"]
    vm2 = native.load("vm2_confirmation_source", VM2 / "check.py")
    pins = {}
    parent = prior["receipt_inputs"](pins, VM2 / "evidence.json")
    for directory in ("padded-retry-application", "padded-eager-delivery"):
        prior["receipt_inputs"](pins, PROOF / directory / "evidence.json")
    prior["add_inputs"](pins, [HERE / "check.py", CUTOFF / "check.py"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    tool_dir = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    tools = {name: sha(tool_dir/name) for name in parent["tools_sha256"]}
    boundary, n_boundary = vm2.boundary(work, verus)
    roster, dependencies = native.exports(work, boundary, verus)
    for key, expected in dependencies["inputs_sha256"].items():
        if sha(ROOT/key) != expected:
            raise ValueError(f"changed roster input {key}")
        prior["add_inputs"](pins, [ROOT/key])

    source = work / "source"
    source.mkdir()
    lib, files = vm2.stage(source, boundary)
    files.extend(runpy.run_path(str(HERE / "stage.py"))["source_observation"](lib))
    prior["add_inputs"](pins, files)
    n_source = vm2.strict([*prior["params"](verus,boundary,"vm2_source"),"--no-cheating","--compile",
                           "--export","source.vir",lib],source)
    if n_source != parent["strict_socket_and_queue_verified"] + 1:
        raise ValueError("VM2 verification count differs")

    joined = work / "joined"
    joined.mkdir()
    with native.checkout_reads() as reads:
        lib, paths = runpy.run_path(str(HERE / "stage.py"))["stage"](joined,native)
    prior["add_inputs"](pins, [*paths, *(p for p in reads if p.is_file())])
    flags = [verus,"--crate-type","lib","--num-threads","4","--rlimit","50","--triggers-mode","silent",
             *native.import_flags(roster,boundary), "-L",f"dependency={source}",
             "--extern",f"vm2_source={source}/libvm2_source.rlib","--import",f"vm2_source={source}/source.vir"]
    n_joined = vm2.strict([*flags,"--no-cheating","--compile",lib],joined)
    rejected = []
    for label, module, fn, old, new in CONTROLS:
        path = lib.with_name(module+".rs")
        original = path.read_text()
        if original.count(old) != 1:
            raise ValueError(f"changed control {label}")
        path.write_text(original.replace(old,new))
        full = "source_delivery::native_confirm" if module=="native_confirm" else module
        try:
            code, output = vm2.run([*flags,"--verify-only-module",full,"--verify-function",fn,lib],joined)
        finally:
            path.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",output,re.M)
        if code != 1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",output,re.M|re.I):
            raise ValueError(f"{label}: {output[-5000:]}")
        rejected.append({"mutation":label,"target":f"{full}::{fn}","error":error[1]})
    changed = [name for name,h in pins.items() if sha(ROOT/name)!=h]
    if changed:
        raise ValueError(f"inputs changed during verification: {changed}")
    return {"verified":{"boundary":n_boundary,**dependencies["verified"],"vm2_source":n_source,
                        "native_confirmation_histories_and_retry_bound":n_joined},
            "strict_flags":["--no-cheating","--compile"],"rejected_changes":rejected,"inputs_sha256":pins,
            "tools_sha256":tools,"exports_sha256":{**dependencies["exports_sha256"],**{f.name:sha(f) for f in
                [source/"source.vir",source/"libvm2_source.rlib",boundary/"confined_boundary.vir",boundary/"libconfined_boundary.rlib"]}}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="early-confirmation-") as tmp:
        print(json.dumps(check(Path(tmp)),sort_keys=True,indent=2))
