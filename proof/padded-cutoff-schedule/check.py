"""Rebuild the source and schedule on one native boundary and verify their connection."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import native

HERE = native.HERE
PROOF = native.PROOF
ROOT = native.ROOT
VM2 = PROOF / "padded-vm2-interruption-proof"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def add_inputs(pins, paths):
    for path in paths:
        key = str(path.relative_to(ROOT))
        h = sha(path)
        if key in pins and pins[key] != h:
            raise ValueError(f"changed proof input {key}")
        pins[key] = h


def receipt_inputs(pins, receipt):
    add_inputs(pins, [receipt])
    recorded = json.loads(receipt.read_bytes())
    for name, h in recorded["inputs_sha256"].items():
        if sha(ROOT / name) != h:
            raise ValueError(f"changed parent input {name}")
        pins[name] = h
    return recorded


def params(verus, boundary, name):
    return [verus, "--crate-type", "lib", "--crate-name", name, "--num-threads", "4",
            "--rlimit", "50", "--triggers-mode", "silent",
            "--extern", f"confined_boundary={boundary}/libconfined_boundary.rlib",
            "--import", f"confined_boundary={boundary}/confined_boundary.vir"]


def verify(work):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    vm2 = native.load("vm2_completion_proof", VM2 / "check.py")
    pins = {}
    parent = receipt_inputs(pins, VM2 / "evidence.json")
    receipt_inputs(pins, PROOF / "padded-exact-fill-order/evidence.json")
    add_inputs(pins, [HERE / name for name in ("check.py", "native.py", "cutoff.rs")])
    tool_dir = Path(os.environ.get("ZDR_VERUS_TOOLS", verus.parent))
    tools = {name:sha(tool_dir / name) for name in parent["tools_sha256"]}
    version = subprocess.check_output([verus, "--version"], text=True)
    if "Version: 0.2026.11.22.1ce6a59" not in version:
        raise ValueError("different Verus release")
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())

    boundary, boundary_count = vm2.boundary(work, verus)
    roster, roster_receipt = native.exports(work, boundary, verus)
    for key, h in roster_receipt["inputs_sha256"].items():
        add_inputs(pins, [ROOT / key])
        if pins[key] != h:
            raise ValueError(key)
    source_dir = work / "socket"
    source_dir.mkdir()
    source, paths = vm2.stage(source_dir, boundary)
    add_inputs(pins, paths)
    flags = params(verus, boundary, "vm2_source")
    source_count = vm2.strict([*flags, "--no-cheating", "--compile", "--export", "source.vir", source], source_dir)
    if source_count != parent["strict_socket_and_queue_verified"]:
        raise ValueError("different VM2 source proof")
    article = work / "schedule"
    article.mkdir()
    lib, paths = native.schedule_stage(article)
    add_inputs(pins, paths)
    target = lib.with_name("cutoff.rs")
    original = (HERE / "cutoff.rs").read_text()
    target.write_text(original)
    with lib.open("a") as file:
        file.write("pub mod cutoff;\n")
    flags = [verus, "--crate-type", "lib", "--num-threads", "4", "--rlimit", "50",
             "--triggers-mode", "silent", *native.import_flags(roster, boundary),
             "-L", f"dependency={source_dir}", "--extern", f"vm2_source={source_dir}/libvm2_source.rlib",
             "--import", f"vm2_source={source_dir}/source.vir"]
    joined = vm2.strict([*flags, "--no-cheating", "--compile", lib], article)
    controls = [
        ("read_while_pending", "prefix", "Observation::Pending=>st,",
         "Observation::Pending=>s::advance::<D>(v,idx,st,b,s::Action::Read(order::probe(t.worker.socket as nat))),"),
        ("consume_one_extra_byte", "prefix", "budget:(bytes.len()-t.offset) as nat}))",
         "budget:(bytes.len()-t.offset+1) as nat}))"),
        ("finish_response_before_client_activation", "phase_four_refusal",
         "s::advance::<D>(v,idx,st,b,s::Action::Receive(t.worker,p,input))",
         "s::advance::<D>(v,idx,order::finish_cursor(st,t.worker.socket as nat),b,s::Action::Receive(t.worker,p,input))"),
    ]
    rejected = []
    for name, fn, before, after in controls:
        if original.count(before) != 1:
            raise ValueError(f"changed mutation anchor {name}")
        target.write_text(original.replace(before, after))
        try:
            code, output = vm2.run([*flags, "--verify-only-module", "cutoff", "--verify-function", fn, lib], article)
        finally:
            target.write_text(original)
        error = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)", output, re.M)
        if code != 1 or not error or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M):
            raise ValueError(f"{name}: {output[-4000:]}")
        rejected.append({"name":name, "function":fn, "error":error[1]})
    if any(sha(ROOT/p) != h for p,h in pins.items()):
        raise ValueError("source changed during verification")
    return {"verified":{"boundary":boundary_count, **roster_receipt["verified"],
                        "vm2_source":source_count, "cutoff_schedule":joined},
            "strict_flags":["--no-cheating","--compile"], "rejected_changes":rejected,
            "tools_sha256":tools, "rustc_sha256":sha(rustc), "inputs_sha256":pins,
            "staged_roster_rust_sha256":roster_receipt["staged_rust_sha256"],
            "exports_sha256":{**roster_receipt["exports_sha256"], **{
                p.name:sha(p) for p in [boundary/"confined_boundary.vir",boundary/"libconfined_boundary.rlib",
                                        source_dir/"source.vir",source_dir/"libvm2_source.rlib"]}}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="cutoff-schedule-") as tmp:
        print(json.dumps(verify(Path(tmp)), indent=2, sort_keys=True))
