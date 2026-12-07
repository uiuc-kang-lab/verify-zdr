#!/usr/bin/env python3
"""Check the joined verifier, one-session traffic contract and genuine early-stop probes."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGER = runpy.run_path(str(HERE / "stage.py"))
BIND = runpy.run_path(str(HERE / "binding.py"))
PARENTS = STAGER["PARENTS"]
sha = STAGER["sha"]
RUNNER = runpy.run_path(str(ROOT / "proof/offer-qualification/check.py"))
CONTROLS = [
    ("omit the reached verifier calls", "effects", "connect_monitored",
     "&mut first,log,time,port)", "&mut first,&mut Ghost(Seq::empty()),time,port)"),
    ("approve a different challenge", "effects", "connect_monitored",
     "primitives,expected,nonce,&offer_buffer", "primitives,expected,&[0u8;32],&offer_buffer"),
    ("stamp a different clock second", "nitro_client", "verify_claims_at_monitored",
     "verification_second:Ghost(now)", "verification_second:Ghost(0u64)"),
    ("send a different request ID", "monitored_client_session", "authorize",
     "io,session,&ID,body", "io,session,&[1u8;8],body"),
    ("release the status byte as output", "monitored_client_session", "authorize",
     "slice_subrange(plain,10,n)", "slice_subrange(plain,9,n)"),
    ("treat a failed receipt flush as success", "effects", "request",
     "if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }\n    Report {result:Ok((code,n-16))",
     "if let Err(_)=emitted.result {}\n    Report {result:Ok((code,n-16))"),
]


def stage(work):
    lib = STAGER["stage"](work)
    BIND["check"](lib)
    return lib


def controls(args, lib, work):
    results = {}
    for label, module, function, old, new in CONTROLS:
        path = lib.with_name(module + ".rs")
        source = path.read_text()
        body = BIND["body"](source,function)
        changed = STAGER["once"](body, old, new)
        try:
            path.write_text(STAGER["once"](source, body, changed))
            code, log = RUNNER["capture"](
                [*args, "--verify-only-module",module,"--verify-function","*"+function,lib],
                work, ok=False,
            )
        finally:
            path.write_text(source)
        failures = sorted(set(re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",log,re.M)))
        if (not code or not failures or not re.search(re.escape(path.name) + r":\d+:\d+",log)
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
                or re.search(r"timeout|timed out|rlimit|resource limit|error\[E",log,re.I)):
            raise ValueError("different semantic control " + label + "\n" + log)
        results[label] = {"function": module+"::"+function, "diagnostics":failures}
    return results


def parents(verus):
    for path, expected in PARENTS.items():
        f = ROOT/path
        if sha(f) != expected:
            raise ValueError("different parent " + path)
        parent = json.loads(f.read_bytes())
        for file, digest in (parent["inputs_sha256"] | parent.get("parents_sha256",{})).items():
            if sha(ROOT/file) != digest:
                raise ValueError("different parent input " + file)
        for name, digest in parent["tools_sha256"].items():
            if sha(verus.parent/name) != digest:
                raise ValueError("different verifier " + name)
    original = runpy.run_path(str(STAGER["SESSION"] / "check.py"))
    original["sources"]()
    monitor = runpy.run_path(str(STAGER["MONITOR"] / "check.py"))
    return monitor["provenance"](verus)


def run(verus, work):
    binding = parents(verus)
    lib = stage(work)
    args = [verus,"--crate-type","lib","--num-threads","1","--rlimit","60","--triggers-mode","silent"]
    strict = RUNNER["strict"]([*args,"--no-cheating",lib],work)
    rejected = controls(args, lib, work)
    runtime = runpy.run_path(str(HERE/"runtime.py"))["run"](work,lib)
    files = [p for p in HERE.iterdir() if p.suffix in {".py",".rs",".md"}]
    archive = ROOT / "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"
    monitor = json.loads((STAGER["MONITOR"]/"evidence.json").read_bytes())
    return {
        "schema":1, "parents_sha256":PARENTS,
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in [*files,archive]},
        "staged_modules_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in sorted(lib.parent.rglob("*.rs"))},
        "source_binding_sha256":BIND["check"](lib), "strict_verus_obligations":strict, "verus_threads":1,
        "semantic_controls":rejected, "runtime":runtime, "tools_sha256":monitor["tools_sha256"],
        "erased_tools_sha256":binding["erased_tool_sha256"],
        "selected_parent_client_sha256":binding["selected_parent_client_sha256"],
        "entry":"monitored_client_session::authorize", "source_approval":"client::approve_monitored",
        "success":["attested_client_session::delivered", "monitored_client_session::session_approval",
                   "exact four successful local frame flushes","monitored_signing_callback::Port::joined"],
        "returning_failure":"monitored_client_session::returning_writes",
        "host_probe_successful_service_approvals":0,
        "selected_native_monitor_installed":False, "production_issuer_law_proved":False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--check",action="store_true")
    options = parser.parse_args()
    if not options.verus:
        parser.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="monitored-client-session-") as directory:
        result = run(options.verus.resolve(),Path(directory))
    report = json.dumps(result,indent=2,sort_keys=True)+"\n"
    if options.check:
        if report != (HERE/"evidence.json").read_text():
            raise ValueError("different monitored client session evidence")
        print("matched monitored client session evidence")
    else:
        print(report,end="")


if __name__ == "__main__":
    main()
