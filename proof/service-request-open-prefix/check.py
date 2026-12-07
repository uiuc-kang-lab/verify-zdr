#!/usr/bin/env python3
"""Replay service request opening, dispatch, and behavior on early returns."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGE = runpy.run_path(str(HERE/"stage.py"))
PARENT = STAGE["PARENT"]
BASE = runpy.run_path(str(PARENT/"check.py"))
PARENT_SHA = "704166f98c8a4494888e52dcb6809134feeabe2b1e3056170d63bd56c43e1c8d"
RUN = BASE["RUN"]
MUTATIONS = (
    ("lose opens returning a short plaintext", "service_request_open_prefix", "sample", "service_request_open_prefix",
     "let opening=if before.received()!=after.received() {",
     "let opening=if before.received()!=after.received() && after.received().last().len()+16==cipher.len() {"),
    ("require a handler call for every successful open", "service_request_open_prefix", "serve", "composition",
     "&&& changed ==> (", "&&& changed ==> called\n    &&& changed ==> ("),
    ("forget the open on a later service channel failure", "service_request_open_prefix", "serve", "composition",
     "&&& !changed ==> !called && result is Err", "&&& called && result is Err ==> !changed\n    &&& !changed ==> !called && result is Err"),
    ("interpret the accepted request using the send key", "service_request_open_prefix","numerical","service_request_open_prefix",
     "traffic::open(o.transport.receive_key(),o.ciphertext)==Some(o.plaintext)",
     "traffic::open(o.transport.send_key(),o.ciphertext)==Some(o.plaintext)"),
    ("detach the sealed response from its service return", "service_request_open_prefix","same_response","service_request_open_prefix",
     "s.valid(), service::linked::<P,H>(a,s.data()),", "s.valid(), s.data().events.len()==3,"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(lib):
    return BASE["BASE"]["tree"](lib)


def parent():
    path = PARENT/"evidence.json"
    if sha(path)!=PARENT_SHA:
        raise ValueError("different active record source proof")
    data=json.loads(path.read_bytes())
    for name, expected in (data["inputs_sha256"] | data["parents_sha256"]).items():
        if sha(ROOT/name)!=expected:
            raise ValueError("different predecessor input "+name)
    return data


def stage(work):
    return STAGE["stage"](work)


def source(work):
    lib=BASE["stage"](work)
    original=tree(lib)
    if original!=parent()["staged_modules_sha256"]:
        raise ValueError("different complete endpoint stage")
    targets=("composition.rs","effects.rs","interrupted_service_response.rs")
    before={n:lib.with_name(n).read_text() for n in targets}
    STAGE["extend"](lib)
    after=tree(lib)
    if set(after)!=set(original)|{"service_request_open_prefix.rs"} or {
           n for n in original if after[n]!=original[n]}!=set(targets)|{"lib.rs"}:
        raise ValueError("different retention stage inventory")
    relation=runpy.run_path(str(HERE/"binding.py"))["check"](before,lib)
    return lib,after,relation


def controls(lib,work,flags):
    found={}
    for label,source_name,function,module,old,new in MUTATIONS:
        path=lib.with_name(source_name+".rs")
        original=path.read_text()
        path.write_text(RUN["once"](original,old,new))
        try:
            status,log=RUN["capture"]([*flags,"--verify-only-module",module,"--verify-function",function,lib],work,ok=False)
        finally:
            path.write_text(original)
        errors=sorted(set(re.findall(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$",log,re.M)))
        counted=re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
        incidental=re.search(r"rlimit|resource limit|timed out|timeout|error\[E",log,re.I)
        if not status or not errors or not counted or incidental or module+".rs:" not in log:
            raise ValueError("unexpected mutation outcome "+label+"\n"+log)
        found[label]={"function":module+"::"+function,"diagnostics":errors}
    return found


def receipt(n,hashes,binding,host,negative):
    prior=parent()
    files=list(p for p in HERE.iterdir() if p.suffix in {".py",".md",".rs"})
    files += [PARENT/"check.py",PARENT/"stage.py",ROOT/"tee/boundary/src/effects.rs",
              ROOT/"tee/boundary/src/composition.rs",ROOT/"tee/boundary/src/noise_nk.rs",
              HERE.parent/"interrupted-service-response/binding.py",HERE.parent/"offer-verifier-queries/erasure.py"]
    return {"schema":1,"parents_sha256":{str((PARENT/"evidence.json").relative_to(ROOT)):PARENT_SHA},
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in files},"tools_sha256":prior["tools_sha256"],
            "strict_verus_obligations":n,"verus_threads":1,"staged_modules_sha256":hashes,
            "service_erased_body_sha256":binding,"runtime":host,"semantic_controls":negative,
            "constructor":"service_request_open_prefix::serve","return_type":"service_request_open_prefix::Retained",
            "return_projection":"Retained::ordinary","opening_projection":"Retained::observation",
            "source_entry":"interrupted_service_response::serve_retaining",
            "unchanged_client_and_service_return":True,
            "source_transition":"service_request_open_prefix::transition",
            "return_relation":"service_request_open_prefix::captured",
            "channel_log_relation":"service_request_open_prefix::coherent",
            "numerical_open":"service_request_open_prefix::numerical",
            "paired_record":"service_request_open_prefix::paired_record",
            "same_response_witness":"service_request_open_prefix::same_response",
            "requires_response_emission":False,"requires_handler_call":False,
            "requires_well_formed_plaintext":False,"requires_peer_pair_or_relay":False}


def run(verus,work):
    lib,hashes,binding=source(work)
    flags=BASE["flags"](verus)
    # The full parent and the strong, single-threaded service body can exceed
    # the inherited 20-minute wall limit on a CPU-shared runner.
    run=subprocess.run([*flags,"--no-cheating",lib],cwd=work,capture_output=True,text=True,timeout=3600)
    log=run.stdout+run.stderr
    matched=re.search(r"^verification results:: (\d+) verified, 0 errors\s*$",log,re.M)
    if run.returncode or not matched or "partial verification" in log:
        raise ValueError("incomplete whole-crate verification\n"+log)
    count=int(matched[1])
    bad=controls(lib,work,flags)
    host=runpy.run_path(str(HERE/"runtime.py"))["run"](verus,work/"host",lib)
    if hashes!=tree(lib):
        raise ValueError("different staged sources after controls")
    return receipt(count,hashes,binding,host,bad)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    cli.add_argument("--check",action="store_true")
    args=cli.parse_args()
    if not args.verus:
        cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="service-request-open-") as t:
        out=run(args.verus.resolve(),Path(t))
    encoded=json.dumps(out,sort_keys=True,indent=2)+"\n"
    if args.check and encoded!=(HERE/"evidence.json").read_text():
        raise SystemExit("different service opening receipt")
    print(encoded,end="")
