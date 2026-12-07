#!/usr/bin/env python3
"""Replay the numerical first-record accounting and the capped integrity experiment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
STAGER=runpy.run_path(str(HERE/"stage.py"))
PARENT=ROOT/"proof/duplex-traffic-keys/evidence.json"
FROZEN="d51019c5cf156b84c844d59d55c8c53cb8c7ee8b6971962bdd1a30a35c09c068"
MAIN="causal_record_authentication"
SOURCE="causal_record_source"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    return STAGER["stage"](work)


def validate(verus):
    if sha(PARENT)!=FROZEN:
        raise ValueError("changed numerical first-record receipt")
    rec=json.loads(PARENT.read_bytes())
    for path,h in (rec["inputs_sha256"]|rec["parents_sha256"]).items():
        if sha(ROOT/path)!=h:
            raise ValueError("different first-record parent input "+path)
    for name in ["verus","rust_verify","z3","vstd.vir"]:
        if sha(verus.parent/name)!=rec["tools_sha256"][name]:
            raise ValueError("different tool "+name)
    return rec


CONTROLS=[
    (MAIN,"output_match","ignore a prior return from another endpoint",
     "r.nonce==q.nonce && r.ad==q.ad && r.cipher==cipher","r.label==q.label && r.nonce==q.nonce && r.ad==q.ad && r.cipher==cipher"),
    (MAIN,"output_match","count another nonce as a returned ciphertext",
     "r.nonce==q.nonce && r.ad==q.ad && r.cipher==cipher","r.ad==q.ad && r.cipher==cipher"),
    (MAIN,"output_match","count another associated-data string as a return",
     "r.nonce==q.nonce && r.ad==q.ad && r.cipher==cipher","r.nonce==q.nonce && r.cipher==cipher"),
    (MAIN,"query_at","omit rejected opening attempts from the projection",
     "if e.ctx.key==key {old.push(ask(h.len()-1,e))}","if e.ctx.key==key && !(e.action is Open && e.action->Open_answer is None) {old.push(ask(h.len()-1,e))}"),
    (MAIN,"reduce_fresh","credit a disclosed-key acceptance as a clean win",
     "answer is Some && !s.exposed && !seen(s.table,q,c)","answer is Some && !seen(s.table,q,c)"),
    (MAIN,"budget","accept an over-budget request",
     "Some(s)=>if within(cost(qs),cap)","Some(s)=>if true"),
    (MAIN,"nonce_accounting","clear a repeated nonce on the same key",
     "repeated_nonce:s.repeated_nonce || used_nonce(s.table,q.nonce)","repeated_nonce:s.repeated_nonce"),
    (SOURCE,"emitted","assign a source encryption to the receiving key",
     "ctx:auth::first(sender.send_key())","ctx:auth::first(sender.receive_key())"),
]


def command(args,work):
    p=subprocess.run(args,cwd=work,capture_output=True,text=True,timeout=1200)
    return p.returncode,p.stdout+p.stderr


def positive(args,lib,work):
    code,log=command([*args,"--rlimit","60","--no-cheating",lib],work)
    m=re.search(r"^verification results:: (\d+) verified, 0 errors$",log,re.M)
    if code or not m or "partial verification" in log:
        raise ValueError(log)
    return int(m[1])


def controls(args,lib,work):
    results={}
    for module,function,label,old,new in CONTROLS:
        path=lib.with_name(module+".rs")
        original=path.read_text()
        if original.count(old)!=1:
            raise ValueError("changed mutation site "+label)
        try:
            path.write_text(original.replace(old,new))
            code,log=command([*args,"--verify-only-module",module,"--verify-function","*"+function,lib],work)
        finally:
            path.write_text(original)
        diagnostics=sorted(set(re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",log,re.M)))
        if (not code or not diagnostics or path.name+":" not in log
                or re.search(r"rlimit|resource limit|timed? ?out|timeout|error\[E",log,re.I)
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)):
            raise ValueError(label+"\n"+log)
        results[label]={"function":module+"::"+function,"diagnostics":diagnostics}
    return results


def receipt(lib,verus,count,failed):
    parent=validate(verus)
    staged={p.name:sha(p) for p in lib.parent.glob("*.rs")}
    files=[p for p in HERE.iterdir() if p.suffix in {".py",".rs",".md"}]+[PARENT.with_name("stage.py")]
    return {
        "schema":1,"parents_sha256":{str(PARENT.relative_to(ROOT)):FROZEN},
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in files},
        "staged_modules_sha256":staged,"tools_sha256":{name:parent["tools_sha256"][name] for name in ["verus","rust_verify","z3","vstd.vir"]},"strict_verus_obligations":count,
        "semantic_controls":failed,"public_recording":runpy.run_path(str(HERE/"recording.py"))["check"](),
        "verus_threads":1,"numerical_nonce":0,"numerical_ad_bytes":0,"traffic_key_bytes":32,
        "theorems":["source_or_fresh","reduce_fresh","query_at","query_origin","query_prefix","return_at","return_origin","nonce_accounting"],
        "source_bindings":["causal_record_source::emitted","causal_record_source::opened"],
        "per_key_caps":["encryption calls","opening calls including rejection","exposure calls"],
        "projected_requests_include_recorded_replies":False,"physical_history_completeness_proved":False,
        "nonce_respecting_source_required_for_standard_bound":True,"computational_integrity_bound_proved":False,
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check",action="store_true")
    a=parser.parse_args()
    if not a.verus:parser.error("source scripts/env.sh or pass --verus")
    verus=a.verus.resolve()
    with tempfile.TemporaryDirectory(prefix="record-integrity-") as d:
        work=Path(d);lib=stage(work)
        args=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent"]
        count=positive(args,lib,work)
        failed=controls(args,lib,work)
        data=json.dumps(receipt(lib,verus,count,failed),sort_keys=True,indent=2)+"\n"
    if a.check:
        if data!=(HERE/"evidence.json").read_text():raise ValueError("different record authentication evidence")
        print("matched causal record authentication evidence")
    else:
        print(data,end="")
