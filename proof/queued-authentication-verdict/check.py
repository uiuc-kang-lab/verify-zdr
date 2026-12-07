#!/usr/bin/env python3
"""Strictly check the retained authentication result and the three measured continuations."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
from stage_verdict import HERE, MATH, NATIVE, PINS, QUEUE, ROOT, SNOW, checked, digest, must, stage
from live import binary, run_live

def verify(flags,entry,work):
    p=subprocess.run([*flags,entry],cwd=work,text=True,capture_output=True,timeout=350)
    return p.returncode,p.stdout+p.stderr

def controls(entry,flags,work):
    cases={
        "classify_a_different_tag_as_equal":("queued::verdict","compare","verdict.rs",
            "if reference[i]!=incoming[i] {return Some(false);}","if reference[i]!=incoming[i] {return Some(true);}"),
        "grant_authentication_to_the_unequal_tag":("queued::verdict","same_body","verdict.rs",
            "if reference==incoming {Some(plain)} else {None}","Some(plain)"),
        "expose_a_buffered_result_as_a_return":("queued::verdict","phase","verdict.rs",
            "if k.public_return {2} else {1}","if k.matching {2} else {1}"),
        "consume_the_opposite_later_verdict":("queued::verdict","event","verdict.rs",
            "if !k.public_return || (mark==11)!=k.matching","if !k.public_return || (mark==11)==k.matching"),
        "return_a_different_owners_handle":("queued::verdict","advance","verdict.rs",
            "Seen::DecryptReturn=>Advance::DecryptReturn(s)","Seen::DecryptReturn=>Advance::DecryptReturn(1-s)"),
        "lose_the_last_retained_operand_byte":("application_frame","body_when_ready","application_frame.rs",
            "        Some(body)\n    }\n}\n}\n","        body.pop();\n        Some(body)\n    }\n}\n}\n"),
    }
    results={}
    for label,(module,method,filename,old,new) in cases.items():
        p=entry.with_name(filename)
        source=p.read_text()
        must(source.count(old)==1,"changed source role "+label)
        p.write_text(source.replace(old,new))
        try:
            code,log=verify([*flags,"--verify-only-module",module,"--verify-function","*"+method],entry,work)
        finally:
            p.write_text(source)
        diagnostics=re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)\n\s*--> [^\n]*"
                                +re.escape(filename)+r":\d+:\d+",log,re.M)
        must(code and diagnostics and re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)
             and not re.search(r"timed out|resource limit|timeout|internal error|error\[E",log,re.I),label+"\n"+log)
        results[label]={"method":module+"::"+method,"diagnostics":sorted(set(diagnostics))}
    return results

def check(root,work,verus):
    docs=checked(root)
    tools=docs[QUEUE]["tools_sha256"]
    for name,pin in tools.items(): must(digest(verus.parent/name)==pin,"different verifier "+name)
    entry=stage(root,work/"proof-stage")
    flags=[verus,"--crate-type","lib","--crate-name","application_scheduler","--edition","2021",
           "--num-threads","1","--triggers-mode","silent","--out-dir",work]
    code,log=verify([*flags,"--no-cheating"],entry,work)
    must(not code and re.search(r"^verification results:: 384 verified, 0 errors$",log,re.M) and
         "partial verification" not in log,log)
    semantic=controls(entry,flags,work)
    exe=binary(root,docs,work,entry,verus)
    experiment=run_live(exe,docs)
    files=[p for p in HERE.iterdir() if p.suffix in (".py",".rs",".md")]
    return {"schema":"queued-authentication-verdict-v1","source_revision":"ccdbd94327ce39f9c545d352848cb6a0b6986acf",
            "parents_sha256":PINS,"inputs_sha256":{"proof/queued-authentication-verdict/"+p.name:digest(p) for p in files},
            "staged_sha256":{p.name:digest(p) for p in entry.parent.glob("*.rs")},
            "tools_sha256":tools,"source_game_sha256":docs[QUEUE]["game_sha256"],"charged_ports":docs[QUEUE]["charged_ports"],
            "native_client_sha256":docs[NATIVE]["client_sha256"],"native_runner_sha256":docs[NATIVE]["runner_sha256"],
            "snow_game_sha256":docs[SNOW]["build"]["snow_game_sha256"],"native_certificate_sha256":docs[NATIVE]["certificate_sha256"],
            "strict_including_dependencies":384,"semantic_controls":semantic,"live":experiment,
            "theorems":["classified_open","same_body","Proof::numerical","Slot::service","Slot::event","advance","preserve"],
            "scope":{"retained_operand":"client Reading(Response), Ready, original frame prefix excluding exactly its 4-byte header",
                     "numerical_domain":"same encrypted body and length as an earlier authentic reference; same response key, first nonce zero and empty AD",
                     "actual_return":"charged InitiatorReceive on the addressed slot, original application row and Receipt or Silent",
                     "branch_markers":[11,12],"decrypt_return_marker":8,"pre_open_eof_consumes_result":False,
                     "three_workers_committed_before_input":True,"future_native_verdict_supplied_to_service":False,
                     "arbitrary_silent_implies_authentication_failure":False,"native_internal_schedule_law":None,
                     "production_probability":None}}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-root",type=Path,default=ROOT)
    p.add_argument("--work",type=Path)
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if not a.verus: p.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="queued-verdict-") as temp:
        work=(a.work or Path(temp)).resolve()
        work.mkdir(parents=True,exist_ok=True)
        r=check(a.source_root.resolve(),work,a.verus.resolve())
    encoded=json.dumps(r,sort_keys=True,indent=2)+"\n"
    if a.check:
        must(encoded==(HERE/"evidence.json").read_text(),"frozen result differs")
        print("Matched queued authentication verdict evidence")
    else: print(encoded,end="")
