#!/usr/bin/env python3
"""Verify the original two Rust stages and run the real two-owner Snow fixture."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from runtime import run as ordinary
from stage import HERE, HEADER, PINS, RETURNED, STOPPED, boundary, load, participant, sha, table

BASE = "8d4b2210928da7f960002af56c94efa6af418fb6"
MUTATIONS = {
    "return_another_position":("boundary","header","part.push(self.wire[i]);","part.push(self.wire[(i+1)%4]);"),
    "shorten_the_actual_return":("participant","driver","self.lanes[at.0].committed_tail(n)","self.lanes[at.0].committed_tail(n-1)"),
    "credit_stale_incarnation":("participant","journal","if r.0==at{older+r.2}","if r.0.0==at.0{older+r.2}"),
    "fabricate_return_at_issue":("participant","sensor","Notice::Issue(id,d)=>TransferEvent::Issue(id,d)","Notice::Issue(id,d)=>TransferEvent::Return(id,Step::Progress(d))"),
    "keep_call_pending_after_return":("participant","sensor","Notice::Return(o,_) if r.0==at && o==id=>None","Notice::Return(o,_) if r.0==at && o==id=>Some(0usize)"),
    "ignore_private_delivery":("participant","events","Event::Settled(r)=>tape::row_hit(r,at,code)","Event::Settled(_)=>false"),
    "charge_failed_finish_as_false":("participant","capture","Some(Failure::Finish(_)) if !self.hit=>None,_=>Some(self.hit)","Some(Failure::Finish(_)) if !self.hit=>Some(false),_=>Some(self.hit)"),
    "accept_unreturned_kth_byte":("participant","observed","if got.len()<k{None}","if got.len()<k{Some(got)}"),
    "invent_unreached_empty_reading":("participant","observed","returned(rows,at) || crate::sensor::pending(p,at,id).is_some()","true"),
    "move_stopped_cut_into_future":("participant","observed","Some((pre.len()+returned.len()) as usize)","Some((pre.len()+returned.len()+later.len()) as usize)"),
}
EXTERNAL = [
    "proof/issued-header-transfer/stage.py","proof/issued-header-transfer/lockstep.rs",
    "proof/issued-execution-history/stage.py","proof/issued-execution-history/capture.rs","proof/issued-execution-history/driver.rs",
    "proof/issued-execution-history/runtime.py","proof/issued-execution-history/vectors.rs","proof/returned-header-bank/bank.rs",
    "proof/returned-header-bank/journal.rs","proof/stopped-private-receipt-header/observer.rs",
    "proof/stopped-private-receipt-header/tester.rs",
]


def invoke(command,entry):
    return subprocess.run([*command,entry],cwd=entry.parent,text=True,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800,
                          env=os.environ|{"RUST_MIN_STACK":"67108864"})


def strict(command,entry,extra=()):
    outcome=invoke([*command,"--no-cheating","--compile",*extra],entry)
    value=re.search(r"verification results:: (\d+) verified, 0 errors",outcome.stdout)
    if outcome.returncode or not value or "partial verification" in outcome.stdout:
        raise ValueError(outcome.stdout[-5000:])
    return int(value[1])


def negative(command,entry,module,before,after):
    file=entry.with_name(module+".rs")
    original=file.read_text()
    if original.count(before)!=1:
        raise ValueError("changed negative anchor "+before)
    try:
        file.write_text(original.replace(before,after))
        result=invoke([*command,"--verify-only-module",module],entry)
    finally:
        file.write_text(original)
    message=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed|invariant not satisfied at end of loop body)$",result.stdout,re.M)
    if (not result.returncode or not message or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",result.stdout)
            or re.search(r"timed? ?out|resource limit|error\[E|internal error",result.stdout,re.I)):
        raise ValueError("mutation failed to give a semantic rejection\n"+result.stdout[-5000:])
    return message[1]


def commands(verifier,deps):
    engine=[verifier,"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--out-dir",deps]
    header=[*engine,"--crate-name","confined_boundary","--rlimit","160"]
    test=[*engine,"--crate-name","interleaved","--rlimit","80","-L",f"dependency={deps}",
          "--import",f"confined_boundary={deps}/confined_boundary.vir","--extern",f"confined_boundary={deps}/libconfined_boundary.rlib"]
    return header,test


def check(root,work,verifier):
    for path,expected in PINS.items():
        if sha(root/path)!=expected:
            raise ValueError("unexpected parent "+path)
    original=json.loads((root/RETURNED).read_bytes())
    detector=json.loads((root/STOPPED).read_bytes())
    for name in ["observer.rs","tester.rs"]:
        key="proof/stopped-private-receipt-header/"+name
        if sha(root/key)!=detector["inputs_sha256"][key]:
            raise ValueError("different stopped detector "+name)
    load("original_cold_checker",root/"proof/interleaved-issued-application/check.py").verify_inputs(root,verifier)
    deps=work/"deps"
    deps.mkdir()
    old=boundary(root,work/"boundary",verifier)
    entry=participant(root,work/"bank",verifier)
    header,bank=commands(verifier,deps)
    a=strict(header,old,["--export",deps/"confined_boundary.vir"])
    print("cold boundary",a,flush=True)
    b=strict(bank,entry)
    print("cold participant",b,flush=True)
    return finish(root,work,verifier,original,old,entry,deps,header,bank,a,b)


def finish(root,work,verifier,original,old,entry,deps,header,bank,a,b):
    diagnostic={}
    for name,(which,module,prior,new) in MUTATIONS.items():
        cmd,file=(header,old) if which=="boundary" else (bank,entry)
        diagnostic[name]=negative(cmd,file,module,prior,new)
        print("rejected",name,flush=True)
    # The earlier fixture loads its own workload evaluator with this module name.
    previous=sys.modules.get("stage")
    sys.modules["stage"]=load("prior_workload_stage",root/"proof/joint-workload-refinement/stage.py")
    host=work/"snow"
    host.mkdir()
    try:
        sample=ordinary(root,HERE,host,verifier,deps,deps/"libinterleaved.rlib",load)
    finally:
        sys.modules["stage"]=previous
    print(sample["summary"],flush=True)
    local={"proof/returned-prefix-observer/"+p.name:sha(p) for p in HERE.iterdir() if p.is_file() and p.name!="evidence.json"}
    return {"schema":"returned-prefix-observer/v1","source_revision":BASE,"parents_sha256":PINS,
            "inputs_sha256":local|{p:sha(root/p) for p in list(PINS)+EXTERNAL},
            "staged_sha256":{"boundary":table(old.parent),"participant":table(entry.parent)},
            "images":original["images"],"tools_sha256":original["tools_sha256"],"rustc_sha256":original["rustc_sha256"],
            "strict_no_cheating":{"boundary":a,"participant":b},"semantic_controls":diagnostic,"ordinary":sample,
            "scope":{"known_public":"addressed header bytes on an actual returned raw write",
                     "issue":"existing Transfer callback with demand and owner; zero bytes inferred",
                     "wire_at_issue":"unchanged at the last observed return",
                     "known_private":"addressed status on all earlier cuts and any earlier match despite a failed finish",
                     "unknown_private":"incomplete resumed exchange without an earlier matching delivery",
                     "known_workload_test":"fixed private-status test and same coarse environment and host choices",
                     "width_zero_requires_reached_cut":True,"header_prelude_bytes":88,"elapsed_time":None,"production_population":None,
                     "source_registration":"same lane, incarnation and public monitor ownership required",
                     "deployment_probability":None}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,required=True)
    parser.add_argument("--work",type=Path)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work=args.work.resolve() if args.work else Path(tmp)
        work.mkdir(exist_ok=True)
        receipt=check(args.sources.resolve(),work,args.verus.resolve())
    contents=json.dumps(receipt,sort_keys=True,indent=2)+"\n"
    file=HERE/"evidence.json"
    if args.write:
        file.write_text(contents)
    elif file.read_text()!=contents:
        raise ValueError("different returned-prefix evidence")
    print(json.dumps(receipt["strict_no_cheating"],sort_keys=True))


if __name__=="__main__":
    main()
