#!/usr/bin/env python3
"""Compile the bounded v1 consumer and transfer the exact stopped schedule-loss counts."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from fixture import words
from ring_stage import HERE, PARENT, BOUNDED, sha, check, stage

TCP = "proof/committed-tcp-reader/evidence.json"
PINS = {PARENT: "f8e9bb1754dc91a146d15842991f6d2c0aedcffd8458f9ba6cb8e6c6cdabc725",
        BOUNDED: "a8c26ed8e6cdcc8769ef76a8c97595438834ed84fccce11a2471a32c3249f4c0"}
LOCAL = ("README.md", "drive.rs", "transfer.rs", "capacity.rs", "check.py", "runner.rs", "fixture.py", "ring_stage.py")
CONTROLS = (
    ("consume_foreign_lane", "drive", "ring_driver", "advance", "t.id==owner.id && t.to_service==owner.to_service",
     "t.id==owner.id"),
    ("suppress_eof", "drive", "ring_driver", "advance", "if eof {let empty", "if false {let empty"),
    ("read_scratch_tail", "drive", "ring_driver", "advance", "g.publish(&scratch[..n])", "g.publish(&scratch[n..])"),
    ("dispatch_after_stop", "drive", "ring_driver", "run", "while i<input.len() && !halt", "while i<input.len()"),
    ("charge_only_reads", "drive", "ring_driver", "run", "copies+=steps as u128", "copies+=if matches!(&input[i],Input::Read(_,_)){steps as u128}else{0}"),
    ("forget_retained_prior", "transfer", "ring_transfer", "ticket", "t.view.seen.skip(prior.seen.len() as int)", "t.view.seen"),
    ("truncate_before_true_stop", "transfer", "ring_transfer", "stopped", "pref(a,b),a==b || ob::literal((),r,prior,a).done()",
     "pref(a,b)"),
    ("full_means_short_output", "capacity", "ring_capacity", "try_one", "Attempt::Resource(Space::Full)}", "Attempt::Resource(Space::ShortOutput)}"),
)

def read(root):
    rec = {}
    for name, h in PINS.items():
        check(sha(root/name)==h, "changed direct parent "+name)
        rec[name] = json.loads((root/name).read_bytes())
        for field in ("inputs_sha256", "parents_sha256"):
            for rel, v in rec[name][field].items():
                check(sha(root/rel)==v, "changed prerequisite "+rel)
    a, b = rec[PARENT], rec[BOUNDED]
    check(a["images"]==b["images"] and a["game_sha256"]==b["packet_game_sha256"]
          and a["tools_sha256"]==b["tools_sha256"] and a["parents_sha256"][TCP]==b["parents_sha256"][TCP],
          "different native inputs, game, or verifier")
    return rec

def run(args,cwd,ok=True):
    p = subprocess.run(args,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=500)
    if ok:
        check(p.returncode==0,p.stdout)
    return p

def mutants(entry,flags):
    results = {}
    for name,src,mod,method,old,new in CONTROLS:
        f=entry.with_name("current_"+src+".rs")
        before=f.read_text()
        check(before.count(old)==1,"ambiguous mutation "+name)
        f.write_text(before.replace(old,new))
        try:
            p=run([*flags,"--verify-only-module",mod,"--verify-function","*"+method,entry],entry.parent,False)
        finally:
            f.write_text(before)
        diag=re.search(r'^error: (assertion failed|(?:precondition|postcondition) not satisfied|invariant not satisfied[^\n]*)',p.stdout,re.M)
        check(p.returncode and diag and f.name+":" in p.stdout
              and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",p.stdout)
              and not re.search(r"error\[E|timed out|resource limit|internal error|no function",p.stdout,re.I),name+"\n"+p.stdout)
        results[name] = dict(function=mod+"::"+method,diagnostic=diag[1])
        print("rejected "+name,file=sys.stderr,flush=True)
    return results

def compile_samples(root,work,verus,rec):
    flags=["rustc","--edition=2021","--extern",f"full_socket={work}/libfull_socket.rlib","--extern",
           "vstd="+str(verus.parent/"libvstd.rlib"),"-L",f"dependency={verus.parent}"]
    new=work/"ring_cuts"
    old=work/"schedule_votes"
    run([*flags,"-o",new,HERE/"runner.rs"],work)
    run([*flags,"-o",old,(root/PARENT).with_name("runner.rs")],work)
    return words(new,old,rec[PARENT],json.loads((root/TCP).read_bytes()))

def finish(root,entry,rec,count,vectors,rejections):
    a=rec[PARENT];b=rec[BOUNDED]
    return dict(schema="stopped-ring-schedule-v1",source_revision="39139f4d64aaa9a56bf40c488fd6318307f09821",
                parents_sha256=PINS,inputs_sha256={"proof/stopped-ring-schedule/"+n:sha(HERE/n) for n in LOCAL},
                images=a["images"],game_sha256=a["game_sha256"],tools_sha256=a["tools_sha256"],rustc=a["rustc"],
                inherited_application=a["strict_application"],strict_join=count,staged_entry_sha256=sha(entry),
                staged_sha256={n:sha(entry.with_name(n)) for n in ("cursor.rs","bounded.rs","ring.rs","observer.rs",
                    "reader_compare.rs","reader_physical.rs","current_drive.rs","current_transfer.rs","current_capacity.rs")},
                semantic_controls=rejections,runtime=vectors,
                scope=dict(consumer="ring_driver::run",actual_dispatch="bounded::dispatch",
                    gate="ring_driver::Retained",population="ring_transfer::population",on_resource_failure="ring_capacity::fallback",
                    byte_work="2*consumed+unread",workspace_limit="2*b+K",weighted_limit="A*(2*b+K)",
                    disposition="same passive reached physical prefix, both discrepancy counts unchanged",
                    qualified_addressed_rows_required=True,stopped_tail_capacity_required=False,
                    pending_is_eof=False,includes_observer_history_cost=False,includes_write_generation=False,
                    unqualified_failure_mass_requires_bound=True,whole_simulator_time=None,deployment_probability=None))

def build(root,work,v):
    rec=read(root)
    check(subprocess.check_output(["rustc","-V"],text=True).strip()==rec[PARENT]["rustc"],"different Rust")
    _,entry,flags=stage(root,work,v)
    good=run([*flags,"--no-cheating","--compile",entry],work)
    count=re.search(r"^verification results:: (\d+) verified, 0 errors$",good.stdout,re.M)
    check(count and "partial verification" not in good.stdout,good.stdout)
    return finish(root,entry,rec,int(count[1]),compile_samples(root,work,v,rec),mutants(entry,flags))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources",type=Path,default=HERE.parents[1])
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.verus is None:
        p.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="stopped-ring-") as tmp:
        evidence=build(a.sources.resolve(),Path(tmp),a.verus.resolve())
    data=(json.dumps(evidence,sort_keys=True,indent=2)+"\n").encode()
    if a.check:
        check(data==(HERE/"evidence.json").read_bytes(),"receipt differs")
        print("Verified",sha(HERE/"evidence.json"))
    else:
        sys.stdout.buffer.write(data)

if __name__=="__main__":
    main()
