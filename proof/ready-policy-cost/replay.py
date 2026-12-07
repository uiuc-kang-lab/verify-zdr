"""Verify the measured ready-policy costs, replay the source fixtures, and challenge each bound."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

from cost_stage import HERE,PARENT,PIN,digest,method,pinned,same_body,stage

MUTANTS={
    "omit_admission_probe":("fn cost_busy","*inspected+=1;","*inspected+=0;"),
    "miss_second_owner_probe":("fn cost_choose_public","*inspected+=1;\n                let second","*inspected+=0;\n                let second"),
    "bill_new_element_as_moved":("fn observed_push","log@.add(v@.len())","log@.add(v@.len()+1)"),
    "discard_partial_pair_credit":("pub proof fn last_pair_credit","ensures owner_reads<=delivered+(if owed {1nat} else {0nat}),","ensures owner_reads<=delivered,"),
    "ignore_refused_scan_mass":("pub proof fn full_admission_bound","<=r*(r-1)+2*failed*r,","<=r*(r-1),"),
}

def controls(work,entry,flags,capture):
    original=entry.read_text()
    offset=original.index("/// Sum of the old lengths")
    results={}
    for name,(fn,a,b) in MUTANTS.items():
        found=list(re.finditer(r"(?m)^( *)"+re.escape(fn)+r"(?=[(<])",original[offset:]))
        if len(found)!=1:raise ValueError("ambiguous method "+fn)
        m=found[0];start=offset+m.start()
        body=re.search(r"(?m)^"+m[1]+r"\{(?:\}|$)",original[start:])
        if not body:raise ValueError("missing body "+fn)
        if body[0].endswith("}"):
            end=start+body.end()
        else:
            end=original.index("\n"+m[1]+"}",start+body.end())+len(m[1])+2
        block=original[start:end]
        if block.count(a)!=1:raise ValueError("ambiguous control "+name)
        replaced=block.replace(a,b)
        entry.write_text(original[:start]+replaced+original[end:])
        try:status,log=capture([*flags,entry],work,ok=False)
        finally:entry.write_text(original)
        lo=original.count("\n",0,start)+1
        hi=lo+replaced.count("\n")
        errors=re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|"
                          r"invariant not satisfied at end of loop body)\n\s*--> [^\n]*"+re.escape(entry.name)+r":(\d+):\d+",log,re.M)
        local=sorted({msg for msg,n in errors if lo<=int(n)<=hi})
        if (not status or not local or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"error\[E|partial verification|timeout|timed out|resource limit",log,re.I)):
            raise ValueError(f"missing semantic rejection for {name}\n{log}")
        results[name]={"method":fn.split()[-1],"diagnostics":local}
        print("verified control",name,file=sys.stderr,flush=True)
    return results

def erasure_controls(entry):
    text=entry.read_text()
    base=method(text,"ReadyBoard","choose_public")
    measured=method(text,"ReadyBoard","cost_choose_public")
    same_body(base,measured)
    cases={
        "extra_unbilled_row_access":("let first=self.board.rows[a].owner;","let _extraneous=self.board.rows[a].owner; let first=self.board.rows[a].owner;"),
        "replace_second_public_owner":("let second=self.board.rows[b].owner;","let second=self.board.rows[a].owner;"),
    }
    for label,(a,b) in cases.items():
        if measured.count(a)!=1:raise ValueError(label)
        try:same_body(base,measured.replace(a,b))
        except ValueError:continue
        raise ValueError("accepted changed source body "+label)
    return sorted(cases)

def fixtures(work,root,entry,verus,rustc,capture):
    import archive
    span=archive.render(root,work/"archive_inputs.rs")
    shutil.copy(root/"proof/overlapping-packet-arbiter/vectors.rs",work/"parent_vectors.rs")
    shutil.copy(HERE/"vectors.rs",work/"cost_vectors.rs")
    harness=work/"harness.rs"
    harness.write_text('mod fixture {include!("parent_vectors.rs");include!("cost_vectors.rs");}\n'
                       'fn main(){fixture::cost_vectors();}\n')
    deps=["--edition=2021","-L",f"dependency={verus.parent}"]
    capture([rustc,*deps,"--crate-name","application_scheduler","--crate-type","rlib","--extern",
             f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry],work)
    capture([rustc,*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib","-o",work/"fixtures",harness],work)
    _,out=capture([work/"fixtures"],work)
    rows=[json.loads(row) for row in out.splitlines()]
    expected=[
        {"case":"archived_pair","scan_rows":[0,1,2,2],"choice_owner_reads":[0,0,2,0,0,0],"waits":14,
         "rows":3,"marks":12,"prior_slots":[3,66]},
        {"case":"blocked","inflight_at_cut":1,"waits_at_cut":37,"choice_owner_reads_at_cut":0,"retained_at_cut":[2,6],"latest_refused_scan":2},
        {"case":"unserved_backlog","accepted":32,"refused":17,"accepted_scans":496,"refused_scans":544,"rows":32,"marks":32},
    ]
    if rows!=expected:raise ValueError("unexpected measured source cost "+out)
    return {"archive_public_span":span,"runs":rows}

def check(work,root,verus,rustc):
    work.mkdir(parents=True,exist_ok=True)
    entry=stage(root,work)
    from check_executable_observer import capture,strict
    parent=json.loads((root/PARENT).read_bytes())
    for name,h in parent["tools_sha256"].items():pinned(verus.parent/name,h)
    _,version=capture([rustc,"-Vv"],work)
    if version.strip()!=parent["rustc"]:raise ValueError("Rust toolchain mismatch")
    flags=[verus,"--no-cheating","--crate-name","application_scheduler","--crate-type","lib","--num-threads","1",
           "--triggers-mode","silent","--out-dir",work]
    count=strict([*flags,entry],work)
    if count!=384:raise ValueError(f"expected 384 strict obligations, got {count}")
    inputs=["README.md","cost_stage.py","growth.rs","ledger.rs","vectors.rs","replay.py"]
    return {
        "source_revision":"4221dceeafae3c60721821e64b6deb885157fed4","parent_sha256":{PARENT:PIN},
        "inputs_sha256":{"proof/ready-policy-cost/"+n:digest(HERE/n) for n in inputs},
        "staged_entry_sha256":digest(entry),"strict_including_dependencies":count,"rustc":version.strip(),
        "tools_sha256":parent["tools_sha256"],"game_sha256":parent["game_sha256"],"charged_ports":parent["charged_ports"],
        "host_vectors":fixtures(work,root,entry,verus,rustc,capture),"erasure_controls":erasure_controls(entry),
        "semantic_controls":controls(work,entry,flags,capture),
        "bounds":{"admission_scans":"R*(R-1)/2 + refused_scans","refused_scans_upper":"F*R",
                  "decision_owner_reads_upper":"D + owed","polls":"I + D + W",
                  "row_appends":"R","mark_appends":"R + I + S + D","prior_slots_per_vector":"N*(N-1)/2"},
        "scope":{"allocator_copy_bytes":None,"worker_time":None,"production_probability":None,
                 "relocation_premise":"Each append relocates at most its vector's previous length of existing elements once."},
    }


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-root",type=Path,default=HERE.parents[1]);p.add_argument("--work",type=Path)
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"));p.add_argument("--rustc",default="rustc")
    args=p.parse_args()
    if not args.verus:p.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="ready-policy-cost-") as tmp:
        value=check((args.work or Path(tmp)).resolve(),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    print(json.dumps(value,sort_keys=True,indent=2))
