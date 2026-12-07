"""Replay the source arbiter, the exact serial obstruction and archived blocked-worker vectors."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

import archive
from build import HERE, ROOT, PENDING, PIN, digest, pinned, stage


RUNTIME=("two archived public flights matched in both service orders; shared-bit tags 0 and 1; "
         "a queued release and buffered delivery occurred during a blocked backend call; quota stop delivered once")


def host(root,work,entry,verus,rustc):
    from check_executable_observer import capture
    observations=archive.render(root,work/"archive_inputs.rs")
    shutil.copyfile(HERE/"vectors.rs",work/"vectors.rs")
    deps=["--edition=2021","-L",f"dependency={verus.parent}"]
    capture([rustc,*deps,"--crate-name","application_scheduler","--crate-type","rlib",
             "--extern",f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry],work)
    capture([rustc,*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o",work/"vectors",work/"vectors.rs"],work)
    _,out=capture([work/"vectors"],work)
    if out.strip()!=RUNTIME:
        raise ValueError("unexpected host observations: "+out)
    return observations


# The diagnostic must point at this source theorem or method and be a semantic proof failure.
MUTANTS={
    "release_same_owner_before_delivery":("Board","release",
        "if self.busy(who) || self.rows.len()==usize::MAX", "if self.rows.len()==usize::MAX"),
    "issue_wrong_handle":("Board","choose",
        "Some(Job{id,op,prefix:Ghost(self.runs())})", "Some(Job{id:0,op,prefix:Ghost(self.runs())})"),
    "replace_the_actual_backend_return_with_an_issue":("pending","returned_segment",
        ".push(Event::Return(r))", ".push(Event::Issue(r.call))"),
    "forget_actual_worker_return":("Board","store",
        "self.rows[i].state=State::Available(r.answer);", "self.rows[i].state=State::Available(None);"),
    "fabricate_a_gate_stop_at_delivery":("Board","deliver",
        "Some(value)", "Some(None)"),
    "reverse_the_specified_public_delivery":("TwoHandles","select",
        "6=>Choice::Deliver(1)","6=>Choice::Deliver(0)"),
    "assert_independence_of_shared_state":("SharedBit","respond",
        "let tag=if self.seen", "let tag=if false"),
    "ignore_the_fixed_public_seed":("TwoHandles","select",
        "2=>Choice::Serve((seed%2) as usize)", "2=>Choice::Serve(0)"),
    "discard_intervening_return":("pending","intervening_return",
        "ensures i+1<j","ensures i+1==j"),
}


def method_bounds(source,owner,name):
    if owner=="pending":
        start=source.index("pub proof fn "+name+"(")
        return start,source.index("\n}",start)+2
    if owner=="root":
        start=source.index("pub fn "+name+"<")
        return start,source.index("\n}",start)+2
    blocks=list(re.finditer(r"^impl[^\n]*?(?:\s|>)"+owner+r"(?:<|\s*\{)",source,re.M))
    eligible=[]
    for b in blocks:
        end=source.index("\n}",b.end())
        m=re.search(r"^    (?:pub )?fn "+name+r"(?=[<(])",source[b.end():end],re.M)
        if m:
            start=b.end()+m.start()
            eligible.append((start,source.index("\n    }",start)+6))
    if len(eligible)!=1:
        raise ValueError(f"ambiguous {owner}::{name}")
    return eligible[0]


def reject(work,entry,flags):
    from check_executable_observer import capture
    result={}
    for label,(owner,name,old,new) in MUTANTS.items():
        path=entry.with_name("pending.rs") if owner=="pending" else entry
        source=path.read_text()
        lo,hi=method_bounds(source,owner,name)
        original=source[lo:hi]
        if label=="fabricate_a_gate_stop_at_delivery":
            old="        Some(value)\n"
            new="        Some(None)\n"
        if original.count(old)!=1:
            raise ValueError("missing unique control anchor for "+label)
        replaced=original.replace(old,new)
        path.write_text(source[:lo]+replaced+source[hi:])
        try:
            status,log=capture([*flags,entry],work,ok=False)
        finally:
            path.write_text(source)
        start=source.count("\n",0,lo)+1
        end=start+replaced.count("\n")
        matches=re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)\n"
                           r"\s*--> [^\n]*"+re.escape(path.name)+r":(\d+):\d+",log,re.M)
        diagnostic=sorted({typ for typ,line in matches if start<=int(line)<=end})
        # The contract of a trait implementation points first at the trait's ensures,
        # then at the offending match at the end of this particular implementation.
        if owner=="TwoHandles" and name=="select" and not diagnostic:
            trait_failure=re.search(r"^error: postcondition not satisfied\n"
                                    r"\s*--> [^\n]*"+re.escape(path.name)+r":\d+:\d+\n"
                                    r"(?P<snippet>(?:(?!^error:).)*?at the end of the function body)",
                                    log,re.M|re.S)
            if trait_failure:
                snippet=trait_failure.group("snippet")
                cited=[int(line) for line in re.findall(r"^\s*(\d+)\s*\|",snippet,re.M)]
                if "ensures c==Self::decision(seed,past@)" in snippet and any(start<=line<=end for line in cited):
                    diagnostic=["postcondition not satisfied"]
        if (not status or not diagnostic or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$",log,re.M)
                or re.search(r"timeout|timed out|resource limit|partial verification|error\[E",log,re.I)):
            raise ValueError(f"expected semantic failure in {owner}::{name} for {label}\n"+log)
        result[label]={"method":owner+"::"+name,"diagnostics":diagnostic}
    return result


def worker_source(text):
    lo,hi=method_bounds(text,"Worker","execute")
    body=text[lo:hi]
    call="let answer=self.q.tick(job.op);"
    completion="returned_after:self.q.machine().finished()"
    passthrough="Ready{id:job.id,answer,step:Ghost(row),prefix:job.prefix}"
    if body.count("self.q.tick(")!=1 or any(body.count(item)!=1 for item in (call,completion,passthrough)):
        raise ValueError("changed original worker invocation or output binding")
    if not body.index(call)<body.index(completion)<body.index(passthrough):
        raise ValueError("changed return capture order")


def source_controls(entry):
    text=entry.read_text()
    worker_source(text)
    variants={"skip_selected_worker_call":("let answer=self.q.tick(job.op);","let answer=None;"),
              "use_prior_return_class_history":("returned_after:self.q.machine().finished()",
                                             "returned_after:old(self).quota().machine().finished()"),
              "substitute_an_unrelated_scheduled_operation":("let answer=self.q.tick(job.op);",
                                                       "let answer=self.q.tick(Scheduled::Respond(0));")}
    for label,(before,after) in variants.items():
        if text.count(before)!=1:
            raise ValueError("ambiguous checked source role "+label)
        try:
            worker_source(text.replace(before,after))
        except ValueError:
            continue
        raise ValueError("accepted changed source role "+label)
    return sorted(variants)


def check(work,root,verus,rustc):
    work.mkdir(parents=True,exist_ok=True)
    entry=stage(work,root)
    from check_executable_observer import capture,strict
    parent=json.loads((root/PENDING).read_bytes())
    for name,pin in parent["tools_sha256"].items():
        pinned(verus.parent/name,pin)
    flags=[verus,"--no-cheating","--crate-name","application_scheduler","--crate-type","lib",
           "--num-threads","1","--triggers-mode","silent","--out-dir",work]
    count=strict([*flags,entry],work)
    if count!=305:
        raise ValueError(f"expected 305 verified obligations, got {count}")
    structure=source_controls(entry)
    fixture=host(root,work,entry,verus,rustc)
    controls=reject(work,entry,flags)
    sources=["archive.py","arbiter.rs","build.py","composing.rs","policy.rs","separation.rs","vectors.rs","replay.py","README.md"]
    return {
        "source_revision":"08f17d964c4279a242bdd788c07ee2a049d43891",
        "parents_sha256":{PENDING:PIN,archive.PARENT:archive.PIN}|archive.PINS,
        "game_sha256":parent["game_sha256"],"charged_ports":parent["charged_ports"],
        "scope":{"positive":"two","shared_worker":"actual single owned Quota::tick",
                 "public_overlapping_owners":"any finite number within usize capacity",
                 "public_policy":{"entry":"Causal::turn","common_fixed_seed":True,"inputs":["prior queue-management marks","seed"]},
                 "max_pending_per_owner":1,"max_in_flight_backend":1,
                 "exact_backend_visibility_obstruction":"intervening_return","actual_backend_transcript_segment":"backend_segment",
                 "cross_owner_fifo":False,"unconditional_commutation":False,
                 "native_hidden_service_order":None,"population_fit":None,"production_probability":None},
        "archive":fixture,"host_vectors":RUNTIME,"strict_including_dependencies":count,
        "semantic_controls":controls,"source_controls":structure,"tools_sha256":parent["tools_sha256"],
        "rustc":capture([rustc,"-Vv"],work)[1].strip(),
        "inputs_sha256":{"proof/overlapping-packet-arbiter/"+n:digest(HERE/n) for n in sources},
        "staged_sha256":{p.name:digest(p) for p in sorted(entry.parent.glob("*.rs"))},
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=ROOT)
    parser.add_argument("--work",type=Path)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    if args.work:
        result=check(args.work.resolve(),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    else:
        with tempfile.TemporaryDirectory(prefix="packet-arbiter-") as tmp:
            result=check(Path(tmp),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    print(json.dumps(result,sort_keys=True,indent=2))
