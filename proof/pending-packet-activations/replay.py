"""Strictly replay pending calls and compare the two erased schedulers on blocked Rust calls."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from assemble import HERE, PARENT, PIN, ROOT, method, one, pinned, sha, stage


SCOPE = {
    "population_theorem":"mixed_authentication_mass",
    "max_outstanding_per_scheduler":1,
    "requires_full_game_law":True,
    "production_probability":None,
}


def harness(root, work, crate, verus, rustc, capture):
    work.mkdir(exist_ok=True, parents=True)
    source=root/"proof/packet-schedule-resources/vectors.rs"
    text=source.read_text().split("\nfn main() {")[0]
    text=one(text,"q: Quota<Game,Identity,TestDigest>","q: Quota<crate::Observed<Game>,Identity,TestDigest>")
    text=one(text,"q:Quota::new(game,2,3","q:Quota::new(crate::Observed(game),2,3")
    old="let output = self.q.tick(op);"
    text=one(text,old,old+"""
            if self.inputs.borrow().len()>previous {
                crate::completed(self.inputs.borrow()[previous],self.q.counts());
            }""")
    driver=work/"blocked.rs"
    driver.write_text(text+"\n"+(HERE/"blocking.rs").read_text())
    shutil.copyfile(root/"proof/noise-packets/application_scheduler_vectors.rs",work/"application_scheduler_vectors.rs")
    deps=["--edition=2021","-L",f"dependency={verus.parent}"]
    capture([rustc,*deps,"--crate-type","rlib","--crate-name","application_scheduler",
             "--extern",f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,crate],work)
    capture([rustc,*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o",work/"blocked",driver],work)
    _,log=capture([work/"blocked"],work)
    if len(log.splitlines())!=3 or "issued 2 completed 1" not in log:
        raise ValueError("different blocking fixture output: "+log)
    return log.splitlines()


def stable_path_check(crate):
    # Catch a proof/data-flow bypass even if a replacement callback never returns.
    # All governed delegates receive the same witness. The parent and current sources are pinned.
    calls={
        "application_scheduler.rs":{
            "perform_observed_entered":["self.initiate_entered(id,Ghost(grant))","self.respond_entered(id,Ghost(grant))",
                                        "self.step_entered(side,id,event,Ghost(grant))"],
            "step_entered":["Self::advance_entered(&mut self.clients,&mut self.sessions,id,event,Ghost(grant))",
                            "Self::advance_entered(&mut self.services,&mut self.sessions,id,event,Ghost(grant))"],
            "advance_entered":["lane.received_entered::<G,P,H>(sessions,Ghost(grant))",
                               "lane.seal_entered(sessions,plain,flag,Ghost(grant))",
                               "lane.seal_entered(sessions,public_record::from_length(role,n),false,Ghost(grant))"],
            "initiate_entered":["self.sessions.publish_entered(id,Ghost(grant))"],
            "respond_entered":["self.sessions.dispatch_entered(id,Ghost(grant))"],
        },
        "application_lane.rs":{name:["sessions.application_entered(self.id,input,Ghost(grant))"] for name in ("received_entered","seal_entered")},
        "flight_sessions.rs":{
            "publish_entered":["self.readers.publish_entered(attempt,Ghost(grant))"],
            "dispatch_entered":["self.readers.dispatch_entered(context,Ghost(grant))"],
            "application_entered":["self.readers.application_entered(id,input,Ghost(grant))"],
        },
        "first_read_pool.rs":{
            "publish_entered":["FirstWrite::publish_entered(&mut self.history,attempt,Ghost(grant))"],
            "dispatch_entered":["reader.dispatch_entered(&mut self.history,Ghost(grant))"],
            "application_entered":["self.history.application_entered(id,input,Ghost(grant))"],
        },
        "flight_stream.rs":{
            "publish_entered":["history.first_entered(attempt,Ghost(grant))"],
            "dispatch_entered":["history.responder_entered(self.context,peer,Ghost(grant))"],
        },
    }
    edges=0
    for file,methods in calls.items():
        for name,callees in methods.items():
            _,body=method(crate.with_name(file),name)
            if body.count("_entered")!=len(callees):
                raise ValueError("different number of issuer delegates in "+name)
            for call in callees:
                if body.count(call)!=1:
                    raise ValueError("changed governed issuer edge in "+name)
                edges+=1
    flight=crate.with_name("flight_history.rs")
    for name,invocation in (("first","invoke_first"),("responder","invoke_responder"),("application","invoke_application")):
        _,body=method(flight,name+"_entered")
        positions=[body.index(k) for k in ("self.meter.record(call);","permit:grant","crate::pending::enter(cut);",
                                          invocation+"(&mut self.game","crate::pending::completed(cut,completed);",
                                          "self.finished = Ghost(self.finished().push(completed));")]
        if positions!=sorted(positions):
            raise ValueError("issue/return cut has moved in "+name)
    return edges


MUTATIONS = {
    "fabricate_return_at_issue":("flight_history.rs","first_entered",
        "done:self.finished(),current:call",
        "done:self.finished().push(crate::pending::Return{call,class:crate::pending::Class::First(false),source:None}),current:call"),
    "omit_first_issue_charge":("flight_history.rs","first_entered",
        "self.meter.record(call);", "proof { assert(old(self).ledger()==self.ledger()); }"),
    "attribute_responder_to_other_address":("flight_history.rs","responder_entered",
        "current:call, permit:grant","current:Call{context:call.context,channel:call.channel,session:1}, permit:grant"),
    "fabricate_visible_application_return":("flight_history.rs","application_entered",
        "class:crate::pending::Class::Application(!(output is Silent))","class:crate::pending::Class::Application(true)"),
    "downgrade_gate_to_ordinary":("application_scheduler.rs","perform_observed_entered",
        "self.initiate_entered(id,Ghost(grant))","self.initiate_entered(id,Ghost(None))"),
    "ignore_exhausted_quota":("application_scheduler.rs","tick",
        "if counts[i] >= self.limits[i]","if counts[i] > self.limits[i]"),
    "count_open_call_as_returned":("pending.rs","prefix",
        "prefix_returned(x,k).len()==k/2","prefix_returned(x,k).len()==(k+1)/2"),
    "drop_game_law_bound_for_mixed_rows":("application_scheduler.rs","mixed_authentication_mass",
        "weight(rows,true)*actual.den<=weight(rows,false)*actual.numerator(terms),","true,"),
    "discard_actual_return_from_transcript":("pending.rs","completed",
        ".push(Event::Return(row))", ".push(Event::Issue(row.call))"),
}


def mutation_controls(work,crate,flags,capture):
    result={}
    for label,(file,name,old,new) in MUTATIONS.items():
        path=crate.with_name(file)
        original=path.read_text()
        if file=="pending.rs" or name=="mixed_authentication_mass":
            start=original.index("pub proof fn "+name)
            end=original.index("\n}",start)+2
        else:
            head,body=method(path,name)
            start=original.index(head+body)
            end=start+len(head+body)
        method_text=one(original[start:end],old,new)
        mutated=original[:start]+method_text+original[end:]
        lo=mutated.count("\n",0,start)+1
        hi=lo+method_text.count("\n")
        path.write_text(mutated)
        try:
            status,log=capture([*flags,crate],work,ok=False)
        finally:
            path.write_text(original)
        pattern=(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)\n"
                 r"\s*--> [^\n]*"+re.escape(file)+r":(\d+):\d+")
        targeted={typ for typ,line in re.findall(pattern,log,re.M) if lo<=int(line)<=hi}
        if (not status or not targeted or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$",log,re.M)
                or re.search(r"timeout|timed out|resource limit|partial verification|error\[E",log,re.I)):
            raise ValueError(f"expected semantic failure in {name} for {label}\n"+log)
        result[label]={"obligation":name,"diagnostics":sorted(targeted)}
    return result


def check(work,root,verus,rustc):
    work.mkdir(parents=True,exist_ok=True)
    crate=stage(work/"joined",root)
    from stage import stage as ordinary_stage
    ordinary=ordinary_stage(work/"ordinary",root)
    from check_executable_observer import capture,strict
    parent=json.loads((root/PARENT).read_bytes())
    for name,pin in parent["staged_sha256"].items():
        pinned(ordinary.with_name(name),pin)
    for name,pin in parent["tools_sha256"].items():
        pinned(verus.parent/name,pin)
    flags=[verus,"--crate-name","application_scheduler","--crate-type","lib","--num-threads","1",
           "--triggers-mode","silent","--no-cheating","--out-dir",work]
    count=strict([*flags,crate],work)
    if count!=261:
        raise ValueError(f"expected 261 verified obligations, received {count}")
    edges=stable_path_check(crate)
    before=harness(root,work/"ordinary-host",ordinary,verus,rustc,capture)
    after=harness(root,work/"joined-host",crate,verus,rustc,capture)
    if before!=after:
        raise ValueError("ordinary and joined schedulers differ on the blocked or resumed fixture")
    controls=mutation_controls(work,crate,flags,capture)
    sources=["assemble.py","blocking.rs","pending.rs","invoke.rs","population.rs","replay.py","README.md"]
    return {
        "scope":SCOPE,
        "source_revision":"0b64c4577e9086668b562ef0928abaaf936a0866",
        "parents_sha256":{PARENT:PIN},"game_sha256":parent["game_sha256"],
        "charged_ports":parent["charged_ports"],"strict_including_dependencies":count,
        "checked_governed_edges":edges,"actual_backend_calls":["g.first(call)","g.respond(call,peer)","g.apply(call,input)"],
        "prefix_scope":"Sequential reduction interface, zero or one outstanding backend call, a genuine issue is charged at entry and a return carries its genuine result class. Positive-weight game-law realization, runtime, concurrency and deployment rates are separate premises.",
        "finite_law":"mixed_authentication_mass derives the original seven capped port maxima for complete or checked-prefix rows and calls the original whole-law failure_mass under its directional probability premise.",
        "host_vectors":{"ordinary":before,"joined":after},"semantic_controls":controls,
        "tools_sha256":parent["tools_sha256"],"rustc":capture([rustc,"-Vv"],work)[1].strip(),
        "inputs_sha256":{"proof/pending-packet-activations/"+n:sha(HERE/n) for n in sources},
        "staged_sha256":{p.name:sha(p) for p in sorted(crate.parent.glob("*.rs"))},
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=ROOT)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    parser.add_argument("--work",type=Path)
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    if args.work:
        result=check(args.work.resolve(),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    else:
        with tempfile.TemporaryDirectory(prefix="pending-packet-") as tmp:
            result=check(Path(tmp),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    print(json.dumps(result,indent=2,sort_keys=True))
