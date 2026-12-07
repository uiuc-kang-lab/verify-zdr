#!/usr/bin/env python3
"""Replay an external V2 request against the public model named by the issued offer."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import check_issued_external as registered
from check_retained_wire import ROOT, base, command, source_tree
import check_scheduled_external as scheduled

wire = registered.wire
HERE = wire.HERE
MODEL_PROOF = scheduled.HERE/"scheduled_external_evidence.json"
ARTICLE = HERE/"issued_model.rs.in"
FIXTURE = HERE/"issued_model_vectors.rs"
EXPECTED = "10 issued-model polling and receipt cases, 8 profile and flush rejections"
CONTROLS = {
    "omit_model_digest": ("|| !confined_boundary::same_digest(&model.expected,&deployment[1])", ""),
    "omit_deployment_match": ("if !confined_boundary::policy::same_bytes(&body[36..164],&record[31..])", "if false"),
    "use_lower_response_cap": ("offer.max_response as usize!=model::MAX_OUTPUT","offer.max_response as usize>model::MAX_OUTPUT"),
    "bind_first_replica": ("let m=ticket.bind(id)?;", "let m=ticket.bind(0)?;"),
    "use_receive_key_for_reply": ("receive:m.receive,send:m.send","receive:m.receive,send:m.receive"),
}


def stage(work):
    prior = registered.receipt(MODEL_PROOF,"88470ceca7f4e516c2d011fa88e323080030df8d02ba06d69a1622478a9c2baa")
    root,prod,lib = scheduled.stage(work)
    for name,h in prior["staged_sha256"].items():
        if base.sha(work/name) != h:
            raise ValueError("changed model specialization "+name)
    with root.open("a") as f:
        f.write(registered.EPOCH.read_text())
        f.write(ARTICLE.read_text())
    # Use the issued relay's pinned scheduler and the selected boundary for all crates.
    parents = registered.receipt(registered.REPLIES,"802cf4fcdab428a79122bb3b249de7d5e9e7ca92e427bab4cd2b9696a6df5ccf")
    selected = json.loads(wire.BOUNDARY.read_bytes())["source_trees_sha256"]["tee/boundary/src"]
    if source_tree(base.BOUNDARY) != selected:
        raise ValueError("different selected service boundary")
    driver = work/"driver"
    driver.mkdir()
    wire.interleaved.stage(driver)
    entry = driver/"query_driver.rs"
    with entry.open("a") as f:
        f.write(wire.SUPPLEMENT.read_text())
    if base.sha(entry)!=parents["staged_scheduler_sha256"]:
        raise ValueError("different issued-game scheduler")
    crates = {
        "query_driver": (entry,[]), "wire_origin":(wire.SOURCE,["query_driver"]),
        "issued_inputs":(wire.INPUTS,["wire_origin","query_driver"]), "application_frame":(wire.FRAME,[]),
        "issued_outputs":(wire.OUTPUTS,["application_frame","issued_inputs","wire_origin","query_driver","confined_boundary"]),
    }
    return parents,root,prod,lib,crates


def vectors():
    legacy = (scheduled.HERE/"public_external_vectors.rs").read_text()
    shared = legacy[:legacy.index("#[derive(Clone,Copy,PartialEq)]\nenum Case")]
    cases = (scheduled.HERE/"scheduled_external_vectors.rs").read_text()
    cases = wire.once(cases,"s:&mut Scratch,limit:&str)", "s:&mut Scratch,limit:&str,digest:[u8;32])")
    cases = wire.once(cases,"let mut state=ready();","let mut state=model_ready(model,digest,ProfileCase::Good).unwrap();")
    cases = wire.once(cases,"state.answer_scheduled(TestAead,model,", "state.answer(TestAead,")
    cases = wire.once(cases,"run_scheduled(case,&model,&mut s,&limit);","run_scheduled(case,&model,&mut s,&limit,sha);")
    cases = wire.once(cases,'println!("'+scheduled.RUNTIME+'");','''use ProfileCase::*;
    for c in [WrongPolicy,WrongModel,WrongInput,WrongOutput,Epoch,Honest,Short,Failed] {
        assert!(model_ready(&model,sha,c).is_none());
    }
    println!("'''+EXPECTED+'''");''')
    return shared+FIXTURE.read_text()+cases


def native(work,verus,rustc,weights,root,prod,lib,crates):
    out = work/"native"
    out.mkdir()
    common = [rustc,"--edition=2021","-C","opt-level=2","-L",f"dependency={verus.parent}","-L",f"dependency={out}",
              "--extern",f"vstd={verus.parent}/libvstd.rlib"]
    def extern(names):
        return [item for n in names for item in ("--extern",f"{n}={out}/lib{n}.rlib")]
    entries = {"confined_boundary":(base.BOUNDARY/"lib.rs",[]), "confined_inference":(lib,[]),
               "confined_producer":(prod,["confined_inference","confined_boundary"])} | crates
    for name,(path,deps) in entries.items():
        features = ["--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"'] if name=="confined_inference" else []
        command([*common,"--crate-type","rlib","--crate-name",name,"--out-dir",out,*features,*extern(deps),path],work)
    fixture = out/"vectors.rs"
    fixture.write_text(vectors())
    # Exercise both the checked poll specialization and the production generic
    # callback on the same V2 sessions, public checkpoint and test cases.
    generic = root.with_name("production_callback.rs")
    s = root.read_text()
    s = wire.once(s,"let mut producer=match ScheduledProducer::new(model.bytes,cache,buffers,Polls::new(source))",
        """let missing=std::cell::Cell::new(false);
        let mut live=source;
        let mut producer=match confined_producer::Producer::new(model.bytes,cache,buffers,|| {
            match live.next() {Some(b)=>b,None=>{missing.set(true);true}}
        })""")
    s = wire.once(s,"producer.invoke_scheduled(","producer.invoke(")
    generic.write_text(wire.once(s,"if producer.exhausted()","if missing.get()"))
    results = {}
    for label,entry in [("verified_specialization",root),("production_callback",generic)]:
        command([*common,"--crate-type","rlib","--crate-name","public_external","--out-dir",out,*extern(entries),entry],work)
        command([*common,*extern([*entries,"public_external"]),fixture,"-o",out/"run"],work)
        result = command([out/"run",weights,scheduled.fixed.EXPECTED_MODEL],work).strip()
        if result!=EXPECTED:
            raise ValueError("unexpected public model replay")
        results[label]=result
    return results


def replay(work,weights):
    parent,root,prod,lib,crates = stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip())
    if base.sha(rustc)!=parent["rustc_sha256"] or any(base.sha(verus.parent/n)!=h for n,h in parent["tools_sha256"].items()):
        raise ValueError("different selected tools")
    if base.sha(weights)!=scheduled.fixed.EXPECTED_MODEL:
        raise ValueError("different public checkpoint")
    ex=work/"exports"
    ex.mkdir()
    a=scheduled.fixed.arguments(verus,ex)
    counts={}
    for name,path in [("std",ROOT/"proof/stdlib/src/lib.rs"),("boundary",base.BOUNDARY/"lib.rs"),("inference",lib),("producer",prod)]:
        strict=[] if name=="std" else ["--no-cheating"]
        counts[name]=base.strict([*a[name],*strict,"--compile","--export",ex/(name+".vir"),"--out-dir",ex,path],work)
    def imports(names):
        args=[]
        for n in names:
            vir="boundary" if n=="confined_boundary" else n
            args.extend(["--import",f"{n}={ex}/{vir}.vir","--extern",f"{n}={ex}/lib{n}.rlib"])
        return args
    flags=[verus,"--no-cheating","--triggers-mode","silent","--rlimit","60","--num-threads","3","--crate-type","lib",
           "-L",f"dependency={ex}","--out-dir",ex]
    for name,(path,deps) in crates.items():
        counts[name]=base.strict([*flags,"--crate-name",name,"--compile","--export",ex/(name+".vir"),*imports(deps),path],work)
    article=[*a["packet"],*imports(crates),"--no-cheating","--out-dir",ex]
    counts["public_external"]=base.strict([*article,root],work)
    # Fingerprint the checked source before making the native callback variant.
    staged={n:source_tree(p) for n,p in [("scheduler",root.parent),("inference",lib.parent),("producer",prod.parent)]}
    results=native(work,verus,rustc,weights,root,prod,lib,crates)
    registered.enrolled.reject(work,root,CONTROLS,[*article,root],full_count=counts["public_external"])
    sources=[Path(__file__),registered.EPOCH,ARTICLE,FIXTURE,registered.REPLIES,MODEL_PROOF,
             scheduled.HERE/"public_external_vectors.rs",scheduled.HERE/"scheduled_external_vectors.rs",
             Path(registered.__file__),Path(scheduled.__file__),Path(scheduled.fixed.__file__),ROOT/"proof/stdlib/src/lib.rs"]
    return {"verified":counts,"native_execution":results,"public_checkpoint_sha256":scheduled.fixed.EXPECTED_MODEL,
            "staged_sha256":staged,"rejected_changes":sorted(CONTROLS),"rustc_sha256":parent["rustc_sha256"],
            "tools_sha256":parent["tools_sha256"],"source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in sources}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",required=True,type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp),args.weights.resolve()),indent=2,sort_keys=True))
