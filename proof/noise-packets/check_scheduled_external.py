"""Replay ordered online cancellation for one released-key public-model execution."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_public_external as fixed

HERE=fixed.HERE
ROOT=fixed.ROOT
EXPECTED="29da86d26ad6b91221aa27ea90fe556bd44b46d56a4c6d6d3b95f7c6706b3d9a"


def once(s,old,new):
    if s.count(old)!=1:raise ValueError("changed source site: "+old)
    return s.replace(old,new)


def append(path,s):
    path.write_text(path.read_text()+"\nverus! {\n"+s+"\n}\n")


def stage(work):
    evidence=HERE/"public_external_evidence.json"
    fixed.check_hash(evidence,EXPECTED)
    receipt=json.loads(evidence.read_bytes())
    for path,h in receipt["inputs_sha256"].items():fixed.check_hash(ROOT/path,h)
    root,prod,lib=fixed.stage(work)
    for name,h in receipt["staged_sha256"].items():fixed.check_hash(work/name,h)
    model=lib.parent
    (model/"scheduled_external_polls.rs").write_text((HERE/"scheduled_external_polls.rs").read_text())
    lib.write_text(lib.read_text()+"\npub mod scheduled_external_polls;\n")
    inc="\nuse crate::scheduled_external_polls::{NextPoll,Polls,Phase};\n"
    def callable(c):
        c=re.sub(r"<F:\s*FnMut\(\)\s*->\s*bool>","<S:NextPoll>",c)
        c=re.sub(r"cancelled:\s*(?:&mut )?F\b","cancelled:&mut Polls<S>",c)
        return c.replace("mut cancelled:","cancelled:")
    def strengthen(c,end):
        c=c.replace("forall|f:F| f.requires(()),","old(cancelled).valid(),old(cancelled).state()==Phase::Active,")
        return c.replace("    ensures ", "    ensures final(cancelled).follows(*old(cancelled)),\n"
            "        (old(decoder).limit()<=2048 && options.max_new_tokens<=256 ==> final(cancelled).seen().len()<=old(cancelled).seen().len()+2304),\n"
            "        match result {Ok(c)=>(c.stop_reason=="+end+")== (final(cancelled).state()!=Phase::Active),"
            "Err(_)=>final(cancelled).state()==Phase::Active},\n        ")
    file=model/"generation_verified.rs"
    c=fixed.section((ROOT/"src/generation_verified.rs").read_text(),"pub fn generate<F:","/// Every greedy prefix is stable")
    c=c.replace("            forall|f:F| f.requires(()),","            cancelled.follows(*old(cancelled)),cancelled.state()==Phase::Active,")
    c=strengthen(callable(c),"StopReason::Cancelled").replace("fn generate<","fn generate_scheduled<").replace("fn run<","fn run_scheduled<")
    c=once(c,"let result=run(","let result=run_scheduled(").replace("options,&mut cancelled)","options,cancelled)")
    c=once(c,"invariant p<=prompt.len(), decoder.valid()","invariant *cancelled==*old(cancelled),cancelled.follows(*old(cancelled)),cancelled.state()==Phase::Active,p<=prompt.len(), decoder.valid()")
    c=once(c,"invariant crate::native_float::native_model(), decoder.valid()","invariant cancelled.seen().len()==old(cancelled).seen().len()+1+p,options.max_new_tokens>0,crate::native_float::native_model(), decoder.valid()")
    c=once(c,"invariant crate::native_float::native_model(),decoder.valid()","invariant cancelled.seen().len()==old(cancelled).seen().len()+1+prompt.len()+2*generated,crate::native_float::native_model(),decoder.valid()")
    if c.count("if cancelled()")!=4:raise ValueError("different production poll sites")
    c=c.replace("if cancelled()","assert(old(decoder).limit()<=2048 && options.max_new_tokens<=256 ==> cancelled.seen().len()<old(cancelled).seen().len()+2304);\n        let ghost prior=*cancelled;\n        let stop=cancelled.poll();\n        proof {cancelled.chain(prior,*old(cancelled));}\n        if stop")
    file.write_text(file.read_text()+inc);append(file,c)
    file=model/"generation.rs"
    c=fixed.section((ROOT/"src/generation.rs").read_text(),"pub fn generate_checked<F:","\n}\n\n/// Compatibility entry")
    c=strengthen(callable(c),"StopReason::Cancelled").replace("fn generate_checked<","fn generate_scheduled_checked<").replace("generation_verified::generate(","generation_verified::generate_scheduled(")
    file.write_text(file.read_text()+inc);append(file,c)
    file=model/"text.rs"
    c=(ROOT/"src/text.rs").read_text().split("pub fn chat_bounded_checked<F:",1)[1].split("} // verus!",1)[0]
    c=strengthen(callable("pub fn chat_bounded_checked<F:"+c),"generation::StopReason::Cancelled")
    c=c.replace("fn chat_bounded_checked<","fn chat_scheduled_checked<").replace("fn run_checked<","fn run_scheduled_checked<")
    c=c.replace("let result=run_checked(","let result=run_scheduled_checked(").replace("generation::generate_checked(","generation::generate_scheduled_checked(")
    file.write_text(file.read_text()+inc);append(file,c)
    standard=(ROOT/"tee/producer/src/lib.rs").read_text()
    c=fixed.section(standard,"pub struct Producer<","pub open spec fn limits()")+fixed.section(standard,"impl<'a,F:FnMut()->bool> Producer","    fn invoke(&mut self,request:")
    c=c.replace("Producer<'a,F:FnMut()->bool>","ScheduledProducer<'a,S:NextPoll>").replace("impl<'a,F:FnMut()->bool>","impl<'a,S:NextPoll>").replace("Producer<'a,F>","ScheduledProducer<'a,S>")
    c=c.replace("cancelled:F","cancelled:Polls<S>").replace("Handler for ScheduledProducer","ScheduledProducer")
    c=c.replace("forall|f:F| f.requires(()),","cancelled.valid(),cancelled.state()==Phase::Active,").replace(" && forall|f:F| f.requires(())","")
    c=c.replace("Ok(p)=>p.ready()","Ok(p)=>p.polls()==cancelled && p.ready()")
    c=c.replace("requires old(self).ready(),","requires old(self).ready(),old(self).polls().valid(),old(self).polls().state()==Phase::Active,")
    c=c.replace("ensures final(self).ready(),","ensures final(self).polls().follows(old(self).polls()),scheduled_status(final(self).polls().state(),completion),final(self).polls().seen().len()<=old(self).polls().seen().len()+2304,final(self).ready(),")
    c=c.replace("text::chat_bounded_checked(","text::chat_scheduled_checked(")
    c=c.replace("    closed spec fn","    pub closed spec fn")
    prod.write_text(prod.read_text()+"\nuse confined_inference::scheduled_external_polls::{NextPoll,Polls,Phase};\n")
    append(prod,c+"}\n")
    prod.write_text(prod.read_text()+(HERE/"scheduled_external_producer.rs").read_text())
    # Reuse the entire authenticated wire, encoder, seal, writer and receipt path.
    original=(HERE/"public_external.rs").read_text()
    c=original.split("impl ExternalReady {",1)[1].rsplit("\n}\n}",1)[0]
    c=c.replace("The public event fixes the answer to every producer cancellation poll for this epoch.","Each actual producer poll queries the scheduling port once.")
    c=c.replace("answer_public<'a,K:Aead,D:Digest>","answer_scheduled<'a,K:Aead,D:Digest,S:NextPoll>")
    c=c.replace("cancel:bool)->(out:Option<PublicAnswer>)","source:S)->(out:Option<ScheduledAnswer>)")
    c=c.replace("self.valid(),model.valid(),native_float::native_model(),","self.valid(),model.valid(),native_float::native_model(),source.ready(),recorded(source.plan(),source.events()),")
    c=c.replace("out matches Some(answer) ==> {","out matches Some(release) ==> {\n            let answer=release.answer();")
    c=c.replace("&&& model::status_matches(cancel,answer.completion())","""&&& release.seen().len()<=2304
            &&& release.issued()==source.events()+release.seen() && recorded(source.plan(),release.issued())
            &&& trace_ok(release.seen(),release.state()) && release.state()!=PollPhase::Missing
            &&& model::scheduled_status(release.state(),answer.completion())""")
    c=once(c,"Producer::new(model.bytes,cache,buffers,cancel)","ScheduledProducer::new(model.bytes,cache,buffers,Polls::new(source))")
    c=c.replace("producer.invoke_public(","producer.invoke_scheduled(")
    c=once(c,"let ghost produced=response@", "if producer.exhausted() {return None;}\n        let ghost events=producer.polls();\n        proof {events.describe();}\n        let ghost produced=response@")
    c=c.replace("model::public_external_record(","model::scheduled_record(")
    c=c.replace("assert(model::status_matches(cancel,completion));","assert(model::scheduled_status(events.state(),completion));")
    c=once(c,"Some(PublicAnswer{writer:result","let answer=PublicAnswer{writer:result")
    c=once(c,"record:Ghost(record@)})","record:Ghost(record@)};\n        Some(ScheduledAnswer{answer,seen:Ghost(events.seen()),issued:Ghost(events.issued()),state:Ghost(events.state())})")
    root.write_text(root.read_text()+(HERE/"scheduled_external.rs").read_text())
    append(root,"impl ExternalReady {"+c+"\n}")
    return root,prod,lib

RUNTIME="10 ordered poll, completion, exhaustion, adaptive, rejection and receipt cases; cancellation at poll 3 after one decoder step"

def runtime(work,verus,rustc,root,prod,lib,weights):
    native=work/"native";native.mkdir()
    common=[rustc,"--edition=2021","-C","opt-level=2","-L",f"dependency={verus.parent}","-L",f"dependency={native}","--extern",f"vstd={verus.parent}/libvstd.rlib"]
    def ext(n):return ["--extern",f"{n}={native}/lib{n}.rlib"]
    boundary="confined_boundary";inference="confined_inference";producer="confined_producer"
    for n,src,flags in ((boundary,ROOT/"tee/boundary/src/lib.rs",[]),
        (inference,lib,["--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"']),(producer,prod,[*ext(boundary),*ext(inference)])):
        fixed.capture([*common,"--crate-name",n,"--crate-type","rlib","--out-dir",native,*flags,src],work)
    base=(HERE/"public_external_vectors.rs").read_text()
    vectors=native/"scheduled_cases.rs"
    vectors.write_text(base.split("#[derive(Clone,Copy,PartialEq)]\nenum Case",1)[0]+(HERE/"scheduled_external_vectors.rs").read_text())
    # This ordinary Rust comparison jumps to the original generic Producer.
    # Its closure reads the live port at each real poll. It has no peek API.
    generic=root.with_name("scheduled_generic.rs")
    source=root.read_text()
    source=once(source,"let mut producer=match ScheduledProducer::new(model.bytes,cache,buffers,Polls::new(source))",
        """let missing=std::cell::Cell::new(false);
        let mut live=source;
        let mut producer=match confined_producer::Producer::new(model.bytes,cache,buffers,|| {
            match live.next() {Some(b)=>b,None=>{missing.set(true);true}}
        })""")
    source=once(source,"producer.invoke_scheduled(","producer.invoke(")
    source=once(source,"if producer.exhausted()","if missing.get()")
    generic.write_text(source)
    runs={}
    for label,entry in (("online_specialization",root),("stateful_generic_callback",generic)):
        fixed.capture([*common,"--crate-name","public_external","--crate-type","rlib","--out-dir",native,
            *ext(boundary),*ext(inference),*ext(producer),entry],work)
        binary=native/label
        fixed.capture([*common,*ext(boundary),*ext(inference),*ext("public_external"),vectors,"-o",binary],work)
        _,out=fixed.capture([binary,weights,fixed.EXPECTED_MODEL],work)
        if out.strip()!=RUNTIME:raise ValueError("different scheduled cases: "+out)
        runs[label]=out.strip()
    move=native/"reuse.rs"
    move.write_text("use public_external::ScheduledAnswer;\npub fn twice(a:ScheduledAnswer){let _one=a.into_writer();let _two=a.into_writer();}\n")
    code,log=fixed.capture([*common,"--crate-type","lib",*ext("public_external"),move,"--out-dir",native],work,ok=False)
    if not code or "error[E0382]: use of moved value" not in log:
        raise ValueError("expected single-use scheduled answer\n"+log)
    runs["rust_move_rejection"]="second writer extraction"
    return runs

def rejection(work,entry,target,cmd,old,new):
    source=target.read_text()
    target.write_text(once(source,old,new))
    try:
        status,log=fixed.capture([*cmd,entry],work,ok=False)
    finally:
        target.write_text(source)
    diag=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied[^\n]*)$",log,re.M)
    if (not status or not diag or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
        or not re.search(re.escape(target.name)+r":\d+:\d+",log)
        or re.search(r"error\[E|timeout|timed out|rlimit|resource limit|internal error",log,re.I)):
        raise ValueError("expected semantic rejection: "+old+"\n"+log)
    return diag[1]


def controls(work,verus,root,lib,a):
    polls=lib.parent/"scheduled_external_polls.rs"
    base=[verus,"--crate-type","lib","--crate-name","scheduled_external_polls","--no-cheating","--triggers-mode","silent"]
    cases={}
    for name,old,new in [
        ("query_future_event","let next=self.source.next();","let _future=self.source.next();let next=self.source.next();"),
        ("ignore_cancel","Some(true)=>{self.phase=Phase::Cancelled;true}","Some(true)=>{self.phase=Phase::Cancelled;false}"),
        ("ignore_unavailable","None=>{self.phase=Phase::Missing;true}","None=>{self.phase=Phase::Missing;false}"),
        ("replay_first_tape_entry","let b=self.decisions[self.cursor];","let b=self.decisions[0];"),
    ]: cases[name]=rejection(work,polls,polls,base,old,new)
    anchor="if stop { return Ok(Completion { generated:0,stop_reason:StopReason::Cancelled }); }\n        let r=decoder.step(prompt[p]"
    cases["ignore_later_prefill_poll"]=rejection(work,lib,lib.parent/"generation_verified.rs",
        [*a["inference"],"--verify-only-module","generation_verified","--verify-function","*run_scheduled"],
        anchor,anchor.replace("if stop","if false"))
    cases["emit_on_exhaustion"]=rejection(work,root,root,[*a["packet"],"--verify-root","--verify-function","*answer_scheduled"],
        "if producer.exhausted() {return None;}","if false {return None;}")
    cases["reduce_wire_poll_bound"]=rejection(work,root,root,[*a["packet"],"--verify-root","--verify-function","*answer_scheduled"],
        "release.seen().len()<=2304","release.seen().len()<=2303")
    return cases


def check(work,verus,rustc,weights):
    game=fixed.pinned_inputs()
    root,prod,lib=stage(work)
    ex=work/"exports";ex.mkdir();a=fixed.arguments(verus,ex)
    counts={}
    for name,src in (("std",ROOT/"proof/stdlib/src/lib.rs"),("boundary",ROOT/"tee/boundary/src/lib.rs"),("inference",lib),("producer",prod)):
        flags=[] if name=="std" else ["--no-cheating"]
        counts[name]=fixed.strict([*a[name],*flags,"--compile","--export",ex/(name+".vir"),"--out-dir",ex,src],work)
    counts["packet"]=fixed.strict([*a["packet"],"--no-cheating",root],work)
    if counts!={"std":0,"boundary":682,"inference":444,"producer":25,"packet":191}:
        raise ValueError("incomplete scheduled dependency replay")
    reports=controls(work,verus,root,lib,a)
    stages=[root,prod,lib,*(lib.parent/n for n in ("generation_verified.rs","generation.rs","text.rs","scheduled_external_polls.rs"))]
    sources=[HERE/n for n in ("public_external_evidence.json","check_scheduled_external.py","scheduled_external.rs",
        "scheduled_external_polls.rs","scheduled_external_producer.rs","scheduled_external_vectors.rs")]
    return {"verified":counts,"semantic_controls":reports,"generated_game_sha256":game,"public_checkpoint_sha256":fixed.EXPECTED_MODEL,
        "runtime":runtime(work,verus,rustc,root,prod,lib,weights),
        "inputs_sha256":{str(s.relative_to(ROOT)):fixed.sha(s) for s in sources},
        "staged_sha256":{str(p.relative_to(work)):fixed.sha(p) for p in stages},
        "tools_sha256":{n:fixed.sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--weights",type=Path,required=True)
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--rustc",default="rustc")
    args=ap.parse_args()
    if not args.verus:ap.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as t:
        print(json.dumps(check(Path(t),args.verus.resolve(),args.rustc,args.weights.resolve()),indent=2,sort_keys=True))
