#!/usr/bin/env python3
"""Replay the public observation book and inbox against the model's callback contract."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_enrolled_callback as previous
import check_poll_observations as observed

ROOT,HERE,cp=previous.ROOT,previous.HERE,previous.cp
BOARD=HERE/"addressed_callback.rs"
JOIN=HERE/"addressed_callback_model.rs"
PARENT=HERE/"enrolled_callback_evidence.json"
OBS=ROOT/"proof/noise-packets/poll_observations_evidence.json"
PINS={PARENT:"a8b9008489df08447ce8486cbd5eb738c3e0a1338903f318afe38a9c11bbee59",
      OBS:"8152b0a8a6d330190fe460aacb01c52d2975dafddff99dca61f57cd91a95c2b6"}
once=previous.once


def attach(p,l,packet,pub,ol):
    # Both components share the same inference, boundary and producer types.
    polls="scheduled_external_polls.rs"
    ps=ol.with_name(polls).read_text()
    ps=once(ps,"    open spec fn lane(&self)", "    open spec fn public_word(&self)->Seq<bool>{Seq::empty()}\n    open spec fn lane(&self)")
    ps=once(ps,"ensures final(self).lane()==old(self).lane(),","ensures old(self).public_word().is_prefix_of(final(self).public_word()),final(self).lane()==old(self).lane(),")
    ps=once(ps,"    pub closed spec fn issuer(&self)->S {self.source}","""    pub closed spec fn issuer(&self)->S {self.source}
    pub closed spec fn public_word(&self)->Seq<bool>{self.source.public_word()}
    pub fn into_issuer(self)->(s:S) ensures s==self.issuer(),{self.source}""")
    ps=once(ps,"self.issuer().ready(),self.issuer().lane()","self.issuer().ready(),self.issuer().public_word()==self.public_word(),self.issuer().lane()")
    ps=once(ps,"self.valid() && self.lane()==old.lane()", "self.valid() && old.public_word().is_prefix_of(self.public_word()) && self.lane()==old.lane()")
    ps=once(ps,"{ assert(a.seen() =~= self.seen().take(a.seen().len() as int)); }","{ assert(a.seen() =~= self.seen().take(a.seen().len() as int)); assert(a.public_word() =~= self.public_word().take(a.public_word().len() as int)); }")
    ps=once(ps,"ensures q.lane()==source.lane(),","ensures q.issuer()==source,q.public_word()==source.public_word(),q.lane()==source.lane(),")
    l.with_name(polls).write_text(ps)
    enrolled=p.with_name("enrolled_callback_port.rs")
    anchor="use crate::{actual_status,predicted,ordinary_status,CONTEXT,records};"
    enrolled.write_text(once(enrolled.read_text(),anchor,"#[cfg(verus_keep_ghost)] "+anchor))
    old=pub.read_text()
    at=old.index("pub struct PublicProducer")
    begin=old.rindex("verus! {",0,at)
    with p.open("a") as f:f.write("\n"+old[begin:])
    registry=packet.read_text()
    # Surface the predecessor registrar's exact initial row, with no change to
    # its access control or its executable body.
    registry=once(registry,"final(book).rows().last().key()==e.key(),","final(book).rows().last().key()==e.key(),\n            final(book).clock()==old(book).clock() && final(book).rows().last().ordinal()==0 && final(book).rows().last().stage() is Idle,")
    registry+="\npub mod addressed_callback;\npub mod addressed_callback_model;\n"
    packet.write_text(registry)
    shutil.copyfile(BOARD,packet.with_name(BOARD.name));shutil.copyfile(JOIN,packet.with_name(JOIN.name))


def stage(w,v):
    for receipt,h in PINS.items():
        previous.prev.scheduled.fixed.check_hash(receipt,h)
        data=json.loads(receipt.read_text())
        for name,sha in data["inputs_sha256"].items():previous.prev.scheduled.fixed.check_hash(ROOT/name,sha)
        for name,sha in data.get("tools_sha256",data.get("verus_sha256",{})).items():
            previous.prev.scheduled.fixed.check_hash(v.parent/name,sha)
    b,s,p,l=previous.stage(w,v)
    parent=json.loads(PARENT.read_text())
    for f,n in [(b,"staged_boundary"),(s,"staged_scheduler"),(p,"staged_producer")]:
        if cp.tree(f.parent)!=parent[n]:raise ValueError(n)
    for n,h in parent["staged_model_sha256"].items():previous.prev.scheduled.fixed.check_hash(l.with_name(n),h)
    obs=w/"board-source";obs.mkdir();packet,pub,ol=observed.stage(obs)
    evidence=json.loads(OBS.read_text())
    for name,h in evidence["staged_sha256"].items():previous.prev.scheduled.fixed.check_hash(obs/name,h)
    attach(p,l,packet,pub,ol)
    live_model(l,p)
    return b,s,p,l,packet


METER=HERE/"addressed_callback_meter.rs"
LIVE=HERE/"addressed_callback_producer.rs"


def live_model(l,p):
    gen=l.with_name("generation_verified.rs")
    source=gen.read_text()
    start=source.index("pub fn generate_counted<");end=source.index("/// Every greedy prefix",start) if "/// Every greedy prefix" in source[start:] else source.index("\n}\n\n\n}",start)+2
    code=source[start:end]
    if not code.rstrip().endswith("}"): raise ValueError("changed ordinary generation bracket")
    def header(code):
        import re
        code=re.sub(r"<F:\s*FnMut\(\)\s*->\s*bool>","<S:crate::scheduled_external_polls::NextPoll>",code)
        code=re.sub(r"mut cancelled:\s*F\b|cancelled:\s*&mut F\b|cancelled:\s*F\b","cancelled:&mut crate::scheduled_external_polls::Polls<S>",code)
        return code.replace("forall|f:F| f.requires(()),","old(cancelled).valid(),old(cancelled).state()==crate::scheduled_external_polls::Phase::Active,old(cancelled).seen().len()==0,")
    def calls(code):
        return code.replace("ensures ","ensures final(cancelled).follows(*old(cancelled)),final(calls)@==crate::generation_verified::effective(final(cancelled).seen()),\n        ")
    # Frozen ordinary code supplies all baseline-status and stopping-prefix contracts.
    code=code.replace("            forall|f:F| f.requires(()),","            cancelled.follows(*old(cancelled)),cancelled.state()==Phase::Active,calls@==effective(cancelled.seen()),")
    code=header(code).replace("generate_counted<","generate_live<").replace("run_counted<","run_live<")
    code=code.replace("run_counted(decoder","run_live(decoder").replace("options,&mut cancelled,calls)","options,cancelled,calls)")
    code=calls(code).replace("recorded_poll(cancelled,calls,","live_meter(cancelled,calls,")
    code=once(code,"    let ghost want=generation_decision","    assert(calls@ =~= effective(cancelled.seen())); assert(cancelled.seen() =~= old(cancelled).seen().take(old(cancelled).seen().len() as int)); assert(cancelled.follows(*old(cancelled)));\n    let ghost want=generation_decision")
    code=once(code,"        invariant calls@.len()==0,","        invariant *cancelled==*old(cancelled),cancelled.follows(*old(cancelled)),calls@==effective(cancelled.seen()),calls@.len()==0,")
    needle="if live_meter(cancelled,calls,"
    if code.count(needle)!=4:raise ValueError("ordinary sites changed")
    code=code.replace(needle,"let ghost prior=*cancelled;let stop=live_meter(cancelled,calls,")
    import re
    code,count=re.subn(r"(let stop=live_meter\(cancelled,calls,Ghost\(poll_limit\([^;\n]+?\)\)\)) \{",r"\1; proof{cancelled.chain(prior,*old(cancelled));} if stop {",code)
    if count!=4:raise ValueError("wrong live polls")
    gen.write_text(source+"\n"+METER.read_text()+"\nverus!{\n"+code+"\n}\n")
    wrapper=l.with_name("generation.rs");src=wrapper.read_text()
    code=src[src.index("pub fn generate_observed_checked<"):].split('\n}\n}',1)[0]+'\n}'
    code=calls(header(code)).replace("generate_observed_checked<","generate_live_checked<").replace("generation_verified::generate_counted(","generation_verified::generate_live(")
    wrapper.write_text(src+"\nverus!{\n"+code+"\n}\n")
    text=l.with_name("text.rs");src=text.read_text()
    start=src.index("pub fn chat_observed_checked<")
    end=src.index("\n} // verus!",start) if "\n} // verus!" in src[start:] else src.index("\n}\n}\n",start)+2
    code=calls(header(src[start:end])).replace("chat_observed_checked<","chat_live_checked<").replace("run_observed_checked","run_live_checked").replace("generate_observed_checked(","generate_live_checked(")
    code=once(code,"    let system_len=","    assert(calls@ =~= crate::generation_verified::effective(cancelled.seen()));\n    let system_len=")
    text.write_text(src+"\nverus!{\n"+code+"\n}\n")
    oldproof=p.with_name("checkpoint_port")/"registered_checkpoint"/"model_answer_agreement.rs"
    exposed=oldproof.read_text()
    for n in ["emitted_status","error_records"]:
        if "pub proof fn "+n+"(" not in exposed:exposed=once(exposed,"proof fn "+n+"(","pub proof fn "+n+"(")
    oldproof.write_text(exposed)
    ps=p.read_text()
    start=ps.index("    fn run(&mut self",ps.index("pub struct ScheduledProducer"))
    end=ps.index("\n    }\n}",start)+len("\n    }")
    entry=ps[start:end].replace("    fn run(","    fn run_addressed(")
    entry=once(entry,"old(self).polls().state()==Phase::Active,","old(self).polls().state()==Phase::Active,old(self).polls().seen().len()==0,")
    first=entry.index("scheduled_status(");last=entry.index("final(self).ready()",first)
    entry=entry[:first]+"""({let seen=gv::effective(final(self).polls().seen());let n=enrolled_callback_port::baseline(old(self).weights(),old(self).shape(),request@,old(output).len() as nat);
            &&& actual_status(completion)==ordinary_status(old(self).weights(),old(self).shape(),request@,old(output).len() as nat,seen)
            &&& gv::stopped_prefix(n.1,seen)
        }),"""+entry[last:]
    entry=once(entry,"        tokenizer::clear_u8(output);","        let mut calls=Ghost(Seq::<bool>::empty());assert(calls@ =~= gv::effective(self.polls().seen()));\n        tokenizer::clear_u8(output);")
    entry=once(entry,"text::chat_scheduled_checked(","text::chat_live_checked(")
    entry=once(entry,"},&mut self.cancelled);","},&mut self.cancelled,&mut calls);")
    p.write_text(ps+"\nverus! {\nimpl<S:NextPoll> ScheduledProducer<'_,S>{\n"+entry+"\n}\n}\n"+LIVE.read_text())


VECTORS=HERE/"addressed_callback_vectors.rs"


def controls(w,v,packet,lib):
    flags=previous.prev.scheduled.fixed.arguments(v,w)
    board=packet.with_name(BOARD.name);join=packet.with_name(JOIN.name)
    cases=[
        ("claim an unrelated ordinal",packet,board,"addressed_callback","claim",
         "let t=self.inbox.claim(r,n);","let t=self.inbox.claim(r,if n==0{1}else{0});"),
        ("remove the first metadata row regardless of owner",packet,board,"addressed_callback","claim",
         "let item=self.metadata.remove(i);","let item=self.metadata.remove(0);"),
        ("invert the publicly observed cancellation bit",packet,board,"addressed_callback","claim",
         "(Some(item.bit),Ghost(Some(t.view())))","(Some(!item.bit),Ghost(Some(t.view())))"),
        ("replay ordinal zero for a lagging subscriber",packet,board,"addressed_callback","poll",
         "if i<o.word.len(){o.word[i]}","if i<o.word.len(){o.word[0]}"),
        ("hide an unavailable return from the reader",packet,board,"addressed_callback","poll",
         "None=>{self.closed=true;self.missing=true;return None;}","None=>{self.closed=true;self.missing=false;return None;}"),
        ("let an unfinished poll authorize a private record",packet,join,"addressed_callback_model","record",
         "if missing {gate.fail();return Receipt","if false {gate.fail();return Receipt"),
        ("drop the relation between independently issued histories",packet,join,"addressed_callback_model","compare",
         "a.evidence().word.is_prefix_of(b.evidence().word),a.evidence().weights","a.evidence().weights"),
        ("record an unobserved model callback return",lib,lib.with_name("generation_verified.rs"),"generation_verified","live_meter",
         "*calls=Ghost(calls@.push(b));\n        assert(calls@ =~= effective(q.seen()));",
         "*calls=Ghost(calls@.push(!b));\n        assert(calls@ =~= effective(q.seen()));"),
    ]
    results={}
    for name,entry,src,module,fn,old,new in cases:
        args=flags["packet" if entry==packet else "inference"]
        results[name]=previous.prev.scheduled.scheduled.rejection(w,entry,src,[*args,"--verify-only-module",module,"--verify-function","*"+fn],old,new)
    return results


def runtime(w,v,weights):
    import hashlib
    with weights.open("rb") as stream:digest=hashlib.file_digest(stream,"sha256").hexdigest()
    if digest!=previous.prev.scheduled.fixed.EXPECTED_MODEL:raise ValueError("different checkpoint")
    initial=(observed.HERE/"public_external_vectors.rs").read_text().split("fn context_limit_prompt()",1)[0]
    initial=once(initial,"assert_eq!(c.context,0)","assert!(c.context<2)")
    old=(observed.HERE/"poll_observations_vectors.rs").read_text()
    epochs=old[old.index("fn epochs()"):old.index("struct Live<")]
    source=w/"addressed-vectors.rs";source.write_text(initial+"\n"+epochs+"\n"+VECTORS.read_text())
    # The higher-ranked observation factory is intentionally exposed only
    # to ordinary Rust. Compile the same staged bodies in that configuration.
    native=w/"ordinary";native.mkdir(exist_ok=True)
    base=["rustc","--edition=2021","-C","opt-level=2","-L",f"dependency={v.parent}","-L",f"dependency={native}",
          "--extern",f"vstd={v.parent}/libvstd.rlib"]
    def ext(n):return ["--extern",f"{n}={native}/lib{n}.rlib"]
    boundary=w/"boundary/lib.rs";scheduler=w/"packet/observed/proof/noise-packets/application_scheduler.rs"
    p=w/"checkpoint-producer/lib.rs";l=w/"status/model/src/lib.rs";packet=w/"board-source/proof/noise-packets/application_scheduler.rs"
    bd,inf,sch,prod,pk="confined_boundary","confined_inference","event_scheduler","confined_producer","public_external"
    shutil.copyfile(w/"libjoint_environment.rlib",native/"libjoint_environment.rlib")
    for name,entry,flags in [(bd,boundary,[]),(inf,l,["--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"']),
                             (sch,scheduler,ext(bd)),(prod,p,ext(bd)+ext(inf)+ext(sch)+ext("joint_environment")),
                             (pk,packet,ext(bd)+ext(inf)+ext(prod))]:
        cp.capture([*base,"--crate-type","rlib","--crate-name",name,"--out-dir",native,*flags,entry],w)
    exe=w/"addressed-vectors"
    cp.capture([*base,*ext(bd),*ext(inf),*ext(prod),*ext(pk),source,"-o",exe],w)
    _,result=cp.capture([exe,weights],w)
    expected="addressed public polls: two interleaved workers with independent cursors, pending and late returns, stopped worker, and Hello in 15 observed polls"
    if result.strip()!=expected:raise ValueError(result)
    return {"checkpoint_sha256":digest,"interleaved_workers":2,"cancelled_at":[3,2],"natural_polls":15,"natural_output":"Hello",
            "ordinary_fnmut_comparisons":3,"missing_cases":["unreturned Enter","stopped worker"],"late_return_qualifies_other_cursor":True}


def check(w,v,weights):
    b,s,p,l,packet=stage(w,v)
    flags=previous.prev.scheduled.fixed.arguments(v,w)
    counts={}
    for n,f in [("std",ROOT/"proof/stdlib/src/lib.rs"),("inference",l)]:
        strict=[] if n=="std" else ["--no-cheating","-C","opt-level=2"]
        counts[n]=cp.strict([*flags[n],*strict,"--compile","--export",w/(n+".vir"),"--out-dir",w,f],w)
    counts["boundary"]=previous.prev.paired.boundary(w,v,b)
    counts["scheduler"]=cp.strict([*cp.events.flags(w,v),"--no-cheating","--compile","--export",w/"events.vir",s],w)
    counts["joint_environment"]=previous.prev.paired.real.joint(w,v)
    counts["producer"]=cp.strict([*previous.prev.paired.real.flags(w,v),"--compile","--export",w/"producer.vir",p],w)
    counts["public_observer_and_product"]=cp.strict([*flags["packet"],"--no-cheating","--compile","--export",w/"packet.vir","--out-dir",w,packet],w)
    negative=controls(w,v,packet,l);live=runtime(w,v,weights)
    files=[Path(__file__).resolve(),BOARD,JOIN,LIVE,METER,VECTORS,Path(previous.__file__),Path(observed.__file__),
           observed.HERE/"poll_observations.rs",observed.HERE/"poll_observations_wire.rs",observed.HERE/"poll_observations_vectors.rs",
           observed.HERE/"public_external_vectors.rs",previous.PORT,previous.PRODUCT]
    sha=previous.prev.paired.ideal.sha
    return {"parents_sha256":{str(f.relative_to(ROOT)):h for f,h in PINS.items()},
            "inputs_sha256":{str(f.relative_to(ROOT)):sha(f) for f in files},
            "tools_sha256":{n:sha(v.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")},
            "staged_boundary":cp.tree(b.parent),"staged_scheduler":cp.tree(s.parent),"staged_producer":cp.tree(p.parent),
            "staged_model_sha256":{n:sha(l.with_name(n)) for n in ("lib.rs","generation_verified.rs","generation.rs","text.rs","scheduled_external_polls.rs")},
            "staged_packet_sha256":{n:sha(packet.with_name(n)) for n in (packet.name,"poll_observations.rs",BOARD.name,JOIN.name)},
            "verified":counts,"semantic_controls":negative,"erased":live}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--weights",type=Path,required=True)
    args=parser.parse_args()
    if not args.verus:parser.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="addressed-callback-") as d:
        result=check(Path(d),args.verus.resolve(),args.weights.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
