#!/usr/bin/env python3
"""Verify ordinary callback observations through model invocation and paired private delivery."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

import check_model_answer_agreement as paired
import check_producer_status as scheduled
HERE, ROOT = paired.HERE, paired.ROOT
sys.path.insert(0, str(ROOT / "proof/model-decoder"))
import check_generation_poll_budget as metered

once = paired.ideal.once
cp = paired.real.cp
GEN = HERE / "recorded_producer_agreement_generation.rs"
TEXT = HERE / "recorded_producer_agreement_text.rs"
STATUS = HERE / "recorded_producer_agreement_status.rs"
ARTICLE = HERE / "recorded_producer_agreement.rs"


def read_between(text, start, end):
    first = text.index(start)
    return text[first:text.index(end, first)]


def extend_inference(work):
    source = work / "status"
    source.mkdir()
    _, lib = scheduled.stage(source)
    status_parent=json.loads((HERE/"producer_status_evidence.json").read_text())
    for name,sha in status_parent["staged_sha256"].items():
        scheduled.fixed.check_hash(source/name,sha)
    prior = work / "generic-polls"
    prior.mkdir()
    counted = metered.stage(prior)
    counted_path = counted.with_name("generation_verified.rs")
    budget_parent=json.loads((ROOT/"proof/model-decoder/generation_poll_budget_evidence.json").read_text())
    scheduled.fixed.check_hash(counted_path,budget_parent["staged_generation_sha256"])
    base = (ROOT / "src/generation_verified.rs").read_text()
    text = counted_path.read_text()
    if not text.startswith(base):
        raise ValueError("different production callback source")
    extra = text[len(base):]
    original = lib.with_name("generation_verified.rs")
    at = extra.index("pub fn generate_counted<")
    prefix, gen = extra[:at], extra[at:]
    goal = """generation_decision(old(decoder).model_weights(),prompt@,old(decoder).limit(),
        old(output).len() as nat,old(logits).len() as nat,options.max_new_tokens,all_continue(old(decoder).limit(),options.max_new_tokens),0)"""
    cls = """ordinary_generated(old(decoder).model_weights(),prompt@,old(decoder).limit(),old(output).len() as nat,
        old(logits).len() as nat,options.max_new_tokens,final(calls)@,result)"""
    # The meter calls the original FnMut first; the all-false sequence is ghost-only.
    if gen.count("ensures poll_result") != 2:
        raise ValueError("changed production generator wrappers")
    gen = gen.replace("ensures poll_result", "ensures " + cls + ",\n        poll_result")
    gen = once(gen,"    let capacity=decoder.capacity();","""    let ghost want=""" + goal + """;
    let ghost plan=all_continue(old(decoder).limit(),options.max_new_tokens);
    let capacity=decoder.capacity();""")
    first = "invariant calls@.len()==1+p, clear_polls(calls@),"
    gen = once(gen,first,"""invariant plan==all_continue(old(decoder).limit(),options.max_new_tokens),
            want==""" + goal + """,
            want==prefill(weights,prompt@,capacity as int,options.max_new_tokens,plan,calls@.len(),p as nat),
            calls@.len()==1+p, clear_polls(calls@),""")
    second = "invariant calls@.len()==1+prompt.len()+2*generated, clear_polls(calls@),"
    gen = once(gen,second,"""invariant plan==all_continue(old(decoder).limit(),options.max_new_tokens),
            want==""" + goal + """,
            want==emit(weights,prompt@,capacity as int,options.max_new_tokens,plan,calls@.len(),generated as nat),
            calls@.len()==1+prompt.len()+2*generated, clear_polls(calls@),""")
    gen = once(gen,"    let mut generated=0usize;","    proof {reveal(prefill);reveal(emit);}\n    let mut generated=0usize;")
    gen = once(gen,"    while p<prompt.len()\n        invariant plan","    proof {reveal(prefill);}\n    while p<prompt.len()\n        invariant plan")
    parts = gen.split(metered.POLL)
    if len(parts) != 5:
        raise ValueError("different ordinary poll sites")
    gen = parts[0]
    for idx, tail in enumerate(parts[1:]):
        before = ("", "reveal(prefill);", "reveal(emit);", "reveal(emit);")[idx]
        gen += ("let ghost pos=calls@.len(); proof {" + before
                + "continue_at(prompt@.len(),capacity as nat,options.max_new_tokens,pos);}"
                + "\n        " + metered.POLL + tail)
    original.write_text(original.read_text() + "\n" + GEN.read_text() + "\n" + prefix + gen)

    path = lib.with_name("generation.rs")
    generic = read_between((ROOT / "src/generation.rs").read_text(), "pub fn generate_checked<F:", "\n}\n\n/// Compatibility entry")
    generic = once(generic,"pub fn generate_checked<F:", "pub fn generate_observed_checked<F:")
    generic = once(generic,"options: Options, cancelled: F,", "options: Options, cancelled: F, calls:&mut Ghost<Seq<bool>>,")
    generic = once(generic, "requires crate::native_float", "requires old(calls)@.len()==0, crate::native_float")
    generic = once(generic, "ensures final(decoder)", "ensures crate::generation_verified::" + cls + ",\n        final(decoder)")
    generic = once(generic,"generation_verified::generate(", "generation_verified::generate_counted(")
    generic = once(generic,"options,cancelled)", "options,cancelled,calls)")
    path.write_text(path.read_text()+"\nverus! {\n"+generic+"\n}\n")

    path = lib.with_name("text.rs")
    generic = read_between((ROOT / "src/text.rs").read_text(),"pub fn chat_bounded_checked<F:","\n} // verus!")
    generic = generic.replace("cancelled:F)","cancelled:F,calls:&mut Ghost<Seq<bool>>)")
    generic = generic.replace("requires crate::native_float","requires old(calls)@.len()==0,crate::native_float")
    generic = generic.replace("    ensures final(decoder)", """    ensures ordinary_text(old(decoder).model_weights(),tokenizer::verified_format::system_bytes(system),
        user.spec_bytes(),old(buffers).shape(),old(decoder).limit(),limits,options.max_new_tokens,
        old(output).len() as nat,final(calls)@,result),final(decoder)""")
    for old,new in [("pub fn chat_bounded_checked<","pub fn chat_observed_checked<"),("fn run_checked<","fn run_observed_checked<"),
                    ("let result=run_checked(","let result=run_observed_checked("),("generate_checked(decoder","generate_observed_checked(decoder"),
                    ("limits,options,cancelled);","limits,options,cancelled,calls);"),("options,cancelled) {","options,cancelled,calls) {")]:
        generic = once(generic,old,new)
    path.write_text(path.read_text()+"\n"+TEXT.read_text()+"\nverus! {\n"+generic+"\n}\n")
    return lib


def extend_producer(p):
    text=p.read_text()
    text=once(text,"    trace:Ghost<Seq<(Seq<u8>,Seq<u8>,Completion)>>,",
              "    observed:Ghost<Seq<bool>>,\n    trace:Ghost<Seq<(Seq<u8>,Seq<u8>,Completion)>>,")
    text=once(text,"pub closed spec fn weights(&self)->Seq<f32>","pub closed spec fn decisions(&self)->Seq<bool>{self.observed@}\n    pub closed spec fn weights(&self)->Seq<f32>")
    text=once(text,"Ok(Self { decoder,buffers,cancelled,trace:","Ok(Self { decoder,buffers,cancelled,observed:Ghost(Seq::empty()),trace:")
    text=once(text,"    {\n        tokenizer::clear_u8(output);","    {\n        proof {self.observed=Ghost(Seq::empty());}\n        tokenizer::clear_u8(output);")
    text=once(text,"    ensures final(self).ready(),final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),",
            "    ensures actual_status(completion)==ordinary_status(old(self).weights(),old(self).shape(),request@,old(output).len() as nat,final(self).decisions()),\n        final(self).ready(),final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),")
    text=once(text,"text::chat_bounded_checked(&mut self.decoder","text::chat_observed_checked(&mut self.decoder")
    text=once(text,"},&mut self.cancelled);","},&mut self.cancelled,&mut self.observed);")
    pred=read_between(scheduled.MODEL.read_text(),"pub open spec fn predicted(","pub open spec fn returned(")
    text += "\n#[cfg(verus_keep_ghost)] use confined_inference::generation_verified as gv;\nverus!{\n"+pred+"\n}\n"+STATUS.read_text()
    p.write_text(text)


def extend_handler(boundary,scheduler,p):
    composition=boundary.with_name("composition.rs")
    text=composition.read_text()
    marker="    fn invoke(&mut self, request: &[u8], output: &mut [u8])"
    text=once(text,marker,"""    open spec fn callback_decisions(&self)->Seq<bool>{Seq::empty()}
    open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{true}
"""+marker)
    start=text.index(marker)
    idx=text.index("ensures ",start)+len("ensures ")
    text=text[:idx]+"old(self).measured(request@,final(output)@,completion,final(self).callback_decisions()),\n            "+text[idx:]
    composition.write_text(text)
    def specific(file,marker,decisions,formula,expose=False):
        s=file.read_text()
        s=once(s,marker,("    open" if expose else "    closed")+""" spec fn callback_decisions(&self)->Seq<bool>{"""+decisions+"""}
    open spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{"""+formula+"}\n"+marker)
        file.write_text(s)
    specific(p,"    closed spec fn ready(&self)->bool {","self.decisions()",
             "actual_status(c)==ordinary_status(self.weights(),self.shape(),q,o.len(),tape)",expose=True)
    checkpoint=p.with_name("checkpoint_port.rs")
    specific(checkpoint,"    closed spec fn ready(&self)->bool {self.bound()", "self.producer.decisions()",
             "crate::actual_status(c)==crate::ordinary_status(self.weights(),self.shape(),q,o.len(),tape)")
    pin=checkpoint.with_suffix("")/"registered_checkpoint.rs"
    specific(pin,"    closed spec fn ready(&self)->bool{self.pinned()", "self.model.callback_decisions()",
             "self.source().measured(q,o,c,tape)")
    with pin.open("a") as out:out.write("\npub mod recorded_producer_agreement;\n")
    shutil.copyfile(ARTICLE,pin.with_suffix("")/ARTICLE.name)
    ideal=p.with_name("ideal_private_completion.rs")
    s=ideal.read_text()
    s=once(s,"    pub invocations:Seq<","    pub decisions:Seq<bool>,\n    pub invocations:Seq<")
    s=once(s,"&&& self.claim().invocations==seq![","""&&& crate::actual_status(self.claim().end)==crate::ordinary_status(
            bf16_weights(self.claim().source),self.claim().shape,self.claim().request.skip(9),
            self.claim().generated.len(),self.claim().decisions)
        &&& self.claim().invocations==seq![""")
    s=once(s,"invocations:model.calls()","decisions:model.decisions(),invocations:model.calls()")
    ideal.write_text(s)
    events=scheduler.with_name("private_ports")/"ideal_port_events.rs"
    s=events.read_text()
    s=once(s,"impl<A:Handler> Handler for CheckedHandler<A> {","""impl<A:Handler> Handler for CheckedHandler<A> {
    closed spec fn callback_decisions(&self)->Seq<bool>{self.actual.callback_decisions()}
    closed spec fn measured(&self,q:Seq<u8>,o:Seq<u8>,c:Completion,tape:Seq<bool>)->bool{self.actual.measured(q,o,c,tape)}""")
    sched=scheduler.read_text()
    marker="    let length = encode_response(gate, response, request, completion);\n    Ok(length)"
    sched=once(sched,marker,"""    assert(handler.calls()==old(handler).calls().push((accepted.skip(9),produced,completion)));
    assert(handler.last_observed()==Some((accepted.skip(9),produced,completion)));
    assert(old(handler).allowed(accepted.skip(9),produced,completion));
    let length = encode_response(gate, response, request, completion);
    assert(composition::response_for(accepted,produced,completion,response@.take(length as int),maximum_response));
    assert(10<=length<=response@.len() && length<=maximum_response+10);
    assert(old(transport).incoming(ciphertext@)==Some(accepted));
    assert(accepted==request@ && records::request_valid(accepted,maximum_request));
    assert(exists|out:Seq<u8>,c:Completion|
        handler.calls()==old(handler).calls().push((accepted.skip(9),out,c))
        && handler.last_observed()==Some((accepted.skip(9),out,c))
        && old(handler).allowed(accepted.skip(9),out,c)
        && composition::response_for(accepted,out,c,response@.take(length as int),maximum_response));
    Ok(length)""")
    scheduler.write_text(sched)
    s=once(s,"completion:Completion, source:Ghost<A>,","completion:Completion, source:Ghost<A>,decisions:Ghost<Seq<bool>>,")
    s=once(s,"pub open spec fn valid(&self)->bool{self.source().allowed(self.input(),self.output(),self.completion())}",
           """pub closed spec fn decisions(&self)->Seq<bool>{self.decisions@}
    pub open spec fn valid(&self)->bool{self.source().allowed(self.input(),self.output(),self.completion())
        && self.source().measured(self.input(),self.output(),self.completion(),self.decisions())}""")
    s=once(s,"let w=Observation{input,output:produced,completion,source};",
           "let w=Observation{input,output:produced,completion,source,decisions:Ghost(self.actual.callback_decisions())};")
    s=once(s,"&&& final(l).log()==old(l).log().push(e) && e.permitted()",
           "&&& w.valid() && w.input()==old(self).body() && final(l).log()==old(l).log().push(e) && e.permitted()")
    events.write_text(s)
    hub=events.with_suffix("")/"shared_port_history.rs"
    s=hub.read_text()
    s += '''
verus! {
pub open spec fn recorded_for<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:ResidentPrimitives,A:Handler>(
    r:&Registry<'b,G,P,D,X,A>,g:Grant,e:Event<A>)->bool where G::Reply:SecondReply {
    let observed=r.ledger().witness(g);
    &&& observed.is_some() && observed.unwrap().valid()
    &&& e matches Event::Complete(owner,body,_,h,out,c,_) && owner==g
        && h==observed.unwrap().source() && body==observed.unwrap().input()
        && out==observed.unwrap().output() && c==observed.unwrap().completion()
}
}
'''
    s=once(s,"row.phase()==Phase::Completed && row.completed()==Some(d.returned().record@)",
           "recorded_for(old(r),self.binding(),final(r).log().last()) && row.phase()==Phase::Completed && row.completed()==Some(d.returned().record@)")
    hub.write_text(s)
    leaf=pin.with_suffix("")/"selected_private_delivery.rs"
    s=leaf.read_text()
    s=once(s,"&&& trace.len()==3 && explains(row,trace[2],selected)",
           "&&& shared::recorded_for(old(r),g,final(r).log().last())\n                &&& trace.len()==3 && explains(row,trace[2],selected)")
    leaf.write_text(s)
    obs=pin.with_suffix("")/"selected_delivery_observation.rs"
    s=obs.read_text()
    s=once(s,"==> explains(row,step.after.last(),selected)",
           "==> shared::recorded_for(before,g,step.after.last()) && explains(row,step.after.last(),selected)")
    obs.write_text(s)


def stage(work,v):
    b,s,p,_=paired.stage(work,v)
    pair_parent=json.loads((HERE/"model_answer_agreement_evidence.json").read_text())
    for src,key in [(b,"staged_boundary"),(s,"staged_scheduler"),(p,"staged_producer")]:
        if cp.tree(src.parent)!=pair_parent[key]:
            raise ValueError("different staged model agreement "+key)
    lib=extend_inference(work)
    extend_producer(p)
    extend_handler(b,s,p)
    return b,s,p,lib


PARENTS = {
    HERE/"model_answer_agreement_evidence.json": "f4b9c2d6c1cb1b5d1d7f77f83d601fec4b8c046c06dfc2df71779efc358b4595",
    HERE/"producer_status_evidence.json": "5edb4a3160040a5af0fdeba5075af6ecabcb8aecda3986b6b651587bf089e3e9",
    ROOT/"proof/model-decoder/generation_poll_budget_evidence.json": "e3e5944596827e20572edc2d6c3fb9fd04e950d84e4939342210c2420a78f076",
}
VECTORS = HERE/"recorded_producer_agreement_vectors.rs"
MODULE = "checkpoint_port::registered_checkpoint::recorded_producer_agreement"


def prerequisites(v):
    for receipt,digest in PARENTS.items():
        scheduled.fixed.check_hash(receipt,digest)
        data=json.loads(receipt.read_text())
        for name,sha in data["inputs_sha256"].items():
            scheduled.fixed.check_hash(ROOT/name,sha)
        for name,sha in data["tools_sha256"].items():
            scheduled.fixed.check_hash(v.parent/name,sha)


def controls(w,v,b,s,p,lib):
    inference=scheduled.fixed.arguments(v,w)["inference"]
    producer=[f for f in paired.real.flags(w,v) if f!="--no-cheating"]
    scheduler=cp.events.flags(w,v)
    events=s.with_name("private_ports")/"ideal_port_events.rs"
    product=p.with_name("checkpoint_port")/"registered_checkpoint"/ARTICLE.name
    checks=[
        ("record the opposite callback return",inference,lib,lib.with_name("generation_verified.rs"),
         "generation_verified","recorded_poll","*calls=Ghost(calls@.push(b))","*calls=Ghost(calls@.push(!b))"),
        ("discard an actual cancellation",producer,p,p,"","run","}else{gv::Verdict::Cancelled}","}else{gv::Verdict::Rejected}"),
        ("retain a prior handler tape",scheduler,s,events,"private_ports::ideal_port_events","invoke",
         "decisions:Ghost(self.actual.callback_decisions())","decisions:Ghost(source@.callback_decisions())"),
        ("retain an empty ideal tape",producer,p,p.with_name("ideal_private_completion.rs"),"ideal_private_completion","submit",
         "decisions:model.decisions(),invocations:model.calls()","decisions:Seq::empty(),invocations:model.calls()"),
        ("infer equality across different observed decisions",producer,p,product,MODULE,"deliver",
         "&& observed.unwrap().decisions()==pending.claim().decisions ==>","==>"),
        ("ignore actual output capacity",producer,p,product,MODULE,"deliver",
         " && out.len()==claim.generated.len()",""),
    ]
    results={}
    for name,flags,entry,target,module,method,before,after in checks:
        mode=["--verify-only-module",module] if module else ["--verify-root"]
        results[name]=scheduled.scheduled.rejection(w,entry,target,[*flags,*mode,"--verify-function","*"+method],before,after)
    return results


def runtime(w,v,weights,b,s,p,lib):
    native=w/"native-ordinary"
    native.mkdir(exist_ok=True)
    # Use the erased rlibs from the same strict Verus run. The inference export
    # is optimized for these executions over the full pinned checkpoint.
    names=["confined_producer","confined_inference","confined_boundary"]
    flags=["rustc","--edition=2021","-C","opt-level=2","-L",f"dependency={v.parent}","-L",f"dependency={w}"]
    for name in names:
        flags.extend(["--extern",f"{name}={w}/lib{name}.rlib"])
    binary=native/"ordinary-vectors"
    cp.capture([*flags,VECTORS,"-o",binary],w)
    with weights.open("rb") as stream:
        sha=hashlib.file_digest(stream,"sha256").hexdigest()
    if sha!=scheduled.fixed.EXPECTED_MODEL:
        raise ValueError("different packed model")
    _,out=cp.capture([binary,weights],w)
    expected="8 independent closure pairs: Hello in 15 polls, online cancellation on polls 1/7/15, rejection after 15 or zero polls"
    if out.strip()!=expected:raise ValueError(out)
    return {"checkpoint_sha256":sha,"ordinary_invocation_pairs":8,"success_polls":15,"observed_cancellation_polls":[1,7,15],
            "success_record_hex":(b"\x02true-ID!\x00Hello").hex(),"cancelled_record_hex":(b"\x02true-ID!\x02").hex(),
            "rejected_record_hex":(b"\x02true-ID!\x01").hex()}


def check(w,v,weights):
    prerequisites(v)
    b,s,p,lib=stage(w,v)
    flags=scheduled.fixed.arguments(v,w)
    counts={}
    for name,entry in [("std",ROOT/"proof/stdlib/src/lib.rs"),("inference",lib)]:
        strict=["--no-cheating","-C","opt-level=2"] if name!="std" else []
        counts[name]=cp.strict([*flags[name],*strict,"--compile","--export",w/(name+".vir"),"--out-dir",w,entry],w)
    counts["boundary"]=paired.boundary(w,v,b)
    counts["scheduler"]=cp.strict([*cp.events.flags(w,v),"--no-cheating","--compile","--export",w/"events.vir",s],w)
    counts["joint_environment"]=paired.real.joint(w,v)
    counts["producer_and_product"]=cp.strict([*paired.real.flags(w,v),"--compile",p],w)
    negatives=controls(w,v,b,s,p,lib)
    live=runtime(w,v,weights,b,s,p,lib)
    files=[Path(__file__).resolve(),GEN,TEXT,STATUS,ARTICLE,VECTORS,Path(paired.__file__),Path(scheduled.__file__),
           Path(metered.__file__),ROOT/"src/generation_verified.rs",ROOT/"src/generation.rs",ROOT/"src/text.rs",
           ROOT/"tee/producer/src/lib.rs",ROOT/"tee/boundary/src/composition.rs"]
    return {"parents_sha256":{str(n.relative_to(ROOT)):h for n,h in PARENTS.items()},
            "inputs_sha256":{str(x.relative_to(ROOT)):paired.ideal.sha(x) for x in files},
            "tools_sha256":{n:paired.ideal.sha(v.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")},
            "staged_boundary":cp.tree(b.parent),"staged_scheduler":cp.tree(s.parent),"staged_producer":cp.tree(p.parent),
            "staged_model_sha256":{n:paired.ideal.sha(lib.with_name(n)) for n in ("lib.rs","generation_verified.rs","generation.rs","text.rs")},
            "verified":counts,"semantic_controls":negatives,"erased":live}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--weights",type=Path,required=True)
    a=ap.parse_args()
    if not a.verus:ap.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="recorded-producer-agreement-") as tmp:
        result=check(Path(tmp),a.verus.resolve(),a.weights.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
