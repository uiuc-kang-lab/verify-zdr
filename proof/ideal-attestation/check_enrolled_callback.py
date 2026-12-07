#!/usr/bin/env python3
"""Couple independent per-enrollment readers through the registered real and ideal private records."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import check_recorded_producer_agreement as prev

ROOT,HERE,cp,once=prev.ROOT,prev.HERE,prev.cp,prev.once
GEN=HERE/"enrolled_callback_generation.rs"
TEXT=HERE/"enrolled_callback_text.rs"
PORT=HERE/"enrolled_callback_port.rs"
PRODUCT=HERE/"enrolled_callback.rs"
VECTORS=HERE/"enrolled_callback_vectors.rs"
PARENT=HERE/"recorded_producer_agreement_evidence.json"
PIN="fdf3e50457f76f110875c5fd953798eccce7a5ceca0a0865aeef7e845dfb2a2d"


def generic(lib):
    g=lib.with_name("generation_verified.rs");src=g.read_text()
    anchor="if clear_polls(seen) {\n        &&& generation_decision"
    new="stopped_prefix(generation_decision(weights,prompt,limit,out,logits,maximum,all_continue(limit,maximum),0).1,seen) && "+anchor
    src=once(src,anchor,new)
    at=src.index("fn run_counted<");body=src[at:]
    anchor="continue_at(prompt@.len(),capacity as nat,options.max_new_tokens,pos);"
    pieces=body.split(anchor)
    if len(pieces)!=5:raise ValueError("different ordinary production polls")
    floor=[
        "cut_prefill(old(decoder).model_weights(),prompt@,capacity as int,options.max_new_tokens,plan,1,0);",
        "cut_prefill(weights,prompt@,capacity as int,options.max_new_tokens,plan,pos+1,p as nat+1);",
        "cut_emit(weights,prompt@,capacity as int,options.max_new_tokens,plan,pos+2,generated as nat+1);",
        "cut_emit(weights,prompt@,capacity as int,options.max_new_tokens,plan,pos+1,generated as nat);",
    ]
    body=pieces[0]+"".join(anchor+call+tail for call,tail in zip(floor,pieces[1:]))
    g.write_text(src[:at]+body)
    t=lib.with_name("text.rs");src=t.read_text()
    anchor="if gv::clear_polls(seen) {\n        text_decision"
    new="gv::stopped_prefix(text_decision(weights,system,user,shape,limit,limits,maximum,out,gv::all_continue(limit,maximum),0).1,seen) && "+anchor
    t.write_text(once(src,anchor,new))


def model(p):
    # Preserve the unrestricted FnMut path. The enrolled branch uses the
    # predecessor's source-checked specialization of the very same four polls.
    for target in [p,p.with_name("startup.rs"),p.with_name("checkpoint_port.rs"),
                   p.with_name("checkpoint_port")/"registered_checkpoint.rs",p.with_name("ideal_private_completion.rs")]:
        src=target.read_text()
        if "cancelled:F" not in src:raise ValueError("changed callback argument in "+str(target))
        target.write_text(src.replace("cancelled:F","cancelled:crate::enrolled_callback_port::Callback<F>"))
    shutil.copyfile(PORT,p.with_name(PORT.name))
    src=p.read_text()+"\npub mod enrolled_callback_port;\n"
    fn="crate::enrolled_callback_port::"
    src=once(src,"    observed:Ghost<Seq<bool>>,","    missing:bool,\n    observed:Ghost<Seq<bool>>,")
    src=once(src,"decoder,buffers,cancelled,observed:Ghost","decoder,buffers,cancelled,missing:false,observed:Ghost")
    src=once(src,"    pub closed spec fn decisions",'''    pub closed spec fn enrollment(&self)->Option<crate::enrolled_callback_port::Profile>{self.cancelled.enrollment()}
    pub closed spec fn missing(&self)->bool{self.missing}
    pub fn exhausted(&self)->(b:bool) ensures b==self.missing(),{self.missing}
    pub closed spec fn decisions''')
    src=once(src,"&& p.weights()==confined_inference::decoder::bf16_weights(weights@)","&& p.enrollment()==cancelled.enrollment() && p.weights()==confined_inference::decoder::bf16_weights(weights@)")
    src=once(src,"ensures actual_status(completion)==",'''ensures final(self).enrollment()==old(self).enrollment(),
        crate::enrolled_callback_port::governed(old(self).weights(),old(self).shape(),request@,old(output).len() as nat,old(self).enrollment(),final(self).decisions(),completion),
        (final(self).enrollment() matches Some((_,_,word)) ==> final(self).missing()==(final(self).decisions().len()>word.len())),
        actual_status(completion)==''')
    src=once(src,"        proof {self.observed=Ghost(Seq::empty());}","""        let ghost weights=self.weights();let ghost shape=self.shape();let ghost cap=output@.len();
        if let crate::enrolled_callback_port::Callback::Enrolled(e)=&self.cancelled {
            proof {crate::enrolled_callback_port::cut_producer(weights,shape,request@,cap,e.profile().2);
                crate::enrolled_callback_port::relation(e.profile().2,crate::enrolled_callback_port::baseline(weights,shape,request@,cap));
                assert(crate::enrolled_callback_port::booleans(crate::enrolled_callback_port::raw(e.profile().2,0)) =~= Seq::empty());}
        }
        self.missing=false;proof {self.observed=Ghost(Seq::empty());}""")
    start=src.index("        let result=text::chat_observed_checked")
    end=src.index("        match result",start)
    arg=src[start:end].strip().removeprefix("let result=text::chat_observed_checked(").removesuffix(",&mut self.cancelled,&mut self.observed);")
    assert arg.endswith("generation::Options { max_new_tokens:maximum }")
    src=src[:start]+'''        let result=match &mut self.cancelled {
            crate::enrolled_callback_port::Callback::Ordinary(f)=>text::chat_observed_checked('''+arg+''',f,&mut self.observed),
            crate::enrolled_callback_port::Callback::Enrolled(e)=>{
                let ghost word=e.profile().2;
                let mut port=confined_inference::scheduled_external_polls::Polls::new(e.open());
                let r=text::chat_scheduled_checked('''+arg+''',&mut port);
                self.missing=port.exhausted();
                proof {
                    crate::enrolled_callback_port::describe(&port,word);
                    self.observed=Ghost(crate::enrolled_callback_port::booleans(port.seen()));
                    let d=predicted(weights,shape,request@,cap,word,0);
                    assert(d==(text::text_result(r,port.state()),port.issued().len()));
                    assert(d.1==self.observed@.len());
                    assert(self.missing==(self.observed@.len()>word.len())) by {
                        if self.observed@.len()>word.len() {
                            let i=word.len() as int;
                            assert(port.seen()[i].is_none());
                            port.describe();
                        }
                    }
                }
                r
            },
        };
'''+src[end:]
    src=once(src,"{actual_status(c)==ordinary_status(self.weights(),self.shape(),q,o.len(),tape)}",
             "{actual_status(c)==ordinary_status(self.weights(),self.shape(),q,o.len(),tape) && "+fn+"governed(self.weights(),self.shape(),q,o.len(),self.enrollment(),tape,c)}")
    src=once(src,"ensures final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),",
             "ensures (final(self).enrollment() matches Some((_,_,w)) ==> final(self).missing()==(final(self).decisions().len()>w.len())),final(self).enrollment()==old(self).enrollment(),final(self).weights()==old(self).weights(),final(self).shape()==old(self).shape(),")
    p.write_text(src)
    target=p.with_name("startup.rs");src=target.read_text()
    target.write_text(once(src,"&& p.shape()==buffers.shape()","&& p.enrollment()==cancelled.enrollment() && p.shape()==buffers.shape()"))
    target=p.with_name("checkpoint_port.rs");src=target.read_text()
    src=once(src,"    pub closed spec fn weights(&self)->Seq<f32>{self.producer.weights()}",
             "    pub closed spec fn enrollment(&self)->Option<"+fn+"Profile>{self.producer.enrollment()}\n    pub closed spec fn weights(&self)->Seq<f32>{self.producer.weights()}")
    src=once(src,"{crate::actual_status(c)==crate::ordinary_status(self.weights(),self.shape(),q,o.len(),tape)}",
             "{crate::actual_status(c)==crate::ordinary_status(self.weights(),self.shape(),q,o.len(),tape) && "+fn+"governed(self.weights(),self.shape(),q,o.len(),self.enrollment(),tape,c)}")
    src=once(src,"&&& model.ready() && model.bound() && model.loaded()==*loaded","&&& model.enrollment()==cancelled.enrollment() && model.ready() && model.bound() && model.loaded()==*loaded")
    target.write_text(src)
    target=p.with_name("ideal_private_completion.rs");src=target.read_text()
    src=once(src,"    pub decisions:Seq<bool>,","    pub enrollment:Option<"+fn+"Profile>,\n    pub decisions:Seq<bool>,")
    src=once(src,"&&& crate::actual_status(self.claim().end)==","""&&& crate::enrolled_callback_port::governed(bf16_weights(self.claim().source),self.claim().shape,
            self.claim().request.skip(9),self.claim().generated.len(),self.claim().enrollment,self.claim().decisions,self.claim().end)
        &&& crate::actual_status(self.claim().end)==""")
    src=once(src,"&& p.claim().source==checkpoint.bytes()","&& p.claim().enrollment==cancelled.enrollment() && p.claim().source==checkpoint.bytes()")
    src=once(src,"decisions:model.decisions(),invocations:model.calls()","enrollment:prior.enrollment(),decisions:model.decisions(),invocations:model.calls()")
    target.write_text(src)
    pin=p.with_name("checkpoint_port")/"registered_checkpoint.rs"
    with pin.open("a") as f:f.write("\npub mod enrolled_callback;\n")
    shutil.copyfile(PRODUCT,pin.with_suffix("")/PRODUCT.name)


def stage(w,v):
    prev.scheduled.fixed.check_hash(PARENT,PIN)
    parent=json.loads(PARENT.read_text())
    for name,sha in parent["inputs_sha256"].items():prev.scheduled.fixed.check_hash(ROOT/name,sha)
    for name,sha in parent["tools_sha256"].items():prev.scheduled.fixed.check_hash(v.parent/name,sha)
    prev.prerequisites(v)
    b,s,p,l=prev.stage(w,v)
    for file,key in [(b,"staged_boundary"),(s,"staged_scheduler"),(p,"staged_producer")]:
        if cp.tree(file.parent)!=parent[key]:raise ValueError("different parent "+key)
    for name,sha in parent["staged_model_sha256"].items():prev.scheduled.fixed.check_hash(l.with_name(name),sha)
    for name,source in [("generation_verified.rs",GEN),("text.rs",TEXT)]:
        with l.with_name(name).open("a") as f:f.write("\n"+source.read_text())
    generic(l)
    model(p)
    return b,s,p,l


def controls(w,v,p,l):
    inference=prev.scheduled.fixed.arguments(v,w)["inference"]
    producer=[x for x in prev.paired.real.flags(w,v) if x!="--no-cheating"]
    port=p.with_name(PORT.name)
    product=p.with_name("checkpoint_port")/"registered_checkpoint"/PRODUCT.name
    target_module="checkpoint_port::registered_checkpoint::enrolled_callback"
    checks=[
        ("read one decision after the natural endpoint",inference,l,l.with_name("generation_verified.rs"),"generation_verified","cut_generation",
         "if i>=end {None}","if i>end {None}"),
        ("claim the last natural poll cannot cancel",inference,l,l.with_name("generation_verified.rs"),"generation_verified","run_counted",
         "0<seen.len()<=n && seen.last()","0<seen.len()<n && seen.last()"),
        ("discard a missing poll from the source view",producer,p,port,"enrolled_callback_port","describe",
         "|i:int|r[i]!=Some(false)","|i:int|r[i]==Some(true)"),
        ("issue an extra enrollment decision",producer,p,port,"enrolled_callback_port","issue",
         "word.extend_from_slice(&self.word);","word.extend_from_slice(&self.word);word.push(false);"),
        ("encode after a missing required decision",producer,p,port,"enrolled_callback_port","guarded_record",
         "if p.exhausted(){gate.fail();return None;}","if false{gate.fail();return None;}"),
        ("misreport whether the source was exhausted",producer,p,p,"","run",
         "self.missing=port.exhausted();","self.missing=!port.exhausted();"),
        ("couple different enrolled policies",producer,p,product,target_module,"deliver",
         " && h.source().enrollment()==claim.enrollment",""),
        ("let one callback disobey the common adaptive rule",producer,p,product,target_module,"adaptive",
         "&& port::follows_policy(supply.2,pending.claim().decisions) ==>","==>"),
        ("waive the ideal callback's local authorization",producer,p,product,target_module,"authorized",
         "&& port::locally_authorized(supply.2,pending.claim().decisions) ==>","==>"),
    ]
    results={}
    for label,flags,entry,file,module,method,old,new in checks:
        mode=["--verify-only-module",module] if module else ["--verify-root"]
        results[label]=prev.scheduled.scheduled.rejection(w,entry,file,[*flags,*mode,"--verify-function","*"+method],old,new)
    return results


def runtime(w,v,weights):
    # The vectors execute the exact verified product rlibs.
    import hashlib
    with weights.open("rb") as f:h=hashlib.file_digest(f,"sha256").hexdigest()
    if h!=prev.scheduled.fixed.EXPECTED_MODEL:raise ValueError("different packed checkpoint")
    flags=["rustc","--edition=2021","-C","opt-level=2","-L",f"dependency={v.parent}","-L",f"dependency={w}"]
    for name in ("confined_boundary","confined_producer","confined_inference"):
        flags.extend(["--extern",f"{name}={w}/lib{name}.rlib"])
    exe=w/"enrolled-vectors"
    cp.capture([*flags,VECTORS,"-o",exe],w)
    line=cp.capture([exe,weights],w)[1].strip()
    expected="7 shared-enrollment triples: exact and excess supply, early cancellation, missing third and fifteenth decisions, rendering and preflight rejection"
    if line!=expected:raise ValueError(line)
    return {"checkpoint_sha256":h,"enrolled_pairs_with_ordinary_control":7,"guarded_record_runs":3,
            "success_body":"Hello","natural_attempts":15,"explicit_cancellation_attempt":3,"exhaustion_attempts":[3,15]}


def check(w,v,weights):
    b,s,p,l=stage(w,v)
    flags=prev.scheduled.fixed.arguments(v,w)
    verified={}
    for name,entry in [("std",ROOT/"proof/stdlib/src/lib.rs"),("inference",l)]:
        full=["--no-cheating","-C","opt-level=2"] if name!="std" else []
        verified[name]=cp.strict([*flags[name],*full,"--compile","--export",w/(name+".vir"),"--out-dir",w,entry],w)
    verified["boundary"]=prev.paired.boundary(w,v,b)
    verified["scheduler"]=cp.strict([*cp.events.flags(w,v),"--no-cheating","--compile","--export",w/"events.vir",s],w)
    verified["joint_environment"]=prev.paired.real.joint(w,v)
    verified["producer_and_product"]=cp.strict([*prev.paired.real.flags(w,v),"--compile",p],w)
    negative=controls(w,v,p,l)
    live=runtime(w,v,weights)
    files=[Path(__file__).resolve(),GEN,TEXT,PORT,PRODUCT,VECTORS,Path(prev.__file__),prev.scheduled.GEN,
           prev.metered.ARTICLE,prev.GEN,prev.TEXT,prev.STATUS,prev.ARTICLE]
    return {"parents_sha256":{str(PARENT.relative_to(ROOT)):PIN},
            "inputs_sha256":{str(x.relative_to(ROOT)):prev.paired.ideal.sha(x) for x in files},
            "tools_sha256":{n:prev.paired.ideal.sha(v.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")},
            "staged_boundary":cp.tree(b.parent),"staged_scheduler":cp.tree(s.parent),"staged_producer":cp.tree(p.parent),
            "staged_model_sha256":{n:prev.paired.ideal.sha(l.with_name(n)) for n in ("lib.rs","generation_verified.rs","generation.rs","text.rs")},
            "verified":verified,"semantic_controls":negative,"erased":live}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--weights",type=Path,required=True)
    a=ap.parse_args()
    if not a.verus:ap.error("source scripts/env.sh or provide --verus")
    with tempfile.TemporaryDirectory(prefix="enrolled-callback-") as tmp:
        result=check(Path(tmp),a.verus.resolve(),a.weights.resolve())
    print(json.dumps(result,indent=2,sort_keys=True))
