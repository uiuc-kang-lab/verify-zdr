"""Verify local public-model evaluation after a flushed class-miss key release."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_application_scheduler import check_hash
from check_executable_observer import capture, sha, strict
from check_external_continuation import pins as external_pins, stage_external

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
EXPECTED_MODEL="a74093f6d736652f709bbfd39c436c32601125d56c674215a4b67153cf1805e9"


def section(source,start,end):
    if source.count(start)!=1 or source.count(end)!=1:
        raise ValueError("changed specialization boundary: "+start)
    return start+source.split(start,1)[1].split(end,1)[0]


def specialize(work,lib):
    # Keep every original generic function. Append copies with just the
    # private callback field and its four polls specialized to a public bit.
    # The generic Producer is executed independently by the erased comparison.
    verification=work/"model"
    shutil.copytree(ROOT/"src",verification/"src")
    (verification/"models").symlink_to(ROOT/"models",target_is_directory=True)
    def callback(s):
        s=re.sub(r"<F:\s*FnMut\(\)\s*->\s*bool>","",s)
        s=re.sub(r"forall\|f:F\| f.requires\(\(\)\),","",s)
        return re.sub(r"cancelled:\s*F\b","cancelled:bool",s)
    def status(c,reason):
        return c.replace("    ensures ","    ensures result matches Ok(c) ==> (c.stop_reason=="+reason+")==cancelled,\n        ")
    def append(path,chunk):
        path.write_text(path.read_text()+"\nverus! {\n"+chunk+"\n}\n")
    gen=verification/"src/generation_verified.rs"
    c=section(gen.read_text(),"pub fn generate<F:", "/// Every greedy prefix is stable")
    if c.count("if cancelled()")!=4: raise ValueError("different production poll count")
    c=callback(c).replace("pub fn generate(","pub fn generate_public(").replace("fn run(","fn run_public(")
    c=c.replace("let result=run(","let result=run_public(").replace("cancelled:&mut F","cancelled:bool").replace("options,&mut cancelled)","options,cancelled)")
    append(gen,status(c.replace("if cancelled()","if cancelled"),"StopReason::Cancelled"))
    gen=verification/"src/generation.rs"
    c=section(gen.read_text(),"pub fn generate_checked<F:", "\n}\n\n/// Compatibility entry")
    append(gen,status(callback(c),"StopReason::Cancelled").replace("generate_checked(","generate_public_checked(").replace("generation_verified::generate(","generation_verified::generate_public("))
    t=verification/"src/text.rs"
    c=t.read_text().split("pub fn chat_bounded_checked<F:",1)[1].split("} // verus!",1)[0]
    c=callback("pub fn chat_bounded_checked<F:"+c)
    append(t,status(c,"generation::StopReason::Cancelled").replace("chat_bounded_checked(","chat_public_checked(").replace("run_checked(","run_public_checked(").replace("generation::generate_checked(","generation::generate_public_checked("))
    original=lib.read_text()
    decl=section(original,"pub struct Producer<","pub open spec fn limits()")
    methods=section(original,"impl<'a,F:FnMut()->bool> Producer","/// The concrete producer's successful")
    c=decl+methods
    c=c.replace(",F:FnMut()->bool","").replace("Producer<'a,F>","PublicProducer<'a>").replace("struct Producer<","struct PublicProducer<")
    c=c.replace(",forall|f:F| f.requires(())","").replace(" && forall|f:F| f.requires(())","")
    c=c.replace("cancelled:F","cancelled:bool").replace("text::chat_bounded_checked(","text::chat_public_checked(").replace("&mut self.cancelled","self.cancelled")
    c=c.replace("Ok(p)=>p.ready()","Ok(p)=>p.event()==cancelled && p.ready()")
    c=c.replace("ensures final(self).ready(),final(self).weights()", "ensures status_matches(old(self).event(),completion),final(self).event()==old(self).event(),\n            final(self).ready(),final(self).weights()")
    append(lib,c)
    return verification/"src/lib.rs"


def stage(work):
    proof=HERE/"external_continuation_evidence.json"
    check_hash(proof,"b3f133c60772a5c93d23b9c05b83a5a02ef451518ac5ba07612be6f35e3a4e99")
    receipt=json.loads(proof.read_bytes())
    for name in ("check_external_continuation.py","external_continuation.rs"):
        source=HERE/name
        check_hash(source,receipt["inputs_sha256"][str(source.relative_to(ROOT))])
    root=stage_external(work)
    for path in root.parent.glob("*.rs"):
        check_hash(path,receipt["staged_scheduler_sha256"][path.name])
    packet=(HERE/"external_continuation.rs").read_text()
    source=root.read_text()
    if not source.endswith(packet):
        raise ValueError("different external continuation")
    specialized=packet.replace("use confined_boundary::{effects::measured_prelude::owned::{ExternalGrant,Label},\n    handshake::Session, noise_nk::{Primitives as Aead,Secret}};", "use confined_boundary::noise_nk::{Primitives as Aead,Secret};")
    specialized=specialized.replace("pub struct Assignment {pub context:usize,pub owner:Label,pub session:Session}","pub struct Assignment {pub context:usize}")
    start=specialized.index("    // Consumes the only continuation")
    end=specialized.index("\n}\n\npub struct ExternalWriter",start)
    specialized=specialized[:start]+specialized[end:]
    if re.search(r"ExternalGrant|Label|pub session:Session",specialized):
        raise ValueError("registered private capability in public continuation")
    root.write_text(source[:-len(packet)]+specialized+(HERE/"public_external.rs").read_text())
    producer=work/"producer"
    shutil.copytree(ROOT/"tee/producer/src",producer)
    lib=producer/"lib.rs"
    inference=specialize(work,lib)
    lib.write_text(lib.read_text()+"\n"+(HERE/"public_external_producer.rs").read_text())
    return root,lib,inference


def arguments(verus,exports):
    base=[verus,"--crate-type","lib","--num-threads","1","--rlimit","60","--triggers-mode","silent","-L",f"dependency={exports}"]
    def imported(name,short):
        return ["--import",f"{name}={exports}/{short}.vir","--extern",f"{name}={exports}/lib{name}.rlib"]
    std=imported("tokenizer_std_specs","std")
    inference=imported("confined_inference","inference")
    boundary=imported("confined_boundary","boundary")
    producer=imported("confined_producer","producer")
    return {
        "std":[*base,"--crate-name","tokenizer_std_specs"],
        "inference":[*base,"--crate-name","confined_inference","--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"',*std],
        "boundary":[*base,"--crate-name","confined_boundary"],
        "producer":[*base,"--crate-name","confined_producer",*std,*inference,*boundary],
        "packet":[*base,"--crate-name","public_external",*std,*inference,*boundary,*producer],
    }

RUNTIME="public model verified; 2048-token context-limit completion, cancellation, bad UTF-8, bad tag, bad envelope, failed flush, wrong receipt"


def runtime(work,verus,rustc,root,producer,inference_source,weights):
    native=work/"native";native.mkdir()
    dep=["-L",f"dependency={verus.parent}","-L",f"dependency={native}"]
    common=[rustc,"--edition=2021","-C","opt-level=1",*dep,"--extern",f"vstd={verus.parent}/libvstd.rlib"]
    def external(name):return ["--extern",f"{name}={native}/lib{name}.rlib"]
    boundary="confined_boundary";inference="confined_inference";prod="confined_producer"
    for name,source,flags in ((boundary,ROOT/"tee/boundary/src/lib.rs",[]),
            (inference,inference_source,["--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"']),
            (prod,producer,[*external(boundary),*external(inference)])):
        capture([*common,"--crate-name",name,"--crate-type","rlib","--out-dir",native,*flags,source],work)
    vectors=HERE/"public_external_vectors.rs"
    def execute(label,entry):
        capture([*common,"--crate-name","public_external","--crate-type","rlib","--out-dir",native,
                 *external(boundary),*external(inference),*external(prod),entry],work)
        binary=native/("vectors-"+label)
        capture([*common,*external(boundary),*external(inference),*external("public_external"),vectors,"-o",binary],work)
        _,output=capture([binary,weights,EXPECTED_MODEL],work)
        if output.strip()!=RUNTIME: raise ValueError("unexpected "+label+" runtime coverage: "+output)
        return output.strip()
    # Keep the stage containing the proof intact. Both binaries use the same
    # publicly hashed weights, scheduler/input vectors, buffer sizes and receipt.
    generic=root.with_name("public_external_generic.rs")
    source=root.read_text()
    generic.write_text(source.replace("PublicProducer as Producer","Producer")
        .replace("cache,buffers,cancel)","cache,buffers,move || cancel)")
        .replace("producer.invoke_public(","producer.invoke("))
    runs={label:execute(label,entry) for label,entry in (("specialized",root),("original_generic_producer",generic))}
    for typ in ("ExternalReady","PublicAnswer","ExternalWriter","ExternalReceipt"):
        bad=native/(typ+"_reuse.rs")
        bad.write_text(f"use public_external::{typ};\npub fn duplicate(x:{typ})->({typ},{typ}) {{(x,x)}}\n")
        status,log=capture([*common,"--crate-type","lib",*external("public_external"),bad,"--out-dir",native],work,ok=False)
        if not status or "error[E0382]: use of moved value" not in log:
            raise ValueError("expected move rejection for "+typ+"\n"+log)
    runs["rust_move_rejections"]=["ExternalReady","PublicAnswer","ExternalWriter","ExternalReceipt"]
    return runs


CONTROLS={
    "ignore_public_model_digest":("checked","if !confined_boundary::same_digest(&actual,&expected)","if false"),
    "open_with_response_key":("answer_public","primitive.import(&self.material.receive)","primitive.import(&self.material.send)"),
    "invert_public_cancellation":("answer_public","cache,buffers,cancel)","cache,buffers,!cancel)"),
    "replace_authenticated_request_body":("answer_public","producer.invoke_public(&plain[9..]","producer.invoke_public(&plain[..0]"),
    "seal_status_and_id_only":("answer_public","primitive.seal(&tx,0,&empty,record,&mut encrypted)","primitive.seal(&tx,0,&empty,&record[..10],&mut encrypted)"),
}


def negatives(work,root,base):
    source=root.read_text()
    report={}
    for name,(method,old,new) in CONTROLS.items():
        if source.count(old)!=1: raise ValueError("unexpected mutation site: "+name)
        root.write_text(source.replace(old,new))
        try:
            status,log=capture([*base,"--verify-root","--verify-function","*"+method,root],work,ok=False)
        finally:
            root.write_text(source)
        d=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",log,re.M)
        pos=source.index(old)
        start=source.rfind("    pub fn "+method,0,pos)
        end=source.find("\n    }",pos)
        lo=source.count("\n",0,start)+1; hi=source.count("\n",0,end)+2
        loc=re.findall(r"^error: (?:postcondition not satisfied|precondition not satisfied|assertion failed)\n\s*--> [^\n]*"+re.escape(root.name)+r":(\d+):\d+",log,re.M)
        if (not status or not d or not any(lo<=int(n)<=hi for n in loc)
            or not re.search(r"verification results:: \d+ verified, 1 errors? \(partial verification",log)
            or re.search(r"error\[E|timeout|timed out|rlimit|resource limit|internal error",log,re.I)):
            raise ValueError("expected semantic rejection for "+name+"\n"+log)
        report[name]=d[1]
    return report


def pinned_inputs():
    game=external_pins()
    o=ROOT/"proof/ideal-attestation/owned-evidence.json"
    upstream=json.loads(o.read_bytes())["repository_inputs"]
    paths=[ROOT/"proof/stdlib/src/lib.rs"]
    for folder,pattern in (("src","*.rs"),("tee/producer/src","*.rs"),("tee/boundary/src","*.rs"),("models/tokenizer","*.bin")):
        paths.extend(sorted((ROOT/folder).rglob(pattern)))
    for path in paths:
        check_hash(path,upstream[str(path.relative_to(ROOT))])
    model=ROOT/"assurance/evidence/encrypted-model-9a01ad8.json"
    if json.loads(model.read_bytes())["model"]["sha256"]!=EXPECTED_MODEL:raise ValueError("different public fixture")
    return game


def check(work,verus,rustc,weights):
    game=pinned_inputs()
    root,producer,inference=stage(work)
    exports=work/"exports";exports.mkdir();a=arguments(verus,exports)
    counts={}
    for name,entry in (("std",ROOT/"proof/stdlib/src/lib.rs"),("inference",inference),("boundary",ROOT/"tee/boundary/src/lib.rs"),("producer",producer)):
        flags=[] if name=="std" else ["--no-cheating"]
        counts[name]=strict([*a[name],*flags,"--compile","--export",exports/(name+".vir"),"--out-dir",exports,entry],work)
    counts["packet"]=strict([*a["packet"],"--no-cheating",root],work)
    if counts!={"std":0,"inference":427,"boundary":682,"producer":20,"packet":189}:
        raise ValueError("incomplete verified dependency chain")
    result=negatives(work,root,a["packet"])
    sources=[HERE/"check_public_external.py",HERE/"public_external.rs",HERE/"public_external_producer.rs",HERE/"public_external_vectors.rs",
        HERE/"external_continuation_evidence.json",ROOT/"proof/ideal-attestation/owned-evidence.json",ROOT/"assurance/evidence/encrypted-model-9a01ad8.json"]
    modified=[producer,*(inference.parent/n for n in ["generation_verified.rs","generation.rs","text.rs"])]
    stages={str(p.relative_to(work)):sha(p) for p in [*sorted(root.parent.glob("*.rs")),*modified]}
    return {"verified":counts,"generated_game_sha256":game,"public_checkpoint_sha256":EXPECTED_MODEL,
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in sources},"staged_sha256":stages,
        "semantic_controls":result,"runtime":runtime(work,verus,rustc,root,producer,inference,weights),
        "tool_sha256":{n:sha(verus.parent/n) for n in ("verus","rust_verify","vstd.vir","z3")}}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--weights",type=Path,required=True)
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--rustc",default="rustc")
    args=ap.parse_args()
    if not args.verus: ap.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(Path(temp),args.verus.resolve(),args.rustc,args.weights.resolve()),sort_keys=True,indent=2))
