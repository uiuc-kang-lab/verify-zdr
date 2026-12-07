"""Invoke the certified application handler on the custody route's decrypted and granted request."""
import argparse
import json
from pathlib import Path
import shutil
import tempfile

import check_join as joined

HERE=joined.HERE
RECORD=HERE/"join-evidence.json"
PRODUCER=HERE.parent/"shared-responder-v2/owned_records.rs"
PRODUCER_SHA="e15d039c7603de82c56dade15e591353d605c7398e6e4a9c4a6eee1eb840ab6b"
sha=joined.sha
replace=joined.old.graph.replace


def stage(work,graph):
    if sha(RECORD)!="f0f447ff59e0620128fa4340aa3bc40dcc0e64eb71cdff82062e750854e379d8" or sha(PRODUCER)!=PRODUCER_SHA:
        raise ValueError("different joined scheduler or registered handler")
    entry,flags=joined.stage(work,graph)
    rec=json.loads(RECORD.read_bytes())
    if sha(entry)!=rec["staged_approved_first_sha256"] or any(sha(HERE/n)!=v for n,v in rec["source_sha256"].items()):
        raise ValueError("different qualified joined driver")
    shutil.copyfile(PRODUCER,work/"owned_records.rs")
    entry.write_text(entry.read_text()+"\npub mod owned_records;\n")
    worker=graph/"applications/combined/selected_producer.rs"
    if sha(worker)!="df7b69edcfc93c2ee46e5d187fca32d8cc08910b522d4b3bed34102e4e0a7757":
        raise ValueError("different selected producer and callback")
    selected=worker.read_text().split("impl<C:client::Primitives,F:FnMut()->bool> Checkpoint",1)[0]
    selected=replace(selected,"use super::{Checkpoint,PrivateResult};","")
    selected += """pub proof fn invocation<C:client::Primitives,F:FnMut()->bool>(h:Selected<C,F>,q:Seq<u8>,o:Seq<u8>,c:Completion)
        requires h.allowed(q,o,c), ensures model::allowed(decoder::bf16_weights(h.bytes()),h.shape(),q,o,c),
    {}
}
"""
    (work/"selected_worker.rs").write_text(selected)
    with entry.open("a") as f: f.write("pub mod selected_worker;\n")
    for name in ("confined_inference","confined_producer"):
        ex=graph/"applications/exports"
        flags.extend(["--extern",f"{name}={ex}/lib{name}.rlib","--import",f"{name}={ex}/{name}.vir"])
    p=work/"join.rs";s=p.read_text()
    s=replace(s,"control:Switch,pair:","control:Switch,cap:(u32,u32),model:[u8;32],pair:")
    s=replace(s,"    pub closed spec fn scheduler(", "    pub closed spec fn model(&self)->[u8;32]{self.model}\n    pub closed spec fn limits(&self)->(u32,u32){self.cap}\n    pub closed spec fn scheduler(")
    s=replace(s,"&&& self.installed() && self.resident().valid()", """&&& self.model()==d.accepted.deployment@[1] && self.limits()==(d.accepted.max_request,d.accepted.max_response)
        &&& 0<self.limits().0<=61440 && 0<self.limits().1<=61440
        &&& self.installed() && self.resident().valid()""")
    s=replace(s,"    let (admission,Ghost(a),_)=", """    let decoded=confined_boundary::offer::decode(&document)?;
    let cap=(decoded.max_request,decoded.max_response);let model=decoded.deployment[1];
    let (admission,Ghost(a),_)=""")
    s=replace(s,"        assert(approved.key =~= session.key);","""        assert(cap==(approved.max_request,approved.max_response));
        assert(model =~= approved.deployment@[1]);
        assert(0<cap.0<=61440 && 0<cap.1<=61440);
        assert(approved.key =~= session.key);""")
    p.write_text(replace(s,"clients:app,control,pair:Some(pair)","clients:app,control,cap,model,pair:Some(pair)"))
    # Reuse the four registered traffic calls unchanged. In this variant only
    # the admitted callback supplies the bytes at the second send.
    p=work/"data.rs.in";s=p.read_text()
    s=replace(s,"pub struct Delivered", (HERE/"handled.rs.in").read_text()+"\npub struct Delivered")
    s=replace(s,"pub fn deliver(mut self,req:Vec<u8>,resp:Vec<u8>)","pub fn handle<H:confined_boundary::composition::Handler>(mut self,req:Vec<u8>,handler:&mut H)")
    s=replace(s,"requires self.installed(),","requires old(handler).ready(),self.limits().0<=61440 && self.limits().1<=61440,self.installed(),")
    s=replace(s,"ensures out matches Some(d) ==> d.from_session(self.resident(),req@,resp@)", """ensures final(handler).ready(),
            !confined_boundary::records::request_valid(req@,self.limits().0 as usize) ==> final(handler).calls()==old(handler).calls(),
            final(handler).calls()!=old(handler).calls() ==> (
                exists|response:Seq<u8>| handled(*old(handler),*final(handler),req@,response,self.limits().0,self.limits().1)),
            out matches Some(d) ==> d.from_session(self.resident(),req@,d.private().1)
            && handled(*old(handler),*final(handler),req@,d.private().1,self.limits().0,self.limits().1)""")
    s=replace(s,"let ghost respbytes=resp@;","")
    s=replace(s,"        let b=Rc::new(pair.send(&resp)?);","""        if !confined_boundary::records::validate_request(&plaintext,self.cap.0 as usize){return None;}
        let made=crate::owned_records::produce(handler,&plaintext,self.cap.1);
        let ghost selected=made;
        let resp=made.into_bytes();
        let ghost respbytes=resp@;
        proof {
            assert(plaintext@==reqbytes);
            assert(handled(*old(handler),*handler,reqbytes,respbytes,self.cap.0,self.cap.1)) by {
                assert(selected.valid(reqbytes,self.cap.1));
            }
        }
        let b=Rc::new(pair.send(&resp)?);""")
    p.write_text(s)
    with (work/"join.rs").open("a") as f:
        f.write("\nuse confined_boundary::composition::Handler;\n"+(HERE/"selected.rs.in").read_text())
    return entry,flags


def verify(work,graph):
    entry,flags=stage(work,graph)
    v=joined.old.graph.parent.game.issued.base
    count=v.strict([*flags,"--no-cheating","--compile","--export",work/"approved_first.vir",entry],work)
    controls={
        "admit_malformed_decryption":("data.rs.in","Connected::handle","if !confined_boundary::records::validate_request(&plaintext,self.cap.0 as usize)","if false"),
        "skip_approved_checkpoint":("join.rs","Connected::infer","if !policy::same_bytes(&self.model,&crate::selected_worker::MODEL_SHA256)","if false"),
        "replace_selected_record":("data.rs.in","Connected::handle","let resp=made.into_bytes();","let resp=vec![0u8;10];"),
        "run_handler_on_wrong_record":("data.rs.in","Connected::handle","::produce(handler,&plaintext,self.cap.1)","::produce(handler,&[1u8;9],self.cap.1)"),
        "use_request_cap_for_response":("data.rs.in","Connected::handle","::produce(handler,&plaintext,self.cap.1)","::produce(handler,&plaintext,self.cap.0)"),
    }
    import re
    for name,(file,method,a,b) in controls.items():
        p=work/file;orig=p.read_text()
        try:
            p.write_text(replace(orig,a,b))
            rc,log=v.checked([*flags,"--verify-only-module","join","--verify-function",method,entry],work)
        finally:
            p.write_text(orig)
        if (rc!=1 or str(p)+":" not in log or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b",log)
                or not re.search(r"error: (assertion failed|precondition not satisfied|postcondition not satisfied)",log)
                or re.search(r"internal error|resource limit|timed out|error\[E",log,re.I)):
            raise ValueError(name+"\n"+log[-4000:])
    return {"joined_sha256":sha(RECORD),"handler_source_sha256":PRODUCER_SHA,"verified_bodies":count,
            "source_sha256":{n:sha(HERE/n) for n in ["handled.rs.in","selected.rs.in","check_handler.py"]},
            "staged_sha256":{p.name:sha(p) for p in work.glob("*.rs*")},"rejected_changes":sorted(controls)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--graph-work",type=Path,required=True)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp),a.graph_work.resolve()),indent=2,sort_keys=True))
