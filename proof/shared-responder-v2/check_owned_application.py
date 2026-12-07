#!/usr/bin/env python3
"""Replay the issued V2 honest request, grant, response, receipt and private callback."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import stage_owned_application as stage
import check_request_calls as source
from check_retained_wire import ROOT,base,command,source_tree

parent=stage.parent
previous=parent.parent
HERE=stage.HERE
VECTORS=HERE/"owned_application_vectors.rs"
DUMMY=ROOT/"proof/noise-packets/length_dummy.rs"
CONTROLS={
    "owned_records.rs":{
        "substitute_request_id":("preimage::copy_at(&mut record,1,id);","preimage::copy_at(&mut record,1,&[0u8;8]);"),
        "invoke_on_record_header":("handler.invoke(&record[9..]","handler.invoke(&record[..9]"),
        "skip_flush":("Part::Body if self.cursor==self.bytes.len()=>self.part=Part::Flush","Part::Body if self.cursor==self.bytes.len()=>self.part=Part::Done"),
    },
    "selected_producer.rs":{
        "ignore_checkpoint_bytes":("if !policy::same_bytes(&d,&MODEL_SHA256)", "if false"),
    },
    "application_steps.rs.in":{
        "accept_unflushed_second":("server.used || !matches!(sent.writer.status(),Part::Done)", "server.used"),
        "ignore_checkpoint_pin":("if !policy::same_bytes(&digest,&ep.model)", "if false"),
        "request_on_attempt_zero":("self.hub.packet(ep.attempt,Payload::Request","self.hub.packet(0,Payload::Request"),
        "respond_with_another_record":("bytes.extend_from_slice(p.bytes_ref());","bytes.extend_from_slice(&w.order.request);"),
        "skip_digest_comparison":("if policy::same_bytes(&d,&digest) {","if true {"),
        "complete_before_flush":("if !matches!(writer.status(),Part::Done)","if matches!(writer.status(),Part::Failed)"),
    },
}


def reject_changes(work, root, flags):
    methods = {
        "substitute_request_id":"encode", "invoke_on_record_header":"produce", "skip_flush":"Write::returned",
        "ignore_checkpoint_bytes":"Selected::new", "ignore_checkpoint_pin":"Sessions::submit",
        "accept_unflushed_second":"Sessions::server_receive", "request_on_attempt_zero":"Sessions::submit",
        "respond_with_another_record":"Sessions::respond", "skip_digest_comparison":"Sessions::client_receive",
        "complete_before_flush":"Sessions::complete",
    }
    # Verus reserves --no-cheating for the full positive replay.
    partial = [arg for arg in flags if arg != "--no-cheating"]
    for file, mutations in CONTROLS.items():
        module = ["--verify-root"] if file.endswith(".in") else ["--verify-only-module",Path(file).stem]
        for label, replacements in mutations.items():
            cmd = [*partial,*module,"--verify-function",methods[label],root]
            previous.parent.reg.enrolled.reject(work,root.with_name(file),{label:replacements},cmd)


def fixture():
    # The test port instantiates the same game inputs using both Noise endpoints.
    # Preserve the issued setup, attestation check and deterministic key generation.
    pre=parent.fixture().split("use client_stream::Sockets;")[0]
    pre=stage.once(pre,"fn make_epoch(n:u8,seed:u8,d:&[[u8;32];4])->Epoch{",
        """fn make_epoch(n:u8,seed:u8,d:&[[u8;32];4])->Epoch{epoch_with_caps(n,seed,d,256,256)}
fn epoch_with_caps(n:u8,seed:u8,d:&[[u8;32];4],q:u32,r:u32)->Epoch{""")
    pre=stage.once(pre,"server::start(&mut p,&nonce,d,256,256)","server::start(&mut p,&nonce,d,q,r)")
    pre=stage.once(pre,"    pending:std::collections::BTreeMap", """    clients:std::collections::BTreeMap<usize,Transport>,
    dummy:bool,malformed_digest:bool,false_receipt:bool,
    opened:Vec<(usize,Vec<u8>)>,received:Vec<(usize,Vec<u8>)>,
    pending:std::collections::BTreeMap""")
    pre=stage.once(pre,"noise_nk::finish_initiator(pending,&[k,t].concat())?;",
                   "let channel=noise_nk::finish_initiator(pending,&[k,t].concat())?;\n                self.audit.borrow_mut().clients.insert(id,channel);")
    pre=stage.once(pre,'            _=>panic!("unexpected game call"),', '''            (Input::InitiatorSend,Address::Message(_,a,1),Fields::Send(m,keep,0))=>{
                assert!(!keep);
                let mut audit=self.audit.borrow_mut();
                let p=if audit.dummy {dummy(false,m.len())}else{m.to_vec()};
                let ct=encrypted(audit.clients.get_mut(&(a as usize-1)).unwrap(),&p)?;
                Reply::Request(0,Rc::new(ct.clone()),frame(&ct))
            }
            (Input::ResponderReceive,Address::Message(c,1,1),Fields::Receive(0,ct))=>{
                let mut audit=self.audit.borrow_mut();
                let ctx=c as usize-1;
                let channel=&mut audit.channels.iter_mut().find(|(id,_)|*id==ctx).unwrap().1;
                if let Some(p)=decrypted(channel,ct){audit.opened.push((ctx,p));}
                return None;
            }
            (Input::ResponderSend,Address::Message(c,1,1),Fields::Send(m,keep,0))=>{
                assert!(!keep);
                let mut audit=self.audit.borrow_mut();
                let p=if audit.dummy {dummy(true,m.len())}else{m.to_vec()};
                let channel=&mut audit.channels.iter_mut().find(|(id,_)|*id==c as usize-1).unwrap().1;
                let ct=encrypted(channel,&p)?;
                Reply::Response(0,Rc::new(ct.clone()),frame(&ct))
            }
            (Input::InitiatorReceive,Address::Message(_,a,1),Fields::Receive(0,ct))=>{
                let mut audit=self.audit.borrow_mut();
                let id=a as usize-1;
                match decrypted(audit.clients.get_mut(&id).unwrap(),ct) {
                    Some(p)=>audit.received.push((id,p)),
                    None if !audit.false_receipt=>return None,
                    _=>{},
                }
                let mut d=Sha256::digest(ct).to_vec();
                if audit.malformed_digest{d[0]^=1;}
                Reply::Receipt(frame(&d))
            }
            _=>panic!("unexpected game call"),''')
    # Native oracle for the fixed-bit preimages from the pinned length implementation.
    code=DUMMY.read_text()
    a=code.index("        let i=out.len();",code.index("pub fn from_length"))
    b=code.index("        out.push(b);",a)+len("        out.push(b);")
    synth=code[a:b].replace("match role","match response").replace("Role::Request","false").replace("Role::Response","true")
    return pre+"\nfn dummy(response:bool,n:usize)->Vec<u8>{let mut out=Vec::new();while out.len()<n {\n"+synth+"\n}out}\n"+VECTORS.read_text()


def native(work,entries,weights):
    prior,packages=previous.native(work,entries,weights)
    cargo=work/"cargo"
    (cargo/"vectors.rs").write_text(fixture())
    target=cargo/"target"
    command(["cargo","build","--release","--offline","--target-dir",target,"--bin","measured-handshake-vectors"],cargo)
    result=command([target/"release/measured-handshake-vectors",weights],cargo).strip()
    if result!=EXPECTED:
        raise ValueError("unexpected application comparison: "+result)
    return prior,packages,result


def replay(work,weights):
    receipt,entries=stage.stage(work)
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    rustc=Path(command(["rustup","which","rustc"],work).strip())
    trees={k:source_tree(ROOT/k) for k in receipt["native_trees_sha256"]}
    if (base.sha(rustc)!=receipt["rustc_sha256"] or trees!=receipt["native_trees_sha256"] or
        any(base.sha(verus.parent/k)!=v for k,v in receipt["tools_sha256"].items()) or base.sha(weights)!=receipt["public_checkpoint_sha256"]):
        raise ValueError("different selected tools, native source or checkpoint")
    additions=("approved_first","client_stream_io","client_stream","owned_application")
    underlying=previous.parent
    counts=underlying.verify(work,{k:v for k,v in entries.items() if k not in additions},verus)
    ex=work/"exports"
    for n in additions:
        root,deps=entries[n]
        flags=[verus,"--no-cheating","--rlimit","60","--num-threads","3","--triggers-mode","silent","--crate-type","lib","--crate-name",n,
               "-L",f"dependency={ex}","--out-dir",ex,*underlying.libraries(ex,deps,verify=True)]
        counts[n]=base.strict([*flags,"--compile","--export",ex/(n+".vir"),root],work)
    reject_changes(work,root,flags)
    staged={n:base.sha(p) for n,(p,_) in entries.items()}
    folders={n:source_tree(entries[n][0].parent) for n in (*receipt["staged_trees_sha256"],"owned_application")}
    calls=source.verify(work/"source-calls",rustc,verus,receipt["selected_connect"]["staged_boundary_sha256"])
    original,packages,result=native(work,entries,weights)
    files=[Path(__file__),Path(stage.__file__),stage.RECEIPT,DUMMY,VECTORS,*[HERE/k for k in ("owned_records.rs","owned_application.rs",
           "application_steps.rs.in","socket_packets.rs.in")],Path(source.__file__),HERE/"request_calls.rs.in",HERE/"selected_producer.rs",Path(parent.__file__),ROOT/"tee/boundary/src/composition.rs",ROOT/"tee/boundary/src/effects.rs"]
    return {"verified":counts,"selected_request":calls,"native_execution":result,"previous_native_execution":original,"registry_packages":packages,
            "staged_source_sha256":staged,"staged_trees_sha256":folders,"native_trees_sha256":trees,
            "rejected_changes":sorted(k for ms in CONTROLS.values() for k in ms),
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in files},
            **{k:receipt[k] for k in ("public_checkpoint_sha256","tools_sha256","rustc_sha256")}}


EXPECTED="both fixed bits, two overlapping clients, byte-for-byte stock requests, responses and receipts, owner-bound private completions, refusal schedules and selected-checkpoint inference, rejection and cancellation"

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp),args.weights.resolve()),sort_keys=True,indent=2))
