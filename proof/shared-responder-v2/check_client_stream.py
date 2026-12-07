#!/usr/bin/env python3
"""Check the socket-local client handshake and replay its I/O against effects::connect."""
import argparse
import json
import os
from pathlib import Path
import tempfile

import stage_client_stream as stage
import check_connect_calls as source
from check_retained_wire import ROOT,base,command,source_tree

parent=stage.parent
HERE=parent.HERE
FIXTURE=HERE/"client_stream_vectors.rs"
CONTROLS={
    "client_stream_io": {
        "skip_first_flush":("Phase::FirstBody=>Phase::FirstFlush,Phase::FirstFlush=>Phase::SecondHeader,\n                Phase::OfferHeader", "Phase::FirstBody=>Phase::SecondHeader,Phase::FirstFlush=>Phase::SecondHeader,\n                Phase::OfferHeader"),
        "finish_on_short_body":("Phase::OfferBody=>Phase::Approve,Phase::SecondBody=>if self.size==48","Phase::OfferBody=>Phase::Approve,Phase::SecondBody=>if true"),
        "fail_completed_read":("Phase::OfferBody|Phase::SecondBody=>ok==(self.input.len()==self.size)","Phase::OfferBody|Phase::SecondBody=>!ok || self.input.len()==self.size"),
    },
    "client_stream":{
        "route_finish_to_zero":("clients.forward(self.attempt.unwrap(),Payload::Finish(second),None)","clients.forward(0,Payload::Finish(second),None)"),
        "accept_silent_finish":("let ok=matches!(reply,Some((Answer::Finished,_)));","let ok=reply.is_some();"),
        "substitute_finished_flight":("Payload::Finish(second),None).0","Payload::Finish([0;48]),None).0"),
    },
}


def fixture():
    src=parent.FIXTURE.read_text()
    src=src[:src.index("type Subject")]
    src=stage.once(src,"struct Observed {first:", """struct Observed {
    pending:std::collections::BTreeMap<usize,noise_nk::Initiator<noise::Primitives>>,
    finishes:Vec<(usize,usize)>,first:""")
    src=stage.once(src,"noise_nk::initiate(p,&key,&e.binding,&mut f).unwrap();",
                   "let pending=noise_nk::initiate(p,&key,&e.binding,&mut f).unwrap();\n                assert!(self.audit.borrow_mut().pending.insert(id,pending).is_none());")
    src=stage.once(src,"            _=>panic!", """            (Input::InitiatorFinish,Address::Session(c,a),Fields::Peer(k,t))=>{
                let (ctx,id)=(c as usize-1,a as usize-1);
                self.audit.borrow_mut().finishes.push((ctx,id));
                let pending=self.audit.borrow_mut().pending.remove(&id).unwrap();
                noise_nk::finish_initiator(pending,&[k,t].concat())?;
                Reply::Finish(Status::Ok)
            }
            _=>panic!""")
    coins=parent.parent.reg.wire.FIXTURE.read_text()
    return coins[coins.index("struct Coins("):coins.index("type Channel=")]+src+FIXTURE.read_text()


def vectors(work,weights):
    cargo=work/"cargo"
    (cargo/"vectors.rs").write_text(fixture())
    target=cargo/"target"
    command(["cargo","build","--offline","--release","--target-dir",target,"--bin","measured-handshake-vectors"],cargo)
    runtime=command([target/"release/measured-handshake-vectors",weights],cargo).strip()
    expected=("373 synchronized I/O observations on a valid handshake, 359 interrupted returns, "
              "12 malformed or rejected cases, two overlapping clients finishing in reverse order")
    if runtime!=expected:
        raise ValueError("unexpected client stream replay: "+runtime)
    return runtime


def replay(work,weights):
    receipt,entries=stage.stage(work)
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    rustc=Path(command(["rustup","which","rustc"],work).strip())
    if base.sha(rustc)!=receipt["rustc_sha256"] or any(base.sha(verus.parent/n)!=h for n,h in receipt["tools_sha256"].items()):
        raise ValueError("different selected tools")
    if base.sha(weights)!=receipt["public_checkpoint_sha256"]:
        raise ValueError("different selected checkpoint")
    native_trees={n:source_tree(ROOT/n) for n in receipt["native_trees_sha256"]}
    if native_trees!=receipt["native_trees_sha256"]:
        raise ValueError("different native client or Noise source")
    parent_entries={n:v for n,v in entries.items() if n not in ("approved_first",*CONTROLS)}
    counts=parent.parent.verify(work,parent_entries,verus)
    ex=work/"exports"
    for name in ("approved_first",*CONTROLS):
        path,deps=entries[name]
        flags=[verus,"--no-cheating","--crate-type","lib","--rlimit","60","--num-threads","3","--triggers-mode","silent",
               "--crate-name",name,"--out-dir",ex,"-L",f"dependency={ex}",*parent.parent.libraries(ex,deps,verify=True)]
        counts[name]=base.strict([*flags,"--compile","--export",ex/(name+".vir"),path],work)
        if name in CONTROLS:
            parent.parent.reg.enrolled.reject(work,path,CONTROLS[name],[*flags,path],full_count=counts[name])
    hashes={n:base.sha(p) for n,(p,_) in entries.items()}
    trees={n:source_tree(entries[n][0].parent) for n in receipt["staged_trees_sha256"]}
    projection=source.verify(work/"source-calls",rustc,verus)
    original,packages=parent.native(work,entries,weights)
    runtime=vectors(work,weights)
    files=[Path(__file__),Path(stage.__file__),stage.RECEIPT,parent.FIXTURE,FIXTURE,HERE/"client_stream_io.rs",HERE/"client_stream.rs",
           Path(parent.__file__),ROOT/"tee/boundary/src/effects.rs",ROOT/"tee/boundary/src/client.rs",ROOT/"tee/boundary/src/handshake.rs",
           ROOT/"tee/Cargo.lock",Path(source.__file__),source.RECEIPT,HERE/"connect_calls.rs.in",HERE/"stream_projection.rs"]
    return {"verified":counts,"selected_connect":projection,"previous_native_execution":original,"native_execution":runtime,"registry_packages":packages,
            "rejected_changes":sorted(k for c in CONTROLS.values() for k in c),"staged_source_sha256":hashes,"staged_trees_sha256":trees,
            "native_trees_sha256":native_trees,
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in files},
            **{k:receipt[k] for k in ("tools_sha256","rustc_sha256","public_checkpoint_sha256")}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",required=True,type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp),args.weights.resolve()),sort_keys=True,indent=2))
