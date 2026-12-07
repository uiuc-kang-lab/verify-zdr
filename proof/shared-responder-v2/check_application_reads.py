#!/usr/bin/env python3
"""Replay framed request, response and receipt reads on the owning V2 socket."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile

import stage_application_reads as stage

parent = stage.parent
base = parent.base
HERE = stage.HERE
ROOT = parent.ROOT
VECTORS = HERE/"application_read_vectors.rs"
PROJECTION = HERE/"application_read_projection.rs"
READER = HERE/"application_read.rs"
STEPS = HERE/"application_input_steps.rs.in"
EXPECTED = "fragmented request, response and receipt reads, five receipt schedules and an overlapping stopped server read"


def source_projection(work, receipt, verus):
    work.mkdir()
    calls = parent.source
    prior = json.loads(parent.stage.RECEIPT.read_text())
    calls.stage(work, prior["selected_connect"]["staged_boundary_sha256"])
    src = work/"src"
    if parent.source_tree(src)!=receipt["selected_request"]["staged_boundary_sha256"]:
        raise ValueError("different selected application-call boundary")
    reader = stage.once(READER.read_text(), "use confined_boundary::offer;", "use crate::offer;\nuse alloc::vec::Vec;")
    (src/READER.name).write_text(reader)
    shutil.copyfile(PROJECTION,src/PROJECTION.name)
    root = src/"lib.rs"
    with root.open("a") as f:
        f.write("\npub mod application_read;\n#[cfg(verus_keep_ghost)] pub mod application_read_projection;\n")
    flags = [verus,"--no-cheating","--rlimit","60","--triggers-mode","silent","--num-threads","3","--crate-name","confined_boundary","--crate-type","lib"]
    return {"verified":base.strict([*flags,root],work),"staged_boundary_sha256":parent.source_tree(src)}


def fixture():
    previous = parent.fixture()
    selected = "selected_model(&weights, &model, d);"
    return stage.once(previous,selected,selected+"\n    received_receipts(&d,&model);crossed_receipts(&d,&model);interleaved_reads(&d,&model);")+"\n"+VECTORS.read_text()


def native(work, entries, weights):
    _, packages = parent.previous.native(work,entries,weights)
    cargo = work/"cargo"
    (cargo/"vectors.rs").write_text(fixture())
    target = cargo/"target"
    parent.command(["cargo","build","--release","--offline","--target-dir",target,"--bin","measured-handshake-vectors"],cargo)
    message = parent.command([target/"release/measured-handshake-vectors",weights],cargo).strip()
    if message.splitlines()!=[EXPECTED,parent.EXPECTED]:
        raise ValueError("different framed-read execution")
    return packages,message.splitlines()[0]


# Each control must fail a proof in the method whose behavior it changes.
CONTROLS = [
    ("dispatch_before_return", "application_read.rs", "Reader::take", "if !matches!(self.phase,Phase::Ready)", "if matches!(self.phase,Phase::Taken)"),
    ("accept_failed_complete_read", "application_read.rs", "Reader::returned", "success!=(self.status().remaining==0)", "success && self.status().remaining!=0"),
    ("skip_header_limit", "application_read.rs","Reader::returned","self.declared==0 || self.declared>self.maximum", "self.declared==0"),
    ("receipt_before_server_flush","application_input_steps.rs.in","Sessions::receipt_owner","matches!(w.status(),Part::Done) && w.belongs", "w.belongs"),
    ("ignore_response_origin","application_input_steps.rs.in","Sessions::receipt_owner"," && w.belongs(self.servers[i].context,k)", ""),
    ("release_without_own_digest","application_input_steps.rs.in","Write::receipt","policy::same_bytes(b,&d)", "true"),
]


def replay(work, weights):
    receipt, entries = stage.stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(parent.command(["rustup","which","rustc"],work).strip())
    trees = {k:parent.source_tree(ROOT/k) for k in receipt["native_trees_sha256"]}
    if (base.sha(rustc)!=receipt["rustc_sha256"] or trees!=receipt["native_trees_sha256"] or
        any(base.sha(verus.parent/k)!=v for k,v in receipt["tools_sha256"].items()) or base.sha(weights)!=receipt["public_checkpoint_sha256"]):
        raise ValueError("different selected tools, native source or checkpoint")
    additions = ("approved_first","client_stream_io","client_stream","owned_application")
    graph = parent.previous.parent
    counts = graph.verify(work,{k:v for k,v in entries.items() if k not in additions},verus)
    ex = work/"exports"
    for name in additions:
        root,deps = entries[name]
        flags = [verus,"--rlimit","60","--num-threads","3","--triggers-mode","silent","--crate-type","lib","--crate-name",name,
                 "-L",f"dependency={ex}","--out-dir",ex,*graph.libraries(ex,deps,verify=True)]
        counts[name] = base.strict([*flags,"--no-cheating","--compile","--export",ex/(name+".vir"),root],work)
    for label,file,method,original,mutation in CONTROLS:
        selection = ["--verify-only-module","application_read"] if file==READER.name else ["--verify-root"]
        graph.reg.enrolled.reject(work,root.with_name(file),{label:(original,mutation)},[*flags,*selection,"--verify-function",method,root])
    source = source_projection(work/"source-calls",receipt,verus)
    packages,result = native(work,entries,weights)
    files = (Path(__file__),Path(stage.__file__),stage.RECEIPT,VECTORS,PROJECTION,READER,STEPS,HERE/"application_read_origin.rs.in")
    return {"verified":counts,"selected_source":source,"rejected_changes":sorted(row[0] for row in CONTROLS),
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in files},
            "native_execution":result,"packet_fixture_execution":parent.EXPECTED,
            "registry_packages":packages,"staged_source_sha256":{k:base.sha(p) for k,(p,_) in entries.items()},
            "staged_trees_sha256":{k:parent.source_tree(entries[k][0].parent) for k in receipt["staged_trees_sha256"]},
            **{k:receipt[k] for k in ("native_trees_sha256","public_checkpoint_sha256","rustc_sha256","tools_sha256")}}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",type=Path,required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp),args.weights.resolve()),sort_keys=True,indent=2))
