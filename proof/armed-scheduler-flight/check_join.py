"""Verify custody from the scheduler's armed state through an actual addressed request and response."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_armed as old

HERE = old.HERE
GRAPH = "9950c3919efcf55ee1aefc0870ba0c6c0514ac9abbe710099fdaf726c4917d85"
ARMED = "54129206b377501ca5f6117577a3d1b046203436a1ccd5916dc570ab1faaddce"
DEPS = ["confined_boundary","issued_outputs","issued_inputs","query_driver","wire_origin","run_custody","application_frame","external_continuation"]
FILES = ["custody_port.rs","join.rs","data.rs.in"]
sha = old.sha


def stage(work, qualified):
    graph_file = HERE.parent / "approved-issuer-transport/graph-evidence.json"
    if sha(graph_file)!=GRAPH or sha(HERE/"evidence.json")!=ARMED:
        raise ValueError("different scheduler or custody graph receipt")
    rec = json.loads(graph_file.read_bytes())
    source = qualified / "applications/admission/approval"
    ex = qualified / "applications/exports"
    tree = old.graph.parent.handoff.identity
    if (tree.tree_manifest({old.NAME:(source/"approved_first.rs",[])},[old.NAME])[old.NAME]!=rec["source_trees_sha256"][old.NAME]
            or old.graph.parent.stopped.previous.manifest(ex,[f.stem for f in ex.glob("*.vir")])!=rec["exports_sha256"]):
        raise ValueError("different custody scheduler or transitive exports")
    verus=Path(os.environ["ZDR_VERUS"]).resolve()
    r=json.loads((old.graph.HERE/"provider-graph-evidence.json").read_bytes())
    if any(sha(verus.parent/n)!=v for n,v in r["tools_sha256"].items()):
        raise ValueError("different verifier toolchain")
    for f in source.glob("*.rs"):
        shutil.copyfile(f,work/f.name)
    for n in FILES:
        shutil.copyfile(HERE/n,work/n)
    entry=work/"approved_first.rs"
    entry.write_text(entry.read_text()+"\n"+(HERE/"armed.rs.in").read_text())
    earlier=json.loads((HERE/"evidence.json").read_bytes())
    if sha(entry)!=earlier["staged_approved_first_sha256"]:
        raise ValueError("different one-use first transition")
    entry.write_text(old.graph.replace(entry.read_text(),"&&& x.first_row()==final(self).raw().last()",
        "&&& final(self).log().last().2 matches Answer::First(f) && f@==x.flight()\n                &&& x.first_row()==final(self).raw().last()")
        +"\npub mod custody_port;pub mod join;\n")
    return entry,old.graph.parent.flags_for(verus,ex,old.NAME,DEPS,work)


def check(work, qualified):
    entry,flags=stage(work,qualified)
    verifier=old.graph.parent.game.issued.base
    count=verifier.strict([*flags,'--no-cheating','--compile','--export',work/"approved_first.vir",entry],work)
    changes={
        "omit_resident_pair":("join.rs","connect","control,pair:Some(pair),initial:","control,pair:None,initial:"),
        "allow_foreign_issuer_offer":("join.rs","connect","if !policy::same_bytes(&document,service.bytes())","if false"),
        "accept_other_returned_response":("data.rs.in","Connected::deliver","if !policy::same_bytes(&reply,&b)","if false"),
        "charge_response_to_another_context":("data.rs.in","Connected::deliver","forward(0,Payload::Response(resp,false),Some(0))",
                                            "forward(1,Payload::Response(resp,false),Some(0))"),
    }
    for name,(filename,func,prev,new) in changes.items():
        path=work/filename
        original=path.read_text()
        try:
            path.write_text(old.graph.replace(original,prev,new))
            rc,log=verifier.checked([*flags,'--verify-only-module','join','--verify-function',func,entry],work)
        finally:
            path.write_text(original)
        if (rc!=1 or str(path)+":" not in log or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b",log)
                or not re.search(r"error: (assertion failed|precondition not satisfied|postcondition not satisfied)",log)
                or re.search(r"internal error|timed out|resource limit|error\[E",log,re.I)):
            raise ValueError(name+"\n"+log[-3200:])
    files=[*FILES,"check_join.py"]
    if any(sha(HERE/f)!=sha(work/f) for f in FILES):
        raise ValueError("changing wire or custody source")
    return {"registered_custody_graph_sha256":GRAPH,"armed_scheduler_receipt_sha256":ARMED,"verified_bodies":count,
            "staged_approved_first_sha256":sha(entry),"source_sha256":{f:sha(HERE/f) for f in files},"rejected_changes":sorted(changes)}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--graph-work",type=Path,required=True)
    p.add_argument("--work",type=Path)
    args=p.parse_args()
    if args.work:
        args.work.mkdir()
        result=check(args.work.resolve(),args.graph_work.resolve())
    else:
        with tempfile.TemporaryDirectory() as t:
            result=check(Path(t),args.graph_work.resolve())
    print(json.dumps(result,sort_keys=True,indent=2))
