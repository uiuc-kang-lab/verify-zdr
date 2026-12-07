"""Qualify the scheduler's one-use armed initiator against its actual returned first row."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / "response-token-budget"))
import provider_graph as graph

RECEIPT = "7d53ba1b1c79ef8adea17a5d42e48502602ba6cb5456cc761e4dc5ef00cfae70"
NAME = "approved_first"
sha = graph.grant.registered.sha


def prepare(work, qualified):
    record = graph.HERE / "provider-graph-evidence.json"
    if sha(record) != RECEIPT:
        raise ValueError("different enrolled provider graph")
    receipt = json.loads(record.read_bytes())
    exports = qualified / "applications/exports"
    inputs = qualified / "applications/admission/approval"
    names = [f.stem for f in exports.glob("*.vir")]
    spec = graph.parent.handoff.identity
    if (spec.tree_manifest({NAME:(inputs/"approved_first.rs",[])},[NAME])[NAME]!=receipt["application_trees_sha256"][NAME]
            or graph.parent.stopped.previous.manifest(exports,names)!=receipt["application_exports_sha256"]):
        raise ValueError("different approved scheduler source or exports")
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if any(sha(verus.parent/n)!=v for n,v in receipt["tools_sha256"].items()):
        raise ValueError("different verifier")
    for file in inputs.glob("*.rs"):
        shutil.copyfile(file,work/file.name)
    entry = work/"approved_first.rs"
    source = HERE/"armed.rs.in"
    entry.write_text(entry.read_text()+"\n"+source.read_text())
    deps = ["confined_boundary","issued_outputs","issued_inputs","query_driver","wire_origin","run_custody","application_frame","external_continuation"]
    flags = graph.parent.flags_for(verus,exports,NAME,deps,work)
    return entry,flags


def verify(work, qualified):
    entry,flags = prepare(work,qualified)
    verifier = graph.parent.game.issued.base
    bodies = verifier.strict([*flags,"--no-cheating","--compile",entry],work)
    original=entry.read_text()
    changes={
        "accept_different_first":("if !policy::same_bytes(&f,&first){return None;}","if false{return None;}"),
        "ask_other_attempt":("let (reply,_)=self.run.traffic(id,Payload::First,None);\n        proof {","let (reply,_)=self.run.traffic(0,Payload::First,None);\n        proof {"),
    }
    for name,(a,b) in changes.items():
        try:
            entry.write_text(graph.replace(original,a,b))
            status,log=verifier.checked([*flags,"--verify-root","--verify-function","Clients::first_owned",entry],work)
        finally:
            entry.write_text(original)
        if (status!=1 or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?\b",log)
                or not re.search(r"error: (postcondition not satisfied|precondition not satisfied|assertion failed)",log)
                or str(entry)+":" not in log or re.search(r"timed out|resource limit|internal error|error\[E",log,re.I)):
            raise ValueError(name+"\n"+log[-2800:])
    return {"provider_graph_sha256":RECEIPT,"verified_bodies":bodies,"rejected_changes":sorted(changes),
            "staged_approved_first_sha256":sha(entry),"source_sha256":{n:sha(HERE/n) for n in ("check_armed.py","armed.rs.in")}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-work",type=Path,required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(verify(Path(tmp),args.graph_work.resolve()),sort_keys=True,indent=2))
