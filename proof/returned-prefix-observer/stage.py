"""Append the read-only cursor accessors and ghost postconditions to the pinned sources."""
import hashlib
import importlib.util
from pathlib import Path
import json
import shutil

HERE=Path(__file__).resolve().parent
RETURNED="proof/issued-execution-history/evidence.json"
HEADER="proof/issued-header-transfer/evidence.json"
STOPPED="proof/stopped-private-receipt-header/evidence.json"
PINS={RETURNED:"664b5a7d2e85dd2b11b5fb7acb8cfd8ab55ee604a35448da67dfc31dfb1c27c9",
      STOPPED:"9faba8a20802de0e4d635e6c6cad673567b3d7b8b28d3a58ebedfa228d0fa59d",
      HEADER:"5269699926d0ab1701cea0b04713cb5612076e6d03a5aa1f0235c1899ed4005c"}


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def table(folder):
    return {p.name:sha(p) for p in folder.glob("*.rs")}


def add(path,text):
    with path.open("a") as out:
        out.write("\n"+text)


def replace(path,at,value):
    text=path.read_text()
    if text.count(at)!=1:
        raise ValueError("different original declaration "+str(path)+": "+at)
    path.write_text(text.replace(at,value))


def boundary(root,work,verifier):
    work.mkdir(parents=True)
    orig=load("frozen_header_stage",(root/HEADER).with_name("stage.py"))
    entry=orig.stage(root,work,verifier)
    if table(entry.parent)!=json.loads((root/HEADER).read_bytes())["staged_sha256"]:
        raise ValueError("different original boundary source")
    for target,file in [("header.rs","header_tail.rs"),("header_lockstep.rs","session_tail.rs")]:
        add(entry.with_name(target),(HERE/file).read_text())
    return entry


def participant(root,work,verifier,retained=None):
    evidence=json.loads((root/RETURNED).read_bytes())
    if retained is None:
        work.mkdir(parents=True)
        original=load("frozen_participant_stage",(root/RETURNED).with_name("stage.py"))
        old=original.parents(root,root)
        entry=original.participant(root,root,work,verifier,old)
        folder=entry.parent
    else:
        folder=work/"participant";folder.mkdir(parents=True)
        for p in retained.glob("*.rs"):
            shutil.copyfile(p,folder/p.name)
        entry=folder/"lib.rs"
    if table(folder)!=evidence["staged_sha256"]["participant"]:
        raise ValueError("different original returned participant")
    lane=folder/"endpoint.rs"
    text=lane.read_text()
    if not text.endswith("}\n"):
        raise ValueError("unexpected returned lane scope")
    lane.write_text(text[:-2]+(HERE/"lane_tail.rs").read_text()+"}\n")
    capture=folder/"capture.rs";driver=folder/"driver.rs"
    point="        out is Installed ==> at.0<old(lanes).len()"
    replace(capture,point,(HERE/"capture_spec.rs").read_text()+point)
    point="                assert(lock::live(step)==next.active().is_some());"
    replace(capture,point,(HERE/"capture_proof.rs").read_text()+point)
    point="        let new=lanes@;let n=book.state();"
    replace(capture,point,point+"""
        assert forall|i:int|0<=i<pre.len() implies #[trigger] crate::ownership::ids(new)[i]==crate::ownership::ids(pre)[i] by{
            if i!=at.0{assert(new[i]==pre[i]);}
        }
        assert(crate::ownership::ids(new) =~= crate::ownership::ids(pre));""")
    add(capture,(HERE/"private.rs").read_text())
    point="            v is Installed ==> final(self).ledger().history().last().public.client"
    replace(driver,point,(HERE/"driver_spec.rs").read_text()+point)
    point="            assert forall|i:int|0<=i<self.lanes.len() implies"
    replace(driver,point,"""            if out is Header{
                let i=at.0 as int;let f=self.book.fine().last();
                assert(crate::ownership::ids(self.lanes@)[i]==crate::ownership::ids(prior)[i]);
                assert(self.lanes@[i].owner()==prior[i].owner() && self.lanes@[i].generation()==prior[i].generation());
                assert(f.owner==prior[i].owner() && f.address.1==prior[i].generation());
            }
"""+point)
    add(driver,(HERE/"driver_read.rs").read_text())
    modules=["events","journal","sensor","observed","ownership"]
    for name in modules:
        shutil.copyfile(HERE/(name+".rs"),folder/(name+".rs"))
    detector=root/"proof/stopped-private-receipt-header/observer.rs"
    body=detector.read_text()
    pos=body.index("pub open spec fn latch(");end=body.index("\n}",pos)
    shape=next(l for l in body.splitlines() if l.startswith("pub struct Reading "))
    tester=detector.with_name("tester.rs").read_text()
    i=tester.index("pub open spec fn at_cut(");j=tester.index("\n}",i)
    (folder/"from_original.rs").write_text(
        "use vstd::prelude::*;use crate::from_original as observer;verus!{type Bytes=Seq<u8>;type Guess=Option<Bytes>;\n"
        +shape+"\n"+body[pos:end+2]+"\n"+tester[i:j+2]+"\n}")
    modules.append("from_original")
    add(entry,"".join("pub mod "+n+";\n" for n in modules))
    return entry
