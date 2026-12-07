"""Compose the original executable FIFO with the stopped public socket read projection."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

from cases import cases

HERE=Path(__file__).resolve().parent
RELAY="proof/multiplexed-session-relay/evidence.json"
FRAGMENT="proof/stopped-native-fragment-driver/evidence.json"
LITERAL="proof/observed-full-byte-driver/evidence.json"
PINS={RELAY:"b677f4f08631c15d7fa0cd24e66ae7c34cdba47a75394eb25df2f498f8358fae",
      FRAGMENT:"5d7030cf8bfaa2e69f2d63e7e047c39a89a1f1720064f6e9c7bd7ab88e24df2e",
      LITERAL:"6025bbcfec1ab54c5e19533780011c578461bea15e487e0293b7eaf4e89df38e"}
SOCKET="proof/native-partial-handshake-stop/evidence.json"
OBS="proof/ideal-attestation/stopped_public_observer.rs"
FINITE="tee/boundary/src/finite_oracle.rs"
CONTROLS=(
    ("reuse_oldest_byte","observer","next","l.sent.subrange(l.used as int,l.used+k as int)","l.sent.subrange(0,k as int)"),
    ("erase_commit_contents","observer","send","Event::Commit(r,b)=>Notice::Commit(r,b)","Event::Commit(r,b)=>Notice::Commit(r,Seq::empty())"),
    ("use_unrelated_read_buffer","observer","next","false,b),\n    _=>old==new","false,fifo::reads(new,r.id,r.to_service).skip(fifo::reads(old,r.id,r.to_service).len() as int)),\n    _=>old==new"),
    ("drop_initial_backlog","observer","backlog","l.sent.skip(l.used as int)==fifo::writes","Seq::<u8>::empty()==fifo::writes"),
    ("stop_on_foreign_commit","observer","original_stop","prior,focus(h,owner)).done()","prior,focus(h,owner)).done() || h.len()>0"),
    ("mix_directions","cursor","apply"," || self.route.to_service!=address.to_service",""),
    ("invent_eof_on_empty_queue","cursor","apply","if !self.shut || self.eof","if self.eof"),
    ("allow_eof_with_unread_bytes","cursor","apply"," || self.used!=self.sent.len()",""),
)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def require(ok,why):
    if not ok:
        raise ValueError(why)


def read(root,verus):
    records={}
    for name,pin in PINS.items():
        require(digest(root/name)==pin,"different parent "+name)
        records[name]=row=json.loads((root/name).read_bytes())
        for section in ("parents_sha256","inputs_sha256"):
            for path,h in row.get(section,{}).items():
                require(digest(root/path)==h,"changed input "+path)
    for tool,h in records[FRAGMENT]["tools_sha256"].items():
        require(digest(verus.parent/tool)==h,"different verifier "+tool)
    return records


def excerpt(src,first,after):
    require(src.count(first)==1 and src.count(after)==1,"ambiguous dependency declaration")
    return src[src.index(first):src.index(after)]


def stage(root,work,records):
    entry=runpy.run_path(str((root/RELAY).with_name("stage.py")))["stage"](work)
    for name,h in records[RELAY]["staged_modules_sha256"].items():
        require(digest(entry.with_name(name))==h,"changed FIFO stage")
    base=(root/LITERAL).with_name("observation.rs").read_text()
    fragment=(root/FRAGMENT).with_name("fragment.rs").read_text()
    prefix="use vstd::prelude::*;\nverus! {\n"
    full=excerpt(base,"pub struct Full","pub open spec fn view")
    fold=excerpt(base,"pub open spec fn literal<F>","pub open spec fn apply(")
    (work/"literal_observation.rs").write_text(prefix+full+"}\nuse crate::stopped_public_observer::{Item,Rule,Cut,step};\ntype Word<X> = Seq<Item<X>>;\nverus! {\n"+fold+"}\n")
    event=excerpt(fragment,"pub open spec fn event","pub open spec fn bytes")
    demand=excerpt(fragment,"pub open spec fn want","pub open spec fn frame")
    (work/"fragment_driver.rs").write_text("use crate::literal_observation::Full;use crate::stopped_public_observer::Item;\n"+prefix+event+demand+"}\n")
    shutil.copyfile(root/FINITE,work/"finite_oracle.rs")
    shutil.copyfile(root/OBS,work/"stopped_public_observer.rs")
    for name in ("observer.rs","cursor.rs"):
        shutil.copyfile(HERE/name,work/name)
    with entry.open("a") as out:
        out.write('use vstd::prelude::*;\nuse alloc::vec::Vec;\ninclude!("stopped_public_observer.rs");\n'
                  'pub mod literal_observation;\npub mod fragment_driver;\npub mod finite_oracle;\npub mod observer;\npub mod cursor;\n')
    return entry


def run(args,cwd,good=True):
    p=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
    if good:
        require(p.returncode==0,p.stdout)
    return p


def controls(work,entry,flags):
    result={}
    for name,mod,fn,old,new in CONTROLS:
        path=work/(mod+".rs")
        before=path.read_text()
        require(before.count(old)==1,"ambiguous control "+name)
        path.write_text(before.replace(old,new))
        try:
            p=run([*flags,"--verify-only-module",mod,"--verify-function","*"+fn,entry],work,False)
        finally:
            path.write_text(before)
        error=re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)",p.stdout,re.M)
        require(p.returncode and error and path.name+":" in p.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",p.stdout) and
                not re.search(r"error\[E|resource limit|timed out|internal error",p.stdout),name+"\n"+p.stdout)
        result[name]={"function":mod+"::"+fn,"diagnostic":error[1]}
    return result


def build(root,verus,work):
    records=read(root,verus)
    entry=stage(root,work,records)
    flags=[verus,"--edition","2021","--crate-type","lib","--num-threads","1","--rlimit","45","--triggers-mode","silent"]
    checked=run([*flags,"--no-cheating","--compile","--crate-name","committed_reader","--out-dir",work,entry],work)
    count=re.search(r"^verification results:: (\d+) verified, 0 errors$",checked.stdout,re.M)
    require(count and "partial verification" not in checked.stdout,checked.stdout)
    exe=work/"committed-reader"
    run(["rustc","--edition","2021","-L","dependency="+str(verus.parent),"--extern",
         "committed_reader="+str(work/"libcommitted_reader.rlib"),"-o",exe,HERE/"runner.rs"],work)
    receipt=json.loads((root/SOCKET).read_bytes())
    measured=cases(exe,receipt["cuts"]["second_frame_sha256"])
    return {"schema":"stopped-committed-reader-v1","source_revision":"fa743372acfba09f981a130afa42fbbd6f3ca553",
            "parents_sha256":PINS,"tools_sha256":records[FRAGMENT]["tools_sha256"],
            "inputs_sha256":{**{"proof/stopped-committed-reader/"+n:digest(HERE/n)
                                   for n in ("README.md","check.py","cases.py","cursor.rs","observer.rs","runner.rs")},
                             OBS:digest(root/OBS),FINITE:digest(root/FINITE)},
            "staged_sha256":{p.name:digest(p) for p in sorted(work.glob("*.rs"))},
            "strict_joined":int(count[1]),"semantic_controls":controls(work,entry,flags),"runtime":measured,
            "images":records[FRAGMENT]["images"],"packet_game_sha256":records[FRAGMENT]["game_sha256"],
            "scope":{"theorem":"observer::same_vote","passive_observer":"observer::original_stop",
                     "byte_origin":"observer::byte_origin","initial_backlog":"replayed public prehistory or empty",
                     "missing_return_emits_eof":False,"write_cost_retained":True,"hidden_enqueues_public":False,
                     "qualified_external_eof_required":True,"underlying_os_stream_law":None,"production_probability":None}}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources",type=Path,default=HERE.parents[1])
    p.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.verus is None:
        p.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="committed-reader-") as tmp:
        obj=build(a.sources.resolve(),a.verus.resolve(),Path(tmp))
    data=(json.dumps(obj,sort_keys=True,indent=2)+"\n").encode()
    if a.check:
        require(data==(HERE/"evidence.json").read_bytes(),"receipt differs")
        print("Verified",sha256(data).hexdigest())
    else:
        sys.stdout.buffer.write(data)


if __name__=="__main__":
    main()
