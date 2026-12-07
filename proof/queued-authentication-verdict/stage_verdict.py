"""Stage the frozen queued worker, the RFC 8439 model, and read-only frame accessors."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
QUEUE="proof/queued-native-access/evidence.json"
SNOW="proof/blocked-client-packet-replay/evidence.json"
NATIVE="proof/blocked-client-continuations/evidence.json"
MATH="proof/duplex-traffic-keys/evidence.json"
PINS={QUEUE:"dc671f179ddf35bc579daa595f01d5c782ff6c238040240d673fbbe83aa0142d",
      NATIVE:"c6a40d8eaa65814c7a1e601c185dea5ab050c0c290f15b91064b7b7899e810d6",
      SNOW:"15367d13e76cbdd9380f904d42b372c5ae39a9b361084702db6875a2502f332e",
      MATH:"d51019c5cf156b84c844d59d55c8c53cb8c7ee8b6971962bdd1a30a35c09c068"}

def must(ok,why):
    if not ok: raise ValueError(why)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def checked(root):
    docs={}
    for name,pin in PINS.items():
        must(digest(root/name)==pin,"wrong parent "+name)
        d=json.loads((root/name).read_bytes())
        for group in ("parents_sha256","inputs_sha256"):
            for path,h in d.get(group,{}).items():
                must(digest(root/path)==h,"wrong source "+path)
        docs[name]=d
    return docs

def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def append(path,body):
    with path.open("a") as out: out.write("\n"+body+"\n")

def stage(root,work):
    docs=checked(root)
    parent=root/"proof/queued-native-access"
    sys.path.insert(0,str(parent))
    prior=load(parent/"build.py","queued_parent")
    entry=prior.stage(work,root)
    for name,pin in docs[QUEUE]["staged_sha256"].items():
        must(digest(entry.with_name(name))==pin,"wrong stage "+name)
    math=(root/"proof/duplex-traffic-keys/traffic.rs").read_text()
    must(digest(root/"proof/duplex-traffic-keys/traffic.rs")=="04dffce951009d374bc74fae86c438196d6044cb13462f13f10bbe372840a177","wrong RFC model")
    numerical="use vstd::prelude::*;\n"+math[math.index("verus! {"):]
    # Stop after the verified first_packet roundtrip, before the transport traits.
    numerical=numerical[:numerical.index("\n}",numerical.index("pub proof fn first_packet"))+2]+"\n}\n"
    entry.with_name("numeric_verdict.rs").write_text(numerical)
    append(entry,"pub mod numeric_verdict;")
    append(entry.with_name("application_frame.rs"),(HERE/"read_frame.rs").read_text())
    append(entry.with_name("application_lane.rs"),(HERE/"read_lane.rs").read_text())
    append(entry,(HERE/"read_scheduler.rs").read_text())
    # The original dispatcher supplies its output contract even when the open is silent.
    from assemble import post
    sessions="final(sessions).applications()"
    clause=f"{sessions}!=old(sessions).applications() ==> {sessions}.last().2.allowed({sessions}.last().0.channel)"
    for method in ("received_entered","seal_entered"):
        post(entry.with_name("application_lane.rs"),method,clause)
    post(entry,"advance_entered",clause)
    post(entry,"step_entered",clause.replace("sessions","self"))
    contract="crate::queued::verdict::classified_open"
    post(entry,"perform_observed_entered",contract+"(old(self),final(self),&op)")
    post(entry,"tick",contract+"(&old(self).machine(),&final(self).machine(),&op)")
    post(entry,"execute",contract+"(&old(self).quota().machine(),&final(self).quota().machine(),&job.op())")
    source=entry.read_text()
    anchor="    ensures ran ==> crate::queued::application_step("
    must(source.count(anchor)==1,"changed original arbiter serve")
    entry.write_text(source.replace(anchor,"    ensures ran ==> "+contract+"(&old(worker).quota().machine(),&final(worker).quota().machine(),&old(board).input(id)),\n        ran ==> crate::queued::application_step("))
    queued=entry.with_name("queued.rs")
    post(queued,"feed","(crate::monitor::response(old(self).view(),msg) matches Some((_,m)) && emission(old(self).view().current,m).is_none()) ==> res is Matched && res == Result::Matched(Matched::Ignored)")
    post(queued,"work","""final(w).runs()!=old(w).runs() ==> ({
        let r=final(w).runs().last();
        &&& final(w).runs()==old(w).runs().push(r) && r.id==id && r.op==old(self).board().input(id)
        &&& r.op==final(self).board().input(id) && final(self).board().buffered(id)==r.answer
        &&& r.before==old(w).quota().log() && r.after==final(w).quota().log()
        &&& r.returned_before==old(w).quota().machine().finished() && r.returned_after==final(w).quota().machine().finished()
        &&& crate::queued::verdict::classified_open(&old(w).quota().machine(),&final(w).quota().machine(),&r.op)
    }), final(self).tags()==old(self).tags(), final(w).runs()==old(w).runs() ==> final(w).quota()==old(w).quota()""")
    append(queued,'#[path="verdict.rs"] pub mod verdict;')
    entry.with_name("verdict.rs").write_bytes((HERE/"verdict.rs").read_bytes())
    return entry
