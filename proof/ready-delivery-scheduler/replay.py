"""Replay public ready-owner scheduling at the original packet arbiter."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from ready_stage import HERE,PARENT,PIN,check_pin,digest,stage

ARBITER="proof/overlapping-packet-arbiter/evidence.json"

# Scope each substitution to an executable or proof body in the new overlay, and
# require its located semantic diagnostic. A timeout or compilation error fails.
MUTANTS={
    "reverse_public_owner_priority":("fn prefer_old","=>i<=j,","=>i>=j,"),
    "forget_owed_sibling":("fn action","if let Some(j)=self.owed {ReadyAction::Send(j)}",
                          "if let Some(_)=self.owed {ReadyAction::Serve(self.stored)}"),
    "treat_inflight_as_available":("fn action","} else if self.delivered<self.stored {ReadyAction::Send(self.delivered)}",
                    "} else if self.active && self.delivered==self.stored {ReadyAction::Send(self.stored)} else if self.delivered<self.stored {ReadyAction::Send(self.delivered)}"),
    "retain_delivered_sibling":("fn send","Some(if i==d {d+1} else {d})","Some(i)"),
    "compare_first_owner_twice":("fn choose_public","let second=self.board.rows[b].owner;","let second=self.board.rows[a].owner;"),
    "fabricate_quota_stop":("pub fn advance","Movement::Reply(i,ans)","Movement::Reply(i,None)"),
    "undercharge_new_release":("pub proof fn step_laws","if e is Release {3int} else {-1int}","if e is Release {2int} else {-1int}"),
}

def reject(work,entry,flags,capture):
    source=entry.read_text()
    base=source.index("pub enum ReadyAction ")
    results={}
    for label,(method,before,after) in MUTANTS.items():
        matches=list(re.finditer(r"(?m)^( *)"+re.escape(method)+r"\(",source[base:]))
        if len(matches)!=1:
            raise ValueError(f"ambiguous method {method}")
        m=matches[0];start=base+m.start()
        end=source.index("\n"+m[1]+"}",start)+len(m[1])+2
        block=source[start:end]
        if block.count(before)!=1:
            raise ValueError(f"ambiguous mutation {label}")
        replaced=block.replace(before,after)
        entry.write_text(source[:start]+replaced+source[end:])
        try:
            status,log=capture([*flags,entry],work,ok=False)
        finally:
            entry.write_text(source)
        lo=source.count("\n",0,start)+1
        hi=lo+replaced.count("\n")
        errors=re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)\n"
                          r"\s*--> [^\n]*"+re.escape(entry.name)+r":(\d+):\d+",log,re.M)
        local=sorted({msg for msg,n in errors if lo<=int(n)<=hi})
        if (not status or not local or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"error\[E|partial verification|timeout|timed out|resource limit",log,re.I)):
            raise ValueError(f"missing semantic rejection in {method} for {label}\n"+log)
        results[label]={"checked_method":method.split()[-1],"failed_obligations":local}
    return results


def vectors(work,root,entry,verus,rustc,capture):
    import archive
    from_path=(root/ARBITER).parent
    span=archive.render(root,work/"archive_inputs.rs")
    # The pinned renderer checks both profiles have byte-for-byte equal input tokens.
    # Independently compare each fresh run against that profile's archived return bytes.
    import native_relay_stopping as relay
    shutil.copy(from_path/"vectors.rs",work/"frozen_vectors.rs")
    shutil.copy(HERE/"vectors.rs",work/"ready_vectors.rs")
    main=work/"harness.rs"
    main.write_text('mod examples {include!("frozen_vectors.rs");include!("ready_vectors.rs");}\n'
                    'fn main(){examples::run_case(&std::env::args().nth(1).unwrap());}\n')
    deps=["--edition=2021","-L",f"dependency={verus.parent}"]
    capture([rustc,*deps,"--crate-name","application_scheduler","--crate-type","rlib","--extern",
             f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry],work)
    capture([rustc,*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o",work/"examples",main],work)
    profiles={}
    for profile in ("max","cortex-a53"):
        tokens=relay.archived("honest",profile)
        lanes=["original","framed"]
        incoming=[bytearray(),bytearray()]
        released=[];replied=[];wires=[]
        for row in tokens:
            if row["phase"]=="first" and row["kind"]=="write":
                lane=lanes.index(row["destination"].split("/")[0])
                incoming[lane].extend(bytes.fromhex(row["bytes"]))
                if len(incoming[lane])==52:
                    released.append(lane)
            if row["phase"]=="second" and row["kind"]=="read":
                replied.append(lanes.index(row["source"].split("/")[0]))
                wires.append(row["bytes"])
        _,out=capture([work/"examples",profile],work)
        record=json.loads(out)
        if record!={"profile":profile,"release":released,"service":released,"reply":replied,"wires":wires}:
            raise ValueError(f"changed observed release/reply sequence or packet bytes for {profile}: {record}")
        if (released,replied)!=([1,0],[0,1]):
            raise ValueError("changed archive scope")
        profiles[profile]={"release_lanes":released,"service_lanes_in_model":record["service"],
                           "reply_lanes":replied,"wires":record["wires"],"reply_frame_sha256":[sha256(bytes.fromhex(s)).hexdigest() for s in wires]}
    _,out=capture([work/"examples","controls"],work)
    contrasts=json.loads(out)
    if contrasts!={"blocked_reply_lanes":[1,0],"opposite_release_reply_lanes":[0,1],"original_causal_both_orders":True,
                   "late_higher_owner_waited":True,"genuine_quota_stop":True}:
        raise ValueError("changed readiness/refusal controls")
    return {"archive_public_span":span,"archived_release_lanes":[1,0],"archived_reply_lanes":[0,1],"policy_reply_lanes":[0,1],
            "profiles":profiles,"contrasts":contrasts}


def check(work,root,verus,rustc):
    work.mkdir(parents=True,exist_ok=True)
    entry=stage(root,work)
    from check_executable_observer import capture,strict
    fifo=json.loads((root/PARENT).read_bytes())
    check_pin(root/ARBITER,fifo["parent_sha256"][ARBITER])
    arbiter=json.loads((root/ARBITER).read_bytes())
    for name,h in fifo["tools_sha256"].items():
        check_pin(verus.parent/name,h)
    _,version=capture([rustc,"-Vv"],work)
    if version.strip()!=fifo["rustc"]:
        raise ValueError("Rust compiler version changed")
    flags=[verus,"--no-cheating","--crate-name","application_scheduler","--crate-type","lib",
           "--num-threads","1","--triggers-mode","silent","--out-dir",work]
    count=strict([*flags,entry],work)
    if count!=352:
        raise ValueError(f"expected 352 complete obligations, got {count}")
    inputs=["README.md","policy.rs","controller.rs","ready_stage.py","replay.py","vectors.rs"]
    return {
        "source_revision":"8030c8c7085fbc23567a19212f47c1f01f364c4b",
        "parent_sha256":{PARENT:PIN},"game_sha256":arbiter["game_sha256"],"charged_ports":arbiter["charged_ports"],
        "inputs_sha256":{"proof/ready-delivery-scheduler/"+n:digest(HERE/n) for n in inputs},
        "tools_sha256":fifo["tools_sha256"],"rustc":version.strip(),
        "staged_entry_sha256":digest(entry),"strict_including_dependencies":count,
        "host_vectors":vectors(work,root,entry,verus,rustc,capture),
        "semantic_controls":reject(work,entry,flags,capture),
        "scope":{"production_probability":None,"native_hidden_service_order":None,
                 "domain":"Two buffered original worker answers; FIFO service, public-owner priority inside each ready pair, forced sibling drain."},
    }


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=HERE.parents[1])
    parser.add_argument("--work",type=Path)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="ready-delivery-") as tmp:
        result=check((args.work or Path(tmp)).resolve(),args.source_root.resolve(),args.verus.resolve(),args.rustc)
    print(json.dumps(result,sort_keys=True,indent=2))
