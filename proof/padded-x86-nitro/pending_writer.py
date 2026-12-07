"""Verify pending response publication on the freshly qualified stock sender."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

from pending_response import HERE, response, sha, validate
from response_ready import qualify, RANK


def cases():
    record=json.loads((HERE/"pending-response-evidence.json").read_bytes())
    for name,digest in record["inputs_sha256"].items():
        if sha((HERE/name).read_bytes())!=digest:
            raise ValueError("changed native witness input: "+name)
    validate(record,response())
    if (record["service_sha256"]!=json.loads((HERE/"response-markers-evidence.json").read_bytes())["service_sha256"]
            or record["transport"]!="Linux AF_VSOCK CID_LOCAL" or record["receive_window"]!=4096):
        raise ValueError("different reference run")
    first,middle,last=[row["peer_frame_bytes"] for row in record["cuts"]]
    return f"""
verus! {{
pub proof fn sampled_pending_body()
    ensures ({{
        let s=Cursor{{returned:4,seen:{first},state:Writer::Pending}};
        let events=seq![Event::Peer({middle-first}),Event::Peer({last-middle})];
        let t=Cursor{{returned:4,seen:{last},state:Writer::Pending}};
        &&& run(s,events)==Some(t)
        &&& trace(s,minimum(s),events,witness(s,events),t)
        &&& advance(t,Event::Returned(Step::Progress({last-5}))).is_none()
        &&& advance(t,Event::Returned(Step::Interrupted)).is_none()
        &&& advance(t,Event::Returned(Step::Progress({last-4}))).is_some()
    }}),
{{
    let s=Cursor{{returned:4,seen:{first},state:Writer::Pending}};
    let events=seq![Event::Peer({middle-first}),Event::Peer({last-middle})];
    let t=Cursor{{returned:4,seen:{last},state:Writer::Pending}};
    reveal_with_fuel(run,4);
    assert(events.skip(1)==seq![Event::Peer({last-middle})]);
    assert(events.skip(1).skip(1)==Seq::<Event>::empty());
    online_schedule(s,events,t);
}}
}}
"""


def check(work):
    case=cases()
    predecessor=qualify(work)
    rank=runpy.run_path(str(RANK))
    driver=rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native=rank["load"]("roster_driver",rank["ROSTER_BUILD"])
    root=HERE.parents[1]
    actor=work/"response_dispatch.rs"
    with actor.open("a") as src:
        src.write('\n#[path="pending_writer.rs"] pub mod pending_writer;\n')
    pending=work/"pending_writer.rs"
    original=(HERE/pending.name).read_text()+case
    pending.write_text(original)
    args=[Path(os.environ["ZDR_VERUS"]).resolve(),"--crate-type","lib","--edition=2021","--num-threads","3",
          "--rlimit","100","--triggers-mode","silent",*native.import_flags(work/"roster",work/"boundary")]
    count=driver.strict([*args,"--no-cheating","--compile",actor],work)
    controls=[]
    for name,fn,before,after in (
        ("wait_for_sender_return","Flight::observe","{end}else{s.returned}","{s.returned}else{s.returned}"),
        ("let_header_reads_cross_into_body","Flight::observe","if s.returned<4{4usize}else{61474usize}","61474usize"),
        ("credit_unread_bytes_on_interruption","Flight::observe","Step::Interrupted if s.seen<=s.returned=>self.cursor","Step::Interrupted=>self.cursor"),
        ("forget_observed_pending_bytes","online_schedule","seq![(minimum(t),t)]","seq![(t.returned,t)]"),
        ("give_the_peer_a_different_byte","Flight::observe","v.push(self.wire[j]);","v.push(self.wire[j]^1);"),
    ):
        if original.count(before)!=1:
            raise ValueError("ambiguous mutation "+name)
        pending.write_text(original.replace(before,after))
        try:
            code,log=driver.run([*args,"--verify-only-module","pending_writer","--verify-function",fn,actor],work)
        finally:
            pending.write_text(original)
        if code!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied|precondition not satisfied)",log,re.M):
            raise ValueError(name+"\n"+log[-3500:])
        controls.append(name)
    paths=[HERE/name for name in ("pending_writer.py","pending_writer.rs","pending_response.py","pending-response-evidence.json")]
    return {"verified":count,"fresh_channel_verified":predecessor["verified"],"controls":controls,
            "flags":predecessor["flags"],"toolchain":predecessor["toolchain"],
            "inputs_sha256":{**predecessor["inputs_sha256"],**{str(p.relative_to(root)):rank["sha"](p) for p in paths}},
            "staged_sha256":{**predecessor["staged_sha256"],actor.name:rank["sha"](actor),pending.name:rank["sha"](pending)}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
