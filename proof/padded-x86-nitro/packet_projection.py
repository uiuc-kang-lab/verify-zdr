"""Verify receiver-visible response construction against the signed packet-session record."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

from pending_writer import check as pending
from response_ready import HERE, RANK


def specialization(record):
    t=record["transport"]
    route=f'Route{{src_cid:{t["enclave_cid"]},src_port:{t["service_port"]},dst_cid:{t["parent_cid"]},dst_port:{t["parent_port"]}}}'
    total=0
    lengths=t["response_packets"]
    clauses=[]
    lines=["assert(ns.take(0) =~= Seq::<Notice>::empty());","assert(frontier(route,0,ns.take(0))==0);"]
    for i,n in enumerate(lengths,1):
        total+=n
        clause=f'frontier(route,0,ns.take({i}))=={total}'
        clauses.append("&&& "+clause)
        lines+= [f'assert(ns.take({i}).drop_last() =~= ns.take({i-1}));',
                 f'assert(ns.take({i}).last()==(route,true,{n}));',f'assert({clause});']
    if total!=61474 or not all(n>0 for n in lengths):
        raise ValueError("wrong response extent")
    setup="let route="+route+";let ns=seq!["+ ",".join(f"(route,true,{n}usize)" for n in lengths)+"];"
    return "verus! {pub proof fn measured_packets() ensures ({"+setup+"\n"+"\n".join(clauses)+"\n}),{"+setup+"\n"+"\n".join(lines)+"\n}}"


def verify(work):
    rank=runpy.run_path(str(RANK))
    sha=rank["sha"]
    root=HERE.parents[1]
    record=json.loads((HERE/"packet-session-evidence.json").read_bytes())
    for folder,field in ((HERE,record["inputs_sha256"]),(HERE/"packet-session",record["session"]["archive_sha256"])):
        if any(sha(folder/key)!=digest for key,digest in field.items()):
            raise ValueError("different packet qualification inputs")
    case=specialization(record)
    previous=pending(work)
    driver=rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native=rank["load"]("roster_driver",rank["ROSTER_BUILD"])
    parent=work/"pending_writer.rs"
    with parent.open("a") as f:
        f.write('\n#[path="packet_response.rs"] pub mod packet_response;\n')
    target=work/"packet_response.rs"
    src=(HERE/target.name).read_text()+case
    src+='\n#[path="packet_test.rs"] pub mod packet_test;\n'
    target.write_text(src)
    game=work/"packet_test.rs"
    game_src=(HERE/game.name).read_text()
    game.write_text(game_src)
    flags=[Path(os.environ["ZDR_VERUS"]).resolve(),"--crate-type","lib","--edition=2021","--num-threads","3",
           "--rlimit","100","--triggers-mode","silent",*native.import_flags(work/"roster",work/"boundary")]
    actor=work/"response_dispatch.rs"
    count=driver.strict([*flags,"--no-cheating","--compile",actor],work)
    rejected=[]
    for label,fn,old,new in (
        ("ignore_destination_port","Receiver::packet","route.dst_port!=self.route.dst_port || ",""),
        ("release_control_payload","Receiver::packet","|| !rw || len==0","|| len==0"),
        ("require_guest_completion","Receiver::packet","|| len==0 ||","|| len!=61474 ||"),
        ("omit_response_preparation","Receiver::reserve","source.observe(worker,BEFORE_SEAL);",""),
    ):
        if src.count(old)!=1:
            raise ValueError("ambiguous negative control: "+label)
        target.write_text(src.replace(old,new))
        try:
            code,log=driver.run([*flags,"--verify-only-module","pending_writer::packet_response","--verify-function",fn,actor],work)
        finally:
            target.write_text(src)
        if code!=1 or not re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied)",log,re.M):
            raise ValueError(label+"\n"+log[-3500:])
        rejected.append(label)
    label="discard_the_current_fragment_before_the_next_choice"
    previous_call="h.deliver(n,payload);fuel-=1;"
    if game_src.count(previous_call)!=1:
        raise ValueError("changed adaptive driver")
    game.write_text(game_src.replace(previous_call,"h.deliver(n,None);fuel-=1;"))
    try:
        code,log=driver.run([*flags,"--verify-only-module","pending_writer::packet_response::packet_test","--verify-function","drive",actor],work)
    finally:
        game.write_text(game_src)
    if code!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied)",log,re.M):
        raise ValueError(label+"\n"+log[-3500:])
    rejected.append(label)
    inputs=[HERE/key for key in ("packet_response.rs","packet_test.rs","packet_projection.py","packet-session-evidence.json")]
    return {"verified":count,"controls":rejected,"pending_verified":previous["verified"],
            "flags":previous["flags"],"toolchain":previous["toolchain"],
            "inputs_sha256":{**previous["inputs_sha256"],**{str(p.relative_to(root)):sha(p) for p in inputs}},
            "staged_sha256":{**previous["staged_sha256"],parent.name:sha(parent),target.name:sha(target),game.name:sha(game)}}


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(verify(Path(directory)),indent=2,sort_keys=True))
