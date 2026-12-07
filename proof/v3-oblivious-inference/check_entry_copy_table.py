"""Bind per-implementation retirement tables to the certified native copy traces."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def schedules_from_trace(trace):
    raw=trace.read_bytes().rstrip(b"\n")
    if sha256(raw).hexdigest()!="70d931a91ee147f0508b8c726bfe2c089de76a44b2bfe1aac4315a775eee364e":
        raise ValueError("different native PC and access traces")
    schedules={}
    for target,arms in json.loads(raw).items():
        for side,rows in enumerate(arms):
            pcs=[pc for pc,_ in rows]
            if int(target,16)==0xdc5990:
                # One completed, uninterrupted architectural REP MOVSB.
                start=pcs.index(0xdc59ab)
                n=(283,304)[side]
                if pcs[start:start+n]!=[0xdc59ab]*n or pcs.count(0xdc59ab)!=n:
                    raise ValueError("wrong REP extent")
                pcs[start:start+n]=[0xdc59ab]
            schedules[(target,side)]=pcs
    return schedules


def render(schedules):
    lines=["//! Generated from the native schedules by check_entry_copy_table.py.",
           "use vstd::prelude::*;", "verus! {",
           "pub open spec fn known(t:u64)->bool {",
           "    "+" || ".join("t=="+t for t,s in schedules if s==0),"}",
           "pub closed spec fn pcs(t:u64,second:bool)->Seq<u64> {","    match (t,second) {"]
    for (t,s),pcs in schedules.items():
        lines.append(f"        ({t},{str(bool(s)).lower()})=>seq![")
        for i in range(0,len(pcs),8):
            lines.append("            "+", ".join(f"{pc:#x}u64" for pc in pcs[i:i+8])+",")
        lines.append("        ],")
    lines+=["        _=>Seq::empty(),","    }","}",
            "pub open spec fn pair_count(t:u64)->nat {","    match t {"]
    for t,s in schedules:
        if s==0:
            lines.append(f"        {t}=>{len(schedules[t,0])+len(schedules[t,1])},")
    lines+=["        _=>0,","    }","}","pub proof fn lengths(t:u64)",
            "    ensures pcs(t,false).len()+pcs(t,true).len()==pair_count(t),",
            "        known(t) ==> 20<=pair_count(t)<=220,","{}","}",""]
    return "\n".join(lines)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace",type=Path,help="JSON from check_genuine_entry_copies.py --trace-out")
    cli.add_argument("--write",action="store_true")
    cli.add_argument("--stop",nargs=3,metavar=("IFUNC","COPY","LAST_RETIRED_PC"),
                     help="show candidate local retirement counts, COPY is 1 or 2")
    args=cli.parse_args()
    table=HERE/"entry_copy_table.rs"
    schedules=schedules_from_trace(args.trace)
    contents=render(schedules)
    if args.write:
        table.write_text(contents)
    elif table.read_text()!=contents:
        raise ValueError("different Verus copy tables")
    if args.stop:
        target,side,pc=args.stop
        if side not in ("1","2"):
            cli.error("COPY must be 1 or 2")
        pcs=schedules.get((hex(int(target,0)),int(side)-1))
        if pcs is None:
            cli.error("unknown implementation")
        possible=[i+1 for i,retired in enumerate(pcs) if retired==int(pc,0)]
        if not possible:
            cli.error("PC cannot be the last retired instruction in that copy")
        print(json.dumps(possible))
