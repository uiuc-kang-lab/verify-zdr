"""Export the checked clone3 boundary and verify disjoint post-birth data addresses."""
import argparse
import json
from pathlib import Path

TABLE=Path(__file__).with_name("clone_pc_table.rs")
CHILD_STACK_WORD=0x681fff38


def render(trace,access):
    parent,child=trace["parent"],trace["child"]
    if parent[:1002]!=child[:1002] or len(parent)!=1036 or len(child)!=1008 or parent[1001]!=0xdeb867:
        raise ValueError("different clone boundary")
    for role,sequence in (("parent",parent[1002:]),("child",child[1002:])):
        rows=access[role]
        if [pc for pc,_,_ in rows]!=sequence:
            raise ValueError("different post-clone memory trace")
        for pc,reads,writes in rows:
            for address,width in reads+writes:
                if width<=0:
                    raise ValueError("invalid access width")
                for byte in range(address,address+width):
                    if (CHILD_STACK_WORD<=byte<CHILD_STACK_WORD+8)!=(role=="child"):
                        raise ValueError(f"access outside thread partition at {pc:x}")
    out=["//! Generated from check_worker_clone.py by check_clone_interleaving.py.",
         "use vstd::prelude::*;","verus! {",f"pub const CHILD_WORD:u64=0x{CHILD_STACK_WORD:x};"]
    for name,rows in (("birth",parent[:1002]),("parent",parent[1002:]),("child",child[1002:])):
        out.append(f"pub closed spec fn {name}()->Seq<u64> {{")
        groups=["seq!["+ ",".join(f"0x{v:x}u64" for v in rows[i:i+10])+"]" for i in range(0,len(rows),10)]
        while len(groups)>1:
            groups=[("("+groups[i]+"+\n    "+groups[i+1]+")") if i+1<len(groups) else groups[i]
                    for i in range(0,len(groups),2)]
        out.append("    "+groups[0])
        out.append("}")
    out.extend(["pub proof fn lengths()", "    ensures birth().len()==1002,parent().len()==34,child().len()==6,",
                "        birth().first()==0xdb3f30,birth().last()==0xdeb867,",
                "        parent().first()==0xdeb869,child().first()==0xdeb869,", "{}", "}", ""])
    return "\n".join(out)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("native",type=Path,help="check_worker_clone.py --pcs output")
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    table=render(json.loads(args.native.read_text()),json.loads(args.native.with_suffix(".access.json").read_text()))
    if args.write:
        TABLE.write_text(table)
    elif TABLE.read_text()!=table:
        raise ValueError("different worker birth table")
