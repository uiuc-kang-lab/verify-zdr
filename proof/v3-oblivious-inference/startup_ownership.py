"""Encode the byte ownership used by both native replay and Verus."""
from pathlib import Path

TABLE=Path(__file__).with_name("startup_write_table.rs")


def ranges(addrs):
    out=[]
    for a in sorted(addrs):
        if out and out[-1][1]==a:
            out[-1]=(out[-1][0],a+1)
        else:
            out.append((a,a+1))
    return out


def render(parent,child):
    if parent & child:
        raise ValueError("overlapping write ownership")
    lines=["//! Generated from the enrolled scalar parent/child startup replays.",
           "use vstd::prelude::*;","verus! {","pub enum Owner { Parent, Child, ReadOnly }",
           "pub open spec fn owner(a:int)->Owner {"]
    for keyword,name,addrs in (("if","Parent",parent),("else if","Child",child)):
        clauses=[f"({lo}<=a && a<{hi})" for lo,hi in ranges(addrs)]
        lines += ["    "+keyword+" ("+"\n        || ".join(clauses)+") {Owner::"+name+"}"]
    return "\n".join(lines+["    else {Owner::ReadOnly}","}","}",""])
