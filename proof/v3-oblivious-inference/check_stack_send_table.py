"""Pin each public transition of the candidate framed sender to its native ordinal table."""
from pathlib import Path
from check_worker_transport_table import ordinal_lines

TABLE=Path(__file__).with_name("stack_send_table.rs")
SENDTO=0xdb9e8c
RETURN=0xa7e034
SIZES=(15301,97,161,153,142)


def render(phases):
    out=["//! Generated from the enrolled inline-buffer worker sender.","use vstd::prelude::*;","verus! {"]
    for ix,(name,rows) in enumerate(zip(("first","short_write","cold_interrupt","warm_interrupt","finish"),phases)):
        if len(rows)!=SIZES[ix] or rows[-1][0]!=(RETURN if ix==4 else SENDTO):
            raise ValueError("different native send boundary")
        visits,lines=ordinal_lines(rows,Path(__file__).name)
        if visits[rows[-1][0]]!=[len(rows)]:
            raise ValueError("ambiguous send boundary")
        out.append(f"pub closed spec fn {name}(pc:u64)->Seq<int> {{")
        out+=lines[4:]+["        _=>Seq::empty()","    }","}"]
    out+=["pub proof fn bounds()","    ensures first(0xdb9e8c)==seq![15301int],",
          "        short_write(0xdb9e8c)==seq![97int],cold_interrupt(0xdb9e8c)==seq![161int],",
          "        warm_interrupt(0xdb9e8c)==seq![153int],finish(0xa7e034)==seq![142int],","{}","}",""]
    return "\n".join(out)


def validate(traces):
    normal,split,mixed=traces
    phases=[normal[:15301],mixed[15462:15559],mixed[15301:15462],mixed[15559:15712],normal[15301:]]
    for rows,order in [(normal,[0,4]),(split,[0,1,1,4]),(mixed,[0,2,1,3,4])]:
        actual=[r[0] for r in rows]
        expected=[r[0] for ix in order for r in phases[ix]]
        if actual!=expected:
            raise ValueError("different send retry or return schedule")
    if TABLE.read_text()!=render(phases):
        raise ValueError("different compiled send proof table")
