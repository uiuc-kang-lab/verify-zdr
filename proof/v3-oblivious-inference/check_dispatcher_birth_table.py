"""Bind the second pthread creation and the two return paths to Verus."""
from pathlib import Path

from check_dispatcher_parent_table import render_schedule

TABLE=Path(__file__).with_name("dispatcher_birth_table.rs")


def render(traces):
    common=None
    suffixes={}
    for role,extent in (("parent",34),("child",6)):
        for config in ("disabled","registered"):
            pcs=[pc for pc,_,_ in traces[f"{role}_{config}"]]
            head,tail=pcs[:894],pcs[894:]
            if len(head)!=894 or head[0]!=0xdb3f30 or head[-1]!=0xdeb867 or head.count(0xdeb867)!=1:
                raise ValueError("different notification clone boundary")
            if len(tail)!=extent or tail[0]!=0xdeb869 or (common is not None and common!=head):
                raise ValueError("different notification clone projection")
            if tail!=suffixes.setdefault(role,tail):
                raise ValueError("different notification return PCs")
            common=head
    schedule=render_schedule(common,"check_dispatcher_birth_table.py")
    lines=schedule.splitlines()[:-1]
    for role,pcs in suffixes.items():
        pcs_expr="seq!["+ ",".join(f"0x{pc:x}u64" for pc in pcs)+"]"
        lines.append(f"pub closed spec fn {role}()->Seq<u64> {{{pcs_expr}}}")
    lines.extend(["pub proof fn returns() ensures parent().len()==34,child().len()==6 {}","}",""])
    return "\n".join(lines)


def validate(traces):
    if render(traces)!=TABLE.read_text():
        raise ValueError("different notification birth proof table")
