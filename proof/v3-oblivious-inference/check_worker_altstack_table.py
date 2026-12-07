"""Bind the two enabled guard schedules to the creator and child lifetimes."""
from pathlib import Path

from check_child_start_table import site_lines
from check_dispatcher_parent_table import render_schedule

TABLE = Path(__file__).with_name("worker_altstack_table.rs")
PINS = {
    "disabled": (3785, "766bd6010762400dc4ff97c60692bd27cc1b2b210f7503711ba454440c9b8508"),
    "registered": (3814, "f12efb9174f9e46d91e1c5489aeb300bc6cf97c65220b5dc3a33bcb71002cb84"),
}


def render(traces):
    generator = Path(__file__).name
    parent = traces["disabled"][:996]
    pcs = [row[0] for row in parent]
    if (parent != traces["registered"][:996] or pcs[0] != 0xdb3f30
            or pcs[-1] != 0xdeb867 or pcs.count(0xdeb867) != 1):
        raise ValueError("different first worker creation")
    lines = ["pub mod parent {", render_schedule(pcs, generator).rstrip(), "}", "pub mod child {"]
    children = {name: rows[996:] for name, rows in traces.items()}
    lines.extend(site_lines(children, PINS, generator))
    lines.extend(["pub proof fn boundaries(r:bool)",
                  "    ensures sites(r,0xdeb869)==seq![1int],",
                  "        sites(r,0xd5956b)==seq![if r {3814int} else {3785int}],", "{}", "}", "}", ""])
    return "\n".join(lines)


def validate(traces):
    if render(traces) != TABLE.read_text():
        raise ValueError("different enabled guard proof table")
