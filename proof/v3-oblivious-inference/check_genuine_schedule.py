"""Check the application theorem's compressed PC table against the native symbolic replay."""
from itertools import groupby
from pathlib import Path


# Call instructions of the remaining, separately accounted callee bodies.
# Each occurs once. The two integrated callees (mask and record wipe) continue
# advancing the certified PC sequence inside their own frames.
CALL_SITES = (0xa792a2,0xa792b0,0xa79330,0xa79348,0xa79388,0xa79475,0xa794d0,
              0xa794f1,0xa79572,0xa7961e,0xa7964b,0xa796dd,0xa799d5,0xa799df)


WIPE_HEADS = (0xa796a0,0xa799f0)


def verus_table(order):
    wipes = {}
    for head in WIPE_HEADS:
        first = order.index(head)
        steps = tuple(order[first:first+7])
        stop = first+263*len(steps)
        if (len(set(steps))!=7 or list(steps)*263!=order[first:stop] or
                set(steps).intersection(order[:first]+order[stop:])):
            raise ValueError("different 1,052-byte wipe schedule")
        wipes[first]=(stop,steps)
    edges=set(wipes)|{stop for stop,_ in wipes.values()}
    # Keep the directly observed call sites as singleton blocks. Every other
    # block has an increasing PC range that lies strictly between call sites.
    blocks = []
    start = 0
    for i in range(1,len(order)+1):
        boundary = (i in edges or i==len(order) or not 0 < order[i]-order[i-1] <= 15
                    or any(order[i-1]<=site<=order[i] for site in CALL_SITES))
        if boundary:
            blocks.append(tuple(order[start:i]))
            start = i
    lines = ["//! Generated from the enrolled ELF by check_genuine_schedule.py.",
             "use vstd::prelude::*;", "verus! {", f"pub const TOTAL:u64={len(order)};"]
    lines.append("pub open spec fn wipe_head(second:bool)->int {")
    first,second=wipes
    lines.append(f"    if second {{ {second} }} else {{ {first} }}")
    lines.extend(["}", "pub open spec fn wipe_pc(second:bool,phase:int)->u64 {"])
    for phase,(a,b) in enumerate(zip(wipes[first][1],wipes[second][1])):
        lines.append(f"    if phase=={phase} {{ if second {{ {b:#x} }} else {{ {a:#x} }} }} else")
    lines.extend(["    { 0 }","}"])
    body = ["pub closed spec fn pc(i:int)->u64 {"]
    start = 0
    for block, same in groupby(blocks):
        stop = start + len(block)*sum(1 for _ in same)
        if start in wipes:
            if (stop,block)!=wipes[start]:
                raise ValueError("wipe was split or merged with another basic block")
            second=str(start!=first).lower()
            body.append(f"    if {start}<=i<{stop} {{ wipe_pc({second},(i-{start})%7) }} else")
        elif len(block)==1:
            body.append(f"    if {start}<=i<{stop} {{ {block[0]:#x}u64 }} else")
        else:
            # Keep the large value arrays opaque during interval proofs. The
            # range check lets Verus prove site uniqueness without a 4,982-case split.
            lines.extend(["#[verifier::opaque]",f"spec fn block_{start}(j:int)->u64 {{ seq!["])
            for k in range(0,len(block),8):
                lines.append("    "+", ".join(f"{pc:#x}u64" for pc in block[k:k+8])+",")
            lines.append("][j] }")
            body.append(f"    if {start}<=i<{stop} {{ bounded(block_{start}((i-{start})%{len(block)}),"
                        f"{block[0]:#x},{block[-1]:#x}) }} else")
        start = stop
    lines.extend(["spec fn bounded(pc:u64,lo:u64,hi:u64)->u64 { if lo<=pc<=hi {pc} else {0} }",
                  *body, "    { 0 }","}", "pub open spec fn after_call(site:u64)->Option<nat> {"])
    for site in CALL_SITES:
        if order.count(site)!=1:
            raise ValueError("opaque call site occurs more or less than once")
        lines.append(f"    if site=={site:#x} {{ Some({order.index(site)+1}) }} else")
    lines.extend(["    { None }","}",
                  "pub proof fn locate(i:int,site:u64)",
                  "    requires 0<=i<TOTAL,after_call(site).is_some(),",
                  "    ensures (pc(i)==site)==(i+1==after_call(site).unwrap()),","{}",
                  "pub proof fn locate_wipe(i:int,second:bool,phase:int)",
                  "    requires 0<=i<TOTAL,0<=phase<7,",
                  "    ensures (pc(i)==wipe_pc(second,phase))==({",
                  "        let d=i-wipe_head(second); 0<=d<1841 && d%7==phase",
                  "    }),","{}","}",""])
    return "\n".join(lines)


def verify_table(order):
    model = Path(__file__).with_name("genuine_pc_table.rs")
    if verus_table(order) != model.read_text():
        raise ValueError("Verus PC table differs from native replay")
