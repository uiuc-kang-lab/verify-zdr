"""Bind the completed generator and its 16-byte installation to the sampled service slot."""
from pathlib import Path

from check_timed_poll import dominates


def validate(code,codec_counts):
    start=min(code)
    call=start+0x114
    begin=code[call][0]
    last=start+0x1e3
    release=start+0x298
    dominates(code,last,(call,begin))
    dominates(code,release,(last,code[last][0]))
    pc=begin
    seen=[]
    calls=[]
    while pc<=last:
        nxt,op=code[pc]
        if op.startswith("call "):
            calls.append(pc-start)
        if op.startswith(("j","ret")) or nxt<=pc:
            raise ValueError("different post-generation installation path")
        seen.append(pc)
        pc=nxt
    if calls!=[0x124,0x12f,0x14b] or code[last][1]!="mov %al,0xf(%r14)" or code[release][1]!="mov %al,0x10(%r14)":
        raise ValueError("different last slot byte, release flag or helper")
    # helper_counts independently establishes the ID wipe at 22. Cancellation
    # has a separate, state-dependent count in worker_instruction_count.rs.
    n=len(seen)+22+codec_counts[1]
    theorem=Path(__file__).with_name("service_model_floor.rs").read_text()
    if f"pub const INSTALL:u64={n};" not in theorem:
        raise ValueError("different native installation count")
    return n
