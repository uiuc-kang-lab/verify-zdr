"""Follow the two actual caller edges without assigning a numerical stack address."""
import struct
from pathlib import Path

from accepted_socket_machine import Address, analyze, def_sites
from kv_lifetime_machine import decoded
from images import require, sha

WORKER, START, LAST, CALL, TARGET = 0xb05778, 0xb0e428, 0xb0e70c, 0xb0e720, 0xb080e0
WORKER_CALL = 0xb0599c
SAVED = {"sp":0,"x29":1056,"x21":1200}
ENTRY = {"sp":0,"x0":1200,"x1":960,"x2":32,"x3":104,"x8":544}
SIZES = {"worker":1728,"start":1028}
DIGESTS = {"worker":"5752d4c12c623527983e9563f8eedb433b67a86f405ecb80581ad565b14cd623",
           "start":"06003bce5eba2e4114930350f5f827c942db9feea28448be5626e06b418bbeab"}


def direct(code, pc, dest):
    word,=struct.unpack("<I",code[pc].bytes)
    imm=(word&0x3ffffff)<<2
    offset=imm-(1<<28) if imm&(1<<27) else imm
    require(word>>26==0b100101 and pc+offset==dest,"wrong native BL")


def origins(row,wanted):
    for reg,offset in wanted.items():
        require(row.get(reg)==Address("stack",offset),f"wrong reaching {reg} at offset {offset}")
    return wanted


def arriving(worker,start):
    # Anchor the coordinate system at E-3312, where E is arbitrary worker
    # entry SP. Unknown stack slots carry no caller register identities.
    prior,_,worker_calls=analyze(worker,WORKER,WORKER_CALL,{"sp":Address("stack",3312)},{})
    direct(worker,WORKER_CALL,START)
    entry=prior[WORKER_CALL]
    origins(entry,{"sp":1136,"x0":1200,"x1":1456,"x2":1264,"x8":2528})
    known={k:v for k,v in entry.items() if isinstance(k,str)}
    states,_,start_calls=analyze(start,START,CALL,known,{})
    direct(start,CALL,TARGET)
    origins(states[LAST],SAVED)
    origins(states[CALL],ENTRY)
    sources={}
    for reg in SAVED:
        pcs=def_sites(start,reg,START,LAST)
        require(None not in pcs,"cut register has unaccounted origin")
        sources[reg]=[hex(p) for p in sorted(pcs)]
    return {"worker_entry_sp_offset":3312,"worker_call":hex(WORKER_CALL),
            "start_entry":hex(START),"start_tail":hex(LAST),"constructor_call":hex(CALL),
            "constructor_entry":hex(TARGET),"return_address":hex(CALL+4),
            "callee_preserved_origins":sources,"tail_registers":SAVED,"call_registers":ENTRY,
            "worker_entry_states":len(prior),"start_entry_states":len(states),
            "returned_calls":[[hex(p),hex(t) if t is not None else "indirect"]
                              for p,t in sorted(worker_calls|start_calls)]}


def check_image(img,work):
    raw=[img.at(base,SIZES[name]) for base,name in ((WORKER,"worker"),(START,"start"))]
    require([sha(v) for v in raw]==list(DIGESTS.values()),"changed pinned caller code")
    worker,start=[decoded(b,a) for b,a in zip(raw,(WORKER,START))]
    result=arriving(worker,start)
    snippet=img.at(LAST,CALL+4-LAST)
    (work/"call_tail.bin").write_bytes(snippet)
    # Byte substitutions in memory only. The checker must fail below its
    # whole-file and whole-symbol digest checks, on the actual reached fact.
    controls={}
    for label,block,pc,new_word,why in (
            ("worker_receiver","worker",0xb05988,0x910103e1,"wrong reaching x0"),
            ("lost_preserved_receiver","start",0xb0e46c,0xaa0103f5,"wrong reaching x21"),
            ("public_in_private_slot","start",0xb0e710,0x910083e1,"wrong reaching x1"),
            ("different_binding","start",0xb0e718,0x9101c3e3,"wrong reaching x3"),
            ("wrong_call","start",CALL,0x94000001,"wrong native BL")):
        changed=dict(worker if block=="worker" else start)
        changed.update(decoded(struct.pack("<I",new_word),pc))
        try:
            arriving(changed,start) if block=="worker" else arriving(worker,changed)
        except ValueError as err:
            require(str(err).startswith(why),"control rejected at unintended check: "+str(err))
            controls[label]=str(err)
        else:
            raise ValueError("accepted semantic control "+label)
    return result,controls,sha(snippet)
