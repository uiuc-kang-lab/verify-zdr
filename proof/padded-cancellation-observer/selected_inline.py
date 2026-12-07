"""Check the two inlined poll decisions in the original padded service."""
import argparse
import json
from pathlib import Path
import struct
import sys

import machine
sys.path.insert(0,str(machine.HERE.parent/"nsm-issuer"))
from triton import MemoryAccess
from response_loops import Slice
from request_execution import Counterexample
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM

SITES = [(0xb0c2dc,0xb0c300,16), (0xb0c360,0xb0c380,8)]
CANCEL = 0xb0c3c4


def transfer(raw, site, outcome):
    start,call,delta = site
    s = Slice(raw,start)
    sp = s.region("frame",0x54000000,0x200).pointer
    fp = sp+s.bv(0x100)
    holder = s.region("captured_socket",0x56000000,8).pointer
    socket = s.region("socket_object",0x57000000,4).pointer
    fd = s.symbol("fd",67,32)
    s.reg(s.r.sp,sp)
    s.reg(s.r.x29,fp)
    s.mem((sp+s.bv(24)).evaluate(),holder)
    s.mem(holder.evaluate(),socket)
    s.mem(socket.evaluate(),fd)
    pfd=fp-s.bv(delta)
    loads=[sp+s.bv(24),holder,socket]
    stores=([sp+s.bv(16)] if delta==16 else [])+[pfd]
    mutable={"x0","x1","x2","x8","x9","x30","xzr","n","z","c","v"}
    for pc in range(start,call+4,4):
        ins=s.step(pc,mutable)
        for access,_ in ins.getLoadAccess():
            s.add("socket path address",access.getLeaAst(),loads.pop(0))
        for access,_ in ins.getStoreAccess():
            s.add("frame write",access.getLeaAst(),stores.pop(0))
    if loads or stores:
        raise ValueError("missing socket load or frame write")
    s.add("poll target",s.word("pc"),0xb8acfc)
    s.add("poll return address",s.word("x30"),call+4)
    s.add("pollfd address",s.word("x0"),pfd)
    s.add("one descriptor",s.word("x1"),1)
    s.add("zero timeout",s.word("x2"),0)
    s.add("captured FD",s.t.getMemoryAst(MemoryAccess(pfd.evaluate(),4)),fd)
    s.add("requested POLLRDHUP and cleared revents",s.t.getMemoryAst(MemoryAccess(pfd.evaluate()+4,4)),0x2000)
    rc=s.symbol("poll_return",0xffffffff if outcome=="error" else 1,32)
    flags=s.symbol("returned_revents",8 if outcome=="ready" else 1,16)
    error=s.a.bvslt(rc,s.bv(0,32))
    relevant=s.a.distinct(flags & s.bv(0x2038,16),s.bv(0,16))
    s.domain += [error if outcome=="error" else s.a.lnot(error)]
    if outcome!="error":
        s.domain.append(relevant if outcome=="ready" else s.a.lnot(relevant))
    s.havoc("ordinary_poll_return")
    s.reg(s.r.x0,s.a.zx(32,rc))
    s.reg(s.r.pc,s.bv(call+4))
    s.mem(pfd.evaluate()+6,flags)
    pc=call+4
    while pc not in (CANCEL,call+24):
        if not call<pc<call+24:
            raise ValueError("unexpected branch after poll")
        ins=s.step(pc,mutable)
        for access,_ in ins.getLoadAccess():
            s.add("poll returned flags address",access.getLeaAst(),pfd+s.bv(6))
        if ins.getStoreAccess():
            raise ValueError("store on poll decision path")
        pc=s.word("pc").evaluate()
    s.add("correct cancellation edge",s.word("pc"),call+24 if outcome=="continue" else CANCEL)
    s.discharged()
    return {"exit":hex(pc),"instructions":len(s.steps)}


def check(elf):
    raw=elf.read_bytes()
    selected=json.loads((machine.BUILD/"evidence.json").read_bytes())["artifacts"]["nitro-service"]
    if selected!={"sha256":machine.sha(raw),"bytes":len(raw)}:
        raise ValueError("wrong padded ELF")
    machine.callback(elf,raw)
    symbols=machine.symbols(elf)
    [(base,size)]=[v for k,v in symbols.items() if k.startswith("confined_inference::generation_verified::generate::<")]
    [(addr,code)]=[(addr,code) for addr,(flags,code,_) in machine.loads(raw) if flags==5 and addr<=base<=addr+len(code)-size]
    ops=Cs(CS_ARCH_ARM64,CS_MODE_ARM).disasm(code[base-addr:base-addr+size],base)
    calls=[i.address for i in ops if i.mnemonic=="bl" and i.op_str=="#0xb8acfc"]
    if calls!=[call for _,call,_ in SITES]:
        raise ValueError("different direct poll call sites in generation")
    rejected=[]
    for site in SITES:
        start,call,_=site
        segments=Slice(raw,start).segments
        pc=call+12
        [off]=[offset+pc-base for base,_,offset,size,flags in segments if flags==5 and base<=pc<=base+size-4]
        changed=bytearray(raw)
        word=struct.unpack_from("<I",raw,off)[0]
        if word!=0x52840709:
            raise ValueError("unexpected readiness mask instruction")
        struct.pack_into("<I",changed,off,word ^ (8<<5))
        try:
            transfer(bytes(changed),site,"ready")
        except Counterexample as exc:
            if "correct cancellation edge" not in str(exc):
                raise
            rejected.append(hex(pc))
        else:
            raise ValueError("accepted mask without POLLERR")
    return dict(service_sha256=selected["sha256"],rejected_mask_changes=rejected,sites={hex(call):{case:transfer(raw,(start,call,delta),case)
                    for case in ("error","ready","continue")} for start,call,delta in SITES},
                checker_sha256=machine.sha(Path(__file__).read_bytes()))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2,sort_keys=True))
