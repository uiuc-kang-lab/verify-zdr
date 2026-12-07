"""Refine the sender's outbound libc summaries in its live loader/threshold class."""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import struct

from check_outer_request_setup import trace
from check_private_caller_memcpy import probe, ENTRY, LIMIT, LIBC, LIBC_PIN, LOADER_PIN
from check_private_caller_stdin import require
from check_recipient_slot_count import Machine
from triton import Instruction, EXCEPTION

COPY_END=0x172cc7
FILL=0x1734c0
FILL_START,FILL_END=0x173480,0x1735e8
LONG_LIMIT=0x1ec2d8
PCM=0x71000000
SP=0x6a000008


def mapping(caller,ready,reserved=False):
    values={}
    def inspect(child,read,caller_base,libc_base,covers,library,path):
        relocs=subprocess.check_output(["readelf","-rW",path],text=True)
        row,=re.findall(r"^(\w+)\s+\w+ R_X86_64_GLOB_DAT\s+\w+ memset@GLIBC_2.2.5 ",relocs,re.M)
        slot=int(row,16)
        require(covers(caller,caller_base+slot,8,"r--p") and
                int.from_bytes(read(caller_base+slot,8),"little")==libc_base+FILL,
                "different live memset resolution")
        for lo,hi in ((ENTRY,COPY_END),(FILL_START,FILL_END)):
            require(covers(LIBC,libc_base+lo,hi-lo,"r-xp") and read(libc_base+lo,hi-lo)==library[lo:hi],
                    "different live libc leaf text")
        # This glibc places the second threshold in its anonymous .bss tail.
        phoff=struct.unpack_from("<Q",library,32)[0]
        ents,count=struct.unpack_from("<HH",library,54)
        loads=[struct.unpack_from("<IIQQQQQQ",library,phoff+i*ents) for i in range(count)]
        require(any(kind==1 and flags==6 and va+filesz<=LONG_LIMIT<=va+memsz-8
                    for kind,flags,_,va,_,filesz,memsz,_ in loads),"threshold outside libc writable BSS")
        at=libc_base+LONG_LIMIT
        maps=Path(f"/proc/{child.pid}/maps").read_text().splitlines()
        require(any(len(parts)==5 and parts[1]=="rw-p" and parts[4]=="0" and
                    int(bounds[0],16)<=at<=int(bounds[1],16)-8 for line in maps
                    for parts in [line.split()] for bounds in [parts[0].split("-")]),
                "wrong non-temporal threshold mapping")
        values["non_temporal_threshold"]=int.from_bytes(read(libc_base+LONG_LIMIT,8),"little")
    _,threshold=probe(caller,inspect_read=inspect,ready=ready,reserved=reserved)
    values["rep_movsb_threshold"]=threshold
    require(min(values.values())>=576,"large-copy threshold reached")
    return values


def leaf(raw,name,dst,src,n,thresholds,wrong_store=False):
    m=Machine(raw)
    m.setreg("rdi",dst)
    m.setreg("rsi",src)
    m.setreg("rdx",n)
    m.setreg("rsp",SP)
    m.put(SP,8,PCM)
    for addr,threshold in zip((LIMIT,LONG_LIMIT),thresholds):
        m.put(addr,8,threshold)
    for reg in ("rax","rbx","rcx","rbp","r8","r9","r10","r11","cf","of","sf","zf","af","pf"):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    for i in range(n):
        m.arbitrary(dst+i)
    fill=name=="memset"
    if fill:
        require(src==0 and n==6,"different sender fill")
        expected=[m.a.bv(0,8)]*n
    else:
        require(name=="memcpy" and (dst+n<=src or src+n<=dst),"unexpected name or overlapping copy")
        expected=[m.arbitrary(src+i) for i in range(n)]
    vectors={}
    mask=None
    def address(cell,next_pc):
        def scalar(reg):
            if reg.getName()=="unknown":
                return 0
            if reg.getName()=="rip":
                return next_pc
            require(re.fullmatch(r"r[a-z0-9]+",reg.getName()),"non-scalar address")
            return m.get(reg.getName())
        return (scalar(cell.getBaseRegister())+scalar(cell.getIndexRegister())*cell.getScale().getValue()+
                cell.getDisplacement().getValue())%(1<<64)

    pc=FILL if fill else ENTRY
    pcs=[]
    while pc!=PCM:
        require(len(pcs)<180 and (FILL_START<=pc<FILL_END if fill else ENTRY<=pc<COPY_END),
                "unexpected public libc route")
        pcs.append(pc)
        ins=Instruction(pc,raw[pc:pc+15])
        m.cpu.disassembly(ins)
        asm=ins.getDisassembly()
        op=asm.split()[0]
        args=ins.getOperands()
        next_pc=pc+ins.getSize()
        if op in ("vmovdqu64","vmovdqa64"):
            left,right=args
            store=hasattr(left,"getBaseRegister")
            cell,reg=(left,right) if store else (right,left)
            require(re.fullmatch(r"ymm(1[6-9]|2[0-4])",reg.getName()) and cell.getSize()==32 and "{" not in asm,
                    "unmodeled vector move")
            addr=address(cell,next_pc)
            require(op!="vmovdqa64" or addr%32==0,"misaligned vector move")
            if store:
                require(dst<=addr<=dst+n-32 and reg.getName() in vectors,"bad destination or undefined vector")
                for i,b in enumerate(vectors[reg.getName()]):
                    m.assign(addr+i,b)
            else:
                require(src<=addr<=src+n-32,"bad source")
                vectors[reg.getName()]=[m.mem(addr+i) for i in range(32)]
        elif asm=="vpbroadcastb ymm16, esi":
            require(fill,"unexpected byte broadcast")
            vectors["ymm16"]=[m.a.bv(m.get("esi")&255,8)]*32
        elif asm=="bzhi ecx, ecx, edx":
            require(m.get("edx")==6 and pc==0x173497,"different mask construction")
            result=m.get("ecx")&63
            m.setreg("rcx",result)
            for flag,value in (("cf",0),("of",0),("sf",0),("zf",int(result==0))):
                m.setreg(flag,value)
            for flag in ("af","pf"):
                m.cpu.symbolizeRegister(getattr(m.r,flag))
        elif asm=="kmovd k1, ecx":
            mask=m.get("ecx")
        elif op=="vmovdqu8":
            require(asm=="vmovdqu8 ymmword ptr [rax] {k1}, ymm16" and
                    mask==(1<<n)-1 and m.get("rax")==dst,"different masked store")
            for i in range(n-int(wrong_store)):
                m.assign(dst+i,vectors["ymm16"][i])
        elif asm=="vmovq rcx, xmm16":
            m.setreg("rcx",m.fixed(m.a.concat(vectors["ymm16"][:8][::-1])))
        else:
            m.setreg("rip",pc)
            require(m.cpu.processing(ins)==EXCEPTION.NO_FAULT,f"unsupported libc instruction: {ins}")
            for cell,_ in ins.getLoadAccess():
                addr=m.fixed(cell.getLeaAst()) if cell.getLeaAst() is not None else cell.getAddress()
                require((addr==SP and cell.getSize()==8) or
                        (addr in (LIMIT,LONG_LIMIT) and cell.getSize()==8) or
                        (not fill and src<=addr<=src+n-cell.getSize()),"out-of-bounds scalar load")
            for cell,_ in ins.getStoreAccess():
                addr=m.fixed(cell.getLeaAst()) if cell.getLeaAst() is not None else cell.getAddress()
                require(dst<=addr<=dst+n-cell.getSize(),"out-of-bounds scalar store")
            next_pc=m.get("rip")
        pc=next_pc
    require(m.get("rax")==dst and m.get("rsp")==SP+8,"wrong libc return")
    m.equal(dst,expected,"incorrect leaf data transfer")
    return len(pcs)


def check(path,ready=False,reserved=False):
    values=mapping(path,ready,reserved)
    raw=LIBC.read_bytes()
    thresholds=(values["rep_movsb_threshold"],values["non_temporal_threshold"])
    @lru_cache(None)
    def price(name,dst,src,n):
        return leaf(raw,name,dst,src,n,thresholds)
    rows=[]
    for stack in (8,24):
        for mask in range(16):
            calls=[]
            def collect(name,dst,src,n):
                calls.append(price(name,dst,src,n))
            base=trace(path,ready,stack_residue=stack,heap_mask=mask,observe_bulk=collect,reserved=reserved)
            require(len(calls)==12,"wrong number of external transfers")
            rows.append(dict(stack_mod_32=stack,heap_alignment_mask=mask,call_prices=calls,total=sum(calls)))
    # Independent active controls for both page classes of the six-byte fill.
    fill_prices=[price("memset",0x53000000+off,0,6) for off in (0,4091)]
    try:
        leaf(raw,"memset",0x53000000,0,6,thresholds,wrong_store=True)
    except ValueError as e:
        require("incorrect leaf data transfer" in str(e),"unexpected negative control")
    else:
        raise ValueError("accepted incomplete fill")
    # Corrupt the trailing eight-byte load in the sender's ten-byte copy.
    damaged=bytearray(raw)
    require(damaged[0x172a84]==0xf8,"unexpected memcpy tail displacement")
    damaged[0x172a84]=0xf7
    try:
        leaf(bytes(damaged),"memcpy",0x53000000,0x52000000,10,thresholds)
    except ValueError as e:
        require("incorrect leaf data transfer" in str(e),"unexpected copy negative control")
    else:
        raise ValueError("accepted wrong copy source")
    # Once the two public thresholds cover n, the large disjoint-copy path
    # selects a direction from pointer-difference bits. Each loop then uses
    # only destination alignment (mod 32), n and a 128-byte advance.
    sizes=[n for name,n in base["bulk_calls"] if name=="memcpy"]
    classes={}
    for n in sorted(set(sizes)):
        fees=set()
        for residue in range(32) if n>256 else (0,):
            dst=0x53000000+residue
            for separation in (0x4000,0x4100) if n>256 else (0x4000,):
                fees.add(price("memcpy",dst,dst-separation,n))
        classes[str(n)]=sorted(fees)
    envelope=[sum(bound(classes[str(n)]) for n in sizes)+bound(fill_prices) for bound in (min,max)]
    return dict(caller_sha256=base["caller_sha256"],libc_sha256=LIBC_PIN,loader_sha256=LOADER_PIN,
                memcpy_entry=ENTRY,memset_entry=FILL,thresholds=values,fill_page_classes=fill_prices,
                base_instructions=base["priced_instructions"],placements=rows,copy_length_classes=classes,
                independent_class_envelope=envelope)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller",type=Path)
    release=cli.add_mutually_exclusive_group()
    release.add_argument("--ready",action="store_true")
    release.add_argument("--reserved",action="store_true")
    options=cli.parse_args()
    print(json.dumps(check(options.caller,options.ready,options.reserved),indent=2))
