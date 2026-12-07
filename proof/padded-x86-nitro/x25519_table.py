"""Execute the measured lookup constructor for the fixed public-key base point."""
import argparse
import ctypes
import hashlib
import json
import re
import struct
import subprocess
from pathlib import Path

from triton import EXCEPTION, Instruction
from chacha_block import HERE, OUTPUT, STACK
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN
from native_noise_flights import measured_image
from noise_split import start
from sha256_digest import word
from snow_sha256 import returned
from x25519_affine import PRIME
from x25519_public import ADD, COPY, POINT, SELECT, TABLE

REGIONS=((TABLE,0x5b569),(0x59a80,0x59cea),(0x5c950,0x5cc35),
         (ADD,0x5d94d),(0x5cc40,0x5d5b7),(COPY,0xa8055))
SLOTS={0x9b19b8:0x59a80,0x9b1ec8:COPY}
# Static data addressed by these routines in the measured read-only segment.
CONSTANTS=((0xb5000,0xbc000),(0x4ab000,0x4ac000),(0x990000,0x991000))
SIZE=8*160
D=-121665*pow(121666,-1,PRIME)%PRIME


def within(addr,size,spans):
    return any(lo<=addr and addr+size<=hi for lo,hi in spans)


def vector_step(m,ins,pc,reads):
    op=ins.getDisassembly().split()[0]
    if op=="vzeroupper":
        for i in range(16):
            parent=m.cpu.getParentRegister(getattr(m.r,f"ymm{i}"))
            low=m.a.extract(127,0,reg(m,parent.getName()))
            set_reg(m,parent.getName(),m.a.zx(parent.getBitSize()-128,low))
        return
    dest,*args=ins.getOperands()
    width=dest.getBitSize()
    if width not in (128,256):
        raise ValueError("unexpected AVX destination")
    def value(arg):
        if hasattr(arg,"getName"):
            return m.fixed(reg(m,arg.getName()))
        if not hasattr(arg,"getBaseRegister"):
            return arg.getValue()
        base=arg.getBaseRegister().getName()
        if arg.getIndexRegister().getName()!="unknown" or base=="unknown":
            raise ValueError("unexpected AVX memory operand")
        address=((pc+ins.getSize() if base=="rip" else m.get(base))+arg.getDisplacement().getValue())%(1<<64)
        if not within(address,arg.getSize(),reads):
            raise ValueError(f"AVX operand {address:#x} outside declared memory at {pc:#x}")
        return m.fixed(m.mem(address,arg.getSize()))
    def lanes(n,size):
        return [(n>>i)&((1<<size)-1) for i in range(0,width,size)]
    def pack(xs,size):
        return sum((x&((1<<size)-1))<<(i*size) for i,x in enumerate(xs))
    vals=[value(arg) for arg in args]
    if op in ("vbroadcasti128","vpbroadcastd","vpbroadcastq"):
        size={"vbroadcasti128":128,"vpbroadcastd":32,"vpbroadcastq":64}[op]
        out=pack([vals[0]]*(width//size),size)
    elif op in ("vpinsrd","vpinsrq","vinserti128"):
        size={"vpinsrd":32,"vpinsrq":64,"vinserti128":128}[op]
        items=lanes(vals[0],size)
        items[vals[2]%(width//size)]=vals[1]
        out=pack(items,size)
    elif op=="vpblendd":
        x,y,mask=vals
        out=pack([b if mask>>i&1 else a for i,(a,b) in enumerate(zip(lanes(x,32),lanes(y,32)))],32)
    elif op=="vpermd":
        indices,data=(lanes(v,32) for v in vals)
        out=pack([data[i&7] for i in indices],32)
    elif op in ("vpshufd","vshufps"):
        mask=vals[-1]
        x,y=lanes(vals[0],32),lanes(vals[-2],32)
        out=pack([(x if i%4<2 else y)[(i//4)*4+((mask>>(2*(i%4)))&3)] for i in range(width//32)],32)
    elif op=="vpalignr":
        high,low,count=vals
        out=pack([((h<<128)|l)>>(8*count) for h,l in zip(lanes(high,128),lanes(low,128))],128)
    elif op=="vpsrlq":
        out=pack([n>>min(64,vals[1]) for n in lanes(vals[0],64)],64)
    elif op=="vpsrlvd":
        out=pack([x>>min(n,32) for x,n in zip(lanes(vals[0],32),lanes(vals[1],32))],32)
    elif op in ("vpmuldq","vpmuludq"):
        def factor(v):
            return v-(1<<32) if op=="vpmuldq" and v>>31 else v
        out=pack([factor(x)*factor(y) for x,y in zip(lanes(vals[0],32)[::2],lanes(vals[1],32)[::2])],64)
    elif op=="vpaddq":
        out=pack([x+y for x,y in zip(lanes(vals[0],64),lanes(vals[1],64))],64)
    elif op=="vandps":
        out=vals[0]&vals[1]
    else:
        raise ValueError(f"unsupported table instruction {ins}")
    parent=m.cpu.getParentRegister(dest)
    m.setreg(parent.getName(),out)


def execute(raw):
    m,saved=start(raw)
    m.setreg("rsi",POINT)
    m.setreg("df",0)
    for name in ("rax","rcx","rdx","r8","r9","r10","r11","cf","of","sf","zf","af","pf"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    for i in range(16):
        m.cpu.symbolizeRegister(m.cpu.getParentRegister(getattr(m.r,f"ymm{i}")))
    for lo,hi in CONSTANTS:
        m.cpu.setConcreteMemoryAreaValue(lo,raw[lo:hi])
    for addr,target in SLOTS.items():
        m.put(addr,8,target)
    writes=((STACK-0x3000,STACK),(OUTPUT,OUTPUT+SIZE))
    reads=(*writes,(STACK,STACK+8),*CONSTANTS,*((addr,addr+8) for addr in SLOTS))
    for lo,hi in writes:
        for addr in range(lo,hi,8):
            word(m,addr,8)
    pc=TABLE
    for count in range(40000):
        if pc==RETURN:
            break
        if not within(pc,1,REGIONS):
            raise ValueError(f"unexpected table control {pc:#x}")
        ins=Instruction(pc,raw[pc:pc+15])
        m.setreg("rip",pc)
        m.cpu.disassembly(ins)
        # Apply the immediate independently to each 128-bit half for VPSHUFD.
        if ins.getDisassembly().split()[0]=="vpshufd" or m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
            vector_step(m,ins,pc,reads)
            pc+=ins.getSize()
            continue
        for accesses,regions in ((ins.getLoadAccess(),reads),(ins.getStoreAccess(),writes)):
            for cell,_ in accesses:
                if cell.getLeaAst() is not None:
                    m.fixed(cell.getLeaAst())
                if not within(cell.getAddress(),cell.getSize(),regions):
                    raise ValueError(f"table access outside buffers at {pc:#x}")
        pc=m.get("rip")
    else:
        raise ValueError("table instruction bound")
    if m.get("rax")!=OUTPUT:
        raise ValueError("table return pointer")
    returned(m,saved)
    return b"".join(m.fixed(m.mem(OUTPUT+i,8)).to_bytes(8,"little") for i in range(0,SIZE,8)),count


def check_cached(data,x,y):
    lanes=struct.unpack("<40I",data)
    coords=[sum((lanes[8*j+i]+(lanes[8*j+i+2]<<26))<<(51*j) for j in range(5))%PRIME for i in (0,1,4,5)]
    if any(lanes[8*j+i]>2*(1<<(26 if i%4<2 else 25)) for j in range(5) for i in range(8)):
        raise ValueError("cached coefficient bound")
    a,b,c,t=coords
    if c==0 or ((a+b)-c*y)%PRIME or ((b-a)-c*x)%PRIME or (t-D*x*y*c)%PRIME:
        raise ValueError("incorrect cached multiple")


def check_rows(result):
    y=4*pow(5,-1,PRIME)%PRIME
    square=(y*y-1)*pow(D*y*y+1,-1,PRIME)%PRIME
    x=pow(square,(PRIME+3)//8,PRIME)
    if x*x%PRIME!=square:
        x=x*pow(2,(PRIME-1)//4,PRIME)%PRIME
    if x%2:
        x=PRIME-x
    if x*x%PRIME!=square:
        raise ValueError("invalid base point root")
    multiples=[(0,1)]
    for i in range(8):
        u,v=multiples[-1]
        delta=D*x*y*u*v%PRIME
        u,v=((x*v+y*u)*pow(1+delta,-1,PRIME)%PRIME,(v*y+u*x)*pow(1-delta,-1,PRIME)%PRIME)
        multiples.append((u,v))
        row=result[160*i:160*(i+1)]
        check_cached(row,u,v)
        for j in range(5):
            lanes=struct.unpack_from("<8I",row,32*j)
            if lanes[5]>2*((1<<26)-(19 if j==0 else 1)) or lanes[7]>2*((1<<25)-1):
                raise ValueError("cached negation may underflow")
    return multiples


def verify(raw,relocs):
    result,count=execute(raw)
    multiples=check_rows(result)
    storage=ctypes.create_string_buffer(SIZE+160+31)
    table=(ctypes.addressof(storage)+31)&~31
    output=table+SIZE
    ptr=ctypes.c_void_p
    with measured_image(raw,relocs,()) as base:
        construct=ctypes.CFUNCTYPE(ptr,ptr,ptr)(base+TABLE)
        select=ctypes.CFUNCTYPE(ptr,ptr,ptr,ctypes.c_int)(base+SELECT)
        if construct(table,base+POINT)!=table or ctypes.string_at(table,SIZE)!=result:
            raise ValueError("native table differs from instruction execution")
        for digit in range(-8,9):
            if select(output,table,digit)!=output:
                raise ValueError("native selector return pointer")
            u,v=multiples[abs(digit)]
            check_cached(ctypes.string_at(output,160),-u if digit<0 else u,v)
    return count,hashlib.sha256(result).hexdigest()


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    service=parser.parse_args().service
    raw=service.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    parent=HERE/"x25519-lookup-evidence.json"
    if digest!=json.loads(parent.read_bytes())["service_sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different table relocation")
    count,table_digest=verify(raw,relocs)
    rejected=[]
    for addr,old,new in ((0x5b322,0xa0,0),(POINT,0x1a,0x1b)):
        changed=bytearray(raw)
        if changed[addr]!=old:
            raise ValueError("unexpected mutation site")
        changed[addr]=new
        changed_table,_=execute(bytes(changed))
        try:
            check_rows(changed_table)
        except ValueError as exc:
            if str(exc)!="incorrect cached multiple":
                raise
        else:
            raise ValueError("accepted altered base table")
        rejected.append(hex(addr))
    sources=("x25519_table.py","native_noise_flights.py",parent.name,"x25519_public.py","x25519_affine.py",
             "chacha_block.py","chacha_bulk.py","noise_split.py","decrypt_decision.py","entropy.py","snow_sha256.py","sha256_digest.py")
    print(json.dumps(dict(service_sha256=digest,table_sha256=table_digest,instructions=count,
                          cached_multiples=8,signed_native_cases=17,rejected_mutations=rejected,inputs_sha256={
                              s:hashlib.sha256((HERE/s).read_bytes()).hexdigest() for s in sources}),indent=2))
