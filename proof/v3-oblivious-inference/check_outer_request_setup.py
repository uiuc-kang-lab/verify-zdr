"""Trace the private caller's successful 129-byte request up to its first write."""
import argparse
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from check_private_caller_stdin import caller_layout, require, TRITON
from importlib.metadata import version
import triton
from check_recipient_slot_count import Image, Machine
from triton import EXCEPTION, Instruction, MemoryAccess


# Only unconditional vector data operations. No flags, scalar-register writes,
# masked memory accesses, vector-indexed loads/stores, FP exceptions or control.
VECTOR=set("""vbroadcasti128 vbroadcastf128 vbroadcastss vinserti128 vpshufb vpshufd vpshufhw vpshuflw vpslld vpsrld
    vperm2i128 vpermq vpermd vpermpd vpermps vpblendd vpbroadcastd vpbroadcastq vpsllvd
    vpsrlvd vpsrlvq vpmovzxdq vpmuludq vpsllq vpsrlq vpaddq vshufps vandps vandpd vorps vpor vpxor vxorps vblendps vblendpd vpsubq vpinsrd""".split())


def abstract_vector(m,ins,pc,valid):
    m.cpu.disassembly(ins)
    name=ins.getDisassembly().split()[0]
    if name=="vzeroupper":
        # Exact preserved low halves, cleared upper halves of all YMMs.
        for i in range(16):
            reg=getattr(m.r,f"ymm{i}")
            lower=m.cpu.getRegisterAst(getattr(m.r,f"xmm{i}"))
            parent=m.cpu.getParentRegister(reg)
            v=m.a.zx(parent.getBitSize()-128,lower)
            m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(v),parent)
    else:
        args=ins.getOperands()
        require(name in VECTOR and re.fullmatch(r"[xy]mm[0-9]+",args[0].getName()),
                f"unsupported vector effect {ins}")
        for operand in args[1:]:
            if hasattr(operand,"getBaseRegister"):
                # Every accessed byte is selected by the scalar addressing mode.
                def scalar(reg):
                    if reg.getName()=="rip":
                        return pc+ins.getSize()
                    if reg.getName()=="unknown":
                        return 0
                    require(re.fullmatch(r"r[a-z0-9]+",reg.getName()),"vector-indexed memory")
                    return m.get(reg.getName())
                address=(scalar(operand.getBaseRegister())+
                         scalar(operand.getIndexRegister())*operand.getScale().getValue()+
                         operand.getDisplacement().getValue())%(1<<64)
                valid(address,operand.getSize(),False)
        # Nondeterministic value includes the output of the real SIMD instruction.
        m.cpu.symbolizeRegister(m.cpu.getParentRegister(args[0]))
    return pc+ins.getSize()


def trace(path,ready=False,mutate=None,stack_residue=8,heap_mask=0,observe_bulk=None,reserved=False,at_write=None):
    require(version("triton-library")=="1.0.0rc4" and sha256(Path(triton.__file__).read_bytes()).hexdigest()==TRITON,
            "different symbolic execution backend")
    image=Image(path)
    if reserved:
        from check_reserved_caller import CALLER as pin
        request_entry=0x18e550
    else:
        pin,layout=caller_layout(ready)
        request_entry=layout.request
    require(sha256(image.data).hexdigest()==pin,"different sender enrollment")
    names=subprocess.check_output(["nm","-nC",path],text=True)
    def symbol(suffix):
        hits=[int(m[1],16) for line in names.splitlines()
              if (m:=re.fullmatch(r"([0-9a-f]+) [A-Za-z] (.*)",line)) and m[2].endswith(suffix)]
        require(len(hits)==1,f"ambiguous symbol {suffix}")
        return hits[0]
    # ELF linker layout and monomorphization differ between the two enrollments.
    routine_names={int(m[1],16):m[2] for line in names.splitlines()
                   if (m:=re.fullmatch(r"([0-9a-f]+) [tT] (.*)",line))}
    starts=sorted(routine_names)
    if reserved:
        require(request_entry==symbol("<confined_nitro::protocol::ReservedRequest>::submit::<std::net::tcp::TcpStream>"),
                "different reserved sender entry")
    send=symbol("composition::send_request::<confined_boundary::noise_nk::Channel<confined_tee::noise::Primitives>>")
    setkey=symbol("CipherChaChaPoly as snow::types::Cipher>::set")
    provider=symbol("CipherChaChaPoly as snow::types::Cipher>::encrypt")
    outcall=next(
        int(line.split()[0],16) for line in names.splitlines() if "<std::net::tcp::TcpStream as core::io::write::Write>::write" in line)
    vt,=[slot-32 for slot,target in image.relative.items()
          if target==setkey and image.relative.get(slot+8)==provider]
    raw=bytearray(max(base+length for typ,mode,_,base,_,length,_,_ in image.loads if typ==1 and mode==5)+16)
    for typ,mode,off,base,_,length,_,_ in image.loads:
        if typ==1 and mode==5:
            raw[base:base+length]=image.data[off:off+length]
    if mutate=="private_branch":
        require(raw[send+0xc3:send+0xc7]==bytes.fromhex("4b8d1410"),"wrong mutation site")
        raw[send+0xc3:send+0xc7]=bytes.fromhex("488d1412") # private byte instead of public cursor arithmetic
    elif mutate=="record_tag":
        require(raw[send+0x46:send+0x4a]==bytes.fromhex("41c60101"),"wrong tag mutation site")
        raw[send+0x49]=2
    raw=bytes(raw)
    m=Machine(raw)
    for typ,mode,off,base,_,length,_,_ in image.loads:
        if typ==1 and mode==4:
            m.cpu.setConcreteMemoryAreaValue(base,image.data[off:off+length])
    for slot,target in image.relative.items():
        m.put(slot,8,target)
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    external={}
    for i,name in enumerate(("calloc","memcpy","memset","memmove")):
        for line in relocs.splitlines():
            fields=line.split()
            if len(fields)>=5 and fields[2]=="R_X86_64_GLOB_DAT" and fields[4].split("@")[0]==name:
                target=0x70000000+i*16
                m.put(int(fields[0],16),8,target)
                external[target]=name
    for name in ("chacha20::avx2_cpuid::STORAGE","poly1305::backend::autodetect::avx2_cpuid::STORAGE"):
        m.put(symbol(name),1,1)
    # Fixed illustrative public addresses; layouts, allocation success and cache
    # settings are coupled. Input and send key bytes are unconstrained.
    stack,session,body,key,stream,ret=0x50010008,0x51000000,0x52000000,0x53000000,0x54000000,0x55000000
    stack+=stack_residue-8
    if reserved:
        # Actual LEAs at the direct submit call in main, relative to callee RSP.
        stream,body,ret,owner=(stack+i for i in (0x10,0xa8,0x2f8,0x488))
        session=stack+0x1c8
    allocations=[0x56000000+i*0x10000+16*((heap_mask>>i)&1) for i in range(4)]
    for i in range(stack-8192,stack,64):
        m.cpu.symbolizeMemory(MemoryAccess(i,64))
    for i in range(0x130):
        m.arbitrary(session+i)
    # Occupied send/receive failure flags and established/awaiting tag belong
    # to the public fresh-session class. The remaining bytes stay arbitrary.
    for i in (0x120,0x121,0x122,0x123):
        m.put(session+i,1,0)
    limits=(0x4008,0xf000)
    m.put(session+0x128,4,limits[0])
    m.put(session+0x12c,4,limits[1])
    m.put(session+0xb0,8,key)
    m.put(session+0xb8,8,vt)
    keys=[m.mem(session+i) for i in range(32)]
    inputs=[m.arbitrary(body+i) for i in range(129)]
    for reg in ("rbp","rbx","rax","r8","r9","r10","r11","r12","r13","r14","r15",*(f"xmm{i}" for i in range(16))):
        m.cpu.symbolizeRegister(getattr(m.r,reg))
    for reg,value in (("rsp",stack),("rdi",ret),("rsi",stream),("rdx",session),("rcx",body)):
        m.setreg(reg,value)
    m.put(stream,4,17)
    calls=[]
    traces=Counter()
    output_size=0
    key_calls=0
    capacities=(138,154,61466,61450)
    readable=[(body,129),(session,0x130),(stream,4)]
    writable=[(stack-8192,8192),(key,32),*zip(allocations,capacities)]
    if reserved:
        writable.append((stack,0x618))  # live main frame through owner and session
    readable+=writable
    readable.extend((base,length) for typ,mode,_,base,_,length,_,_ in image.loads if typ==1 and mode==4)
    readable.extend((slot,8) for slot in image.relative)
    readable.extend((int(line.split()[0],16),8) for line in relocs.splitlines() if "R_X86_64_GLOB_DAT" in line)
    readable.extend((symbol(name),1) for name in ("chacha20::avx2_cpuid::STORAGE",
                    "poly1305::backend::autodetect::avx2_cpuid::STORAGE"))
    def valid(address,size,write):
        spans=writable if write else readable
        require(any(start<=address and address+size<=start+n for start,n in spans),
                f"undeclared {'write' if write else 'read'} {address:#x}+{size}")

    price=0
    provider_return=None
    provider_price=None
    preparing=reserved
    if preparing:
        pc=0x18fba7  # main supplies reservation return slot, approved session, width
        m.setreg("rsp",stack+8)
    else:
        pc=request_entry
    while pc!=outcall:
        if preparing and pc==0x18fc03:
            require([n for name,n in calls if name=="calloc"]==list(capacities),
                    "reservation did not initialize the four owners")
            for i,(addr,n) in enumerate(zip(allocations,capacities)):
                require([m.fixed(m.mem(owner+i*24+j*8,8)) for j in range(3)]==[n,addr,n],
                        "wrong published reservation slot")
            require(m.get("rsp")==stack+8,"reservation changed the main frame")
            # The independent stdin replay covers the skipped block, with no
            # writes into the owner. Re-enter at main's submission ABI setup.
            for reg in ("rax","rbx","rcx","rdx","rdi","rsi","rbp",*(f"r{i}" for i in range(8,16))):
                m.cpu.symbolizeRegister(getattr(m.r,reg))
            pc=0x18fcbd
        if preparing and pc==request_entry:
            require((m.get("rsi"),m.get("rdx"),m.get("rcx"),m.get("rsp"))==(owner,stream,body,stack),
                    "reservation does not reach the submitted owner")
            preparing=False
            price=0
            calls.clear()
            traces.clear()
        if pc==provider_return:
            provider_price=price-provider_start
            provider_return=None
        if price>25000:
            raise ValueError(f"unbounded sender trace at {pc:x}")
        if pc in external:
            name=external[pc]
            dst=m.get("rdi")
            if name=="calloc":
                require(not reserved or preparing,"allocation after reserved submission")
                size=dst*m.get("rsi")
                expected=capacities
                index=sum(c[0]=="calloc" for c in calls)
                require(index<4 and (dst,m.get("rsi"))==(expected[index],1),"wrong allocation")
                value=allocations[index]
            else:
                arg,n=m.get("rsi"),m.get("rdx")
                require(n<=2048 and name in ("memcpy","memset","memmove"),"unrecognized bulk operation")
                valid(dst,n,True)
                if observe_bulk is not None and not preparing:
                    observe_bulk(name,dst,arg,n)
                if name!="memset":
                    valid(arg,n,False)
                if name=="memset":
                    require(arg==0,"unexpected fill byte")
                    for i in range(n):
                        m.put(dst+i,1,0)
                else:
                    source=[m.mem(arg+i) for i in range(n)]
                    for i,x in enumerate(source):
                        m.assign(dst+i,x)
                size=n
                value=dst
            calls.append((name,size))
            pc=m.ret()
            m.setreg("rax",value)
            continue
        if pc==setkey:
            require(m.get("rdi")==key,"wrong cipher object")
            m.equal(m.get("rsi"),keys if key_calls==0 else [m.a.bv(0,8)]*32,"wrong cipher key/reset")
            key_calls+=1
        if pc==provider:
            plain=m.get("r8")
            require(m.get("r9")==138 and m.get("rcx")==0 and m.get("rsi")==0 and plain==allocations[0],
                    "wrong outbound encryption ABI")
            m.equal(plain,[m.a.bv(1,8)]+[m.a.bv(0,8)]*8+inputs,"outbound plaintext differs from supplied bytes")
            sp=m.get("rsp")
            require(m.fixed(m.mem(sp+8,8))==allocations[1] and m.fixed(m.mem(sp+16,8))==154,
                    "wrong ciphertext allocation")
            output_size=154
            provider_start=price
            provider_return=m.fixed(m.mem(sp,8))
        require(0<=pc<len(raw)-15 and raw[pc:pc+15]!=bytes(15),f"unmodeled target {pc:x}")
        last_pc=pc
        traces[pc]+=1
        price+=1
        ins=Instruction(pc,raw[pc:pc+15])
        m.setreg("rip",pc)
        if m.cpu.processing(ins)!=EXCEPTION.NO_FAULT:
            pc=abstract_vector(m,ins,pc,valid)
            continue
        for write,access in ((False,ins.getLoadAccess()),(True,ins.getStoreAccess())):
            for cell,_ in access:
                lea=cell.getLeaAst()
                if lea is not None:
                    m.fixed(lea)
                valid(cell.getAddress(),cell.getSize(),write)
        pc=m.get("rip")
    require(provider_price is not None and key_calls==2 and output_size==154 and m.get("rdi")==stream and m.get("rdx")==4 and
            m.fixed(m.mem(m.get("rsi"),4))==int.from_bytes(bytes.fromhex("0000009a"),"little"),
            "wrong first outbound write")
    if at_write is not None:
        at_write(m,raw,image,stream,allocations[1],outcall,valid)
    by_routine=Counter()
    for pc,n in traces.items():
        start=starts[bisect_right(starts,pc)-1]
        require(pc<start+image.sizes[start],f"unclassified executed code at {pc:#x}")
        by_routine[hex(start)]=by_routine.get(hex(start),0)+n
    return dict(by_routine=dict(sorted(by_routine.items())),caller_sha256=pin,last_call_pc=last_pc,first_write=outcall,request_entry=request_entry,
                priced_instructions=price,snow_encrypt_subtotal=provider_price,bulk_calls=calls)


def check(path,ready=False,reserved=False):
    fixture=Path(__file__).with_name("late-input-opening-fixture")
    signed=json.loads((fixture/"verified.json").read_bytes())["arms"]
    for arm in ("admitted","refused"):
        offer=(fixture/arm/"origin-offer.bin").read_bytes()
        require(offer[164:172]==bytes.fromhex("000040080000f000") and
                sha256(offer).hexdigest()==signed[arm]["signed_action"]["origin_approval"]["offer_sha256"],
                "different signed offer limits")
    result=trace(path,ready,reserved=reserved)
    # Each row is a checked placement, not a claim about arbitrary allocators.
    for stack in (8,24):
        for mask in range(16):
            other=result if (stack,mask)==(8,0) else trace(path,ready,stack_residue=stack,heap_mask=mask,reserved=reserved)
            require(other==result,"different public placement subtotal or call schedule")
    for mutation,error in (("private_branch","data-dependent address or control flow"),
                           ("record_tag","outbound plaintext differs")):
        try:
            trace(path,ready,mutate=mutation,reserved=reserved)
        except ValueError as exc:
            require(error in str(exc),f"unexpected mutation result: {exc}")
        else:
            raise ValueError(f"accepted {mutation}")
    return dict(**result,public_placements=32,stack_mod_32=[8,24],independent_heap_mod_32=[0,16])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("caller",type=Path)
    release=cli.add_mutually_exclusive_group()
    release.add_argument("--ready",action="store_true")
    release.add_argument("--reserved",action="store_true")
    a=cli.parse_args()
    print(json.dumps(check(a.caller,a.ready,a.reserved),indent=2))
