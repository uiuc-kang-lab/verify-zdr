"""Exhaust the measured x86 post-syscall errno classifier on Linux error returns."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

from request_wire import HERE, trace
from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, TritonContext

ERROR_TAG = 0x8000000000000007
MASK = 2**64 - 1


def classify(raw):
    ctx = TritonContext(ARCH.X86_64)
    r = ctx.registers
    stack, tls, result = 0x40000000, 0x50000000, 0x60000000
    # Resolve the actual calls through the pinned static PIE's relocation records.
    off = struct.unpack_from("<Q", raw, 40)[0]
    stride, count = struct.unpack_from("<HH", raw, 58)
    for index in range(count):
        _, kind, _, _, pos, length, _, _, _, ent = struct.unpack_from("<II4QII2Q", raw, off+index*stride)
        if kind == 4 and ent == 24:
            for dest, info, addend in struct.iter_unpack("<QQq", raw[pos:pos+length]):
                if info == 8:
                    ctx.setConcreteMemoryValue(MemoryAccess(dest,8),addend)
    ctx.setConcreteMemoryAreaValue(0x4aa6f0,raw[0x4aa6f0:0x4aa775])
    ctx.setConcreteRegisterValue(r.fs,tls)
    ctx.setConcreteMemoryValue(MemoryAccess(tls,8),tls)
    counts = {7:0,8:0}
    for error in range(1,4096):
        ctx.setConcreteMemoryValue(MemoryAccess(stack+0x58,8),0x22539)
        ctx.setConcreteMemoryAreaValue(result,b"\x00"*12)
        ctx.setConcreteMemoryValue(MemoryAccess(tls+0x34,4),0)
        for register, value in [(r.rsp,stack),(r.rax,(-error)&MASK),(r.r15,0),(r.rbx,result),(r.r13,ERROR_TAG),(r.r12,0x61000000),(r.r14,128)]:
            ctx.setConcreteRegisterValue(register,value)
        pc=0xa44d1
        for _ in range(90):
            if pc==0x22719:
                break
            if not 0x10000<=pc<0xb5000:
                raise ValueError(f"unexpected control target {pc:x}")
            ins=Instruction(pc,raw[pc:pc+15])
            if ctx.processing(ins)!=EXCEPTION.NO_FAULT:
                raise ValueError("unsupported instruction")
            for cell,_ in ins.getStoreAccess():
                at=cell.getAddress()
                end=at+cell.getSize()
                if not (stack-256<=at and end<=stack+0x60 or tls+0x34<=at and end<=tls+0x38 or
                        result<=at and end<=result+12):
                    raise ValueError("errno classifier changed persistent state")
            pc=ctx.getConcreteRegisterValue(r.rip)
        else:
            raise ValueError("missed error result")
        tag=ctx.getConcreteMemoryValue(MemoryAccess(result,8))
        code=ctx.getConcreteMemoryValue(MemoryAccess(result+8,4))
        saved=ctx.getConcreteMemoryValue(MemoryAccess(tls+0x34,4))
        if tag!=ERROR_TAG or code!=(7 if error==90 else 8) or saved!=error:
            raise ValueError(f"wrong errno classification for {error}")
        if any(ctx.getConcreteRegisterValue(reg)!=value for reg,value in
               [(r.rsp,stack+0x60),(r.rbx,result),(r.r12,0x61000000),(r.r14,128)]):
            raise ValueError("different cleanup operands")
        counts[code]+=1
    return {"InputTooLarge":counts[7],"InternalError":counts[8],"errno_min":1,"errno_max":4095}


def refused_start(raw):
    """Follow both callers from the failed evidence return to the serve_model return."""
    frame=0x42100000
    caller=frame+0x470
    final=0x70000000
    ctx=TritonContext(ARCH.X86_64)
    r=ctx.registers
    ctx.setConcreteMemoryAreaValue(0xbb13c,raw[0xbb13c:0xbb150])
    # This symbol and its relative relocation are also checked by the worker
    # ELF audit. Verify the relocation before summarizing the error constructor.
    shoff=struct.unpack_from("<Q",raw,40)[0]
    size,n=struct.unpack_from("<HH",raw,58)
    targets=[]
    for i in range(n):
        _,kind,_,_,offset,length,_,_,_,ent=struct.unpack_from("<II4QII2Q",raw,shoff+i*size)
        if kind==4 and ent==24:
            targets.extend(v for at,info,v in struct.iter_unpack("<QQq",raw[offset:offset+length])
                           if at==0x9b1968 and info==8)
    if targets!=[0x218d0]:
        raise ValueError("different protocol error constructor")
    ctx.setConcreteMemoryValue(MemoryAccess(0x9b1968,8),targets[0])
    routes=set()
    for tag in range(256):
        for needs_drop in (False,True):
            ctx.setConcreteRegisterValue(r.rsp,frame)
            ctx.setConcreteRegisterValue(r.rbx,caller+0x228)
            ctx.setConcreteMemoryValue(MemoryAccess(frame+0x18,8),MASK)
            ctx.setConcreteMemoryValue(frame+0x203,tag)
            ctx.setConcreteMemoryValue(MemoryAccess(caller+0x228,8),0)
            ctx.setConcreteMemoryValue(MemoryAccess(caller-8,8),0x148b6)
            ctx.setConcreteMemoryValue(MemoryAccess(caller+0x60,8),int(needs_drop))
            ctx.setConcreteMemoryValue(MemoryAccess(caller+0x9b8,8),final)
            pc=0x1b1cb
            calls=[]
            for _ in range(160):
                if pc==final:
                    break
                if pc in (0x1a890,0x1a7a0,0x12a00,0x218d0):
                    # Ordinary returning destructors preserve both callers'
                    # result slots. The error constructor takes Protocol (4).
                    if pc==0x218d0:
                        if ctx.getConcreteRegisterValue(r.edi)!=4:
                            raise ValueError("different protocol error")
                        ctx.setConcreteRegisterValue(r.rax,0x54000000)
                    else:
                        ctx.setConcreteRegisterValue(r.rax,0)
                    calls.append(pc)
                    sp=ctx.getConcreteRegisterValue(r.rsp)
                    pc=ctx.getConcreteMemoryValue(MemoryAccess(sp,8))
                    ctx.setConcreteRegisterValue(r.rsp,sp+8)
                    continue
                allowed=((0x1b1cb,0x1b1d6),(0x1b212,0x1b282),(0x1b351,0x1b3be),
                         (0x1b16b,0x1b180),(0x148b6,0x148c8),(0x1492c,0x1495c),(0x14bc4,0x14bd5))
                if not any(lo<=pc<hi for lo,hi in allowed):
                    raise ValueError("left refusal blocks")
                if pc==0x148b6 and ctx.getConcreteMemoryValue(MemoryAccess(caller+0x228,8))!=MASK:
                    raise ValueError("start did not return absent offer")
                ins=Instruction(pc,raw[pc:pc+15])
                if ctx.processing(ins)!=EXCEPTION.NO_FAULT:
                    raise ValueError("unmodeled refusal instruction")
                pc=ctx.getConcreteRegisterValue(r.rip)
            else:
                raise ValueError("refusal did not return")
            if calls.count(0x218d0)!=1 or ctx.getConcreteRegisterValue(r.rax)!=0x54000000:
                raise ValueError("different service result")
            routes.add(tuple(calls))
    return {"cleanup_tag_values":256,"cleanup_routes":len(routes),"caller_cases":512,
            "error_constructor":"0x218d0","offer_write_calls":0}


def check(path):
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    classes=classify(raw)
    suffixes=[trace(raw,0,error=error) for error in (90,5)]
    gates=refused_start(raw)
    controls={}
    for label,at,old,new,run,expected in [
        ("wrong_errno_table_entry",0x4aa6f0+89,"5a","59",classify,"wrong errno classification for 90"),
        ("lost_provider_poison",0x21ad0,"41c644240401","41c644240400",
         lambda b:trace(b,0,error=5),"provider did not retain failure"),
        ("present_offer_after_error",0x1b212,"48c703ffffffff","48c70300000000",
         refused_start,"start did not return absent offer")]:
        prev,replace=bytes.fromhex(old),bytes.fromhex(new)
        if raw[at:at+len(prev)]!=prev:
            raise ValueError("different control origin")
        try:
            run(raw[:at]+replace+raw[at+len(prev):])
        except ValueError as exc:
            if str(exc)!=expected:
                raise
        else:
            raise ValueError("accepted "+label)
        controls[label]=hex(at)
    return {"service_sha256":digest,"errno_classes":classes,"error_paths":suffixes,"caller":gates,
            "rejected_changes":controls,"checker_sha256":{p.name:hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (Path(__file__),HERE/"request_wire.py")}}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    print(json.dumps(check(cli.parse_args().service),sort_keys=True,indent=2))
