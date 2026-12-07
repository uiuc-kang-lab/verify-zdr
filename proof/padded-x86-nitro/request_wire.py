"""Follow the selected x86 NSM request through serde and musl to the ioctl instruction."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

import triton

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, MODE, SOLVER_STATE, TritonContext

HERE = Path(__file__).resolve().parent
DRIVER = 0x22390
SYSCALL = 0xa44cf
SHIMS = {0x1d148: "alloc", 0x1d150: "free", 0x1d158: "realloc", 0x1d160: "zeroed"}
PREFIX = b"\xa1\x6bAttestation\xa3\x69user_data\x58\x20"
SUFFIX = b"\x65nonce\xf6\x6apublic_key\xf6"


def trace(raw, growth_mask, reply=None, error=None, *, random_reply=False):
    if random_reply and ((reply is None) == (error is None)):
        raise ValueError("GetRandom replay requires a byte string or an ioctl error")
    returning = reply is not None or error is not None
    provider, tls = 0x52000000, 0x53000000
    ctx = TritonContext(ARCH.X86_64)
    ctx.setMode(MODE.AST_OPTIMIZATIONS, True)
    ctx.setMode(MODE.CONSTANT_FOLDING, True)
    a, r = ctx.getAstContext(), ctx.registers
    stack, argument, binding, out = 0x42108008, 0x48000000, 0x50000000, 0x49000000
    if returning:
        argument,out=stack+8,stack+8+0x50
    if random_reply:
        argument,out=stack+8+0x60,stack+8+0x20
    next_heap = binding + 0x10000
    blocks = {binding:32}
    allocation_log = []
    growth_count = 0
    segments = []
    writes = set()

    def word(addr):
        return ctx.getMemoryAst(MemoryAccess(addr,8))

    def prove(pairs, message):
        diff = [a.distinct(actual, expected) for actual, expected in pairs
                if actual.isSymbolized() or expected.isSymbolized() or actual.evaluate()!=expected.evaluate()]
        if not diff:
            return
        _, status, _ = ctx.getModel(a.lor(diff) if len(diff)>1 else diff[0], status=True)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(message)

    def fixed(expr):
        val = expr.evaluate()
        if expr.isSymbolized():
            prove([(expr,a.bv(val,expr.getBitvectorSize()))], "data-dependent address or control")
        return val

    def register(reg):
        return fixed(ctx.getRegisterAst(reg))

    # Materialize the writable load and
    # apply its ELF relative relocations before execution at bias zero.
    off = struct.unpack_from("<Q",raw,32)[0]
    stride,n = struct.unpack_from("<HH",raw,54)
    for i in range(n):
        kind,flags,pos,va,_,length,memsz,_ = struct.unpack_from("<II6Q",raw,off+stride*i)
        if kind==1:
            segments.append((va,va+length,pos,flags))
            if flags&2:
                ctx.setConcreteMemoryAreaValue(va,raw[pos:pos+length]+bytes(memsz-length))
    off = struct.unpack_from("<Q",raw,40)[0]
    stride,n = struct.unpack_from("<HH",raw,58)
    for i in range(n):
        _,kind,_,_,pos,length,_,_,_,ent = struct.unpack_from("<II4QII2Q",raw,off+i*stride)
        if kind==4 and ent==24:
            for addr,info,val in struct.iter_unpack("<QQq",raw[pos:pos+length]):
                if info==8:
                    ctx.setConcreteMemoryValue(MemoryAccess(addr,8),val)
    for va,end,pos,flags in segments:
        if not flags&2:
            # The large tokenizer shares the read-only segment with constants.
            # Use Triton's contiguous concrete-memory representation.
            ctx.setConcreteMemoryAreaValue(va,raw[pos:pos+end-va])

    volatile = [getattr(r,s) for s in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11",
                "cf","of","sf","zf","af","pf",*(f"xmm{i}" for i in range(16)))]
    for reg in volatile+[r.rbx,r.rbp,r.r12,r.r13,r.r14,r.r15]:
        ctx.symbolizeRegister(reg)
    for reg,val in [(r.rsp,stack),(r.rdi,out),(r.rdx,argument)]:
        ctx.setConcreteRegisterValue(reg,val)
    fd=a.variable(ctx.symbolizeRegister(r.esi))
    if returning:
        for addr in range(stack-8192,stack+256,8):
            ctx.symbolizeMemory(MemoryAccess(addr,8))
    data=[]
    if random_reply:
        blocks.clear()
        ctx.setConcreteMemoryValue(MemoryAccess(argument,8),0x8000000000000006)
    else:
        for off,val in [(0,32),(8,binding),(16,32),(24,2**64-1),(48,2**64-1)]:
            ctx.setConcreteMemoryValue(MemoryAccess(argument+off,8),val)
        for off in [32,40,56,64]:
            ctx.symbolizeMemory(MemoryAccess(argument+off,8))
        data=[a.variable(ctx.symbolizeMemory(MemoryAccess(binding+i,1))) for i in range(32)]
    if random_reply:
        ctx.setConcreteMemoryValue(MemoryAccess(stack,8),0x21c9f)
        ctx.setConcreteRegisterValue(r.r15,0x8000000000000006)
        ctx.setConcreteRegisterValue(r.rbx,32)
        writes.update(range(stack,stack+8))
    elif returning:
        ctx.setConcreteMemoryValue(MemoryAccess(stack,8),0x21a85)
        ctx.setConcreteRegisterValue(r.r15,0x8000000000000004)
        first_result=0x4a000000 if error is None else stack+0xe0
        ctx.setConcreteRegisterValue(r.rbx,first_result)
        writes.update(range(stack,stack+8))
        if error is not None:
            ctx.setConcreteMemoryValue(MemoryAccess(stack+0xc0,8),0x1b1cb)
            ctx.setConcreteRegisterValue(r.r12,provider)
            ctx.setConcreteMemoryValue(provider+4,0)
    if error is not None:
        ctx.setConcreteRegisterValue(r.fs,tls)
        ctx.setConcreteMemoryValue(MemoryAccess(tls,8),tls)
    def access(addr, size, writing):
        if returning and stack+8<=addr and addr+size<=stack+0x100:
            return
        if returning and 0x4a000000<=addr and addr+size<=0x4a000018:
            return
        if error is not None and ((tls<=addr and addr+size<=tls+0x38) or
                                  (provider<=addr and addr+size<=provider+8) or
                                  (0x4b000000<=addr and addr+size<=0x4b000018)):
            return
        if any(base<=addr and addr+size<=base+length for base,length in blocks.items()):
            return
        if stack-8192<=addr and addr+size<=stack+8 or out<=addr and addr+size<=out+128:
            return
        if not writing and (argument<=addr and addr+size<=argument+72 or
                any(base<=addr and addr+size<=end for base,end,_,_ in segments)):
            return
        raise ValueError(f"out-of-range memory access at {pc:x}: {addr:x}/{size}")

    def copy_byte(src,dst):
        expr=ctx.getMemoryAst(MemoryAccess(src,1))
        ctx.assignSymbolicExpressionToMemory(ctx.newSymbolicExpression(expr),MemoryAccess(dst,1))

    def allocator(pc):
        nonlocal next_heap, growth_count
        action=SHIMS[pc]
        first=register(r.rdi)
        if action in ("free","realloc"):
            size=register(r.rsi)
            if blocks.get(first)!=size or register(r.rdx)!=1:
                raise ValueError("allocator input layout")
            target_size=register(r.rcx) if action=="realloc" else 0
        else:
            if register(r.rsi)!=1:
                raise ValueError("unexpected alignment")
            size,target_size=0,first
        if target_size>12288 or action!="free" and target_size==0:
            raise ValueError("unexpected allocation size")
        addr=0
        if target_size:
            move=bool(growth_mask & (1 << growth_count))
            addr=first if action=="realloc" and not move else next_heap
            growth_count+=int(action=="realloc")
            if addr==next_heap:
                next_heap+=0x10000
            if action=="realloc" and addr!=first:
                for i in range(min(size,target_size)):
                    if first+i in writes:
                        copy_byte(first+i,addr+i)
                        writes.add(addr+i)
            if action=="zeroed":
                ctx.setConcreteMemoryAreaValue(addr,bytes(target_size))
                writes.update(range(addr,addr+target_size))
        if returning and action=="free" and size==12288:
            for i in range(0,size,8):
                prove([(word(first+i),a.bv(0,64))],"response allocation retained bytes")
        if action in ("free","realloc"):
            del blocks[first]
        if target_size:
            blocks[addr]=target_size
        allocation_log.append([action,size,target_size])
        sp=register(r.rsp)
        ret=fixed(word(sp))
        ctx.setConcreteRegisterValue(r.rsp,sp+8)
        for reg in volatile:
            ctx.symbolizeRegister(reg)
        if target_size:
            ctx.setConcreteRegisterValue(r.rax,addr)
        return ret

    pc=DRIVER
    steps=0
    def run_until(end):
        nonlocal pc,steps
        while pc!=end:
            if error is not None and pc in (0x403c0,0x14a4c,0x14a69):
                raise ValueError("response decode or offer after device error")
            if reply is not None and pc==0x46a20:
                # errno::last follows ioctl even on success. SysV preserves nonvolatile registers.
                sp=register(r.rsp)
                pc=fixed(word(sp))
                ctx.setConcreteRegisterValue(r.rsp,sp+8)
                for reg in volatile:
                    ctx.symbolizeRegister(reg)
                continue
            if pc in SHIMS:
                pc=allocator(pc)
                continue
            if steps>100000 or not any(flags&1 and va<=pc<end for va,end,_,flags in segments):
                raise ValueError(f"unexpected execution address {pc:x}")
            ins=Instruction(pc,raw[pc:pc+15])
            if ctx.processing(ins)!=EXCEPTION.NO_FAULT:
                raise ValueError(f"unsupported instruction at {pc:x}: {ins}")
            for mem,_ in ins.getLoadAccess():
                addr=fixed(mem.getLeaAst()) if mem.getLeaAst() is not None else mem.getAddress()
                access(addr,mem.getSize(),False)
                # Exclude dependence on uninitialized stack, out buffer or heap.
                if stack-8192<=addr<stack or out<=addr<out+128 or any(
                        base<=addr<base+n for base,n in blocks.items() if base!=binding):
                    if not (returning and stack-8192<=addr<stack+256) and any(k not in writes for k in range(addr,addr+mem.getSize())):
                        raise ValueError(f"uninitialized read at {pc:x} from {addr:x}")
            for mem,_ in ins.getStoreAccess():
                addr=fixed(mem.getLeaAst()) if mem.getLeaAst() is not None else mem.getAddress()
                access(addr,mem.getSize(),True)
                writes.update(range(addr,addr+mem.getSize()))
            pc=register(r.rip)
            steps+=1
    run_until(SYSCALL)
    if raw[pc:pc+2]!=b"\x0f\x05":
        raise ValueError("missing syscall")
    vec=register(r.rdx)
    req,resp=fixed(word(vec)),fixed(word(vec+16))
    wire_size=10 if random_reply else 77
    if blocks.get(req,0)<wire_size or blocks.get(resp)!=12288 or req==resp:
        raise ValueError("different live buffers")
    expected=[a.bv(v,8) for v in PREFIX]+data+[a.bv(v,8) for v in SUFFIX]
    if random_reply:
        expected=[a.bv(v,8) for v in b"\x69GetRandom"]
    prove([(ctx.getRegisterAst(r.rax),a.bv(16,64)),(ctx.getRegisterAst(r.rdi),a.sx(32,fd)),
           (ctx.getRegisterAst(r.rsi),a.bv(0xffffffffc0200a00,64)),(word(vec+8),a.bv(wire_size,64)),
           (word(vec+24),a.bv(12288,64))],"different syscall operands")
    prove([(ctx.getMemoryAst(MemoryAccess(req+i,1)),x) for i,x in enumerate(expected)],"different request bytes")
    if not random_reply and growth_count!=4:
        raise ValueError("different number of growth events")
    request_steps=steps
    response_result={}
    if error is not None:
        for i in range(0,12288,64):
            ctx.symbolizeMemory(MemoryAccess(resp+i,64))
        ctx.setConcreteRegisterValue(r.rax,(-error) % (1<<64))
        ctx.symbolizeRegister(r.rcx)
        ctx.symbolizeRegister(r.r11)
        pc=SYSCALL+2
        run_until(0x22719)
        prove([(word(out),a.bv(0x8000000000000007,64)),
               (ctx.getMemoryAst(MemoryAccess(out+8,4)),a.bv(7 if error==90 else 8,32))],
              "wrong device error")
        # Only the error result, the live heap and the driver's callee-saved
        # pointers are shared with cleanup. Forget the errno classifier's
        # scratch registers and dead frames before running the common suffix.
        driver_sp=register(r.rsp)
        for reg in volatile+[r.rbp,r.r13,r.r15]:
            ctx.symbolizeRegister(reg)
        for addr in range(driver_sp-256,driver_sp,8):
            ctx.symbolizeMemory(MemoryAccess(addr,8))
        if random_reply:
            run_until(0x21c9f)
            prove([(word(out),a.bv(0x8000000000000007,64)),
                   (ctx.getMemoryAst(MemoryAccess(out+8,4)),a.bv(7 if error==90 else 8,32)),
                   (ctx.getRegisterAst(r.rsp),a.bv(stack+8,64)),
                   (ctx.getRegisterAst(r.r15),a.bv(0x8000000000000006,64)),
                   (ctx.getRegisterAst(r.rbx),a.bv(32,64))], "different random error return")
            if blocks:
                raise ValueError("failed random request retained allocation")
            response_result={"errno":error,"error_code":7 if error==90 else 8,
                             "returned_to":"0x21c9f","zero_at_free":12288}
        else:
            run_until(0x21bef)
            def failed(result):
                prove([(word(result),a.bv(2**64-1,64)),
                       (ctx.getMemoryAst(MemoryAccess(result+8,1)),a.bv(19,8)),
                       (ctx.getMemoryAst(MemoryAccess(provider+4,1)),a.bv(1,8))],
                      "provider did not retain failure")
            failed(first_result)
            run_until(0x1b1cb)
            if register(r.rsp)+0x18!=first_result or register(r.rax)!=first_result:
                raise ValueError("different caller evidence result slot")
            if blocks:
                raise ValueError("driver retained an allocation")
            previous_steps=steps
            # Invoke evidence again on the same object with new arguments. The
            # fail-fast branch must avoid even reading the new binding pointer.
            for reg in volatile+[r.rbx,r.rbp,r.r12,r.r13,r.r14,r.r15]:
                ctx.symbolizeRegister(reg)
            ctx.setConcreteRegisterValue(r.rsp,stack)
            ctx.setConcreteRegisterValue(r.rdi,0x4b000000)
            ctx.setConcreteRegisterValue(r.rsi,provider)
            history=len(allocation_log)
            pc=0x219f0
            run_until(0x21bef)
            failed(0x4b000000)
            if len(allocation_log)!=history or steps-previous_steps>24:
                raise ValueError("reissued after poison")
            response_result={"errno":error,"error_code":7 if error==90 else 8,"provider_error":19,
                             "poisoned":True,"retry_steps_to_result":steps-previous_steps,
                             "error_steps_to_result":previous_steps-request_steps,"zero_at_free":12288}
    elif reply is not None:
        header=b"\xa1\x6bAttestation\xa1\x68document\x59"+len(reply).to_bytes(2,"big")
        if random_reply:
            n=len(reply)
            if n<24:
                size=bytes([0x40+n])
            elif n<256:
                size=b"\x58"+bytes([n])
            else:
                size=b"\x59"+n.to_bytes(2,"big")
            header=b"\xa1\x69GetRandom\xa1\x66random"+size
            if len(header)+n>12288:
                raise ValueError("oversized device reply")
        ctx.setConcreteMemoryAreaValue(resp,header+reply)
        writes.update(range(resp,resp+len(header)+len(reply)))
        symbols=[a.variable(ctx.symbolizeMemory(MemoryAccess(resp+len(header)+i,1))) for i in range(len(reply))]
        ctx.setConcreteMemoryValue(MemoryAccess(vec+24,8),len(header)+len(reply))
        ctx.setConcreteRegisterValue(r.rax,0)
        ctx.symbolizeRegister(r.rcx)
        ctx.symbolizeRegister(r.r11)
        pc=SYSCALL+2
        run_until(0x403c0)
        decoder=register(r.rsi)
        prove([(word(decoder+24),a.bv(resp,64)),(word(decoder+32),a.bv(len(header)+len(reply),64)),
               (word(decoder+40),a.bv(0,64))],"different decoder input")
        if random_reply:
            run_until(0x21c9f)
            prove([(word(out),a.bv(0x8000000000000006,64)),(ctx.getRegisterAst(r.rsp),a.bv(stack+8,64)),
                   (ctx.getRegisterAst(r.r15),a.bv(0x8000000000000006,64)),(ctx.getRegisterAst(r.rbx),a.bv(32,64))],
                  "different random reply tag or caller state")
            result_vec=out+8
        else:
            run_until(0x21aa1)
            result_vec=0x4a000000
        returned=fixed(word(result_vec+8))
        if blocks!=({returned:len(reply)} if reply else {}):
            raise ValueError("unexpected live allocations after evidence return")
        prove([(word(result_vec),a.bv(len(reply),64)),(word(result_vec+16),a.bv(len(reply),64))],
              "different returned document extent")
        for off in range(0,len(reply),64):
            prove([(ctx.getMemoryAst(MemoryAccess(returned+i,1)),symbols[i])
                   for i in range(off,min(off+64,len(reply)))],"different returned document bytes")
        if random_reply:
            response_result={"response_instructions":steps-request_steps,"random_bytes":len(reply),
                             "returned_to":"0x21c9f","raw_response_bytes_zero_at_free":12288}
        else:
            response_result={"response_instructions":steps-request_steps,"document_bytes":len(reply),"provider_result":"0x21aa1","raw_response_bytes_zero_at_free":12288}
    for branch in ctx.getPathConstraints():
        condition=branch.getTakenPredicate()
        if condition.isSymbolized():
            _, status, _=ctx.getModel(a.lnot(condition),status=True)
            if status!=SOLVER_STATE.UNSAT:
                raise ValueError("input-dependent execution path")
    return {**response_result,"instructions":request_steps,"allocations":allocation_log,"wire_bytes":len(expected),"syscall_pc":hex(SYSCALL)}


def check(path):
    raw=path.read_bytes()
    pin=hashlib.sha256(raw).hexdigest()
    if pin!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured executable")
    results=[trace(raw,mask) for mask in range(16)]
    if any(row!=results[0] for row in results):
        raise ValueError("allocation choices changed instruction count or request")
    wire=(HERE/"session/public-frames.bin").read_bytes()
    replay=json.loads((HERE/"session-evidence.json").read_bytes())
    if hashlib.sha256(wire).hexdigest()!=replay["public_capture_sha256"]:
        raise ValueError("different public capture")
    pos=4+int.from_bytes(wire[:4],"big")
    length=int.from_bytes(wire[pos:pos+4],"big")
    offer=wire[pos+4:pos+4+length]
    if hashlib.sha256(offer).hexdigest()!=replay["approval"]["offer_receipt"]["offer_sha256"]:
        raise ValueError("different accepted offer")
    doc=offer[176:]
    if len(doc)!=4493 or int.from_bytes(offer[172:176],"big")!=len(doc):
        raise ValueError("different document length")
    response=trace(raw,0,doc)
    controls={}
    for label,pc,old,new,reason in [
        ("wrong_returned_length",0x21a95,bytes.fromhex("48894310"),bytes.fromhex("48895b10"),"different returned document extent"),
        ("changed_field_name",0x4aa0cf,b"user_data",b"user_date","different request bytes"),
        ("changed_device_command",0x2252c,bytes.fromhex("be000a20c0"),bytes.fromhex("be010a20c0"),"different syscall operands"),
        ("zero_extend_descriptor",0xa44a3,bytes.fromhex("4863ff"),bytes.fromhex("89ff90"),"different syscall operands")]:
        if raw[pc:pc+len(old)]!=old:
            raise ValueError("control origin")
        try:
            trace(raw[:pc]+new+raw[pc+len(old):],0,doc if label=="wrong_returned_length" else None)
        except ValueError as exc:
            if str(exc)!=reason:
                raise
        else:
            raise ValueError("accepted "+label)
        controls[label]=hex(pc)
    module=Path(triton.__file__)
    sources=[Path(__file__),module,*sorted(module.with_name("triton_library.libs").glob("*.so*"))]
    tool_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    return {"service_sha256":pin,"checker_and_tools_sha256":tool_hashes,"checked_growth_masks":len(results),"request":results[0],"response":response,"document_sha256":hashlib.sha256(doc).hexdigest(),"rejected_changes":controls}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2,sort_keys=True))
