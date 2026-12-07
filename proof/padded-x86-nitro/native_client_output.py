"""Check the caller after an ordinary native request return in the pinned x86 client."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext
from native_client_session import selected_client, sha
import native_request_cleanup as cleanup

SLOTS = {0x5ee968:0x1d6350, 0x5eea88:0x45b890, 0x5ee958:0x477dd0,
         0x5ee978:0x49cdc0, 0x5ee980:0x48c550, 0x5ef0f0:0x52c700,
         0x5ee988:0x4a26e0, 0x5eefe8:0x52d250, 0x5ee960:0x52c380,
         0x5eefc8:0x4b2480, 0x5ef468:0x5f80a0, 0x5ee948:0x575a20, 0x5e7ef8:0x49e600}


def verify(image, case, aligned):
    ctx=TritonContext(ARCH.X86_64)
    ast,r=ctx.getAstContext(),ctx.registers
    stack,request,record,tls=cleanup.CALLER,0xe00000,0x1c00000,0x1300000
    pc=0x1cb8f8
    def w(n):
        return ast.bv(n,64)
    def reg(name):
        return ctx.getRegisterAst(getattr(r,name))
    def setreg(name,value):
        ctx.setConcreteRegisterValue(getattr(r,name),value)
    def assign(name,value):
        ctx.assignSymbolicExpressionToRegister(ctx.newSymbolicExpression(value),getattr(r,name))
    def put(addr,value,width=8):
        ctx.setConcreteMemoryValue(MemoryAccess(addr,width),value)
    def mem(addr,width=8):
        return ctx.getMemoryAst(MemoryAccess(addr,width))
    def symbolic(addr,value,width):
        put(addr,value,width)
        return ast.variable(ctx.symbolizeMemory(MemoryAccess(addr,width)))
    def store(addr,value):
        ctx.assignSymbolicExpressionToMemory(ctx.newSymbolicExpression(value),MemoryAccess(addr,8))
    setreg("rsp",stack)
    setreg("fs",tls)
    put(tls,tls)
    put(0x5f80a0,0x5e7ef0)
    ctx.setConcreteMemoryAreaValue(0x91010,image(0x91010,16))
    put(tls+0x10,tls)
    put(tls+0x308,0,4)
    put(0x5f79d8,int(case!="guarded"),1)
    for slot,target in SLOTS.items():
        put(slot,target)
    stream=symbolic(stack+4,3,4)
    n=symbolic(stack+0x68,16 if aligned else 11,8)
    put(stack+0x70,request)
    store(stack+0x78,n)
    size=symbolic(stack+0xb0,10 if case in ("empty","refuse") else 16,8)
    put(stack+0xb8,record)
    store(stack+0xc0,size)
    status=symbolic(stack+0xc8,int(case=="refuse"),1)
    domain=[ast.bvuge(n,w(8)),ast.bvule(n,w(16392)),
            ast.bvuge(size,w(10)),ast.bvule(size,w(61450)),ast.bvule(status,ast.bv(3,8)),
            ast.lor([status==ast.bv(0,8),size==w(10)])]
    def check(fact,label):
        if ctx.getModel(ast.land(domain+[ast.lnot(fact)]),status=True)[1]!=SOLVER_STATE.UNSAT:
            raise ValueError(label)
    def step():
        nonlocal pc
        op=Instruction(pc,image(pc,16))
        if ctx.processing(op)!=EXCEPTION.NO_FAULT:
            raise ValueError(f"unsupported instruction at {pc:x}")
        if 0x1c9ce0<=pc<0x1c9dd7:
            for access,value in op.getStoreAccess():
                address=access.getLeaAst()
                if pc==0x1c9d48:
                    check(ast.land([address==w(stack+0xc0),value==w(0)]),"encoded length reset")
                else:
                    check(ast.land([ast.bvuge(address,w(request)),ast.bvult(address,w(request)+n),
                                    value==ast.bv(0,8)]),"wipe byte store")
        pc=ctx.getConcreteRegisterValue(r.rip)
        return op
    def reach(end):
        for _ in range(100):
            if pc==end:
                return
            op=step()
            if op.isControlFlow():
                check(reg("rip")==w(pc),f"caller control at {op.getAddress():x}")
        raise ValueError(f"missed {end:x}")
    def branch(at,condition,yes,no,label):
        reach(at)
        step()
        check(reg("rip")==ast.ite(condition,w(yes),w(no)),label)
        domain.append(condition if pc==yes else ast.lnot(condition))
    def skip(ret):
        nonlocal pc
        sp=ctx.getConcreteRegisterValue(r.rsp)
        check(mem(sp)==w(ret),"callee continuation")
        setreg("rsp",sp+8)
        for name in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
            ctx.symbolizeRegister(getattr(r,name))
        pc=ret
        setreg("rip",pc)
    def kernel(at):
        nonlocal pc
        reach(at)
        if image(pc,2)!=bytes.fromhex("0f05"):
            raise ValueError("different syscall instruction")
        pc+=2
        setreg("rip",pc)
        for name in ("rcx","r11"):
            ctx.symbolizeRegister(getattr(r,name))
    def wipe_loop(head,back,done,begin,extent,stride,ptr,base,counter,remaining):
        # Prove one iteration for every aligned offset below extent. Then
        # resume at the exit with the registers computed by the last step.
        reach(head)
        check(reg(ptr)==base,"wipe loop start")
        if remaining:
            check(reg(counter)==extent,"wipe remaining count")
        else:
            check(reg(counter)==w(0),"wipe initial count")
        i=ast.variable(ctx.newSymbolicVariable(64))
        local=[ast.bvult(i,extent),(i & w(stride-1))==w(0)]
        domain.extend(local)
        if remaining:
            assign(ptr,base+i)
            assign(counter,extent-i)
        else:
            assign(counter,i)
        for j in range(stride):
            op=step()
            (access,value),=op.getStoreAccess()
            check(ast.land([access.getLeaAst()==begin+i+j,value==ast.bv(0,8)]),"wipe byte store")
        reach(back)
        step()
        check(reg("rip")==ast.ite(i+stride==extent,w(done),w(head)),"wipe loop progress")
        check(reg(counter)==(extent-i-stride if remaining else i+stride),"wipe iteration count")
        if remaining:
            check(reg(ptr)==base+i+stride,"wipe pointer advance")
        del domain[-len(local):]
        assign(counter,w(0) if remaining else extent)
        if remaining:
            assign(ptr,base+extent)
        return done

    reach(0x1c9ce0)
    check(reg("rdi")==w(stack+0xb0),"encoded request owner")
    rem=n & w(7)
    bulk=n-rem
    branch(0x1c9cfa,rem==w(0),0x1c9d0b,0x1c9cfc,"encoded request remainder")
    if not aligned:
        pc=wipe_loop(0x1c9d00,0x1c9d09,0x1c9d0b,w(request),rem,1,"rdx",w(request),"rsi",True)
    # The initialized-length bulk loop advances a pointer and compares it
    # with the end pointer. Treat its offset as an induction variable.
    reach(0x1c9d20)
    check(ast.land([reg("rdx")==w(request)+rem,reg("rcx")==w(request)+n]),"initialized bulk range")
    i=ast.variable(ctx.newSymbolicVariable(64))
    local=[ast.bvult(i,bulk),(i&w(7))==w(0)]
    domain.extend(local)
    assign("rdx",w(request)+rem+i)
    for j in range(8):
        op=step()
        (access,value),=op.getStoreAccess()
        check(ast.land([access.getLeaAst()==w(request)+rem+i+j,value==ast.bv(0,8)]),"initialized bulk store")
    reach(0x1c9d46)
    step()
    check(reg("rip")==ast.ite(i+8==bulk,w(0x1c9d48),w(0x1c9d20)),"initialized bulk progress")
    del domain[-2:]
    assign("rdx",w(request)+n)
    pc=0x1c9d48
    reach(0x1c9d80)
    check(ast.land([mem(stack+0xc0)==w(0),reg("rdx")==bulk,reg("rax")==rem]),"capacity wipe split")
    pc=wipe_loop(0x1c9d80,0x1c9dae,0x1c9db0,w(request),bulk,8,"rdi",w(request),"rcx",False)
    reach(0x1c9dcc if aligned else 0x1c9dc0)
    if not aligned:
        pc=wipe_loop(0x1c9dc0,0x1c9dca,0x1c9dcc,w(request)+bulk,rem,1,"rcx",w(request)+bulk,"rdx",False)
    reach(0x1d6350)
    check(ast.land([reg("rdi")==w(request),reg("rsi")==n,reg("rdx")==w(1)]),"encoded request deallocation")
    skip(0x1cb950)
    reach(0x1c9ae0)
    check(ast.land([reg("dil")==status,reg("rsi")==w(record+10),reg("rdx")==size-10]),"private response body")
    branch(0x1c9ae3,status==ast.bv(0,8),0x1c9afc,0x1c9ae5,"private status gate")
    if case=="refuse":
        reach(0x477dd0)
        message=b"enclave rejected/cancelled/failed request"
        if image(0x91cdb,len(message))!=message:
            raise ValueError("changed status message")
        check(ast.land([reg("rsi")==w(0x91cdb),reg("rdx")==w(len(message))]),"private refusal")
    else:
        reach(0x49cdc0)
        skip(0x1c9b16)
        kernel(0x52d36e)
        check(ast.land([reg("rax")==w(72),reg("rdi")==w(1),reg("rsi")==w(1030),
                        reg("rdx")==w(3)]),"duplicate stdout")
        setreg("rax",2**64-24 if case=="dup_error" else 5)
        fd=ast.variable(ctx.symbolizeRegister(r.rax))
        if case=="dup_error":
            domain.append(ast.bvuge(fd,w(2**64-4095)))
            reach(0x1cb969)
            error=(ast.zx(32,ast.extract(31,0,-fd))<<32)|2
            check(reg("rax")==error,"stdout duplication failure")
        else:
            domain.extend([ast.bvuge(fd,w(3)),ast.bvule(fd,w(0x7fffffff))])
            branch(0x1c9b4a,size==w(10),0x1c9c41,0x1c9b50,"empty private output")
            result=w(0)
            if case!="empty":
                reach(0x1c9b7e)
                check(reg("rbp")==w(0),"private initial cursor")
                cursor=ast.variable(ctx.symbolizeRegister(r.rbp))
                domain.append(ast.bvult(cursor,size-10))
                site=0x4fcacc if case=="guarded" else 0x4f9935
                def write_call():
                    kernel(site)
                    check(ast.land([reg("rax")==w(1),reg("rdi")==fd,reg("rsi")==w(record+10)+cursor,
                                    reg("rdx")==size-10-cursor]),"private write operands")
                write_call()
                if case in ("interrupted","other_error","unknown_error"):
                    err={"interrupted":4,"other_error":32,"unknown_error":4095}[case]
                    setreg("rax",2**64-err)
                    raw=ast.variable(ctx.symbolizeRegister(r.rax))
                    domain.append(ast.bvuge(raw,w(2**64-4095)))
                    errno=ast.extract(31,0,-raw)
                    result=(ast.zx(32,errno)<<32)|2
                    reach(0x49e600)
                    check(reg("edi")==errno,"private write errno")
                    branch(0x49e607,ast.bvugt(errno-1,ast.bv(121,32)),0x49e616,0x49e609,"error table bound")
                    if pc==0x49e609:
                        reach(0x49e612)
                        check(ast.land([reg("rax")==ast.zx(32,errno-1),reg("rcx")==w(0x126ef1)]),"error table address")
                        if image(pc,4)!=bytes.fromhex("0fb60408"):
                            raise ValueError("different error table load")
                        kind=ast.bv(0x2b,32)
                        for number,value in enumerate(image(0x126ef1,122),1):
                            kind=ast.ite(errno==ast.bv(number,32),ast.bv(value,32),kind)
                        assign("rax",ast.zx(32,kind))
                        pc+=4
                        setreg("rip",pc)
                    branch(0x1c9c0b,errno!=ast.bv(4,32),0x1c9c43,0x1c9c0d,"private interrupted write")
                    if case=="interrupted":
                        write_call()
                        if not ctx.isSat(ast.land(domain)):
                            raise ValueError("unreachable retry")
                        return
                else:
                    setreg("rax",0 if case=="zero" else 6)
                    count=ast.variable(ctx.symbolizeRegister(r.rax))
                    domain.append(ast.bvule(count,size-10-cursor))
                    branch(0x1c9bcc,count==w(0),0x1c9c7e,0x1c9bd2,"private zero write")
                    if case=="zero":
                        result=w(0x1700000003)
                    else:
                        branch(0x1c9bd8,ast.bvult(cursor+count,size-10),0x1c9b7e,0x1c9bda,"private short write")
                        check(reg("rbp")==cursor+count,"private write cursor")
            reach(0x52c380)
            check(reg("rdi")==fd,"close private descriptor")
            skip(0x1c9c50)
            reach(0x1cb969)
            check(reg("rax")==result,"private output result")
    if pc==0x1cb969:
        success=case in ("complete","guarded","empty")
        branch(0x1cb96c,reg("rax")==w(0),0x1cba07,0x1cb972,"private completion branch")
        check(reg("rip")==w(0x1cba07 if success else 0x1cb972),"private completion classification")
        if success:
            reach(0x1ca400)
            check(reg("rdi")==w(stack+0x10),"response drop argument")
            skip(0x1cba11)
            reach(0x52c380)
            check(ast.land([reg("edi")==stream,mem(stack-8)==w(0x1cba1b)]),"completed stream close")
    if not ctx.isSat(ast.land(domain)):
        raise ValueError("unreachable caller case")


def evidence(client):
    digest=selected_client(client)
    raw=client.read_bytes()
    off,=struct.unpack_from("<Q",raw,32)
    size,count=struct.unpack_from("<HH",raw,54)
    segments=[struct.unpack_from("<IIQQQQQQ",raw,off+i*size) for i in range(count)]
    relocs=subprocess.check_output(["readelf","-rW",client],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^{slot:016x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}\s*$",relocs,re.M):
            raise ValueError("changed caller relocation")
    def run(data,case,aligned):
        def image(pc,n):
            pos,=[o+pc-va for t,flags,o,va,_,length,_,_ in segments if t==1 and flags&4 and va<=pc<=va+length-n]
            return bytes(data[pos:pos+n])
        if case=="cleanup":
            for q in (7,3,8):
                for r in (6,2,8):
                    cleanup.verify(image,q,r)
        else:
            verify(image,case,aligned)
    cases=("complete","guarded","empty","zero","refuse","dup_error","interrupted","other_error","unknown_error")
    run(raw,"cleanup",False)
    for case in cases:
        for aligned in (False,True):
            run(raw,case,aligned)
    controls=[(0x1c9da6,0,1,"wipe byte store"),(0x45b8a5,10,9,"private response body"),
              (0x1c9b1a,1,2,"duplicate stdout"),(0x126ef1+3,0x23,0x2b,"private interrupted write"),
              (0x1cb96d,0x84,0x85,"private completion branch"),
              (0x1d1a71,0,1,"cleanup wipe byte"),(0x1d1c12+2,0xef,0xe7,"cleanup deallocation")]
    for pc,old,new,label in controls:
        pos,=[o+pc-va for t,_,o,va,_,length,_,_ in segments if t==1 and va<=pc<va+length]
        altered=bytearray(raw)
        if altered[pos]!=old:
            raise ValueError("changed mutation site")
        altered[pos]=new
        try:
            run(altered,"cleanup" if label.startswith("cleanup") else
                "interrupted" if label=="private interrupted write" else "complete",False)
        except ValueError as exc:
            if str(exc)!=label:
                raise
        else:
            raise ValueError("surviving mutation: "+label)
    return dict(cleanup_checker_sha256=sha(Path(cleanup.__file__)),cleanup_capacity_classes=9,
                client_sha256=digest,caller_return="0x1cb8f8",request_bytes=[8,16392],
                skipped_response_header_bytes=10,output_syscall="write",stdout_duplication="F_DUPFD_CLOEXEC",
                completed_stream_close_return="0x1cba1b",cases=list(cases),controls=[row[3] for row in controls],
                checker_sha256=sha(Path(__file__)))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    print(json.dumps(evidence(cli.parse_args().client),indent=2))
