"""Check the pinned native client's record, padding, seal operands and ciphertext frame size."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

from triton import ARCH, EXCEPTION, Instruction, MemoryAccess, SOLVER_STATE, TritonContext
from native_client_session import selected_client, sha
import native_request_cleanup as cleanup
from native_unwind_rows import UnwindRows
from native_unwind_stop import verify_empty_stop, verify_startup_cancellation

# Indirect functions use modeled resolver results. Relative relocations use
# link-time addresses throughout, equivalent to one common PIE load bias.
SLOTS = {
    0x5eefc8: ("RELATIVE", 0x4b2480, "__errno_location", 0x4b2480),
    0x5ef468: ("RELATIVE", 0x5f80a0, "core::io::error::os_functions::OS_FUNCTIONS", 0x5f80a0),
    0x5ee948: ("RELATIVE", 0x575a20, "core::io::error::os_functions::get_os_functions", 0x575a20),
    0x5e7ef8: ("RELATIVE", 0x49e600, "std::sys::io::error::unix::decode_error_kind", 0x49e600),
    0x5ef140: ("RELATIVE", 0x52fc60, "__libc_recv", 0x52fc60),
    0x5eeb68: ("RELATIVE", 0x48a810, "<std::net::tcp::TcpStream as alloc::io::read::Read>::read", 0x48a810),
    0x5ef148: ("RELATIVE", 0x52fcc0, "__libc_send", 0x52fcc0),
    0x5eeb78: ("RELATIVE", 0x48a880, "<std::net::tcp::TcpStream as core::io::write::Write>::write", 0x48a880),
    0x5eeb70: ("RELATIVE", 0x1daea0, "confined_nitro::protocol::io_step", 0x1daea0),
    0x5efa60: ("IRELATIVE", 0x5040c0, "memcpy", 0x600100),
    0x5efa68: ("IRELATIVE", 0x504a60, "memset", 0x600200),
    0x5eec18: ("RELATIVE", 0x45afa0, "<confined_tee::memory::SecretBuffer>::new", 0x45afa0),
    0x5ee930: ("RELATIVE", 0x1d6365, "__rustc::__rust_no_alloc_shim_is_unstable_v2", 0x1d6365),
    0x5ee938: ("RELATIVE", 0x1d6360, "__rustc::__rust_alloc_zeroed", 0x1d6360),
    0x5ee9a8: ("RELATIVE", 0x4722a0, "confined_boundary::operations::accepts", 0x4722a0),
    0x5ee9b0: ("RELATIVE", 0x472020, "confined_boundary::operations::pack", 0x472020),
    0x5ef220: ("RELATIVE", 0x464950, "subtle::black_box::<u8>", 0x464950),
    0x5ef1d0: ("RELATIVE", 0x4637e0, "<poly1305::Poly1305 as crypto_common::KeyInit>::new", 0x4637e0),
    0x5e7490: ("RELATIVE", 0x45c9d0, "<snow::resolvers::default::CipherChaChaPoly as snow::types::Cipher>::set", 0x45c9d0),
    0x5e74a0: ("RELATIVE", 0x45c9f0, "<snow::resolvers::default::CipherChaChaPoly as snow::types::Cipher>::decrypt", 0x45c9f0),
    0x5eef28: ("RELATIVE", 0x57101e, "core::panicking::assert_failed::<usize, usize>", 0x57101e),
    0x5eec20: ("RELATIVE", 0x45b750, "<confined_tee::channel::Response>::from_adapter_parts", 0x45b750),
    0x5ee9e8: ("RELATIVE", 0x1dafd0, "<confined_nitro::protocol::ReceiptHash as confined_boundary::effects::Hash>::sha256", 0x1dafd0),
    0x5ee9e0: ("RELATIVE", 0x4720c0, "confined_boundary::operations::unpack", 0x4720c0),
    0x5ee9f0: ("RELATIVE", 0x45bcf0, "<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::wipe", 0x45bcf0),
    0x5eed70: ("RELATIVE", 0x45b000, "confined_tee::memory::clear_bytes", 0x45b000),
    0x5ee9d8: ("RELATIVE", 0x45bb60, "<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::open", 0x45bb60),
    0x5ee9b8: ("RELATIVE", 0x45bc30, "<confined_tee::noise::Primitives as confined_boundary::noise_nk::Primitives>::seal", 0x45bc30),
}


def verify(image, unwind_table, short=False, threaded=False, scenario="progress", header_cut=False):
    ctx = TritonContext(ARCH.X86_64)
    ast, r = ctx.getAstContext(), ctx.registers
    stack, channel, body, original, scratch, wire = cleanup.STACK,cleanup.CALLER+0x338,0xe00000,0xf00000,0x1000000,0x1100000
    def w(x):
        return ast.bv(x,64)
    def reg(name):
        return ctx.getRegisterAst(getattr(r,name))
    def mem(where,width=8):
        return ctx.getMemoryAst(MemoryAccess(where,width))
    def put(where,value,width=8):
        ctx.setConcreteMemoryValue(MemoryAccess(where,width),value)
    def assign(where,expr,width=8):
        ctx.assignSymbolicExpressionToMemory(ctx.newSymbolicExpression(expr),MemoryAccess(where,width))
    def setreg(name,value):
        ctx.setConcreteRegisterValue(getattr(r,name),value)
    def check(fact,label):
        _,status,_ = ctx.getModel(ast.lnot(fact),status=True)
        if status!=SOLVER_STATE.UNSAT:
            raise ValueError(label)

    assumptions=[]
    pc=0x1d09b0
    def step():
        nonlocal pc
        code=image(pc,16)
        if code.startswith(b"\x0f\x05"):
            raise ValueError("unexpected syscall before selected cut")
        op=Instruction(pc,code)
        if ctx.processing(op)!=EXCEPTION.NO_FAULT:
            raise ValueError(f"unsupported instruction at {pc:x}")
        pc=ctx.getConcreteRegisterValue(r.rip)
        return op
    def until(address):
        for _ in range(100):
            if pc==address:
                return
            op=step()
            if op.isControlFlow():
                fact=reg("rip")==w(pc)
                check(ast.lor([ast.lnot(x) for x in assumptions]+[fact]) if assumptions else fact,
                      f"unproved control transfer at {op.getAddress():x}")
        raise ValueError(f"missed {address:x}")
    def invoke(address,target):
        until(address)
        op=step()
        if pc!=target or ctx.getConcreteRegisterValue(r.rsp)%16!=8:
            raise ValueError(f"different call at {address:x}")
        return op.getAddress()+op.getSize()
    def resume(address):
        nonlocal pc
        sp=ctx.getConcreteRegisterValue(r.rsp)
        check(mem(sp)==w(address),"call continuation")
        setreg("rsp",sp+8)
        for name in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
            ctx.symbolizeRegister(getattr(r,name))
        pc=address
        setreg("rip",address)
    def args(label,**expected):
        check(ast.land([reg(name)==value for name,value in expected.items()]),label)
    def sampled(where,width,value):
        put(where,value,width)
        return ast.variable(ctx.symbolizeMemory(MemoryAccess(where,width)))
    def fork(address,condition,yes,no,label):
        until(address)
        step()
        check(reg("rip")==ast.ite(condition,w(yes),w(no)),label)
        assumptions.append(condition if pc==yes else ast.lnot(condition))
    def reachable():
        if ctx.getModel(ast.land(assumptions),status=True)[1]!=SOLVER_STATE.SAT:
            raise ValueError("inconsistent successful path")
    def clear(address,where,count):
        end=invoke(address,0x600200)
        args("zero fill",rdi=w(where),esi=ast.bv(0,32),rdx=count)
        resume(end)

    def unwind(contended):
        # Restart the loop at an arbitrary observed word. A lost compare-
        # exchange supplies the next observation, allowing any finite retries.
        until(0x4f9884)
        initial=sampled(thread_state,4,8)
        fork(0x4f9891,(initial&1)!=ast.bv(0,32),0x4f9899,0x4f9893,"disable already set")
        current=sampled(thread_state,4,24 if contended else 8)
        step()
        fork(0x4f9897,current!=initial,0x4f988a,0x4f9899,"disable compare-exchange")
        check(mem(thread_state,4)==ast.ite(current==initial,current|1,current),"atomic disable update")
        if contended:
            check(reg("eax")==current,"retry observed word")
            fork(0x4f9891,(current&1)!=ast.bv(0,32),0x4f9899,0x4f9893,"retry disable test")
            until(0x4f9899)
        until(0x4f98ad)
        check(mem(0x1200628)==w(2**64-1),"cancelled thread result")
        prior=sampled(thread_state,4,9)
        step()
        check(mem(thread_state,4)==(prior|16),"mark thread exiting")
        frame_ptr=sampled(0x1200300,8,0x1400000)
        invoke(0x4f98be,0x4fd150)
        check(reg("rdi")==frame_ptr,"thread unwind frame")
        invoke(0x4fd18b,0x5683f0)
        args("forced unwind arguments",rdi=w(0x1200670),rsi=w(0x4fd010),rdx=frame_ptr)
        check(ast.land([mem(0x1200670)==w(0),mem(0x1200678)==w(0x4fd140)]),"exception header")

        # Recover the saved PCs from the stack populated by this execution.
        # The caller-to-request return slot is the call verified by the
        # native admission checker; main's caller is outside this comparison.
        sp=ctx.getConcreteRegisterValue(r.rsp)+8
        bp=reg("rbp")
        chain=[0x4fd190,0x4f98c3,0x4f994d if contended else 0x4f9918,
               0x4f995d,0x52fcd7,0x48a894,0x1d0c59 if header else 0x1d0ef4,0x1cb8f8]
        check(mem(sp-8)==w(chain[0]),"forced unwind return address")
        for index,ret in enumerate(chain):
            base,delta,saved=unwind_table.row(ret)
            cfa=(w(sp) if base==7 else bp)+delta
            address=cfa.evaluate()
            check(cfa==w(address),"frame base")
            if index+1==len(chain):
                check(w(sp)==w(stack+8),"main stack at request call")
                break
            check(mem(address+saved[16])==w(chain[index+1]),"saved unwind return address")
            if 6 in saved:
                bp=mem(address+saved[6])
            sp=address
        reachable()

    for slot,(_,_,_,address) in SLOTS.items():
        put(slot,address)
    kind=0xaced0
    put(kind,image(kind,1)[0],1)
    for name,value in (("rsp",stack),("rdi",cleanup.SLOT),("rdx",channel),("rcx",body),("r8",13),("rsi",(cleanup.CALLER+4))):
        setreg(name,value)
    put(stack,0x1cb8f8)
    saved={name:ast.variable(ctx.symbolizeRegister(getattr(r,name))) for name in cleanup.SAVED}
    n=ast.variable(ctx.symbolizeRegister(r.r8))
    assign(cleanup.CALLER+0x68,n)
    put(cleanup.CALLER+0x70,body)
    assign(cleanup.CALLER+0x78,n)
    frame=stack-48-0x6d8
    end=invoke(0x1d09e9,0x600100)
    args("session move",rsi=w(channel),rdi=w(frame+0x318),rdx=w(0x130))
    put(channel+0x128,16392,4)
    cap32=ast.variable(ctx.symbolizeMemory(MemoryAccess(channel+0x128,4)))
    cap=ast.zx(32,cap32)
    response32=sampled(channel+0x12c,4,61440)
    response=ast.zx(32,response32)
    assign(frame+0x444,response32,4)
    assign(frame+0x440,cap32,4)
    resume(end)
    for call,slot,area,extra in [(0x1d0a18,0x78,original,9),(0x1d0a26,0x90,scratch,13)]:
        end=invoke(call,0x45afa0)
        args("secret buffer allocation",rdi=w(frame+slot),rsi=cap+extra)
        assign(frame+slot,cap+extra)
        put(frame+slot+8,area)
        assign(frame+slot+16,cap+extra)
        resume(end)
    resume(invoke(0x1d0a2c,0x1d6365))
    end=invoke(0x1d0a3f,0x1d6360)
    args("wire allocation",rdi=cap+33,rsi=w(1))
    resume(end)
    setreg("rax",wire)
    clear(0x1d0a94,original,cap+9)
    until(0x1d0ac0)
    step()
    check(reg("rip")==ast.ite(ast.bvule(n,cap),w(0x1d0ac6),w(0x1d0c85)),"body cap guard")
    assumptions.append(ast.bvule(n,cap))
    end=invoke(0x1d0afb,0x600100)
    args("original body",rdi=w(original+9),rsi=w(body),rdx=n)
    check(ast.land([mem(original,1)==ast.bv(1,8),mem(original+1)==w(0)]),"request tag and identifier")
    resume(end)
    end=invoke(0x1d0b13,0x600100)
    copied=frame+0xa8
    args("channel move",rdi=w(copied),rsi=w(channel),rdx=w(0x128))
    resume(end)
    invoke(0x1d0b49,0x1ca540)
    sp=ctx.getConcreteRegisterValue(r.rsp)
    args("send inputs",rdi=w(copied),rsi=w(kind),edx=cap32,rcx=w(original),r8=n+9,r9=w(scratch))
    check(ast.land([mem(sp+8)==cap+13,mem(sp+16)==w(wire),mem(sp+24)==cap+33]),"send slices")

    clear(0x1ca57a,scratch,cap+13)
    clear(0x1ca597,wire,cap+33)
    until(0x1ca5a8)
    step()
    limits=ast.land([ast.bvuge(cap,w(1)),ast.bvule(cap,w(61440))])
    check(reg("rip")==ast.ite(limits,w(0x1ca5ae),w(0x1ca6c3)),"protocol capacity")
    assumptions.append(limits)
    until(0x1ca5c8)
    step()
    check(reg("rip")==w(0x1ca5ce),"request buffer widths")
    invoke(0x1ca5e1,0x4722a0)
    until(0x472331)
    step()
    admitted=ast.land([limits,ast.bvule(n,cap)])
    def on_path(fact,label):
        check(ast.lor([ast.lnot(admitted),fact]),label)
    on_path(reg("rip")==w(0x472333),"record accepted length")
    until(0x1ca5ef)
    invoke(0x1ca604,0x472020)
    clear(0x472040,scratch,cap+13)
    # memset contract on the first header bytes. The later tail memcpy
    # leaves the four-byte prefix and the zero padding untouched.
    put(scratch,0,4)
    until(0x47205b)
    step()
    on_path(reg("rip")==w(0x47205d),"record fits packed buffer")
    until(0x472074)
    step()
    check(reg("rip")==w(0x600100),"pack tail call")
    args("packed copy",rdi=w(scratch+4),rsi=w(original),rdx=n+9)
    for i in range(4):
        on_path(mem(scratch+i,1)==ast.extract(31-8*i,24-8*i,n+9),"packed length")
    resume(0x1ca60a)
    # Parameterize the one-shot channel state after the session move.
    for offset in (0x120,0x122):
        put(copied+offset,0,1)
    used=ast.variable(ctx.symbolizeMemory(MemoryAccess(copied+0x120,1)))
    failed=ast.variable(ctx.symbolizeMemory(MemoryAccess(copied+0x122,1)))
    until(0x1ca61d)
    step()
    check(reg("rip")==ast.ite(used==ast.bv(0,8),w(0x1ca61f),w(0x1ca699)),"spent send")
    check(mem(copied+0x120,1)==ast.bv(1,8),"consume send")
    until(0x1ca626)
    step()
    check(reg("rip")==ast.ite(failed==ast.bv(0,8),w(0x1ca628),w(0x1ca699)),"failed channel")
    end=invoke(0x1ca664,0x45bc30)
    sp=ctx.getConcreteRegisterValue(r.rsp)
    args("seal operands",rdi=w(copied+0x80),rsi=w(copied),rdx=w(0),r8=w(0),r9=w(scratch))
    check(ast.land([mem(sp+8)==cap+13,mem(sp+16)==w(wire+4),mem(sp+24)==cap+29]),"seal buffers")
    resume(end)
    setreg("rax",16392+29-int(short))
    returned=ast.variable(ctx.symbolizeRegister(r.rax))
    clear(0x1ca679,scratch,cap+13)
    until(0x1ca687)
    step()
    check(reg("rip")==ast.ite(returned==cap+29,w(0x1ca689),w(0x1ca6b5)),"returned ciphertext size")
    if short:
        clear(0x1ca6bd,wire,cap+33)
        until(0x1d0b4e)
        check(reg("al")==ast.bv(0,8),"wrong count refuses")
        clear(0x1d0b5e,original,cap+9)
        until(0x1d1162)
        reachable()
        return
    until(0x1ca697)
    for i in range(4):
        on_path(mem(wire+i,1)==ast.extract(31-8*i,24-8*i,cap+29),"wire length")
    check(reg("al")==ast.bv(1,8),"send success")

    clear(0x1d0b5e,original,cap+9)
    end=invoke(0x1d0b81,0x600100)
    args("retained channel",rdi=w(frame+0x478),rsi=w(copied),rdx=w(0x123))
    resume(end)
    # Session tag at offset 0x123 is outside this 0x123-byte copy.
    # The normal post-send continuation accepts any tag other than 2.
    put(copied+0x123,0,1)
    tag=ast.variable(ctx.symbolizeMemory(MemoryAccess(copied+0x123,1)))
    until(0x1d0b97)
    step()
    check(reg("rip")==ast.ite(tag==ast.bv(2,8),w(0x1d1374),w(0x1d0b9d)),"continuation tag")
    resume(invoke(0x1d0bb9,0x600100))
    until(0x1d0c40)
    for i in range(4):
        on_path(mem(frame+0xa8+i,1)==ast.extract(31-8*i,24-8*i,cap+29),"TCP header")
    put((cleanup.CALLER+4),5,4)
    fd=ast.variable(ctx.symbolizeMemory(MemoryAccess((cleanup.CALLER+4),4)))
    setreg("fs",0x1200000)
    thread_state=0x1200308
    put(0x1200010,0x1200000)
    put(0x1200000,0x1200000)  # pthread self and errno share the live FS base.
    put(0x5f80a0,0x5e7ef0)  # Initialized Rust OS error-function table.
    ctx.setConcreteMemoryAreaValue(0xb2440,image(0xb2440,16))  # io_step error-representation jump table.
    for header in (True,False):
        cursor_reg="rbx" if header else "r15"
        total=w(4) if header else cap+29
        base=frame+0xa8 if header else wire+4
        label="header" if header else "ciphertext"
        check(reg(cursor_reg)==w(0),label+" initial offset")
        # An arbitrary intermediate cursor covers all short positive writes.
        # Complete this iteration concretely so the next phase is also run.
        cursor=ast.variable(ctx.symbolizeRegister(getattr(r,cursor_reg)))
        end=invoke(0x1d0c56 if header else 0x1d0ef1,0x48a880)
        args(label+" write suffix",rdi=w((cleanup.CALLER+4)),rsi=w(base)+cursor,rdx=total-cursor)
        invoke(0x48a88e,0x52fcc0)
        case=scenario if header==header_cut else "progress"
        single=sampled(0x5f79d8,1,int(not threaded))
        first=sampled(thread_state,4,{"disabled":1,"exiting":16}.get(case,0))
        fork(0x4f98ea,single!=ast.bv(0,8),0x4f9930,0x4f98ec,"single-thread dispatch")
        if pc==0x4f98ec:
            fork(0x4f98ee,(first&1)!=ast.bv(0,32),0x4f9930,0x4f98f0,"disable bit")
        if pc==0x4f98f0:
            fork(0x4f98f2,(first&16)!=ast.bv(0,32),0x4f9930,0x4f98f4,"exit bit")
        slow=pc==0x4f98f4
        if slow:
            until(0x4fcaa0)
            check(reg("rdi")==w(thread_state),"cancellation word address")
            before=sampled(thread_state,4,8 if case=="before" else 0)
            fork(0x4fcaa5,(before&8)!=ast.bv(0,32),0x4f9870,0x4fcaab,"pre-syscall cancellation")
            if case=="before":
                unwind(contended=False)
                return
        until(0x4fcacc if slow else 0x4f9935)
        if image(pc,2)!=b"\x0f\x05":
            raise ValueError("missing syscall")
        args(label+" sendto",rax=w(44),rdi=ast.sx(32,fd),rsi=w(base)+cursor,rdx=total-cursor,
             r10=w(0x4000),r8=w(0),r9=w(0))
        pc+=2
        ctx.symbolizeRegister(r.rcx)
        ctx.symbolizeRegister(r.r11)
        errors={"after":4,"retry":4,"other":32,"unknown":4095}
        error=errors.get(case)
        seed=-error if error else (4 if header else 16392+29)
        setreg("rax",seed % (1<<64))
        count=ast.variable(ctx.symbolizeRegister(r.rax))
        assumptions.append(ast.bvult(cursor,total))
        assumptions.append(ast.bvuge(count,w(2**64-4095)) if error else ast.bvule(count,total-cursor))
        if slow:
            after=sampled(thread_state,4,8 if case=="after" else 0)
            fork(0x4f9924,count==w(2**64-4),0x4f9940,0x4f9926,"raw interrupted result")
            if pc==0x4f9940:
                fork(0x4f9946,(after&0x39)!=ast.bv(8,32),0x4f9926,0x4f9948,"interrupted cancellation mask")
                if case=="after":
                    until(0x4f9870)
                    unwind(contended=True)
                    return
        if error:
            until(0x48a8a0)
            errno=ast.extract(31,0,-count)
            check(mem(0x1200000-56,4)==errno,"TLS errno")
            until(end)
            check(ast.lor([ast.lnot(ast.bvuge(count,w(2**64-4095))),
                           ast.land([reg("rax")==w(1),reg("rdx")==((ast.zx(32,errno)<<32)|2)])]),
                  "Rust errno representation")
        else:
            until(end)
        invoke(0x1d0c5f if header else 0x1d0efa,0x1daea0)
        if error:
            until(0x49e600)
            check(reg("edi")==errno,"decode returned errno")
            fork(0x49e607,ast.bvugt(errno-1,ast.bv(121,32)),0x49e616,0x49e609,"errno table bound")
            if pc==0x49e609:
                until(0x49e612)
                args("errno table operands",rax=ast.zx(32,errno-1),rcx=w(0x126ef1))
                # Lift the indexed load explicitly: Triton's ordinary memory
                # mode reads one concrete index. Its reachable table has 122 bytes.
                if image(pc,4)!=bytes.fromhex("0fb60408"):
                    raise ValueError("changed errno table load")
                table=image(0x126ef1,122)
                kind=ast.bv(0x2b,32)
                for number,value in enumerate(table,1):
                    kind=ast.ite(errno==ast.bv(number,32),ast.bv(value,32),kind)
                ctx.assignSymbolicExpressionToRegister(ctx.newSymbolicExpression(ast.zx(32,kind)),r.rax)
                pc+=4
            until(0x1daef0)
            step()
            fact=reg("rip")==ast.ite(errno==ast.bv(4,32),w(0x1daeff),w(0x1daef2))
            check(ast.lor([ast.lnot(ast.land(assumptions)),fact]),"interrupted error kind")
            retry=case=="retry"
            assumptions.append(errno==ast.bv(4,32) if retry else errno!=ast.bv(4,32))
            destination=(0x1d0c40 if header else 0x1d0edf) if retry else 0x1d15af
            until(destination)
            check(reg(cursor_reg)==cursor,label+" error preserves cursor")
            if retry:
                invoke(0x1d0c56 if header else 0x1d0ef1,0x48a880)
                args(label+" retry suffix",rdi=w((cleanup.CALLER+4)),rsi=w(base)+cursor,rdx=total-cursor)
            reachable()
            return
        until(0x1d0c61 if header else 0x1d0efc)
        check(reg("rdx")==count,label+" returned count")
        until(0x1d0c69 if header else 0x1d0f04)
        step()
        check(reg("rip")==ast.ite(count==w(0),w(0x1d15af),w(0x1d0c6f if header else 0x1d0f0a)),
              label+" zero write")
        until(0x1d0c76 if header else 0x1d0f10)
        step()
        fits=ast.land([ast.bvult(cursor,total),ast.bvule(count,total-cursor),count!=w(0)])
        settled=ast.ite(count==total-cursor,w(0x1d0c78 if header else 0x1d0f12),
                        w(0x1d0c40 if header else 0x1d0edf))
        check(ast.lor([ast.lnot(fits),ast.land([reg("rip")==settled,reg(cursor_reg)==cursor+count])]),
              label+" short write progress")
        assumptions.append(count==total-cursor)
        if header:
            until(0x1d0edf)

    # Follow the completed writes with the same stream and session. The
    # allocation and copy contracts below model successful, disjoint buffers.
    assumptions.append(ast.bvule(response,w(61440)))
    receive_wire, receive_plain, receive_record=0x1800000,0x1900000,0x1a00000
    full=response+34
    resume(invoke(0x1d0f1b,0x1d6365))
    end=invoke(0x1d0f2e,0x1d6360)
    args("response wire allocation",rdi=full,rsi=w(1))
    resume(end)
    setreg("rax",receive_wire)
    for call,slot,area,extra in ((0x1d0f55,0x448,receive_plain,14),(0x1d0f64,0x460,receive_record,10)):
        end=invoke(call,0x45afa0)
        args("response workspace allocation",rdi=w(frame+slot),rsi=response+extra)
        assign(frame+slot,response+extra)
        put(frame+slot+8,area)
        assign(frame+slot+16,response+extra)
        resume(end)
    end=invoke(0x1d0f7c,0x600100)
    args("response session move",rdi=w(frame+0x478),rsi=w(frame+0x1e0),rdx=w(0x138))
    assign(frame+0x5a8,mem(frame+0x310,4),4)
    resume(end)
    clear(0x1d0fca,receive_plain,response+14)
    clear(0x1d0fe4,receive_record,response+10)
    invoke(0x1d100e,0x1cc0c0)
    args("response read buffer",rdi=w(frame+0x60),rsi=w(receive_wire),rdx=full)
    until(0x1cc0fb)
    check(reg("r13")==w(0),"response initial cursor")
    cursor=ast.variable(ctx.symbolizeRegister(r.r13))
    assumptions.append(ast.bvult(cursor,full))
    invoke(0x1cc108,0x48a810)
    args("response read suffix",rdi=w((cleanup.CALLER+4)),rsi=w(receive_wire)+cursor,rdx=full-cursor)
    invoke(0x48a81e,0x52fc60)
    # Select a reachable direct or guarded dispatch on this new read.
    put(0x5f79d8,int(not threaded),1)
    put(thread_state,0,4)
    syscall=0x4fcacc if threaded else 0x4f9935
    until(syscall)
    if image(pc,2)!=bytes.fromhex("0f05"):
        raise ValueError("missing response syscall")
    args("response recvfrom operands",rax=w(45),rdi=ast.sx(32,fd),rsi=w(receive_wire)+cursor,
         rdx=full-cursor,r10=w(0),r8=w(0),r9=w(0))
    pc+=2
    ctx.symbolizeRegister(r.rcx)
    ctx.symbolizeRegister(r.r11)
    setreg("rax",61474)
    received=ast.variable(ctx.symbolizeRegister(r.rax))
    assumptions.append(ast.bvule(received,full-cursor))
    until(0x1cc11a)
    step()
    check(reg("rip")==ast.ite(received==w(0),w(0x1cc128),w(0x1cc11c)),"response EOF")
    assumptions.append(received!=w(0))
    until(0x1cc122)
    step()
    decision=ast.ite(received==full-cursor,w(0x1cc124),w(0x1cc0fb))
    check(ast.lor([ast.lnot(ast.land(assumptions)),
                   ast.land([reg("rip")==decision,reg("r13")==cursor+received])]),"response read progress")
    assumptions.append(received==full-cursor)
    until(0x1d1013)
    check(reg("al")==ast.bv(1,8),"completed response read")
    end=invoke(0x1d1037,0x600100)
    args("completed response session",rdi=w(frame+0xa8),rsi=w(frame+0x1e0),rdx=w(0x138))
    assign(frame+0x1d8,mem(frame+0x310,4),4)
    assign(frame+0xa8,mem(frame+0x1e0))
    resume(end)
    state=frame+0x5b0
    end=invoke(0x1d104f,0x600100)
    args("receive channel move",rdi=w(state),rsi=w(frame+0x1e8),rdx=w(0x128))
    resume(end)
    invoke(0x1d1086,0x1ca6e0)
    args("receive handoff",rdi=w(state),rsi=w(frame+0x60),rdx=w(frame+0xa8),ecx=response32,
         r8=w(receive_wire),r9=full)
    sp=ctx.getConcreteRegisterValue(r.rsp)
    check(ast.land([mem(sp+8)==w(receive_plain),mem(sp+16)==response+14,
                    mem(sp+24)==w(receive_record),mem(sp+32)==response+10]),"receive workspaces")
    clear(0x1ca733,receive_plain,response+14)
    clear(0x1ca757,receive_record,response+10)
    fork(0x1ca770,ast.lor([response32==ast.bv(0,32),ast.bvugt(response32,ast.bv(61440,32))]),
         0x1ca8f6,0x1ca776,"receive capacity guard")
    # A completed read fills the frame with peer-supplied bytes. Keep the
    # four-byte network-order prefix unrestricted and check the native gate.
    sampled(receive_wire,4,int.from_bytes((61470).to_bytes(4,"big"),"little"))
    prefix=ast.concat([mem(receive_wire+i,1) for i in range(4)])
    fork(0x1ca7af,ast.zx(32,prefix)!=response+30,0x1ca8f6,0x1ca7b5,"response length prefix")
    used=sampled(state+0x121,1,0)
    failed=sampled(state+0x122,1,0)
    fork(0x1ca7c5,used!=ast.bv(0,8),0x1ca8b5,0x1ca7cb,"spent receive")
    check(mem(state+0x121,1)==ast.bv(1,8),"consume receive")
    fork(0x1ca7d3,failed!=ast.bv(0,8),0x1ca8b5,0x1ca7d9,"failed receive channel")
    invoke(0x1ca80e,0x45bb60)
    args("response open operands",rdi=w(state+0x80),rsi=w(state+0x20),rdx=w(0),r8=w(0),r9=w(receive_wire+4))
    sp=ctx.getConcreteRegisterValue(r.rsp)
    check(ast.land([mem(sp+8)==response+30,mem(sp+16)==w(receive_plain),
                    mem(sp+24)==response+14]),"response open slices")
    # Instantiate the live provider layout with the linked Snow ChaChaPoly
    # vtable. Primitive calls below use their ordinary calling contracts.
    cipher=0x1b00000
    put(state+0xb0,cipher)
    put(state+0xb8,0x5e7470)
    key=[sampled(state+0x20+i,8,0) for i in range(0,32,8)]
    invoke(0x45bb95,0x45c9d0)
    args("install response key",rdi=w(cipher),rsi=w(state+0x20))
    end=invoke(0x45bbc1,0x45c9f0)
    check(ast.land([mem(cipher+8*i)==k for i,k in enumerate(key)]),"installed response key")
    sp=ctx.getConcreteRegisterValue(r.rsp)
    result=sp+0x40
    args("cipher decrypt operands",rdi=w(result),rsi=w(cipher),rdx=w(0),r8=w(0),r9=w(receive_wire+4))
    check(ast.land([mem(sp+8)==response+30,mem(sp+16)==w(receive_plain),
                    mem(sp+24)==response+14]),"cipher decrypt slices")
    if scenario=="open_length":
        # Test the adapter against a provider outside its normal contract.
        tag=sampled(result,1,0)
        length=sampled(result+8,8,61453)
        resume(end)
    else:
        end=invoke(0x45ca48,0x600100)
        args("ciphertext body copy",rdi=w(receive_plain),rsi=w(receive_wire+4),rdx=response+14)
        resume(end)
        end=invoke(0x45ca85,0x45fb50)
        work=ctx.getConcreteRegisterValue(r.rsp)+8
        args("ChaCha initialization",rdi=w(work+0x7c),rsi=w(work+0x10),rdx=w(work+0x70))
        check(ast.land([mem(work+0x70,4)==ast.bv(0,32),mem(work+0x74)==w(0)]+
                       [mem(work+0x10+8*i)==value for i,value in enumerate(key)]),"response key and nonce")
        resume(end)
        end=invoke(0x45caa7,0x460f10)
        args("MAC key stream",rdi=w(work+0x7c),rsi=w(work+0x30),rdx=w(32))
        check(mem(work+0x30,32)==ast.bv(0,256),"MAC key stream input")
        # The stream primitive fills its 32-byte destination.
        for i in range(0,32,8):
            sampled(work+0x30+i,8,0)
        resume(end)
        end=invoke(0x45caba,0x4637e0)
        args("Poly1305 key input",rdi=w(work+0x100),rsi=w(work+0x30))
        resume(end)
        end=invoke(0x45cb68,0x45f950)
        args("response stream seek",rdi=w(work+0x7c),rsi=w(64))
        check(mem(work+0x30,32)==ast.bv(0,256),"MAC key temporary cleared")
        resume(end)
        end=invoke(0x45cb7d,0x600100)
        args("response stream state copy",rdi=w(work+0x340),rsi=w(work+0x7c),rdx=w(0x84))
        resume(end)
        end=invoke(0x45cb9a,0x45fc10)
        args("detached authentication",rdi=w(work+0x100),rdx=w(0),rcx=w(receive_plain),
             r8=response+14,r9=w(receive_wire+4)+response+14)
        resume(end)
        setreg("rax",int(scenario=="open_failure"))
        status=ast.variable(ctx.symbolizeRegister(r.al))
        fork(0x45cba1,status==ast.bv(0,8),0x45cc57,0x45cba7,"detached result")
        until(0x45bbc4)
        check(mem(work+0x10,32)==ast.bv(0,256),"response key temporary cleared")
        tag=mem(result,1)
        length=mem(result+8)
        check(tag==ast.bv(int(scenario=="open_failure"),8),"provider result tag")
        if scenario!="open_failure":
            check(length==response+14,"provider success count")
    # Independently check the adapter reset for arbitrary key contents.
    for i in range(0,32,8):
        sampled(cipher+i,8,0)
    invoke(0x45bbce,0x45c9d0)
    args("reset response key",rdi=w(cipher),rsi=w(0xac640))
    ctx.setConcreteMemoryAreaValue(0xac640,image(0xac640,32))
    until(0x45bbd1)
    check(ast.land([mem(cipher+i)==w(0) for i in range(0,32,8)]),"cleared response key")
    fork(0x45bbd6,tag==ast.bv(0,8),0x45bbdc,0x45bbd8,"cipher decrypt result")
    if scenario=="open_failure":
        until(0x1ca8e2)
        check(mem(state+0x122,1)==ast.bv(1,8),"mark receive failed")
        invoke(0x1ca8e2,0x45bcf0)
        until(0x45b000)
        args("failed plaintext wipe",rdi=w(receive_plain),rsi=response+14)
        resume(0x1ca8e8)
        clear(0x1ca8f0,receive_plain,response+14)
        until(0x1d108b)
        check(reg("rax")==w(0),"failed delivery")
        until(0x1d19ff)
        reachable()
        return
    fork(0x45bbf2,length!=response+14,0x45bc08,0x45bbf4,"decrypt count assertion")
    if scenario=="open_length":
        invoke(0x45bc28,0x57101e)
        args("assertion count pointers",rsi=w(result-16),rdx=w(result-8))
        check(ast.land([mem(result-16)==length,mem(result-8)==response+14]),"assertion counts")
        reachable()
        return
    until(0x1ca814)
    check(ast.lor([ast.lnot(ast.land(assumptions)),ast.land([reg("rax")==w(1),reg("rdx")==response+14])]),
          "accepted plaintext count")
    invoke(0x1ca84c,0x4720c0)
    args("response unpack operands",esi=response32,rdx=w(receive_plain),rcx=response+14,
         r8=w(receive_record),r9=response+10)
    spec=ctx.getConcreteRegisterValue(r.rdi)
    check(ast.land([reg("rdi")==w(spec),mem(spec,1)==ast.bv(1,8),mem(spec+1)==w(0)]),"response record specification")
    padded=scenario in ("record_padding","bad_padding","last_padding","empty_status")
    seed=(16 if scenario=="last_padding" else 10) if padded else 61450
    sampled(receive_plain,4,int.from_bytes(seed.to_bytes(4,"big"),"little"))
    length=ast.zx(32,ast.concat([mem(receive_plain+i,1) for i in range(4)]))
    record_tag=sampled(receive_plain+4,1,1 if scenario=="wrong_record_tag" else 2)
    for i in range(8):
        sampled(receive_plain+5+i,1,0)
    status=sampled(receive_plain+13,1,2 if scenario=="empty_status" else 0)
    fork(0x4720ff,ast.bvuge(response+10,length),0x47210b,0x472101,"encoded record fits")
    invalid=ast.lor([ast.bvult(length,w(10)),ast.bvugt(length-10,response)])
    fork(0x47212c,invalid,0x472224,0x472132,"response payload bounds")
    fork(0x472135,record_tag!=ast.bv(2,8),0x472224,0x47213b,"response record tag")
    if scenario=="wrong_record_tag":
        until(0x1ca852)
        check(reg("rax")==w(0),"wrong record tag refused")
        clear(0x1ca860,receive_plain,response+14)
        until(0x1d19ff)
        reachable()
        return
    fork(0x472142,ast.bvugt(status,ast.bv(3,8)),0x472224,0x472148,"response status range")
    fork(0x47214f,length==w(10),0x472159,0x472151,"empty response record")
    if pc==0x472151:
        fork(0x472153,status!=ast.bv(0,8),0x472224,0x472159,"nonempty response status")
    branches=((0x472161,0x472167),(0x47216f,0x472175),(0x47217d,0x472183),(0x47218b,0x472191),
              (0x472199,0x47219f),(0x4721a7,0x4721a9),(0x4721b1,0x4721b3),(0x4721bb,0x4721bd))
    for i,(branch,fall) in enumerate(branches):
        fork(branch,mem(receive_plain+5+i,1)!=ast.bv(0,8),0x472224,fall,"response identifier")
    fork(0x4721e3,ast.bvuge(length+4,response+14),0x472203,0x4721e5,"response padding range")
    if padded:
        until(0x4721f0)
        check(reg("rdi")==length+4,"first padding index")
        # An arbitrary loop iteration reads the selected byte. Prove its
        # effective address before using Triton's concrete memory index.
        if scenario in ("last_padding","empty_status"):
            setreg("rdi",61453)
        index=ast.variable(ctx.symbolizeRegister(r.rdi))
        assumptions += [ast.bvuge(index,length+4),ast.bvult(index,response+14)]
        address=receive_plain+index.evaluate()
        byte=sampled(address,1,int(scenario=="bad_padding"))
        op=step()
        (access,_),=op.getLoadAccess()
        check(access.getLeaAst()==w(receive_plain)+index,"response padding address")
        fork(0x4721f5,byte!=ast.bv(0,8),0x472103,0x4721fb,"nonzero response padding")
        if scenario=="bad_padding":
            until(0x1ca852)
            check(reg("rax")==w(0),"bad padding refused")
            clear(0x1ca860,receive_plain,response+14)
            until(0x1d19ff)
        else:
            fork(0x472201,ast.bvult(index+1,response+14),0x4721f0,0x472203,"response padding progress")
            check(reg("rdi")==index+1,"next padding index")
        if pc!=0x472203:
            reachable()
            return
    end=invoke(0x47220e,0x600100)
    args("accepted response copy",rdi=w(receive_record),rsi=w(receive_plain+4),rdx=length)
    assign(receive_record+9,status,1)
    resume(end)
    until(0x1ca852)
    args("accepted record count",rax=w(1),rdx=length)
    clear(0x1ca860,receive_plain,response+14)
    end=invoke(0x1ca880,0x1dafd0)
    digest=ctx.getConcreteRegisterValue(r.rdi)
    args("response receipt hash",rdi=w(digest),rsi=w(receive_wire+4),rdx=response+30)
    resume(end)
    # The hash contract writes the SHA-256 digest at this destination.
    invoke(0x1ca898,0x1d2ff0)
    args("receipt writer operands",rdi=w(frame+0x60),rsi=w(digest),rdx=w(32),rcx=w(32))
    until(0x1d3060)
    receipt_header=ctx.getConcreteRegisterValue(r.rsp)+12
    check(mem(receipt_header,4)==ast.bv(0x20000000,32),"receipt wire header")
    for header in (True,False):
        total=4 if header else 32
        start=receipt_header if header else digest
        until(0x1d3060 if header else 0x1d30ab)
        check(reg("r14")==w(0),"receipt initial cursor")
        cursor=ast.variable(ctx.symbolizeRegister(r.r14))
        assumptions.append(ast.bvult(cursor,w(total)))
        end=invoke(0x1d3073 if header else 0x1d30bd,0x48a880)
        args("receipt write suffix",rdi=w((cleanup.CALLER+4)),rsi=w(start)+cursor,rdx=w(total)-cursor)
        resume(end)
        setreg("rax",0)
        setreg("rdx",0 if scenario=="receipt_zero" and not header else total)
        count=ast.variable(ctx.symbolizeRegister(r.rdx))
        assumptions.append(ast.bvule(count,w(total)-cursor))
        fork(0x1d3087 if header else 0x1d30d1,count==w(0),0x1d30de,
             0x1d3089 if header else 0x1d30d3,"zero receipt write")
        if pc==0x1d30de:
            until(0x1ca8f0)
            clear(0x1ca8f0,receive_record,response+10)
            until(0x1d19ff)
            reachable()
            return
        fork(0x1d3090 if header else 0x1d30d9,ast.bvult(cursor+count,w(total)),
             0x1d3060 if header else 0x1d30ab,0x1d3092 if header else 0x1d30db,"receipt write progress")
        check(reg("r14")==cursor+count,"receipt returned cursor")
    until(0x1d108b)
    args("delivery after receipt",rax=w(1),rdx=length)
    resume(invoke(0x1d10bc,0x1d2280))
    # Execute both linked zeroizing destructors.
    until(0x1d10e6)
    end=invoke(0x1d10e6,0x45afa0)
    args("private response allocation",rdi=w(frame+0x478),rsi=length)
    private=0x1c00000
    assign(frame+0x478,length)
    put(frame+0x480,private)
    assign(frame+0x488,length)
    resume(end)
    end=invoke(0x1d1114,0x600100)
    args("private record copy",rdi=w(private),rsi=w(receive_record),rdx=length)
    resume(end)
    invoke(0x1d112f,0x45b750)
    args("private response construction",rdi=w(frame+0xa8),rsi=w(frame+0x478),edx=ast.zx(24,status))
    fork(0x45b760,ast.bvuge(ast.zx(24,status)-1,ast.bv(3,32)),0x45b76d,0x45b762,"private status class")
    until(0x1d1a48)
    slot=cleanup.SLOT
    check(ast.land([mem(slot)==length,mem(slot+8)==w(private),mem(slot+16)==length,
                    mem(slot+24,1)==status]),"private response result slot")
    words,registers=cleanup.entry(cap,response)
    def value(expr):
        return w(expr) if isinstance(expr,int) else expr
    check(ast.land([mem(frame+off)==value(expr) for off,expr in words.items()]+
                   [reg(name)==value(expr) for name,expr in registers.items()]),"ordinary cleanup inputs")
    check(ast.land([mem(stack-48+i*8)==saved[name] for i,name in enumerate(cleanup.SAVED)]+
                   [mem(stack)==w(0x1cb8f8),mem(cleanup.CALLER+0x68)==n,
                    mem(cleanup.CALLER+0x70)==w(body),mem(cleanup.CALLER+0x78)==n]),"ordinary cleanup caller frame")
    reachable()


def verify_tag_decision(image, matching):
    """Check the native comparison after MAC finalization in the detached routine."""
    ctx=TritonContext(ARCH.X86_64)
    ast,r=ctx.getAstContext(),ctx.registers
    stack,tag,buffer,state=0x2000000,0x2100000,0x2200000,0x2300000
    def store(address,value,size=8):
        ctx.setConcreteMemoryValue(MemoryAccess(address,size),value)
    def variable(address,seed,size):
        store(address,seed,size)
        return ast.variable(ctx.symbolizeMemory(MemoryAccess(address,size)))
    ctx.setConcreteRegisterValue(r.rsp,stack)
    ctx.setConcreteRegisterValue(r.rbx,state)
    store(0x5ef220,0x464950)
    store(stack+0x38,tag)
    store(stack+0x20,buffer)
    size=variable(stack+0x28,61454,8)
    computed=variable(stack,0,16)
    supplied=variable(tag,int(not matching),16)
    equal=computed==supplied
    path=equal if matching else ast.lnot(equal)
    def check(fact,label):
        _,status,_=ctx.getModel(ast.land([path,ast.lnot(fact)]),status=True)
        if status!=SOLVER_STATE.UNSAT:
            raise ValueError(label)
    if not ctx.isSat(path):
        raise ValueError("empty tag decision case")
    pc=0x4601a1
    for _ in range(400):
        op=Instruction(pc,image(pc,16))
        if ctx.processing(op)!=EXCEPTION.NO_FAULT:
            raise ValueError("unsupported comparison instruction")
        pc=ctx.getConcreteRegisterValue(r.rip)
        if op.isControlFlow():
            check(ctx.getRegisterAst(r.rip)==ast.bv(pc,64),"authentication tag decision")
        if pc in (0x460f10,0x460386):
            break
    if pc!=(0x460f10 if matching else 0x460386):
        raise ValueError("unexpected tag continuation")
    if matching:
        check(ast.land([ctx.getRegisterAst(r.rdi)==ast.bv(state+0x240,64),
                        ctx.getRegisterAst(r.rsi)==ast.bv(buffer,64),ctx.getRegisterAst(r.rdx)==size,
                        ctx.getRegisterAst(r.r14b)==ast.bv(0,8)]),"authenticated stream operands")
    else:
        check(ctx.getRegisterAst(r.al)==ast.bv(1,8),"tag mismatch result")


def evidence(path):
    pin=selected_client(path)
    raw=path.read_bytes()
    phoff=struct.unpack_from("<Q",raw,32)[0]
    size,count=struct.unpack_from("<HH",raw,54)
    segments=[struct.unpack_from("<IIQQQQQQ",raw,phoff+i*size) for i in range(count)]
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    symbols=subprocess.check_output(["nm","-C",path],text=True).splitlines()
    for slot,(kind,target,name,_) in SLOTS.items():
        if not re.search(rf"^{slot:016x}\s+\w+\s+R_X86_64_{kind}\s+{target:x}\s*$",relocs,re.M) or not any(
                row.startswith(f"{target:016x} ") and row[19:]==name for row in symbols):
            raise ValueError("changed linked call: "+name)
    def offset(pc,n):
        start,=[o+pc-va for typ,flags,o,va,_,length,_,_ in segments if typ==1 and flags&4 and va<=pc<=va+length-n]
        return start
    def run(data,short=False,**options):
        def image(pc,n):
            off=offset(pc,n)
            return bytes(data[off:off+n])
        if options.get("scenario") == "tag":
            for matching in (False,True):
                verify_tag_decision(image,matching)
            return
        if options.get("scenario") == "startup":
            for last_thread in (False, True):
                verify_startup_cancellation(image, last_thread)
            return
        if options.get("scenario") == "stop":
            for end,reached in ((True,False),(False,True),(False,False)):
                verify_empty_stop(image,end,reached)
            return
        header,size = next((va,length) for typ,_,_,va,_,length,_,_ in segments if typ==0x6474e550)
        table=UnwindRows(image,header,size) if options.get("scenario") in ("before","after") else None
        verify(image,table,short,**options)
    run(raw)
    run(raw,scenario="open_failure")
    run(raw,scenario="open_length")
    for case in ("wrong_record_tag","record_padding","bad_padding","last_padding","empty_status","receipt_zero"):
        run(raw,scenario=case)
    run(raw,scenario="tag")
    run(raw,scenario="startup")
    run(raw,scenario="stop")
    run(raw,short=True)
    run(raw,threaded=True)
    for phase in (True,False):
        for case in ("retry","other","unknown"):
            run(raw,scenario=case,header_cut=phase)
        for case in ("disabled","exiting","before","after","retry","other","unknown"):
            run(raw,threaded=True,scenario=case,header_cut=phase)
    controls=[(0x1d0ab2,0x96,0x92,"body cap guard"),(0x1d0add,1,2,"request tag and identifier"),
              (0x1ca65b,0x20,0x28,"seal operands"),(0x1ca692+2,3,2,"wire length"),
              (0x1d0c07,4,3,"ciphertext write suffix"),
              (0x1d0f1a,34,33,"response wire allocation"),
              (0x52fc6e,45,44,"response recvfrom operands"),
              (0x1ca7e5,4,5,"response open operands")]
    cancellation_controls=[
        (0x472134,2,3,"response record tag","progress"),
        (0x4721f4,0,1,"nonzero response padding","record_padding"),
        (0x1ca887,32,31,"receipt writer operands","progress"),
        (0x1d1110,0xf6,0xfe,"private record copy","progress"),
        (0x460346,15,14,"authentication tag decision","tag"),
        (0x45bbf1,0xea,0xe2,"decrypt count assertion","open_length"),
        (0x1ca8d3,1,0,"mark receive failed","open_failure"),
        (0x4afe2e,0x70,0x78,"startup cancellation registration","startup"),
        (0x4fd371,0x20,0x28,"restored startup context","startup"),
        (0x4afe6b,60,61,"cancellation thread exit syscall","startup"),
        (0x4fd074,17,16,"stop callback decision","stop"),
        (0x4fd052,1,2,"longjmp operands","stop"),
        (0x15948e,0x52,0x50,"unexpected CIE or language handler","before"),
        (0x4fd180,0x8c,0x8d,"forced unwind arguments","before"),
        (0x4fcaa4,8,4,"pre-syscall cancellation","before"),
        (0x4f9942,0x39,0x31,"interrupted cancellation mask","after"),
        (0x4f98b4,16,8,"mark thread exiting","after"),
        (0x126ef1+3,0x23,0x2b,"interrupted error kind","retry"),
    ]
    for pc,old,new,label,case in [(*row,None) for row in controls]+cancellation_controls:
        off=offset(pc,1)
        if raw[off]!=old:
            raise ValueError("changed mutation site "+hex(pc))
        altered=bytearray(raw)
        altered[off]=new
        try:
            run(altered,threaded=case is not None,scenario=case or "progress")
        except ValueError as exc:
            if str(exc)!=label:
                raise
        else:
            raise ValueError("surviving control "+label)
    import replay_session
    here=Path(__file__).resolve().parent
    sessions=here/"native-client-session-evidence.json"
    prior=json.loads(sessions.read_bytes())
    if prior["native_client_sha256"]!=pin or len(prior["runs"])!=2:
        raise ValueError("different hardware client or run count")
    observations=[]
    for folder,trial in zip(("native-client-session","native-client-repeat"),prior["runs"]):
        path=here/folder/"public-frames.bin"
        if sha(path)!=trial["public_capture_sha256"]:
            raise ValueError("changed public capture")
        frames=replay_session.returns.frames(path.read_bytes())
        request=bytes.fromhex(frames[4]["wire_hex"])
        q=trial["approval"]["offer_receipt"]["max_request_bytes"]
        if len(request)!=q+33 or request[:4]!=(q+29).to_bytes(4,"big"):
            raise ValueError("request frame disagrees with the offer capacity")
        response=bytes.fromhex(frames[5]["wire_hex"])
        response_cap=trial["approval"]["offer_receipt"]["max_response_bytes"]
        if len(response)!=response_cap+34 or response[:4]!=(response_cap+30).to_bytes(4,"big"):
            raise ValueError("response frame disagrees with the offer capacity")
        receipt=bytes.fromhex(frames[6]["wire_hex"])
        if receipt!=bytes.fromhex("00000020")+hashlib.sha256(response[4:]).digest():
            raise ValueError("receipt differs from the framed response digest")
        observations.append(dict(receipt_digest=receipt[4:].hex(),response_capacity=response_cap,response_bytes=len(response),launch_id=trial["launch_id"],offer_capacity=q,frame_length=len(request),
                                 header=request[:4].hex()))
    return dict(client_sha256=pin,capacity_range=[1,61440],original_header_bytes=9,
                packed_bytes_over_capacity=13,ciphertext_bytes_over_capacity=29,frame_bytes_over_capacity=33,
                write_syscall="x86_64 sendto, MSG_NOSIGNAL", verified_short_return_cleanup=True,
                response_read=dict(wire_bytes_over_capacity=34,plaintext_workspace_over_capacity=14,
                                   record_workspace_over_capacity=10,syscall="x86_64 recvfrom",flags=0),
                cleanup_checker_sha256=sha(Path(cleanup.__file__)),
                response_record=dict(tag=2,identifier=0,max_status=3,zero_padding=True,receipt_bytes=32),
                response_open=dict(compared_tag_bytes=16,key_reset_bytes=32,provider="Snow CipherChaChaPoly",
                                   wrong_success_count="assert_failed",decrypt_error="wipe and refuse"),
                hardware_frames=observations,session_replay_sha256=sha(sessions),
                cancellation=dict(phases=["request header","request ciphertext"],errno_range=[1,4095],
                                  retry_errno=4,pre_call_mask=8,interrupted_mask=57,interrupted_value=8,
                                  unwind_entry="0x4fd150",forced_unwind_entry="0x5683f0",
                                  stop_callback="0x4fd010",frames_without_language_handler=8,
                                  startup_cancellation_exits=["exit(0)", "SYS_exit(0)"],
                                  empty_cleanup_list=["end of stack", "saved stack reached", "continue"]),
                stop_checker_sha256=sha(Path(__file__).with_name("native_unwind_stop.py")),
                unwind_decoder_sha256=sha(Path(__file__).with_name("native_unwind_rows.py")),
                controls=[x[3] for x in controls+cancellation_controls],checker_sha256=sha(Path(__file__)))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    print(json.dumps(evidence(parser.parse_args().client),indent=2))
