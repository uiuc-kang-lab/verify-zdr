"""Verify the measured Snow SHA-256 context across input, result and reset."""
import argparse
import ctypes
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

from chacha_block import HERE, OUTPUT, STACK, STATE, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, branch, run
from sha256_digest import COMPRESS, COPY, IV, RELOCS, SAVED, ZERO, setup, store, word

INPUT, RESET, RESULT = 0x50c50,0x50d10,0x50d40
METHODS = {0x9ae978:0x50fe8,0x9ae980:0x50fe0,0x9ae988:RESET,0x9ae990:INPUT,0x9ae998:RESULT}
BUFFER, COUNT, CURSOR = STATE+0x28,STATE+0x20,STATE+0x68
FRAME = STACK-0x98
REGION = ((INPUT,0x50fc7),)
PRESERVED = SAVED+("rbp",)


def context(raw):
    m=setup(raw)
    m.setreg("rsp",STACK)
    m.setreg("rdi",STATE)
    for off in range(0,0x68,8):
        word(m,STATE+off,8)
    m.arbitrary(CURSOR)
    saved=[m.a.variable(m.cpu.symbolizeRegister(getattr(m.r,r))) for r in PRESERVED]
    return m,saved


def returned(m,saved):
    equal(m,[reg(m,r) for r in PRESERVED]+[reg(m,"rsp")],saved+[m.a.bv(STACK+8,64)],"context method return")


def fresh_context(m):
    equal(m,[m.mem(STATE+4*i,4) for i in range(8)]+[m.mem(COUNT,8),m.mem(CURSOR)],
          [m.a.bv(x,32) for x in IV]+[m.a.bv(0,64),m.a.bv(0,8)],"reset hash state")


def reset(raw):
    m,saved=context(raw)
    run(m,RESET,RETURN,REGION,((STATE,CURSOR+1),))
    fresh_context(m)
    m.equal(BUFFER,[m.a.bv(0,8)]*64,"reset buffer")
    returned(m,saved)


def operands(m,dest,src,size,label):
    equal(m,[reg(m,r) for r in ("rdi","rsi","rdx")],[dest,src,size],label)


def call_return(m,base,extent):
    # The operand proof uses only the separate callee's write footprint.
    # Forget the whole buffer on copies, including its unused bytes.
    for i in range(0,extent,8):
        word(m,base+i,8)
    return m.ret()


def update(raw,short,buffered,direct):
    m,saved=context(raw)
    a=m.a
    def count(bits):
        return a.zx(64-bits,a.variable(m.cpu.newSymbolicVariable(bits)))
    t=count(6)
    if not short:
        t=a.ite(t==0,a.bv(1,64),t) if buffered else a.bv(0,64)
    store(m,CURSOR,a.extract(7,0,t))
    old=m.mem(COUNT,8)
    free=64-t
    if short:
        n=count(6)
        size=a.ite(a.bvult(n,free),n,a.bv(0,64))
        next_cursor=t+size
        blocks=a.bv(0,64)
    else:
        n=count(55)
        blocks=a.ite(n==0,a.bv(1,64),n) if direct else a.bv(0,64)
        next_cursor=count(6)
        size=(free if buffered else 0)+blocks*64+next_cursor
        if not buffered and not direct:
            raise ValueError("empty context requires a complete input block on this path")
    src=a.variable(m.cpu.symbolizeRegister(m.r.rsi))
    set_reg(m,"rdx",size)
    s=a.bv(STATE,64)
    buf=a.bv(BUFFER,64)
    writes=((STACK-48,STACK),(CURSOR,CURSOR+1),(COUNT,COUNT+8))
    pc=INPUT
    # Only the summarized copy and compression calls may write the buffer
    # and chaining words. Each checked copy has disjoint, valid operands.
    if short or buffered:
        run(m,pc,COPY,REGION,writes)
        operands(m,buf+t,src,size if short else free,"append to retained prefix")
        pc=call_return(m,BUFFER,64)
    added=0
    if not short:
        if buffered:
            run(m,pc,COMPRESS,REGION,writes)
            operands(m,s,buf,a.bv(1,64),"completed buffered block")
            equal(m,[m.mem(COUNT,8)],[old+1],"buffered block count")
            pc=call_return(m,STATE,32)
            src=src+free
            added=1
        if direct:
            run(m,pc,COMPRESS,REGION,writes)
            operands(m,s,src,blocks,"direct block span")
            equal(m,[m.mem(COUNT,8)],[old+added+blocks],"direct block count")
            pc=call_return(m,STATE,32)
        run(m,pc,COPY,REGION,writes)
        operands(m,buf,src+64*blocks,next_cursor,"retained input suffix")
        pc=call_return(m,BUFFER,64)
    run(m,pc,RETURN,REGION,writes)
    equal(m,[m.mem(CURSOR),m.mem(COUNT,8)],[a.extract(7,0,next_cursor),old+added+blocks],"updated cursor and count")
    returned(m,saved)


def result(raw,t):
    m,saved=context(raw)
    a=m.a
    m.put(CURSOR,1,t)
    state=[m.mem(STATE+4*i,4) for i in range(8)]
    prefix=[m.mem(BUFFER+i) for i in range(t)]
    blocks=a.zx(9,a.variable(m.cpu.newSymbolicVariable(55)))
    store(m,COUNT,blocks)
    capacity=a.variable(m.cpu.symbolizeRegister(m.r.rdx))
    m.setreg("rsi",OUTPUT)
    for i in range(0,0x68,8):
        word(m,FRAME+i,8)
    bits=blocks*512+t*8
    expected=prefix+[a.bv(128,8)]+[a.bv(0,8)]*((55-t)%64)+[a.extract(j+7,j,bits) for j in range(56,-1,-8)]
    scratch=((FRAME-8,STACK),(BUFFER,BUFFER+64))
    pc=RESULT
    if t<63:
        run(m,pc,ZERO,REGION,scratch)
        operands(m,a.bv(BUFFER+t+1,64),a.bv(0,64),a.bv(63-t,64),"padding memset")
        run(m,ZERO,0x50d99,((ZERO,0xa810a),),((BUFFER+t+1,BUFFER+64),))
        pc=0x50d99
    for off in range(0,len(expected),64):
        run(m,pc,COMPRESS,REGION,scratch)
        src=FRAME+0x20 if off else BUFFER
        operands(m,a.bv(STATE,64),a.bv(src,64),a.bv(1,64),"final block arguments")
        m.equal(src,expected[off:off+64],"incremental SHA-256 padding")
        equal(m,[m.mem(STATE+4*i,4) for i in range(8)],state,"final block chaining words")
        state=[word(m,STATE+4*i,4) for i in range(8)]
        pc=m.ret()
    run(m,pc,0x50e42,REGION,scratch+((STATE,CURSOR+1),))
    fresh_context(m)
    branch(m,0x50e42,a.bvule(capacity,a.bv(31,64)),0x50fc7,0x50e48,(),"digest output capacity")
    run(m,0x50e48,RETURN,REGION,((OUTPUT,OUTPUT+32),(FRAME,FRAME+0x68)))
    m.equal(OUTPUT,[a.extract(j+7,j,w) for w in state for j in (24,16,8,0)],"incremental digest output")
    returned(m,saved)


def native(raw):
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory)
        # Keep the original address differences for all relative branches and loads.
        (root/"measured.bin").write_bytes(raw[INPUT:0xba800])
        asm=[".text",".p2align 6",".space 16","image:",'.incbin "measured.bin"']
        for name,addr in (("snow_reset",RESET),("snow_input",INPUT),("snow_result",RESULT)):
            asm.extend([f".globl {name}",f".set {name},image+{addr-INPUT}"])
        for slot,target in sorted(RELOCS.items()):
            asm.extend([f".org image+{slot-INPUT}",f".quad image+{target-INPUT}"])
        asm.extend([f".org image+{0x9b202b-INPUT}",".byte 1",'.section .note.GNU-stack,"",@progbits'])
        (root/"context.S").write_text("\n".join(asm)+"\n")
        subprocess.run(["cc","-shared","-nostdlib","-Wl,-z,notext","context.S","-o","context.so"],cwd=root,check=True)
        lib=ctypes.CDLL(str(root/"context.so"))
        lib.snow_reset.argtypes=[ctypes.c_void_p]
        lib.snow_input.argtypes=lib.snow_result.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_size_t]
        for fn in (lib.snow_reset,lib.snow_input,lib.snow_result):
            fn.restype=None
        ctx=ctypes.create_string_buffer(112)
        lib.snow_reset(ctx)
        out=ctypes.create_string_buffer(b"Z"*34,34)
        for t in range(64):
            for size in (0,63-t,64-t,65-t,128-t,161,4097):
                first=bytes(range(t))
                second=bytes((i*37+t)%256 for i in range(size))
                lib.snow_input(ctx,first,t)
                lib.snow_input(ctx,second,size)
                lib.snow_result(ctx,ctypes.addressof(out)+1,32)
                if out.raw!=b"Z"+hashlib.sha256(first+second).digest()+b"Z":
                    raise ValueError("native multipart digest")
                # The subsequent trial reuses this context without explicit reset.
        lib.snow_input(ctx,b"discard",7)
        lib.snow_reset(ctx)
        lib.snow_result(ctx,ctypes.addressof(out)+1,32)
        if out.raw[1:-1]!=hashlib.sha256(b"").digest():
            raise ValueError("native explicit reset")
    return 64*7


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocations=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in (RELOCS|METHODS).items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocations,re.M):
            raise ValueError("different incremental hash relocation")
    for method,expected in ((0x50fe8,64),(0x50fe0,32)):
        m,saved=context(raw)
        run(m,method,RETURN,((method,method+6),),())
        if m.get("rax")!=expected:
            raise ValueError("incorrect Snow hash interface size")
        returned(m,saved)
    reset(raw)
    for case in ((True,False,False),(False,True,False),(False,False,True),(False,True,True)):
        update(raw,*case)
    for tail in range(64):
        result(raw,tail)
    native_cases=native(raw)
    rejected=[]
    for addr,fn,args,label in ((0x50cd5,update,(False,True,True),"retained input suffix"),
                               (0x50d79,result,(55,),"incremental SHA-256 padding"),
                               (0x50e41,result,(56,),"digest output capacity")):
        changed=bytearray(raw)
        changed[addr]^=1
        try:
            fn(bytes(changed),*args)
        except ValueError as exc:
            if not str(exc).startswith(label):
                raise
        else:
            raise ValueError("accepted altered context method")
        rejected.append(hex(addr))
    sources=("snow_sha256.py","sha256_digest.py","chacha_block.py","chacha_bulk.py","decrypt_decision.py",
             "entropy.py","sha256-blocks-evidence.json","memcpy-evidence.json")
    print(json.dumps(dict(native_multipart_cases=native_cases,service_sha256=digest,update_paths=4,final_tail_lengths=64,result_resets=True,
          rejected_mutations=rejected,inputs_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                                                     for f in sources}),indent=2))
