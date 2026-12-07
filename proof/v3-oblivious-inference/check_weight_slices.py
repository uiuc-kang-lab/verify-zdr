"""Follow BF16 decoder dispatch and check all per-layer projection descriptors."""
import argparse
import hashlib
from pathlib import Path
import re

from check_rotary import HEAD_STACK_WRITES
from check_rounds import FAMILIES,width
from check_sqrt import disassemble
from check_stack_wipe import SERVICE
from check_wipe import block
from compare_stack_wipe import relocations, symbols

# Disjoint public address ranges for an ordinary invocation. Only offsets
# within a region matter; all audited comparisons concern tags/sizes/counters.
WEIGHTS,DECODER,STACK,LOGITS=(i<<36 for i in range(1,5))
SIZE=1192099840
MASK=2**64-1


def load_word(memory, address, size=8):
    return int.from_bytes(bytes(memory[address+i] for i in range(size)), "little")


def store_word(memory, address, value, size=8):
    for i in range(size):
        memory[address+i] = (value >> (8*i)) & 255


def dispatch(code,pc,end,regs,mem,trace,*,norm_pc=0x48df0,matrix_pc=0x48600,
             frame_size=0x2b8,protected=(0x8,0x10,0x30,0x68,0x70,0x90,0x98),visits=None):
    def read(x,size=8):
        if x.startswith("$"): return int(x[1:],0)
        if x.startswith("%"): return regs[FAMILIES[x[1:]]] & (2**(8*width(x))-1)
        return load_word(mem,address(x),size)
    def address(x):
        m=re.fullmatch(r"(0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),([1248]))?\)",x)
        if not m: raise ValueError("unknown address "+x)
        return read(m[2])+int(m[1] or "0",0)+(read(m[3])*int(m[4]) if m[3] else 0)
    def write(x,v,size=8):
        if x.startswith("%"):
            key=FAMILIES[x[1:]]
            n=8*width(x)
            if n<32: v=(regs[key]&~((1<<n)-1))|(v&((1<<n)-1))
            regs[key]=v&((1<<32)-1 if n==32 else MASK)
        else:
            addr=address(x)
            if not STACK <= addr <= STACK+frame_size-size:
                raise ValueError("dispatch store escapes decoder stack frame")
            for offset in protected:
                if addr < STACK+offset+8 and STACK+offset < addr+size:
                    raise ValueError("dispatch clobbers round setup")
            store_word(mem,addr,v,size)
    eq=below=None
    for _ in range(160):
        if pc==end: return
        if visits is not None: visits[pc] += 1
        nxt,asm=code[pc]
        op,args=asm.split(maxsplit=1)
        p=re.split(r",(?![^()]*\))",args.split(" <",1)[0])
        d=p[-1]
        if op in ("mov","movq","movl","movabs"):
            if d.startswith("%"): size=width(d)
            elif p[0].startswith("%"): size=width(p[0])
            else: size={"movq":8,"movl":4}[op]
            write(d,read(p[0],size),size)
        elif op=="lea": write(d,address(p[0]))
        elif op in ("cmp","cmpb","test"):
            size=1 if op=="cmpb" else width(d)
            a,b=read(d,size),read(p[0],size)
            if op=="cmpb": a,b=a&255,b&255
            if any(WEIGHTS <= value < LOGITS+(1<<36) for value in (a,b)):
                raise ValueError("unexpected pointer comparison")
            eq=(a&b==0) if op=="test" else a==b
            below=False if op=="test" else a<b
        elif op in ("je","jne","jb","ja","jmp"):
            if op!="jmp" and eq is None: raise ValueError("unknown branch flags")
            if {"je":eq,"jne":not eq,"jb":below,"ja":not below and not eq,"jmp":True}[op]:
                nxt=int(d,16)
        elif op in ("add","and","imul","xor","inc"):
            if op=="imul": v=read(p[0])*read(p[1])
            elif op=="xor" and p[0]==d: v=0
            elif op=="inc": v=read(d)+1
            elif op=="and": v=read(d)&read(p[0])
            elif op=="add": v=read(d)+read(p[0])
            else: raise ValueError(asm)
            write(d,v)
            eq=below=None
        elif op=="call":
            target=int(d,16)
            if target==norm_pc:
                desc=regs["rdx"]
                args=(regs["rsi"],regs["r8"],regs["rdi"],regs["rcx"])
                name="norm"
            elif target==matrix_pc:
                desc=regs["rdi"]
                args=(regs["rdx"],regs["r8"],regs["rsi"],regs["rcx"])
                name="matrix"
            else: raise ValueError("unexpected callee")
            tag,base,length=(load_word(mem,desc+i) for i in (0,8,16))
            if tag!=2 or not WEIGHTS<=base<=base+length<=WEIGHTS+SIZE:
                raise ValueError("invalid BF16 slice")
            trace.append((name,base-WEIGHTS,length,*args))
            for r in ("rax","rdi","rsi","rdx","rcx","r8","r9","r10","r11"):
                regs.pop(r,None)
            eq=below=None
        else: raise ValueError("unknown operation "+asm)
        pc=nxt
    raise ValueError("dispatch exceeded instruction limit")


def check_attention_call(path, code):
    # AT&T operands are ordered source, destination. The first six integer
    # arguments use registers. The last three are pushed in reverse order.
    instructions = {
        pc: (end, " ".join(asm.split("#")[0].split(" <")[0].split()))
        for pc, (end, asm) in code.items()
    }
    block(instructions, 0x4658f, """mov %rdi,%r14
mov 0x28(%rdi),%rcx
mov $0x2,%al
mov %rcx,0x98(%rsp)""")
    block(instructions, 0x46720, "mov %rax,0xa0(%rsp)")
    for pc in (0x47acc, 0x47ae2):
        block(instructions, pc, "lea 0x18(%r14),%rbx")
    block(instructions, 0x47200, "lea 0x6068(%r14),%r15")
    end = block(instructions, 0x47bf5, """mov $0x400,%ecx
mov $0x400,%r9d
mov %rbx,%rdi
mov 0xa0(%rsp),%r13
mov %r13,%rsi
lea 0x4068(%r14),%rdx
lea 0x5068(%r14),%r8
call 49130
cmp $0xff,%al
jne 480b4
sub $0x8,%rsp
mov $0x800,%r8d
mov %rbx,%rdi
mov %r13,%rsi
mov 0xa0(%rsp),%rdx
lea 0x2068(%r14),%rcx
lea 0xf068(%r14),%r9
push $0x800
push %r15
push $0x800
call *0x581fc7(%rip)
add $0x20,%rsp
cmp $0xff,%al
jne 480b4""")
    if end != 0x47c6d:
        raise ValueError("attention return does not reach output projection")
    # At this call site the 8-byte stack adjustment makes 0xa0(%rsp)
    # address the position at original offset 0x98, not the layer at 0xa0.
    slot = code[0x47c5b][0] + 0x581fc7
    names = symbols(path)
    if not names[relocations(path)[slot]].endswith("17decoder_attention3run"):
        raise ValueError("wrong attention helper")
    if not names[0x49130].endswith("13decoder_cache9append_kv"):
        raise ValueError("wrong cache helper")


def check(path, on_layer=None):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("wrong measured service")
    _,_,code=disassemble(path,"7decoderNtB4_7Decoder4step")
    check_attention_call(path,code)
    # Position-dependent round setup supplies the row. Its value is only
    # carried here; the head proof checks all rows separately.
    row = 5 << 36
    regs=dict(rsp=STACK,r14=DECODER,rax=0,rbp=row)
    mem={}
    for addr,value in ((DECODER,2),(DECODER+8,WEIGHTS),(DECODER+16,SIZE),(STACK+0x90,LOGITS)):
        store_word(mem,addr,value)
    def forget_frame(offset,length):
        for addr in range(STACK+offset,STACK+offset+length):
            mem.pop(addr,None)
    calls=[]
    events=[]
    def run(a,b):
        start=len(calls)
        dispatch(code,a,b,regs,mem,calls)
        events.extend(calls[start:])
    run(0x46667,0x4666e)
    for layer in range(28):
        calls.clear()
        events.clear()
        run(0x46720,0x46f77)
        live = tuple(regs[name] for name in ("rsp","r14","rbp","rbx","r11"))
        if live != (STACK,DECODER,row,DECODER+0x2068,STACK+0xa8):
            raise ValueError("incorrect caller state at head-loop entry")
        start=2*(155582464+15730944*layer)
        def descriptor(slot):
            return tuple(load_word(mem,STACK+slot+i) for i in (0,8,16))
        if (load_word(mem,STACK+0x18),load_word(mem,STACK+0x60)) != (WEIGHTS+start,2):
            raise ValueError("incorrect saved BF16 layer descriptor")
        if descriptor(0x38)!=(2,WEIGHTS+start+2*6292480,256):
            raise ValueError("query normalization slice")
        # Compose the head-loop and two success-return contracts. Retain
        # only live ABI-preserved registers. Discard every head stack write,
        # including the normalized private scratch vector. The flag byte
        # tested at 0x47e62 is the one postcondition needed from those slots.
        events.append(("heads",regs["rbx"],DECODER+0x4068,descriptor(0x38)[1]-WEIGHTS,
                       load_word(mem,STACK+0x18)-WEIGHTS+0xc00900))
        if load_word(mem,STACK+0xa0)!=layer:
            raise ValueError("cache append would receive a different layer")
        events.append(("append",layer,DECODER+0x4068,DECODER+0x5068))
        events.append(("attention",layer,DECODER+0x2068,DECODER+0x6068))
        for off,size in HEAD_STACK_WRITES.items():
            forget_frame(off,size)
        forget_frame(0xa8,512)
        store_word(mem,STACK+0x50,0,1)
        regs.clear()
        regs.update(rsp=STACK,rbp=row,r14=DECODER,r15=DECODER+0x6068,r12=DECODER+0x1068)
        run(0x47c6d,0x47c8c)
        events.append(("add",regs["r14"]+0x68,regs["r14"]+0x8068))
        regs.pop("rax",None)  # residual loop counter
        run(0x47d08,0x47f22)
        # The gated activation calls exp per lane, spills a full private
        # XMM register, and repurposes two callee-saved registers.
        events.append(("silu",regs["r14"]+4*0x241a,regs["r14"]+4*0x241a+0x3000))
        forget_frame(0x50,16)
        for name in ("rax","rdi","rsi","rdx","rcx","r8","r9","r10","r11","r13","rbx"):
            regs.pop(name,None)
        run(0x47f71,0x47fc3)
        hidden,normalized,query,key,value,attention,projected,gate,up=(DECODER+v for v in
                (0x68,0x1068,0x2068,0x4068,0x5068,0x6068,0x8068,0x9068,0xc068))
        def norm(off,src,dst):
            return ("norm",start+2*off,2048,1024,1024,src,dst)
        def matrix(off,w,n,src,dst):
            return ("matrix",start+2*off,2*w*n,w,n,src,dst)
        expected=[norm(0,hidden,normalized),matrix(1024,1024,2048,normalized,query),matrix(2098176,1024,1024,normalized,key),
                  matrix(3146752,1024,1024,normalized,value),matrix(4195328,2048,1024,attention,projected),
                  norm(6292736,hidden,normalized),matrix(6293760,1024,3072,normalized,gate),
                  matrix(9439488,1024,3072,normalized,up),matrix(12585216,3072,1024,gate,projected)]
        events.append(("add",regs["r14"]+0x68,regs["r14"]+0x8068))
        regs.pop("rax",None)
        run(0x48048,0x46720 if layer<27 else 0x48064)
        if regs["rax"]!=layer+1: raise ValueError("wrong next layer")
        if (regs["r14"],regs["rbp"],regs["rsp"],regs["r13"]) != (DECODER,row,STACK,DECODER+0x1068):
            raise ValueError("incorrect live registers at the layer back edge")
        if layer==27:
            run(0x48064,0x48233)
            expected.extend([("norm",SIZE-2048,2048,1024,1024,hidden,normalized),
                             ("matrix",0,311164928,1024,151936,normalized,LOGITS)])
            if regs["r14"] != LOGITS:
                raise ValueError("logit canonicalization uses a different buffer")
        if on_layer is not None:
            on_layer(layer,events)
        if calls!=expected: raise ValueError(f"different kernel arguments in layer {layer}")
    print("28 layers: 196 matrix projections, normalization slices and final vocabulary projection checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    check(cli.parse_args().service)
