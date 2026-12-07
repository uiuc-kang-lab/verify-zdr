"""Check rotary coefficient and activation accesses in the revised native step."""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
from pathlib import Path
import re
import struct

from check_rounds import FAMILIES,width
from check_stack_wipe import SERVICE
from check_sqrt import disassemble
from compare_stack_wipe import relocations, rodata, symbols

TABLE=0x4a75bc
STACK=1<<40
DECODER=2<<40
HEAD=3<<40
MASK=2**64-1
# Scalar writes between the first query head and cache append.
HEAD_STACK_WRITES = {0x20:8, 0x28:4, 0x50:4, 0x40:8, 0x48:8, 0x38:8}


@lru_cache(None)
def address_parts(x):
    m=re.fullmatch(r"(-?0x[0-9a-f]+)?\((%\w+)?(?:,(%\w+),([1248]))?\)",x)
    if not m or not (m[2] or m[3]):
        raise ValueError("unexpected address "+x)
    return int(m[1] or "0",0),m[2],m[3],int(m[4] or "1")


def run(code,start,stop,regs,stack,counts,words=None,call=None,stack_writes=HEAD_STACK_WRITES,visits=None):
    # Every scalar operand must derive from defined public state. Keep private
    # activation values in opaque XMM registers and forbid transfers to GPRs.
    def val(x):
        if x.startswith("$"): return int(x[1:],0)
        if "(" in x: return stack[addr(x)]
        return regs[FAMILIES[x[1:]]] & ((1 << (8*width(x)))-1)
    def addr(x):
        off,b,i,scale=address_parts(x)
        return (off+(val(b) if b else 0)+(scale*val(i) if i else 0))&MASK
    def put(x,v):
        if "(" in x: stack[addr(x)]=v
        else:
            reg = FAMILIES[x[1:]]
            bits = 8*width(x)
            mask = (1<<bits)-1
            regs[reg] = (regs[reg] & ~mask if bits < 32 else 0) | (v & mask)
    frame=regs["rsp"]
    xmm={}
    pc=start
    eq=ge=above=None
    for _ in range(16000 if call else 800):
        if pc==stop: return
        if visits is not None: visits[pc] += 1
        nxt,op,p=code[pc]
        d=p[-1]
        if op in ("movups","movss"):
            for i,x in enumerate(p):
                if "(" in x:
                    a=addr(x)
                    for delta in range(0,16 if op=="movups" else 4,4):
                        counts[i,a+delta]+=1
                    if words is not None:
                        n=4 if op=="movups" else 1
                        if i==0:
                            xmm[d]=[words[a+4*k] for k in range(n)]
                        else:
                            for k in range(n):
                                words[a+4*k]=xmm[p[0]][k]
                elif not x.startswith("%xmm"):
                    raise ValueError("unexpected SIMD transfer")
        elif op in ("shufps","movaps","mulps","subps","addps","mulss","addss","subss"):
            if not all(x.startswith(("%xmm","$")) for x in p):
                raise ValueError("unclassified arithmetic operand")
            if words is not None:
                if op=="movaps":
                    xmm[d]=xmm[p[0]].copy()
                elif op=="shufps":
                    imm=int(p[0][1:],0)
                    xmm[d]=[xmm[d if k<2 else p[1]][(imm>>(2*k))&3] for k in range(4)]
                else:
                    n=4 if op.endswith("ps") else 1
                    xmm[d]=[fp_term(op[:3],xmm[d][k],xmm[p[0]][k]) for k in range(n)]
        elif op in ("lea","mov","movq","movl"):
            v=(nxt+int(p[0].split("(")[0],16) if op=="lea" and "%rip" in p[0]
               else addr(p[0]) if op=="lea" else val(p[0]))
            if call is not None and "(" in d:
                size = width(p[0]) if p[0].startswith("%") else {"movl":4,"movq":8}[op]
                if stack_writes.get(addr(d)-frame) != size:
                    raise ValueError("unexpected scalar stack write in head sequence")
            put(d,v)
        elif op=="test":
            eq=(val(d)&val(p[0]))==0
            ge,above=True,not eq
        elif op in ("cmp","cmpq"):
            a,b=val(d),val(p[0])
            eq,ge,above=(a==b,a>=b,a>b)
        elif op in ("cmovae","cmove"):
            cond=ge if op=="cmovae" else eq
            if cond is None: raise ValueError("unknown move condition")
            if cond: put(d,val(p[0]))
        elif op in ("xor","add","sub","inc","and","shr","shl"):
            if op=="xor" and p[0]==d: v=0
            elif op=="inc": v=val(d)+1
            else:
                a,b=val(d),val(p[0])
                v={"add":lambda:a+b,"sub":lambda:a-b,"and":lambda:a&b,
                   "shl":lambda:a<<b,"shr":lambda:a>>b}[op]()
            put(d,v)
            eq=val(d)==0
            ge=above=None
        elif op=="call" and call is not None:
            call(pc,nxt,d,regs,words)
            for name in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
                regs.pop(name,None)
            xmm.clear()
            eq=ge=above=None
        elif op=="jb":
            if ge is None: raise ValueError("unknown carry flag")
            if not ge: nxt=int(d,16)
        elif op in ("jmp","je","jne","ja"):
            if op!="jmp" and (eq if op in ("je","jne") else above) is None:
                raise ValueError("unknown branch condition")
            if op=="jmp" or (op=="je" and eq) or (op=="jne" and not eq) or (op=="ja" and above):
                nxt=int(d,16)
        elif op not in ("nop","nopl","nopw","data16","cs"):
            raise ValueError("unclassified instruction "+op)
        pc=nxt
    raise ValueError("rotary block did not terminate")


def fp_term(operation, left, right):
    # One separately rounded binary32 operation. Only addition and
    # multiplication commute under canonical NaN comparison.
    if operation in ("mul","add") and right < left:
        left, right = right, left
    return operation, left, right


def source_head_pair(left, right, sin, cos):
    return (fp_term("sub", fp_term("mul",left,cos), fp_term("mul",right,sin)),
            fp_term("add", fp_term("mul",right,cos), fp_term("mul",left,sin)))


def check_head_sequence(code, registers, stack, row, helpers, *, integer_image=False):
    scratch = STACK + (0xb8 if integer_image else 0xa8)
    query = DECODER + 0x2068
    key = DECODER + 0x4068
    # Both public layer dispatch and round setup have reached this cut.
    state = {name:registers[name] for name in ("rbp","rsp","r14")}
    if not integer_image:
        state.update(rbx=query, r11=scratch)
    # The per-layer replay checks these descriptor inputs for every layer.
    layer_base = 4 << 40
    stack.update({STACK+(0x30 if integer_image else 0x18):layer_base,
                  STACK+(0x50 if integer_image else 0x60):2, STACK+0x38:2,
                  STACK+0x40:layer_base+0xc00800, STACK+0x48:256})
    if integer_image:
        start,stop,norm_pc,writes = 0x476d8,0x48375,0x48ce0,{0x80:8,0x40:8,0x48:8,0x38:8}
    else:
        start,stop,norm_pc,writes = 0x46f77,0x47bf5,0x48df0,HEAD_STACK_WRITES
    verify_head_values(code,start,stop,state,stack,row,helpers,norm_pc,STACK+0x38,
                       scratch,query,key,layer_base,writes)
    if any(state[name] != registers[name] for name in ("rsp","r14","rbp")):
        raise ValueError("head loop changed frame, decoder or rotary row base")
    if integer_image:
        if (state["r12"],state["rbx"],state["r15"]) != (scratch,query,DECODER+0x1068):
            raise ValueError("different record, attention query or normalization buffer")
        return
    if stack[STACK+0x50] & 255:
        raise ValueError("unexpected post-normalization bounds flag")
    if (state["rbx"],state["r12"],state["r15"]) != (DECODER+0x18,DECODER+0x1068,DECODER+0x6068):
        raise ValueError("incorrect buffers carried to cache and attention")


def verify_head_values(code,start,stop,state,stack,row,helpers,norm_pc,descriptor_addr,
                       scratch,query,key,layer_base,writes,visits=None):
    words = {row+4*i: ("sc",i) for i in range(128)}
    called = []

    def call(pc, end, target, regs, words):
        if target == f"{norm_pc:x}" and helpers[norm_pc].endswith("11transformer4norm"):
            source = regs["rdi"]
            args = tuple(regs[name] for name in ("rsi","rdx","rcx","r8"))
            if args != (128, descriptor_addr, scratch, 128):
                raise ValueError("unexpected head normalization arguments")
            descriptor = tuple(stack[descriptor_addr+i] for i in (0,8,16))
            offset = 0xc00800 if source < key else 0xc00900
            if descriptor != (2,layer_base+offset,256):
                raise ValueError("incorrect head normalization weights")
            if any(source+4*i in words for i in range(128)):
                raise ValueError("normalization input head was already overwritten")
            called.append(("norm",source))
            for i in range(128):
                words[scratch+4*i] = ("norm_value",source,descriptor[1],i)
        else:
            match = re.fullmatch(r"\*0x([0-9a-f]+)\(%rip\)",target)
            if not match or helpers[end+int(match[1],16)] != "memset":
                raise ValueError(f"unexpected head helper at {pc:x}")
            if (regs["rdi"],regs["rsi"],regs["rdx"]) != (scratch,0,512):
                raise ValueError("unexpected scratch initialization")
            called.append(("clear",scratch))
            for i in range(128):
                words[scratch+4*i] = 0

    counts = Counter()
    run(code,start,stop,state,stack,counts,words,call,stack_writes=writes,visits=visits)
    heads = [query+512*i for i in range(16)] + [key+512*i for i in range(8)]
    if called != [event for head in heads for event in (("clear",scratch),("norm",head))]:
        raise ValueError("unexpected head call order")
    expected = Counter()
    for head in heads:
        for i in range(128):
            expected[0,row+4*i] += 1
            expected[0,scratch+4*i] += 1
            expected[1,head+4*i] += 1
        for i in range(64):
            weight = layer_base + (0xc00800 if head < key else 0xc00900)
            left,right = ("norm_value",head,weight,i), ("norm_value",head,weight,64+i)
            sin,cos = ("sc",2*i), ("sc",2*i+1)
            lo,hi = source_head_pair(left,right,sin,cos)
            if (words[head+4*i],words[head+256+4*i]) != (lo,hi):
                raise ValueError("rotated head does not match normalization source")
    if counts != expected:
        raise ValueError("unexpected access across head sequence")


def check(path):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different service")
    base,data=rodata(path)
    source=(Path(__file__).resolve().parents[2]/"src/rope_data.rs").read_text()
    constants=[int(v,16) for v in re.findall(r"0x([0-9a-fA-F]{8}),",source)]
    if len(constants)!=262144 or struct.pack("<262144I",*constants)!=data[TABLE-base:TABLE-base+4*len(constants)]:
        raise ValueError("compiled rotary table differs")
    _,_,native=disassemble(path,"7decoderNtB4_7Decoder4step")
    code={}
    for pc,(end,asm) in native.items():
        fields=asm.split("#",1)[0].split(" <",1)[0].strip().split(maxsplit=1)
        if fields[0] in ("data16","cs") and "nop" not in fields[1]:
            raise ValueError("unclassified prefixed instruction")
        code[pc]=(end,fields[0],re.split(r",(?![^()]*\))",fields[1] if len(fields)>1 else ""))
    heads=[]
    # All replicated rotary blocks have one 4-pair vector loop and one
    # scalar tail loop after the head-width norm call.
    vectors=[pc for pc,(_,op,p) in code.items() if op=="movups" and p[0]=="0x0(%rbp,%rax,8)"]
    if len(vectors)!=11: raise ValueError("unexpected rotary block count")
    for j,v in enumerate(vectors):
        start=max(nxt for pc,(nxt,op,p) in code.items() if pc<v and op=="call" and p[0]=="48df0")
        back=[nxt for pc,(nxt,op,p) in code.items() if pc>=v and op=="jne" and int(p[0],16)<=pc]
        heads.append((start,back[1],HEAD if j<3 else DECODER+0x4068+(j-3)*512))
    names = symbols(path)
    helpers = {slot:names.get(dest) for slot,dest in relocations(path).items()}
    helpers[0x48df0] = names[0x48df0]
    for pos in range(262):
        stack={STACK+0x98:pos}
        regs={"rsp":STACK,"r14":DECODER}
        run(code,0x46667,0x46720,regs,stack,Counter())
        if regs["rax"] != 0 or regs["r13"] != DECODER+0x1068:
            raise ValueError("incorrect first layer or normalization buffer")
        if regs["rbp"]!=TABLE+512*pos: raise ValueError("wrong row base")
        check_head_sequence(code,regs,stack.copy(),regs["rbp"],helpers)
        for start,end,dest in heads:
            state=dict(rsp=STACK,rbp=regs["rbp"],r14=DECODER,r13=HEAD+256,r15=HEAD,rbx=0)
            counts=Counter()
            row=TABLE+512*pos
            words={row+4*i:("sc",i) for i in range(128)}
            words.update({STACK+0xa8+4*i:("x",i) for i in range(128)})
            run(code,start,end,state,stack.copy(),counts,words)
            for i in range(64):
                sin,cos=("sc",2*i),("sc",2*i+1)
                left,right=("x",i),("x",i+64)
                lo,hi = source_head_pair(left,right,sin,cos)
                if words[dest+4*i]!=lo or words[dest+256+4*i]!=hi:
                    raise ValueError("different rotary arithmetic or lane order")
            expected=Counter((0,TABLE+512*pos+i) for i in range(0,512,4))
            expected.update((0,STACK+0xa8+i) for i in range(0,512,4))
            expected.update((1,dest+i) for i in range(0,512,4))
            if counts!=expected: raise ValueError(f"wrong tensor accesses at {start:x} in round {pos}")
    print("24 BF16 heads and 11 rotary blocks checked at every one of 262 positions; all 262144 coefficient words match source")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    check(cli.parse_args().service)
