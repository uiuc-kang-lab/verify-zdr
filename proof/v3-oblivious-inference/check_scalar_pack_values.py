"""Prove the four-wide UTF-8 window pack and its scalar tail produce the enrolled slots."""
import re
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift,query
from check_token import Lift,bv,resize
from check_wipe import block


def concat(words):
    return f"(concat {' '.join(reversed(words))})"


def lane(x,i,n):
    return f"((_ extract {n*(i+1)-1} {n*i}) {x})"


def scalar(data,live):
    a,b,c,d=[resize(x,8,32) for x in data]
    def bits(x,mask,shift=0):
        return f"(bvshl (bvand {x} {bv(mask,32)}) {bv(shift,32)})"
    two=f"(bvor {bits(a,31,6)} {bits(b,63)})"
    three=f"(bvor {bits(a,15,12)} {bits(b,63,6)} {bits(c,63)})"
    four=f"(bvor {bits(a,7,18)} {bits(b,63,12)} {bits(c,63,6)} {bits(d,63)})"
    decoded=f"(ite (bvult {a} #x00000080) {a} (ite (bvult {a} #x000000e0) {two} (ite (bvult {a} #x000000f0) {three} {four})))"
    return f"(ite (and {live} (distinct (bvand {a} #x000000c0) #x00000080)) {decoded} #xffffffff)"


def vector_group(image, body):
    b,m=min(body),Lift()
    length,i=m.var("length"),m.var("i")
    m.lines.append(f"(assert (bvule i {bv(128,64)}))")
    data=[m.var("byte"+str(k),8) for k in range(7)]
    regs={}
    stores={}
    def put(reg,x):
        name=f"vec{len(m.lines)}"
        m.lines.append(f"(define-fun {name} () (_ BitVec 128) {x})")
        regs[reg]=name
    def step(pc):
        end,asm=body[b+pc]
        op,args=asm.split(maxsplit=1)
        args=re.split(r",(?![^()]*\))",args)
        src,dst=args[-2:]
        if "(%rip)" in src:
            off=int(src.split("(")[0],16)
            x=bv(int.from_bytes(image.data(".rodata",end+off,16),"little"),128)
        elif "(%rdi,%rax,1)" in src:
            k=3+int(src.split("(")[0] or "0",0)
            assert 0<=k<=3 and op=="movd"
            x=resize(concat(data[k:k+4]),32,128)
        elif src=="%rsi":
            assert op=="movq"
            x=resize(length,64,128)
        elif src.startswith("$"):
            x=None
        else:
            x=regs[src]
        old=regs.get(dst)
        if op in ("movdqa","movq","movd"):
            if op=="movd" and "(" in dst:
                stores[int(dst.split("(")[0] or "0",0)]=lane(x,0,32)
                return end-b
            value=x
        elif op in ("pxor","pand","pandn","por","andps","orps"):
            fn={"pxor":"bvxor","pand":"bvand","pandn":"bvand","por":"bvor","andps":"bvand","orps":"bvor"}[op]
            value=f"({fn} {old if op!='pandn' else '(bvnot '+old+')'} {x})"
        elif op in ("pshufd","shufps"):
            mask=int(args[0][1:],16)
            value=concat([lane(old if op=="shufps" and k<2 else x,(mask>>(2*k))&3,32) for k in range(4)])
        elif op in ("pcmpgtb","pcmpgtd","pcmpeqb","pcmpeqd","pminub","paddq","pslld"):
            n=8 if op in ("pcmpgtb","pcmpeqb","pminub") else 64 if op=="paddq" else 32
            parts=[]
            for k in range(128//n):
                l=lane(old,k,n)
                r=lane(x,k,n) if x else bv(int(src[1:],0),n)
                if op=="pminub": v=f"(ite (bvult {l} {r}) {l} {r})"
                elif op=="paddq": v=f"(bvadd {l} {r})"
                elif op=="pslld": v=f"(bvshl {l} {r})"
                else:
                    compare="bvsgt" if op.startswith("pcmpgt") else "="
                    v=f"(ite ({compare} {l} {r}) {bv(-1,n)} {bv(0,n)})"
                parts.append(v)
            value=concat(parts)
        elif op in ("punpcklbw","punpcklwd"):
            n=8 if op=="punpcklbw" else 16
            value=concat([lane(w,k,n) for k in range(64//n) for w in (old,x)])
        else:
            raise ValueError(asm)
        put(dst,value)
        return end-b

    # PXOR and PCMPEQ on identical operands may read arbitrary incoming bits.
    for reg in ("%xmm4","%xmm11"):
        regs[reg]=m.var(reg[1:]+"_entry",128)
    for off in (1,6,0xb,0x13,0x20,0x28,0x2c,0x34,0x39):
        step(off)
    checks=[]
    def indices(k):
        return concat([f"(bvadd i {bv(k+j,64)})" for j in range(2)])
    for reg,k in (("%xmm2",0),("%xmm1",2)):
        checks.append(f"(= {regs[reg]} {concat([bv(k,64),bv(k+1,64)])})")
        put(reg,indices(k))
    invariants={r:regs[r] for r in ("%xmm0","%xmm4","%xmm5","%xmm11","%xmm13")}
    pc=0x50
    while pc<0x227:
        pc=step(pc)
    assert sorted(stores)==[0,24,48,72]
    for k in range(4):
        live=f"(bvult (bvadd i {bv(k,64)}) length)"
        checks.append(f"(= {stores[24*k]} {scalar(data[k:k+4],live)})")
    for r,x in invariants.items():
        checks.append(f"(= {regs[r]} {x})")
    for reg,k in (("%xmm2",4),("%xmm1",6)):
        checks.append(f"(= {regs[reg]} {indices(k)})")
    return query(m,checks)


def tail(body):
    b,m=min(body),Lift()
    data=[m.var(f"byte{i}",8) for i in range(4)]
    for i,x in enumerate(data):
        m.write(f"{0x84+i:#x}(%rdi)",x,8)
    m.write("%rsi",m.var("length"),64)
    pc=b+0x23b
    while pc<b+0x2dd:
        end,asm=body[pc]
        op,args=asm.split()
        if op=="cmp":
            src,dst=args.split(",")
            n=8 if dst in ("%r8b","%cl") else 64
            signed_less=f"(bvslt {m.read(dst,n)} {m.read(src,n)})"
        if op.startswith("cmov"):
            src,dst=args.split(",")
            cond={"cmovb":m.flags[1],"cmovs":m.sign,"cmovns":f"(not {m.sign})","cmovl":signed_less}[op]
            m.write(dst,f"(ite {cond} {m.read(src,32)} {m.read(dst,32)})",32)
        else:
            lift(m,body,pc-b,end-b)
        pc=end
    return query(m,[f"(= {m.read('0xc60(%rdx)',32)} {scalar(data,'(bvugt length '+bv(132,64)+')')})"])


def check(image,body):
    b=min(body)
    block(body,b+0x1b,"mov $0x3,%eax")
    block(body,b+0x42,"mov %rdx,%rcx")
    block(body,b+0x227,f"add $0x4,%rax\nadd $0x60,%rcx\ncmp $0x87,%rax\njne {b+0x50:x}")
    solver=solver_path()
    for proof,off,old,new in ((lambda v:vector_group(image,v),0xc5,"pcmpeqb %xmm10,%xmm8","pcmpeqb %xmm12,%xmm8"),
                              (tail,0x2cd,"cmp $0x85,%rsi","cmp $0x84,%rsi")):
        solve(solver,proof(body),["sat","unsat"])
        pc=b+off
        block(body,pc,old)
        mutation=body.copy()
        mutation[pc]=body[pc][0],new
        solve(solver,proof(mutation),["sat","sat"])
