"""Relate the compiled decomposition sweep and Hangul override to the four output lanes."""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift,query
from check_token import Lift,bv
from check_wipe import block


def vector_ops(m,body,start,end,regs):
    pc=min(body)+start
    while pc < min(body)+end:
        nxt,asm=body[pc]
        op, operands=asm.split()
        args=re.split(r",(?![^()]*\))",operands)
        dst=args[-1]
        src=args[-2]
        if op=="movd":
            value=[m.read(src,32),bv(0,32),bv(0,32),bv(0,32)]
        elif op in ("movdqu","movdqa","movups"):
            value=regs[src]
        elif op=="movsd":
            value=regs[src][:2]+regs[dst][2:]
        elif op in ("pand","pandn","por","pxor"):
            bitop={"pand":"bvand","pandn":"bvand","por":"bvor","pxor":"bvxor"}[op]
            value=[f"({bitop} {a if op!='pandn' else '(bvnot '+a+')'} {b})" for a,b in zip(regs[dst],regs[src])]
        elif op in ("shufps","pshufd"):
            mask=int(args[0][1:],0)
            value=[]
            for lane in range(4):
                source=dst if op=="shufps" and lane<2 else src
                value.append(regs[source][(mask>>(2*lane))&3])
        elif op=="punpckldq":
            value=[regs[dst][0],regs[src][0],regs[dst][1],regs[src][1]]
        elif op=="punpcklqdq":
            value=regs[dst][:2]+regs[src][:2]
        elif op=="mov":
            lift(m,body,pc-min(body),nxt-min(body))
            pc=nxt
            continue
        else:
            raise ValueError(asm)
        regs[dst]=value
        pc=nxt
    assert pc==min(body)+end


def row(body):
    m=Lift()
    m.write("%esi",m.var("scalar",32),32)
    m.write("%r8d",m.var("previous_length",32),32)
    m.write("%rax",m.var("offset"),64)
    m.write("-0x8(%rdi,%rax,1)",m.var("key",32),32)
    m.write("-0x4(%rdi,%rax,1)",m.var("length",32),32)
    regs={"%xmm0":[m.var(f"old{i}",32) for i in range(4)],
          "(%rdi,%rax,1)":[m.var(f"row{i}",32) for i in range(4)]}
    lift(m,body,0x20,0x3b)
    vector_ops(m,body,0x3b,0x5a,regs)
    lift(m,body,0x5a,0x72)
    checks=[f"(= {v} (ite (= key scalar) row{i} old{i}))" for i,v in enumerate(regs["%xmm0"])]
    return query(m,checks+[f"(= {m.read('%r8d',32)} (ite (= key scalar) length previous_length))",
                          f"(= {m.read('%rax',64)} (bvadd offset {bv(24,64)}))",
                          f"(= {m.flags[0]} (= offset {bv(49424,64)}))",
                          f"(= {m.read('%esi',32)} scalar)"])


def hangul_arithmetic(body):
    b=min(body)
    # The 64-bit MUL takes the high product for division by 28. The next
    # multiply uses its low 64 bits for division by 588. Only syllables
    # selected by the final mask can publish these arithmetic results.
    block(body,b+0x8d,"""movabs $0x924924928000000,%rdx
mov %rsi,%rax
mul %rdx
lea (%rdx,%rdx,8),%eax
lea (%rax,%rax,2),%eax
add %edx,%eax
mov %esi,%edx
sub %eax,%edx
mov $0xdee95c4d,%eax
imul %rsi,%rax
shr $0x29,%rax
imul $0x24c,%eax,%edi
add $0x1100,%eax
sub %edi,%esi
imul $0x925,%esi,%esi
shr $0x10,%esi
add $0x1161,%esi
movzwl %si,%edi
lea 0x11a7(%rdx),%r9d""")
    for s in range(11172):
        q=s*0x924924928000000 >> 64
        trailing=(s-28*q)&0xffffffff
        head=(s*0xdee95c4d >> 41)&0xffffffff
        mid=(((s-588*head)*0x925)&0xffffffff)>>16
        assert (head+0x1100,(mid+0x1161)&0xffff,trailing+0x11a7)==(
            0x1100+s//588,0x1161+(s%588)//28,0x11a7+s%28)


def finish(body):
    m=Lift()
    m.write("%esi",m.var("scalar",32),32)
    lift(m,body,0x74,0x8d)
    checks=[f"(= {m.read('%esi',64)} ((_ zero_extend 32) (bvsub scalar {bv(0xac00,32)})))"]
    active=f"(and (bvuge scalar {bv(0xac00,32)}) (bvult scalar {bv(0xd7a4,32)}))"
    checks.append(f"(= {m.read('-0x4(%rsp)',32)} (ite {active} #xffffffff #x00000000))")
    # The preceding arithmetic has no stores and preserves RCX and R8.
    for reg,name in (("%eax","head"),("%edi","mid"),("%r9d","tail"),("%edx","trailing"),("%r8d","length")):
        m.write(reg,m.var(name,32),32)
    regs={"%xmm0":[m.var(f"old{i}",32) for i in range(4)]}
    lift(m,body,0xdc,0xe0)
    vector_ops(m,body,0xe0,0x138,regs)
    lift(m,body,0x138,0x14a)
    for i,(actual,override) in enumerate(zip(regs["(%rcx)"],("head","mid","tail","#x00000000"))):
        checks.append(f"(= {actual} (ite {active} {override} old{i}))")
    checks.append(f"(= {m.read('%eax',32)} (ite {active} (ite (= trailing #x00000000) #x00000002 #x00000003) length))")
    return query(m,checks)


def check(scan):
    base=min(scan)
    block(scan,base,"mov %rdx,%rcx\nmovd %esi,%xmm0\nmov $0x1,%r8d\nmov $0x8,%eax")
    hangul_arithmetic(scan)
    solver=solver_path()
    for proof,off,original,mutated in ((row,0x2a,"sete %r8b","setne %r8b"),
            (finish,0xf0,"shufps $0x24,%xmm2,%xmm3","shufps $0x25,%xmm2,%xmm3"),
            (finish,0x142,"xor $0x3,%eax","xor $0x2,%eax")):
        solve(solver,proof(scan),["sat","unsat"])
        pc=base+off
        block(scan,pc,original)
        changed=scan.copy()
        changed[pc]=scan[pc][0],mutated
        solve(solver,proof(changed),["sat","sat"])
