"""Refine the compiled Unicode composition lookup, Hangul pair and destination sweep."""
import re

from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_table_values import lift,query
from check_token import Lift,bv,resize
from check_wipe import block


def lookup(body):
    b,m = min(body),Lift()
    block(body,b+0x16,f"movabs $0x100000000,%rax\njmp {b+0xee:x}")
    block(body,b+0x79,"mov %rcx,0x8(%rsp)")
    for reg,name,n in (("%ebp","left",32),("%r12d","right",32),("%r13d","a",32),("%r15d","b",32),
                       ("%rbx","lower",64),("%rax","upper",64)):
        m.write(reg,m.var(name,n),n)
    m.write("0x8(%rsp)",resize(m.var("value",32),32,64),64)
    lift(m,body,0xa3,0xee)
    equal="(and (= left a) (= right b))"
    less="(or (bvult left a) (and (= left a) (bvult right b)))"
    expected=f"(ite {equal} {resize('value',32,64)} (ite {less} lower upper))"
    return query(m,[f"(= {m.read('%rax',64)} {expected})"])


def pair(body):
    b,m = min(body),Lift()
    for reg,name,n in (("%ebx","left",32),("%r14d","right",32),("%rax","table",64)):
        m.write(reg,m.var(name,n),n)
    pc=b+0x15
    while pc < b+0xc7:
        end,asm=body[pc]
        if asm.startswith("imul "):
            immediate,src,dst=asm[5:].split(",")
            n=8*width(dst)
            m.write(dst,f"(bvmul {m.read(immediate,n)} {m.read(src,n)})",n)
        elif asm.startswith("ror "):
            shift,dst=asm[4:].split(",")
            n=8*width(dst)
            m.write(dst,f"((_ rotate_right {int(shift[1:],0)}) {m.read(dst,n)})",n)
        elif asm.startswith("lea ("):
            a,c,scale,dest=re.fullmatch(r"lea \((%\w+),(%\w+),([128])\),(%\w+)",asm).groups()
            m.write(dest,f"(bvadd {m.read(a,64)} (bvmul {m.read(c,64)} {bv(int(scale),64)}))",64)
        else:
            lift(m,body,pc-b,end-b)
        pc=end
    def span(name,lo,hi):
        return f"(and (bvuge {name} {bv(lo,32)}) (bvult {name} {bv(hi,32)}))"
    lv=f"(and {span('left',0x1100,0x1113)} {span('right',0x1161,0x1176)})"
    s=f"(bvsub left {bv(0xac00,32)})"
    lvt=f"(and {span('left',0xac00,0xac00+11172)} (= (bvurem {s} {bv(28,32)}) {bv(0,32)}) {span('right',0x11a8,0x11c3)})"
    l,v,t=(resize(f"(bvsub {word} {bv(origin,32)})",32,64) for word,origin in
           (("left",0x1100),("right",0x1161),("right",0x11a7)))
    joined=f"(bvadd {bv(0xac00,64)} (bvmul {l} {bv(588,64)}) (bvmul {v} {bv(28,64)}))"
    expected=f"(ite {lv} {joined} (ite {lvt} (bvadd {resize('left',32,64)} {t}) table))"
    return query(m,[f"(= {m.read('%rax',64)} {expected})"])


def store(body):
    b,m=min(body),Lift()
    for reg,name,n in (("%r11","j",64),("%rdi","chars",64),("%rsi","capacity",64),
                       ("%rcx","start",64),("%r8d","value",32),("%r10","written",64),
                       ("%eax","cp",32),("(%rdi,%r11,4)","prior",32)):
        m.write(reg,m.var(name,n),n)
    for reg,name in (("%dl","merge"),("%r9b","append")):
        m.write(reg,resize(m.var(name,1),1,8),8)
    lift(m,body,0x25,0x7a)
    expected="(ite (and (= append #b1) (= j written)) cp (ite (and (= merge #b1) (= j start)) value prior))"
    checks = [f"(= {m.read('(%rdi,%r11,4)',32)} {expected})",
              f"(= {m.read('%r11',64)} (bvadd j {bv(1,64)}))",f"(= {m.flags[0]} (= j {bv(164,64)}))"]
    for reg,name,n in (("%rdi","chars",64),("%rsi","capacity",64),("%rcx","start",64),
                       ("%r8d","value",32),("%r10","written",64),("%eax","cp",32),
                       ("%dl",resize("merge",1,8),8),("%r9b",resize("append",1,8),8)):
        checks.append(f"(= {m.read(reg,n)} {name})")
    return query(m,checks)


def round_step(body):
    b,m=min(body),Lift()
    for reg,name,n in (("%rax","i",64),("%rbx","start",64),("%r12d","starter",32),
                       ("%r15d","previous",32),("0x10(%rsp)","written",64),("0x38(%rsp)","used",64),
                       ("0x8(%rsp)","capacity",64),("0x30(%rsp)","chars",64),("0x0(%r13,%rax,4)","cp",32)):
        m.write(reg,m.var(name,n),n)
    def equals(reg,n,expected):
        return f"(= {m.read(reg,n)} {expected})"
    def clobber(label):
        for reg in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
            m.write("%"+reg,m.var(label+"_"+reg),64)
    lift(m,body,0x4b,0x63)
    checks=[equals("%edi",32,"cp"),equals("%rsi",64,bv(0,64)),equals("%rdx",64,bv(810,64))]
    clobber("class")
    m.write("%eax",m.var("cc",32),32)
    lift(m,body,0x68,0x70)
    checks += [equals("%edi",32,"starter"),equals("%esi",32,"cp")]
    clobber("pair")
    m.write("%rax",m.var("candidate"),64)
    lift(m,body,0x75,0xa4)
    block(body,b+0xa4,"movabs $0x100000000,%rdx")
    m.write("%rdx",bv(1<<32,64),64)
    lift(m,body,0xae,0xef)
    m.lines += ["(define-fun live () Bool (bvult i used))",
                f"(define-fun merge () Bool (and live (distinct start {bv(165,64)}) (or (= previous #x00000000) (bvult previous cc)) (distinct candidate {bv(1<<32,64)})))",
                "(define-fun append () Bool (and live (not merge)))",
                "(define-fun reset () Bool (and append (= cc #x00000000)))"]
    checks += [equals(reg,n,expected) for reg,n,expected in
               (("%rdi",64,"chars"),("%rsi",64,"capacity"),("%edx",32,"(ite merge #x00000001 #x00000000)"),
                ("%rcx",64,"start"),("%r8d",32,"((_ extract 31 0) candidate)"),
                ("%r9d",32,"(ite append #x00000001 #x00000000)"),("%ebp",32,"cp"))]
    # The first push shifts the caller's written spill from +0x10 to +0x18.
    block(body,b+0xef,"push %rbp\nmov 0x18(%rsp),%r13\npush %r13")
    m.write("%r13",m.read("0x10(%rsp)",64),64)
    checks.append(equals("%r13",64,"written"))
    clobber("store")
    block(body,b+0xfc,"add $0x10,%rsp")
    lift(m,body,0x100,0x178)
    checks += [equals("%r12d",32,"(ite reset cp (ite merge ((_ extract 31 0) candidate) starter))"),
               equals("%rbx",64,"(ite reset written start)"),equals("%r15d",32,"(ite append cc previous)"),
               equals("0x10(%rsp)",64,f"(bvadd written (ite append {bv(1,64)} {bv(0,64)}))"),
               equals("%rax",64,f"(bvadd i {bv(1,64)})"),f"(= {m.flags[0]} (= i {bv(164,64)}))"]
    return query(m,checks)


def check(code):
    tree=code("16composition_scan6lookup")
    compose=code("16composition_scan4pair")
    write=code("17fixed_composition5store")
    block(compose,min(compose)+4,f"mov %esi,%r14d\nmov %edi,%ebx\nmov $0x3ac,%ecx\nxor %edx,%edx\ncall {min(tree):x}")
    block(write,min(write)+7,"mov 0x38(%rsp),%eax\nmov 0x30(%rsp),%r10\nxor %r11d,%r11d")
    rounds=code("17fixed_composition7bounded")
    r=min(rounds)
    block(rounds,r+0xe,"mov %rdx,0x38(%rsp)\nmov %rsi,0x8(%rsp)\nmov %rdi,0x30(%rsp)\nmovq $0x0,0x10(%rsp)\nmov $0xa5,%ebx\nxor %r12d,%r12d\nxor %r15d,%r15d\nxor %eax,%eax")
    for off,func in ((0x63,code("14combining_scan6lookup")),(0x70,compose),(0xf7,write)):
        block(rounds,r+off,f"call {min(func):x}")
    block(rounds,r+0x178,f"jne {r+0x40:x}\nmov 0x10(%rsp),%rax")
    solver=solver_path()
    for proof,body,off,original,mutated in (
        (round_step,rounds,0x9a,"cmp %r14d,%r15d","cmp %r15d,%r14d"),
        (lookup,tree,0xb8,"cmp %r15d,%r12d","cmp %r12d,%r15d"),
        (pair,compose,0x68,"cmp $0x1b,%r14d","cmp $0x1a,%r14d"),
        (store,write,0x4e,"and %r9b,%r15b","or %r9b,%r15b")):
        solve(solver,proof(body),["sat","unsat"])
        pc=min(body)+off
        block(body,pc,original)
        changed=body.copy()
        changed[pc]=body[pc][0],mutated
        solve(solver,proof(changed),["sat","sat"])
