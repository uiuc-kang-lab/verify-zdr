"""Check grouped attention on the integer-divider image, from ABI entry to return."""
import argparse
from pathlib import Path
import re
import struct

from check_attention import VOLATILE
from check_attention_bounds import guards, weighted_vectors
from check_cache import instructions
from check_cache_history import dot_recurrence, history, preserve_scale
from check_client_reply import solve
from check_div_layer_dispatch import check as layers
from check_rounds import width
from check_softmax_value import check_selection
from check_token import Lift, bv
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols


def frame(code):
    # The denominator reuses the low word of an eight-byte temporary.
    # Slots model distinct ranges. An access to a caller slot is read-only.
    owners = {}
    for pc,(end,asm) in code.items():
        if not 0x49041 <= pc < 0x49812:
            continue
        op,args = asm.split(maxsplit=1)
        operands = re.split(r",(?![^()]*\))",args)
        for operand in operands:
            if "%rsp" not in operand or op == "lea":
                continue
            slot = re.fullmatch(r"(0x[0-9a-f]+)?\(%rsp\)",operand)
            if slot is None:
                raise ValueError("unclassified stack operand")
            offset = int(slot[1] or "0",16)
            size = (4 if op in ("subss","movss") else
                    next((width(x) for x in operands if x.startswith("%")),8))
            if offset+size > 0xa8 and (offset not in (0xe0,0xe8,0xf0) or
                                       op not in ("mov","add") or operand != operands[0] or size != 8):
                raise ValueError("attention access outside its frame")
            for byte in range(offset,offset+size):
                if owners.setdefault(byte,offset) != offset:
                    raise ValueError("overlapping attention slots")


def attention(path,z3):
    code = instructions(path,"17decoder_attention3run","T")
    frame(code)
    names, slots = symbols(path), relocations(path)
    for pc, disp, suffix in ((0x49349,0x5807f9,"12native_float3exp"),
                             (0x49390,0x58007a,"11v3_div_bits"),(0x493ad,0x580135,"memset")):
        if not names[slots[code[pc][0]+disp]].endswith(suffix):
            raise ValueError("unexpected attention helper")
    if not names[0x469d0].endswith("4sqrt5sqrtf") or not names[0x466e0].endswith("11v3_div_bits"):
        raise ValueError("different direct helper")
    base, data = rodata(path)
    if data[0x4a74a0-base:0x4a74a4-base] != struct.pack("<f",128):
        raise ValueError("wrong head scale")
    block(code,0x49030,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0xa8,%rsp""")
    m = Lift()
    h,p,t,l,k,group = (m.var(x) for x in ("head","position","token","layer","lane","unroll"))
    def word(x): return bv(x,64) if isinstance(x,int) else x
    def add(x,y): return f"(bvadd {word(x)} {word(y)})"
    def mul(x,y): return f"(bvmul {word(x)} {word(y)})"
    def eq(x,y): return f"(= {word(x)} {word(y)})"
    def setreg(r,x): m.write(r,word(x),64)
    def expect(r,x): m.checks.append(eq(m.read(r,64),x))
    for x,limit in ((h,16),(p,262),(l,28),(k,128),(group,32)):
        m.lines.append(f"(assert (bvult {x} {word(limit)}))")
    m.lines.append(f"(assert (bvule {t} {p}))")
    length = add(p,1)
    capacity = 263*28*2048
    used = mul(2048,add(1,add(mul(p,28),l)))
    record = mul(2048,add(mul(t,28),l))
    grouped = mul(128,f"(bvlshr {h} {word(1)})")
    key_index = add(record,grouped)
    q,s,o,c = (m.var(x) for x in ("query","scores","out","cache"))
    sites = set()
    def run(start,end,taken=None): guards(m,code,start,end,taken or {},sites)
    def call():
        for reg in VOLATILE: m.state.pop(reg,None)
    for r,x in {"%rdx":p,"%rsi":l,"%rcx":q,"%r8":2048,"%r9":s,
                "0xe0(%rsp)":2048,"0xe8(%rsp)":o,"0xf0(%rsp)":2048,
                "(%rdi)":28,"0x8(%rdi)":263,"0x20(%rdi)":2048,"0x28(%rdi)":c,
                "0x30(%rdi)":capacity,"0x38(%rdi)":used,"0x40(%rdi)":1}.items():
        setreg(r,x)
    run(0x49041,0x4910f)
    block(code,0x4910f,"movd 0x45e389(%rip),%xmm0")
    preserve_scale(code,0x49117,0x4914f)
    preserve_scale(code,0x49151,0x491b3)
    preserve_scale(code,0x49400,0x49812)
    run(0x49117,0x49137)
    def header(head):
        for r,x in {"%rax":0x469d0,"%rsi":16,"%r12":s,"%rbx":length,"%r14":l,
                    "%rcx":head,"%r15":add(add(q,12),mul(head,512)),
                    "0x60(%rsp)":mul(head,64)}.items(): expect(r,x)
    header(0)
    setreg("%rcx",h)
    setreg("%r15",add(add(q,12),mul(h,512)))
    setreg("0x60(%rsp)",mul(h,64))
    run(0x49137,0x4914f)
    block(code,0x4914f,"call *%rax")
    call()
    run(0x49151,0x491b3)
    expect("%rbp",grouped)
    expect("%rbx",add(o,mul(h,512)))
    expect("%r14",add(add(c,12),mul(add(mul(l,2048),grouped),4)))
    block(code,0x491b3,"movd %xmm0,%r8d")
    scale = m.var("sqrt_bits",32)
    m.write("%r8d",scale,32)
    run(0x491b8,0x491c5)
    def score_header(token):
        expect("%r12",token)
        expect("%r14",add(add(c,12),mul(add(mul(add(mul(token,28),l),2048),grouped),4)))
        expect("%rcx",28)
        expect("%rdi",2048)
        m.checks.append(f"(= {m.read('%r8d',32)} {scale})")
    score_header(0)
    setreg("%r12",t)
    setreg("%r14",add(add(c,12),mul(key_index,4)))
    # The key iteration requires the append through this layer. Check a
    # satisfiable negative control with that record removed at the last time.
    before = len(m.checks)
    original = dict(m.state)
    setreg("0x18(%rsp)",add(used,-2048))
    run(0x491c5,0x49216)
    stale_checks = m.checks[before:]
    solve(z3,"\n".join(m.lines+[f"(assert {eq(t,p)})",
                              f"(assert (not (and {' '.join(stale_checks)})))",
                              "(check-sat)"]),["sat"])
    del m.checks[before:]
    m.state = original
    run(0x491c5,0x49216)
    m.checks.extend([eq(add(m.read("%r14",64),add(mul(k,4),-12)),add(c,mul(add(key_index,k),4))),
                     eq(add(m.read("%r15",64),add(mul(k,4),-12)),add(q,mul(add(mul(h,128),k),4))),
                     f"(bvult {add(key_index,add(1024,k))} {used})"])
    block(code,0x49216,"pxor %xmm0,%xmm0")
    run(0x4921a,0x49223)
    expect("%rax",0)
    expect("%rcx",0x466e0)
    block(code,0x49223,"data16 data16 data16 cs nopw 0x0(%rax,%rax,1)")
    dot_recurrence(code,0x49230,0x49276,"%xmm0","%r14","%r15")
    setreg("%rax",mul(group,4))
    run(0x49276,0x49282,{0x49280:f"(not {eq(group,31)})"})
    expect("%rax",mul(add(group,1),4))
    block(code,0x49282,"movd %xmm0,%edi")
    run(0x49286,0x4928c)
    m.checks.append(f"(= {m.read('%esi',32)} {scale})")
    block(code,0x4928c,"call *%rcx")
    call()
    run(0x4928e,0x492a5)
    expect("%rcx",s)
    expect("%r12",t)
    block(code,0x492a5,"mov %eax,(%rcx,%r12,4)")
    again = f"(not {eq(t,p)})"
    run(0x492a9,0x492cc,{0x492c6:again})
    score_header(add(t,1))
    run(0x492cc,0x492f8)
    expect("%r12",s)
    expect("%r13",p)
    expect("%rax",-1)
    expect("%rcx",0xff800000)
    check_selection(code,z3,0x492f8,"%r12")
    setreg("%rax",add(t,-1))
    m.checks.append(eq(add(4,mul(m.read("%rax",64),4)),mul(t,4)))
    run(0x49320,0x49328,{0x49326:again})
    expect("%rax",t)
    # After maximum selection ECX holds the maximum word. The exp call
    # spills the entering sum and preserves the loop counters under the ABI.
    block(code,0x49328,"""mov %ecx,0x54(%rsp)
xorps %xmm0,%xmm0
mov $0xffffffffffffffff,%r14
movss %xmm0,0x8(%rsp)
movss 0x4(%r12,%r14,4),%xmm0
subss 0x54(%rsp),%xmm0
call *0x5807f9(%rip)
movss %xmm0,0x4(%r12,%r14,4)
movss 0x8(%rsp),%xmm1
addss %xmm0,%xmm1
movss %xmm1,0x8(%rsp)
movss 0x8(%rsp),%xmm0""")
    call()
    setreg("%r14",add(t,-1))
    run(0x4936c,0x49374,{0x49372:again})
    expect("%r14",t)
    block(code,0x49374,"movss %xmm0,0x8(%rsp)")
    run(0x4937a,0x49387)
    expect("%r14",0)
    expect("%r13",s)
    expect("%r12",length)
    block(code,0x49387,"""mov 0x0(%r13,%r14,4),%edi
mov 0x8(%rsp),%esi
call *0x58007a(%rip)
mov %eax,0x0(%r13,%r14,4)""")
    call()
    setreg("%r14",t)
    run(0x4939b,0x493a3,{0x493a1:again})
    expect("%r14",add(t,1))
    run(0x493a3,0x493ad)
    expect("%rdi",add(o,mul(h,512)))
    expect("%rdx",512)
    expect("%rsi",0)
    block(code,0x493ad,"call *0x580135(%rip)")
    call()
    run(0x493b3,0x493f8)
    block(code,0x493f8,"movd 0x45e0a0(%rip),%xmm0")
    def weighted_header(token):
        for r,x in {"%rcx":token,"%r11":28,"%r14":l,"%r9":2048,"%rbx":length,"%r12":s,
                    "%rdi":add(c,mul(add(grouped,1024),4))}.items(): expect(r,x)
    weighted_header(0)
    setreg("%rcx",t)
    run(0x49400,0x4944c)
    expect("%rax",record)
    expect("0x58(%rsp)",mul(h,128))
    expect("0xe8(%rsp)",o)
    weighted_vectors(code,integer_image=True)
    run(0x497d8,0x497ec,{0x497e6:again})
    weighted_header(add(t,1))
    run(0x497ec,0x49812,{0x4980c:f"(not {eq(h,15)})"})
    header(add(h,1))
    m.checks.append(f"(= {m.read('%r10b',8)} #xff)")
    block(code,0x49812,"jmp 499ae")
    block(code,0x499ae,"""mov %r10d,%eax
add $0xa8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    branches = {pc for pc,(_,asm) in code.items() if pc < 0x49812 and asm.startswith("j")}
    if branches != sites:
        raise ValueError(f"uncovered branches {branches ^ sites}")
    solve(z3,"\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))",
                               "(check-sat)"]),["sat","unsat"])
    history(z3)
    print(f"{len(sites)} branch sites and {len(m.checks)} grouped-attention obligations checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    layers(args.previous,args.service,args.z3)
    attention(args.service,args.z3)
