"""Public loop and bounds induction for the enrolled chronological attention call."""
import argparse
import hashlib
import re
from pathlib import Path

from check_attention import VOLATILE
from check_attention_bounds import guards, weighted_vectors
from check_cache import instructions
from check_cache_history import dot_recurrence, preserve_scale
from check_client_reply import solve
from check_token import Lift, bv
from check_wipe import block


def obligation(code,missing_record=False):
    m = Lift()
    def w(x): return bv(x,64) if isinstance(x,int) else x
    def add(x,y): return f"(bvadd {w(x)} {w(y)})"
    def mul(x,y): return f"(bvmul {w(x)} {w(y)})"
    def eq(x,y): return f"(= {w(x)} {w(y)})"
    def setreg(r,x): m.write(r,w(x),64)
    def expect(r,x): m.checks.append(eq(m.read(r,64),x))
    def unknown_call():
        for r in VOLATILE: m.state.pop(r,None)
    seen = set()
    def run(a,b,taken=None): guards(m,code,a,b,taken or {},seen)
    p,l,h,t,g = (m.var(n) for n in ("position","layer","head","token","group"))
    for x,limit in ((p,262),(l,28),(h,16),(g,32)):
        m.lines.append(f"(assert (bvult {x} {w(limit)}))")
    m.lines.append(f"(assert (bvule {t} {p}))")
    q,o,s,c = (m.var(n) for n in ("query","out","scores","cache"))
    length = add(p,1)
    used = mul(2048,add(add(mul(p,28),l),0 if missing_record else 1))
    rec = mul(2048,add(mul(t,28),l))
    group = mul(128,f"(bvlshr {h} {w(1)})")
    for r,x in {"%rdx":p,"%rsi":l,"%rcx":q,"%r8":2048,"%r9":s,
                "0xf0(%rsp)":2048,"0xf8(%rsp)":o,"0x100(%rsp)":2048,
                "(%rdi)":28,"0x8(%rdi)":263,"0x20(%rdi)":2048,"0x28(%rdi)":c,
                "0x30(%rdi)":263*28*2048,"0x38(%rdi)":used,"0x40(%rdi)":1}.items():
        setreg(r,x)
    run(0x52ec1,0x52fa9)
    block(code,0x52fa9,"movd 0x463c93(%rip),%xmm0")
    run(0x52fb1,0x52fc7)
    def header(head):
        for r,x in {"%rdx":head,"%r15":add(add(q,12),mul(head,512)),
                    "0x68(%rsp)":mul(head,64),"%rcx":0x538d0,"%rbx":length,"%r13":l}.items():
            expect(r,x)
    header(0)
    for r,x in {"%rdx":h,"%r15":add(add(q,12),mul(h,512)),"0x68(%rsp)":mul(h,64)}.items():
        setreg(r,x)
    run(0x52fc7,0x52fe4)
    block(code,0x52fe4,"call *%rcx")
    unknown_call()
    run(0x52fe6,0x53049)
    expect("%r13",add(o,mul(h,512)))
    expect("%rbp",group)
    block(code,0x53049,"movd %xmm0,%r8d")
    run(0x5304e,0x5305b)
    def score(token):
        for r,x in {"%r12":token,"%rbx":add(add(c,12),mul(add(mul(add(mul(token,28),l),2048),group),4)),
                    "%rcx":2048,"%rdi":used,"%rdx":28}.items(): expect(r,x)
    score(0)
    setreg("%r12",t)
    setreg("%rbx",add(add(c,12),mul(add(rec,group),4)))
    run(0x5305b,0x530ab)
    block(code,0x530ab,"pxor %xmm0,%xmm0")
    run(0x530af,0x530b8)
    block(code,0x530b8,"nopl 0x0(%rax,%rax,1)")
    expect("%rax",0)
    expect("%rcx",0x50840)
    dot_recurrence(code,0x530c0,0x53102,"%xmm0","%rbx","%r15")
    setreg("%rax",mul(g,4))
    run(0x53102,0x5310e,{0x5310c:f"(not {eq(g,31)})"})
    expect("%rax",mul(add(g,1),4))
    block(code,0x5310e,"movd %xmm0,%edi\nmov %r8d,%r14d\nmov %r8d,%esi\ncall *%rcx")
    unknown_call()
    run(0x5311a,0x53131)
    expect("%rcx",s)
    block(code,0x53131,"mov %eax,(%rcx,%r12,4)")
    again = f"(not {eq(t,p)})"
    run(0x53135,0x5315c,{0x53156:again})
    score(add(t,1))
    run(0x5315c,0x53184)
    expect("%r12",s)
    expect("%r14",p)
    expect("%rax",-1)
    block(code,0x53184,"""mov %ecx,%edx
movd %ecx,%xmm0
movss 0x4(%r12,%rax,4),%xmm1
xor %esi,%esi
ucomiss %xmm0,%xmm1
seta %sil
movd %xmm1,%ecx
neg %esi
mov %esi,0x58(%rsp)
xor %edx,%ecx
and 0x58(%rsp),%ecx
xor %edx,%ecx""")
    setreg("%rax",add(t,-1))
    run(0x531ac,0x531b4,{0x531b2:again})
    expect("%rax",t)
    block(code,0x531b4,"""mov %ecx,0x54(%rsp)
xorps %xmm0,%xmm0
mov $0xffffffffffffffff,%rbx
movss %xmm0,0x8(%rsp)
movss 0x4(%r12,%rbx,4),%xmm0
subss 0x54(%rsp),%xmm0
call 543e0
movss %xmm0,0x4(%r12,%rbx,4)
movss 0x8(%rsp),%xmm1
addss %xmm0,%xmm1
movss %xmm1,0x8(%rsp)
movss 0x8(%rsp),%xmm0""")
    unknown_call()
    setreg("%rbx",add(t,-1))
    run(0x531f7,0x531ff,{0x531fd:again})
    expect("%rbx",t)
    block(code,0x531ff,"movss %xmm0,0x8(%rsp)")
    run(0x53205,0x53211)
    expect("%r14",s)
    expect("%r12",length)
    expect("%rbx",0)
    block(code,0x53211,"""mov (%r14,%rbx,4),%edi
mov 0x8(%rsp),%esi
call *0x589039(%rip)
mov %eax,(%r14,%rbx,4)""")
    unknown_call()
    setreg("%rbx",t)
    run(0x53223,0x5322b,{0x53229:again})
    expect("%rbx",add(t,1))
    run(0x5322b,0x53235)
    expect("%rdi",add(o,mul(h,512)))
    expect("%rsi",0)
    expect("%rdx",512)
    block(code,0x53235,"call *0x589105(%rip)")
    unknown_call()
    run(0x5323b,0x53277)
    block(code,0x53277,"movd 0x4639c5(%rip),%xmm0")
    def value(token):
        for r,x in {"%rcx":token,"%rbx":length,"%r13":l,"%r11":2048,
                    "%r10":add(c,mul(add(group,1024),4)),"%rbp":mul(h,128)}.items():
            expect(r,x)
    value(0)
    setreg("%rcx",t)
    run(0x5327f,0x532da)
    expect("%rax",rec)
    expect("%rdx",s)
    weighted_vectors(code,enrolled=True)
    run(0x53680,0x5368c,{0x53686:again})
    value(add(t,1))
    run(0x5368c,0x536b2,{0x536ac:f"(not {eq(h,15)})"})
    header(add(h,1))
    m.checks.append(f"(= {m.read('%r9b',8)} #xff)")
    block(code,0x536b2,"jmp 53785")
    block(code,0x53785,"mov %r9d,%eax\nadd $0xb8,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    # The lift checks the condition at every branch. Each taken edge in
    # the ordinary path must land at the matching induction header.
    for pc,target in ((0x5310c,0x530c0),(0x53156,0x5305b),(0x531b2,0x53184),
                      (0x531fd,0x531c2),(0x53229,0x53211),(0x53686,0x5327f),(0x536ac,0x52fc7)):
        block(code,pc,f"jne {target:x}")
    branches = {pc for pc,(_,asm) in code.items() if pc<0x536b2 and asm.startswith("j")}
    assert seen == branches
    return "\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])


def check(image,z3=None):
    code = instructions(image.path,"17decoder_attention3run","T")
    # Both loads furnish exactly binary32(128) to the head's sqrt. The
    # weighted-vector body leaves XMM0 intact across the back edge.
    for pc,offset in ((0x52fa9,0x463c93),(0x53277,0x4639c5)):
        assert image.data(".rodata",code[pc][0]+offset,4) == bytes.fromhex("00000043")
    preserve_scale(code,0x52fb1,0x52fe4)
    preserve_scale(code,0x5327f,0x536b2)
    for missing,expected in ((False,"54b19152b461c898d71f5f1db747b3424994dc50c3419d7b4298af509e90f88a"),
                             (True,"42012b6bc9124d019506af8aed7a6365d849a4d4fa96f1b3db14bdc729f0bb5f")):
        vc = obligation(code,missing)
        if z3 is not None:
            solve(z3,vc,["sat","sat" if missing else "unsat"])
        assert hashlib.sha256(vc.encode()).hexdigest() == expected
    def n(begin,end): return sum(begin<=pc<end for pc in code)
    fixed = n(0x52eb0,0x52fc7)+n(0x536b2,0x536b7)+n(0x53785,0x5379a)
    head = (n(0x52fc7,0x5305b)+n(0x5315c,0x53184)+n(0x531b4,0x531c2)+
            n(0x531ff,0x53211)+n(0x5322b,0x5327f)+n(0x5368c,0x536b2))
    token = (n(0x5305b,0x530c0)+32*n(0x530c0,0x5310e)+n(0x5310e,0x5315c)+
             n(0x53184,0x531b4)+n(0x531c2,0x531ff)+n(0x53211,0x5322b)+n(0x5327f,0x5368c))
    result = dict(fixed=fixed+16*head,per_history_token=16*token)
    assert result == {"fixed":1221,"per_history_token":11872}
    return result


def complete_step(image,result):
    from check_packet_clock_kernel import instructions as region
    by_name = {name:pc for pc,name in image.names.items() if name in ("memcpy","memset")}
    def count(name,start,stop):
        return len(region(image.path,by_name[name]+start,by_name[name]+stop))
    # Fixed 4096-byte copies to two 8-aligned staging halves. Forward REP
    # MOVSQ consumes 512 qwords. A completed REP counts as one instruction.
    copy = count("memcpy",0,0x11)+count("memcpy",0x1d,0x2c)+1
    aligned = count("memset",0,0x18)+count("memset",0x90,0xae)
    unaligned = aligned+count("memset",0xae,0xc4)
    assert (copy,aligned,unaligned) == (11,14,22)
    # Per head one sqrt and per record one score division, one exp and one
    # probability division. All 16 heads start by clearing a 512-byte output.
    progress = result["attention_progress"]
    one = progress["fixed"]+16*result["sqrt_instructions"]
    history = progress["per_history_token"]+16*(2*result["division_instructions"]+result["exp_instructions"])
    calls = result["bf16_step"]["calls"]
    layers = calls["17decoder_attention3run"]
    prefix = (result["step_excluding_attention_and_libc_bodies"]+layers*one+
              calls["memcpy"]*copy+calls["memset"]*unaligned)
    # All 700 top-level wipes use staging at frame+0xa8. The one embedding
    # clear and the 448 per-head output clears share decoder+0x68 mod 16.
    dependent = calls["9embedding4scan"] + 16*layers
    coefficients = {"buffer_aligned":prefix+dependent*aligned,
                    "buffer_unaligned":prefix+dependent*unaligned,"per_history_token":layers*history}
    proof = Path(__file__).with_name("generate_instruction_count.rs").read_text()
    for field,name in (("buffer_aligned","STEP_ALIGNED_BASE"),("buffer_unaligned","STEP_UNALIGNED_BASE"),
                       ("per_history_token","STEP_HISTORY")):
        scalar, = re.findall(rf"^pub const {name}:u64=(\d+);$",proof,re.M)
        assert coefficients[field] == int(scalar)
    return coefficients


if __name__=="__main__":
    from check_admitted_ordering import UNPACK_SERVICE
    from compare_response_decoder import Image
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    parser.add_argument("--z3",type=Path,required=True)
    args = parser.parse_args()
    print(check(Image(args.service,UNPACK_SERVICE),args.z3))
