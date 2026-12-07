"""Relate the pinned integer square root to sqrt_bits for every binary32 input."""
import argparse
import hashlib
from pathlib import Path
import re

from canonical_candidate_profile import SUPERVISED_IMAGES, check_supervised_service
from check_cache import instructions
from check_embedding import SERVICE
from check_exp_value import verify
from check_rounds import width
from check_sqrt import check as trace
from check_token import Lift, bv, resize
from check_wipe import block


def path(m, code, pc, end):
    while pc != end:
        nxt, asm = code[pc]
        op, args = asm.split(maxsplit=1)
        src, dst = args.split(",", 1) if "," in args else (args, args)
        if op == "lea" and args.count(",") == 3:
            match = re.fullmatch(r"\((%\w+),(%\w+),1\),(%\w+)", args)
            left, right, dst = match.groups()
            n = width(dst)*8
            m.write(dst, f"(bvadd {m.read(left,n)} {m.read(right,n)})", n)
        elif op == "movd":
            src, dst = (x[1:] if x.startswith("%xmm") else x for x in (src,dst))
            m.write(dst, m.read(src,32), 32)
        elif op == "setae":
            m.write(dst, f"(ite {m.flags[1]} #x00 #x01)", 8)
        elif op in ("imul", "shr", "shl", "add"):
            n = width(dst)*8
            operator = {"imul":"bvmul", "shr":"bvlshr", "shl":"bvshl", "add":"bvadd"}[op]
            if op in ("shr","shl") and not (src.startswith("$") and 0 < int(src[1:],0) < n):
                raise ValueError("unsupported shift")
            m.write(dst, f"({operator} {m.read(dst,n)} {m.read(src,n)})", n)
            m.flags = m.sign = m.overflow = None
        else:
            m.block(code, pc, nxt)
        pc = nxt


def check(binary, z3, profile=None):
    if profile is None:
        if hashlib.sha256(binary.read_bytes()).hexdigest() != SERVICE:
            raise ValueError("different service")
    else:
        check_supervised_service(binary,profile)
    return check_body(binary, z3)


def check_body(binary, z3):
    flow = trace(binary)
    shift = int(flow["symbol_address"],16) - 0x49db0
    if flow["branch_visits"] != {hex(0x49eab+shift):23, hex(0x49f36+shift):24}:
        raise ValueError("different loop counts")
    code = {}
    for pc,(nxt,asm) in instructions(binary, "confined_inference4sqrt5sqrtf", "T").items():
        if asm.startswith("jne "):
            asm = f"jne {int(asm.split()[1],16)-shift:x}"
        code[pc-shift] = (nxt-shift,asm)
    block(code, 0x49db0, "push %rbp\npush %r15\npush %r14\npush %r12\npush %rbx")
    block(code, 0x49ff1, "pop %rbx\npop %r12\npop %r14\npop %r15\npop %rbp\nret")
    m = Lift()
    read = m.read

    def equal(reg, expected, n=32):
        m.checks.append(f"(= {read(reg,n)} {expected})")

    def prove(label):
        verify(m, z3, label)
        m.checks.clear()
        print(label, flush=True)

    x = m.var("bits",32)
    m.write("xmm0",x,32)
    path(m,code,0x49db8,0x49e65)
    mag = f"(bvand {x} #x7fffffff)"
    invalid = f"(or (bvslt {x} #x00000000) (bvugt {mag} #x7f800000))"
    special = f"(or {invalid} (= {mag} #x00000000) (= {mag} #x7f800000))"
    arg = f"(ite {special} #x3f800000 {x})"
    raw = f"(bvand (bvlshr {arg} #x00000017) #x000000ff)"
    frac = f"(bvand {arg} #x007fffff)"
    equal("%r8d", f"(ite (= {raw} #x00000000) {frac} (bvor {frac} #x00800000))")
    equal("%edi", f"(ite (= {raw} #x00000000) #xffffff82 (bvsub {raw} #x0000007f))")
    equal("%r10", bv(23,64),64)
    prove("classification and initial normalization state")

    # Each body may only modify its listed registers and scratch. In particular
    # every live exception selector, radicand and exponent survives induction.
    def forget(keys, label):
        for key in keys:
            register = key if key.startswith("-") else "%" + key
            m.write(register, m.var(label + str(m.index),64),64)

    def body(start,end,allowed):
        before = dict(m.state)
        path(m,code,start,end)
        for key in m.state:
            if before.get(key) != m.state[key] and key not in allowed:
                raise ValueError("unexpected loop write to "+key)

    mantissa, exponent = m.var("mantissa",32), m.var("exponent",32)
    m.write("%r8d",mantissa,32)
    m.write("%edi",exponent,32)
    body(0x49e70,0x49ea8,{"r11","rdi","r8","rbx","-0x4(%rsp)"})
    small = f"(bvult {mantissa} #x00800000)"
    equal("%r8d",f"(ite {small} (bvadd {mantissa} {mantissa}) {mantissa})")
    equal("%edi",f"(ite {small} (bvsub {exponent} #x00000001) {exponent})")
    prove("arbitrary normalization step")
    block(code,0x49ea8,"dec %r10\njne 49e70")

    # Resume with arbitrary normalized values. Only the specified recurrence
    # and public countdown are needed to connect this cut to its predecessor.
    forget(("r11","rbx","r10","-0x4(%rsp)"), "after_normalization")
    m.write("%r8d",mantissa,32)
    m.write("%edi",exponent,32)
    path(m,code,0x49ead,0x49ef1)
    odd = f"(= ((_ extract 0 0) {exponent}) #b1)"
    even = f"(ite {odd} (bvsub {exponent} #x00000001) {exponent})"
    adjusted = f"(ite {odd} (bvadd {mantissa} {mantissa}) {mantissa})"
    n = f"(bvshl {resize(adjusted,32,64)} {bv(23,64)})"
    equal("%r9",n,64)
    equal("%rbx",bv(1<<23,64),64)
    equal("%r14",bv(24,64),64)
    equal("%r8",bv(0,64),64)
    prove("radicand and initial search state")

    # r and bit remain below 2^24 from initialization, selection by OR,
    # and logical right shift. Thus the 32-bit native select loses no bits.
    r = resize(m.var("root",24),24,64)
    bit = resize(m.var("bit",24),24,64)
    m.write("%r8",r,64)
    m.write("%rbx",bit,64)
    body(0x49f00,0x49f0d,{"r15","r12"})
    candidate = f"(bvor {r} {bit})"
    square = f"(bvmul {candidate} {candidate})"
    equal("%r15",candidate,64)
    equal("%r12",square,64)
    prove("integer root candidate and square")
    square = m.var("candidate_square",64)
    m.write("%r12",square,64)
    body(0x49f0d,0x49f33,{"r15","rbp","r8","rbx","-0x4(%rsp)"})
    equal("%r8",f"(ite (bvule {square} {n}) {candidate} {r})",64)
    equal("%rbx",f"(bvlshr {bit} {bv(1,64)})",64)
    prove("arbitrary integer root search step")
    block(code,0x49f33,"dec %r14\njne 49f00")

    forget(("r15","r12","rbp","rbx","r14","-0x4(%rsp)"), "after_search")
    m.write("%r8",r,64)
    path(m,code,0x49f38,0x49f4d)
    # Ring normalization: (r+1)*r equals r*r+r over 64-bit words.
    # Every mathematical product here fits because r < 2^24.
    midpoint = f"(bvmul (bvadd {bv(1,64)} {r}) {r})"
    equal("%rdi",midpoint,64)
    equal("%r10d",even)
    prove("rounding midpoint and even exponent")
    # Abstract the proven midpoint identically on both sides. This avoids
    # bit-blasting the same 24-bit square in all downstream case splits.
    threshold = m.var("threshold",64)
    m.write("%rdi",threshold,64)
    path(m,code,0x49f4d,0x49ff1)
    low = resize(r,64,32)
    rounded = f"(ite (bvugt {n} {threshold}) (bvadd {low} #x00000001) {low})"
    biased = f"(bvadd (bvsdiv {even} #x00000002) #x0000007f)"
    encoded = f"(ite (= {rounded} #x01000000) (bvshl (bvadd {biased} #x00000001) #x00000017) (bvor (bvshl {biased} #x00000017) (bvand {rounded} #x007fffff)))"
    exception = f"(ite (and {invalid} (distinct {mag} #x00000000)) #x7fc00000 {x})"
    equal("xmm0",f"(ite {special} {exception} {encoded})")
    prove("rounded encoding and all exceptional results")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    cli.add_argument("--candidate-profile",choices=tuple(SUPERVISED_IMAGES))
    args = cli.parse_args()
    check(args.service,args.z3,args.candidate_profile)
