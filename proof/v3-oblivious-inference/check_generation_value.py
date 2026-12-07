"""Compose the native decoder reset, all bounded rounds and the fixed response."""
import argparse
from collections import defaultdict, deque
from pathlib import Path
import re
import subprocess

from check_cache import instructions
from check_layer_value import check as decoder_step
from check_prediction import check as prediction
from check_rounds import FAMILIES, check as round_flow, width
from check_sqrt import output
from check_token import checked as tokens
from check_wipe import block
from check_wire import check as wire
from compare_stack_wipe import relocations, symbols


def constructor(binary):
    code=instructions(binary,"7Decoder15from_bf16_bytes","T")
    block(code,0x46470,"""mov %rdi,%rax
cmp $0x470e0000,%rdx
jne 46498
lea -0x801(%r9),%rdx
cmp $0xfffffffffffff7ff,%rdx
ja 464a4""")
    if ((263-0x801) % (1<<64)) <= 0xfffffffffffff7ff:
        raise ValueError("invalid capacity branch")
    block(code,0x464a4,"""imul $0xe000,%r9,%rdx
cmp %rdx,%r8
jne 4654b
push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
lea 0x0(,%r8,4),%rdx
lea 0x5d96c(%rip),%r14
mov %rcx,%rdi
mov %rsi,%r15
xor %esi,%esi
mov %rax,%rbx
mov %r9,%r12
mov %r8,%r13
mov %rcx,%rbp
call *%r14
lea 0x68(%rbx),%rdi
mov $0x11000,%edx
xor %esi,%esi
call *%r14
mov %rbx,%rax
movq $0x2,(%rbx)
mov %r15,0x8(%rbx)
movq $0x470e0000,0x10(%rbx)
movq $0x1c,0x18(%rbx)
mov %r12,0x20(%rbx)
xorps %xmm0,%xmm0
movups %xmm0,0x28(%rbx)
movq $0x800,0x38(%rbx)
mov %rbp,0x40(%rbx)
mov %r13,0x48(%rbx)
movq $0x0,0x50(%rbx)
movb $0x1,0x58(%rbx)
mov %r12,0x60(%rbx)
add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    names=symbols(binary)
    if names[code[0x464c7][0]+0x5d96c]!="memset" or 0xe000!=28*2048:
        raise ValueError("different cache construction")
    session=instructions(binary,"LinuxPlatformNtNtCs3qf1mvFjcEF_17confined_boundary9lifecycle8Platform7session","t")
    block(session,0x1c212,"""cmp $0x25180,%rdx
jne 1c31b
mov 0x118(%rsp),%rsi
mov 0x120(%rsp),%rdx
mov 0x90(%rsp),%rbx
lea 0x11350(%rsp),%rdi
mov $0x107,%r9d
call *0x5ad99d(%rip)
mov 0x11350(%rsp),%r12
cmp $0xffffffffffffffff,%r12
je 1c31b
movups 0x11358(%rsp),%xmm0
movaps %xmm0,0x240(%rsp)
lea 0x11368(%rsp),%rsi
lea 0x2e8(%rsp),%rdi
mov $0x11050,%edx
call *0x5adc48(%rip)
mov %rbx,0x11338(%rsp)
movq $0x25180,0x11340(%rsp)
mov %r15,0x11348(%rsp)
mov %r12,0x2d0(%rsp)
movdqa 0x240(%rsp),%xmm0
movdqu %xmm0,0x2d8(%rsp)
call 18f00
test %al,%al
je 1c34f
lea 0x5a8566(%rip),%r8
lea 0x14(%rsp),%rdi
lea 0x168(%rsp),%rsi
lea 0x20(%rsp),%rdx
lea 0x2d0(%rsp),%r9
mov $0x1,%ecx
call 18350""")
    slots=relocations(binary)
    if (slots[session[0x1c245][0]+0x5ad99d]!=0x46470
            or names[slots[session[0x1c282][0]+0x5adc48]]!="memcpy"
            or "serve_model" not in names[0x18350]):
        raise ValueError("different producer construction call")
    fp_readback(binary, 0x18f00)


def fp_readback(binary, entry):
    fp=instructions(binary,"13nitro_service14fp_environment5valid","t")
    block(fp,entry,"""movl $0x0,-0x4(%rsp)
movw $0x0,-0x6(%rsp)
lea -0x4(%rsp),%rax
lea -0x6(%rsp),%rcx
stmxcsr (%rax)
fnstcw (%rcx)
mov -0x4(%rsp),%eax
and $0xffffffc0,%eax
cmp $0x1f80,%eax
sete %cl
movzwl -0x6(%rsp),%eax
cmp $0x37f,%eax
sete %al
and %cl,%al
ret""")


def memcpy_extents(binary, start, stop, lengths):
    names = symbols(binary)
    if names[start] != "memcpy" or names[stop] != "memmove":
        raise ValueError("different memcpy extent")
    asm = output("objdump", "-dw", f"--start-address={start}", f"--stop-address={stop}", binary)
    code = {}
    cursor = start
    for line in asm.splitlines():
        parts = line.strip().split("\t")
        if len(parts) != 3:
            continue
        pc = int(parts[0][:-1], 16)
        if pc != cursor:
            raise ValueError("incomplete memcpy disassembly")
        cursor += len(bytes.fromhex(parts[1]))
        code[pc] = cursor, " ".join(parts[2].split(" <")[0].split())
    end = block(code, start, f"""mov %rdi,%rax
cmp $0x8,%rdx
jb {start+0x1d:x}
test $0x7,%edi
je {start+0x1d:x}
movsb %ds:(%rsi),%es:(%rdi)
dec %rdx
test $0x7,%edi
jne {start+0x11:x}
mov %rdx,%rcx
shr $0x3,%rcx
rep movsq %ds:(%rsi),%es:(%rdi)
and $0x7,%edx
je {start+0x31:x}
movsb %ds:(%rsi),%es:(%rdi)
dec %edx
jne {start+0x2c:x}
ret""")
    if end != stop:
        raise ValueError("incomplete memcpy return")
    # Follow the checked assembly's alignment loop, REP count and tail
    # loop. The ABI clears DF and both ranges are valid without wraparound.
    for length in lengths:
        if not 0 <= length < 1 << 64:
            raise ValueError("invalid memcpy count")
        for alignment in range(8):
            remaining = length
            copied = []
            if remaining >= 8:
                while (alignment + len(copied)) % 8:
                    copied.append(len(copied))
                    remaining -= 1
            for _ in range(remaining >> 3):
                copied.extend(range(len(copied), len(copied)+8))
            for _ in range(remaining & 7):
                copied.append(len(copied))
            if copied != list(range(length)):
                raise ValueError("different copy extent")


def copies(binary):
    memcpy_extents(binary, 0xa3de3, 0xa3e15, (0x11050, 0x41c))
    if (0x11368-0x11350,0x2e8-0x2d0,0x11338-0x2d0)!=(24,24,24+0x11050):
        raise ValueError("producer copy fields overlap or leave a gap")


def forwarded(code,target,argument,result,slot,terminal_jump=None):
    """Track the producer pointer on every direct CFG path reaching target."""
    entry=min(code)
    predecessors=defaultdict(set)
    edges={}
    for pc,(nxt,asm) in code.items():
        op,_,args=asm.partition(" ")
        dest=[] if op in ("ret","ud2","jmp") or pc==target else [nxt]
        if op.startswith("j") and pc!=target:
            if args.startswith("*"):
                if pc!=terminal_jump or op!="jmp": raise ValueError("unknown indirect jump")
            else: dest.append(int(args,16))
        edges[pc]=dest
        for d in dest: predecessors[d].add(pc)
    live={target}
    queue=[target]
    while queue:
        for pred in predecessors[queue.pop()]-live:
            live.add(pred)
            queue.append(pred)
    if entry not in live: raise ValueError("missing handler path")
    states={entry:(0,{argument})}
    queue=deque([entry])
    while queue:
        pc=queue.popleft()
        if pc==target: continue
        sp,old=states[pc]
        known=set(old)
        op,_,args=code[pc][1].partition(" ")
        operands=re.split(r",(?![^()]*\))",args)
        src,dst=operands[0],operands[-1]
        def family(x):
            return FAMILIES.get(x[1:]) if x.startswith("%") else None
        def address(x):
            m=re.fullmatch(r"(-?0x[0-9a-f]+)?\(%rsp\)",x)
            return sp+int(m[1] or "0",16) if m else None
        def store(off,size,copied):
            if off is not None and off<slot+8 and slot<off+size:
                known.discard("slot")
                if off==slot and size==8 and copied: known.add("slot")
        if op=="push":
            sp-=8
            store(sp,8,family(src) in old)
        elif op=="pop":
            known.discard(family(dst))
            sp+=8
        elif dst=="%rsp" and op in ("sub","add") and src.startswith("$"):
            sp+=(1 if op=="add" else -1)*int(src[1:],0)
        elif op=="call":
            known.difference_update(("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"))
        elif op.startswith(("j","cmp","test","nop")) or op in ("cs","data16"):
            pass
        elif op=="mul" and re.fullmatch(r"%r(?:[a-z]+|[0-9]+)",args):
            known.difference_update(("rax","rdx"))
        elif op=="xchg" and args=="%ax,%ax":
            pass
        else:
            if op not in ("add","and","bswap","dec","inc","lea","mov","movabs","movaps",
                          "movb","movdqa","movdqu","movl","movq","movups","movw","movzbl","sub","xor","xorps",
                          "setae","setb","sete"):
                raise ValueError("unclassified handler operation "+code[pc][1])
            destreg=family(dst)
            if destreg=="rsp": raise ValueError("unexpected stack pointer update")
            if destreg:
                known.discard(destreg)
                if op=="mov" and width(dst)==8 and (family(src) in old or
                        (address(src)==slot and "slot" in old)):
                    known.add(destreg)
            if "(" in dst and not destreg:
                off=address(dst)
                if off is None and "%rsp" in dst:
                    raise ValueError("indexed caller-frame write")
                if off is not None:
                    size=(width(src) if family(src) else
                          16 if src.startswith("%xmm") else
                          {"movb":1,"movw":2,"movl":4,"movq":8}.get(op,16))
                    store(off,size,op=="mov" and family(src) in old)
        for d in edges[pc]:
            if d not in live: continue
            if d in states:
                oldsp,prior=states[d]
                if sp!=oldsp: raise ValueError("inconsistent caller frame")
                joined=prior & known
                if joined==prior: continue
            else: joined=known
            states[d]=(sp,joined)
            queue.append(d)
    if result not in states[target][1]:
        raise ValueError("producer pointer lost before call")


def service_calls(binary):
    names=symbols(binary)
    protocol=instructions(binary,names[0x18350],"t")
    handler=instructions(binary,names[0x13a20],"t")
    block(protocol,0x18aa5,"call 13a20")
    block(protocol,0x185ed,"jmp *0x5b0dc5(%rip)")
    if not names[relocations(binary)[protocol[0x185ed][0]+0x5b0dc5]].endswith("8protocol6failed"):
        raise ValueError("different failure tail call")
    forwarded(protocol,0x18aa5,"r9","rdx",8-0x978-48,0x185ed)
    forwarded(handler,0x14354,"rdx","rdi",0x28-0x7d8-48)
    block(handler,0x142b7,"""cmp $0x9,%rbx
jb 14486
cmp 0x820(%rsp),%rbx
ja 14486
lea -0xa(%r15),%rdx
mov 0x828(%rsp),%rax
lea 0xa(%rax),%rdi
cmp $0x10,%rdx
mov %r14,0x10(%rsp)
mov %r12d,(%rsp)
jne 1436b
cmp $0x425,%rbx
jne 1436b
mov 0x818(%rsp),%r14
lea 0x9(%r14),%rsi
xorps %xmm0,%xmm0
movaps %xmm0,0x580(%rsp)
lea 0x160(%rsp),%r15
mov $0x41c,%edx
mov %rdi,%r12
mov %r15,%rdi
call *0x5b5ba9(%rip)
mov 0x28(%rsp),%rdi
mov 0x11068(%rdi),%rsi
mov 0x11070(%rdi),%rdx
lea 0x11078(%rdi),%r9
lea 0x580(%rsp),%r8
mov %r15,%rcx
mov 0x830(%rsp),%r15
call 11ea0
movaps 0x580(%rsp),%xmm0
movups %xmm0,(%r12)""")
    if names[relocations(binary)[handler[0x14321][0]+0x5b5ba9]]!="memcpy":
        raise ValueError("different request copy")


def frame(code):
    # check_wipe verifies the exact entry/exit resets. check_prediction
    # verifies argument saves, the initial zero fields, and the update.
    block(code,0x4a17f,"""xor %ebx,%ebx
mov $0x0,%esi
cmp $0x105,%rbp
je 4a197
mov 0x20(%rsp),%rax
mov (%rax,%rbp,4),%esi""")
    block(code,0x4a1e5,"""mov 0x28(%rsp),%rdi
mov %r14,%rdx
mov %r15,%rcx
call *0x57f8d2(%rip)""")
    # Exclude writes to any input, pointer, count or cleanup slot; retain
    # disjoint private spills at their actual emitted widths. A decoder
    # call inherits the ABI and writes only its own buffers and frame.
    writable={(8,4),(12,4),(24,8),(72,8),(80,8)}
    for pc,(end,asm) in code.items():
        if not 0x4a120<=pc<0x4a2dd: continue
        op,_,args=asm.partition(" ")
        if op.startswith("j") or op in ("cmp","test","nop","call"): continue
        src,dst=re.split(r",(?![^()]*\))",args)[0],args.rsplit(",",1)[-1]
        if dst.startswith("%"):
            if FAMILIES[dst[1:]]=="r12" and pc not in (0x4a1be,0x4a1c2):
                raise ValueError("lost feedback mask")
            if FAMILIES[dst[1:]] in ("rbp","r14","r15","rsp") and (pc,asm)!=(0x4a120,"inc %rbp"):
                raise ValueError("lost loop counter, logit buffer or frame")
        elif "(" in dst:
            match=re.fullmatch(r"0x([0-9a-f]+)\(%rsp\)",dst)
            if not match or not src.startswith("%") or (int(match[1],16),width(src)) not in writable:
                raise ValueError("unexpected generation frame write "+asm)
        else:
            raise ValueError("unknown generation destination "+asm)


def prefix(z3):
    # Use a common abstract source decoder step on the two histories. The
    # native value theorem supplies that substitution for each valid call.
    # cache, scores and choice are opaque; no probability or agreement of
    # dummy logits is assumed. The reference prefix recursion is unfolded
    # only at i and i+1 for the induction step.
    script="""(set-logic QF_UFLIA)
(declare-sort Cache 0)(declare-sort Scores 0)
(declare-const i Int)(declare-const used Int)(declare-const raw Int)
(declare-const actual Cache)(declare-const ref Cache)
(declare-fun advance (Cache Int Int) Cache)(declare-fun logits (Cache Int Int) Scores)
(declare-fun choose (Scores) Int)(declare-fun finite (Scores) Bool)
(declare-const promptScores Scores)(declare-const first Int)(declare-const ok Bool)
(assert (and (<= 0 i 261)(<= 1 used 261)(<= 0 raw 151935)(<= 0 first 151935)))
(assert (=> (<= i used) (= actual ref)))
(assert (=> (= i used) (and (= ok (finite promptScores))
                            (=> ok (= first (choose promptScores))))))
(define-fun feedback () Bool (and (= i used) ok (distinct first 151643) (distinct first 151645)))
(define-fun token () Int (ite (< i used) raw (ite feedback first 0)))
(define-fun genuineFirst () Bool (= (+ i 1) used))
(define-fun predictScores () Scores (logits actual i token))
(define-fun expectedNext () Scores (logits ref used (choose promptScores)))
(assert (=> genuineFirst (= promptScores (logits ref i raw))))
(check-sat)
(assert (not (and
 (=> (= i 261) (>= i used))
 (<= 0 token 151935) (< i 263)
 (= (+ (* i 28 2048) (* 28 2048)) (* (+ i 1) 28 2048))
 (<= (* (+ i 1) 28 2048) (* 263 28 2048))
 (=> (< i used) (= (advance actual i token) (advance ref i raw)))
 (=> genuineFirst (= predictScores promptScores))
 (=> feedback (= predictScores expectedNext))
 (=> (and (>= i used) (not feedback)) (= token 0))
 (= (= (+ i 1) 262) (= i 261)) )))
(check-sat)"""
    result=subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    if result.stdout.splitlines()!=["sat","unsat"]:
        raise ValueError("round prefix induction failed: "+result.stdout)


def check(original,revised,z3):
    decoder_step(original,revised,z3)
    constructor(revised)
    copies(revised)
    service_calls(revised)
    wire(original)
    tokens(original,z3)
    prediction(original,z3)
    round_flow(original)
    frame(instructions(original,"9v3_decode8generate","T"))
    prefix(z3)
    print("constructor, generator reset, 262 decoder calls, prediction and fixed reply composed")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original",type=Path)
    cli.add_argument("revised",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.original,args.revised,args.z3)
