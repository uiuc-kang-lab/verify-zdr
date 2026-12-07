"""Check the private V3 reply parser and its bounded client release path."""
import argparse
import copy
from pathlib import Path
import re
import struct
import subprocess

from check_cache import instructions
from check_client_close import check as close
from check_rounds import width
from check_token import Lift, bv
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols


def solve(z3,script,expected):
    p=subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    if p.stdout.splitlines()!=expected:
        raise ValueError("client reply proof failed: "+p.stdout)


def parser(code,z3):
    m=Lift()
    def rev(x):
        octets=[f"((_ extract {i+7} {i}) {x})" for i in range(0,32,8)]
        return f"(concat {octets[0]} (concat {octets[1]} (concat {octets[2]} {octets[3]})))"
    words=[m.var(name,32) for name in ("tag","count","first","second")]
    source=m.var("source")
    out=m.var("out")
    m.write("%rsi",source,64)
    m.write("%rdi",out,64)
    fields=["(%rsi)","0x4(%rsi)","0x8(%rsi)","0xc(%rsi)"]
    for field,x in zip(fields,words): m.write(field,rev(x),32)
    eos="(or (= first (_ bv151643 32)) (= first (_ bv151645 32)))"
    valid=f"""(and (= tag #x56334131) (bvult first (_ bv151936 32)) (bvult second (_ bv151936 32))
        (or (and (= count #x00000001) {eos} (= second #x00000000))
            (and (= count #x00000002) (not {eos}))))"""
    pending=[(min(code),m,[],None)]
    visited=set()
    while pending:
        pc,m,conditions,flags=pending.pop()
        while True:
            visited.add(pc)
            nxt,asm=code[pc]
            op,_,args=asm.partition(" ")
            if op=="ret":
                tag=m.read("(%rax)",64)
                pair=m.read("0x8(%rax)",64)
                count=m.read("0x10(%rax)",64)
                m.checks.extend([f"(= {m.read('%rax',64)} out)",f"(= {tag} (ite {valid} (_ bv1 64) (_ bv0 64)))",
                                 f"(=> {valid} (and (= {pair} (concat second first)) (= {count} ((_ zero_extend 32) count))))"])
                script="\n".join(m.lines+[f"(assert {pred})" for pred in conditions]+
                                 ["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])
                solve(z3,script,["sat","unsat"])
                break
            if op in ("je","jne","ja"):
                eq,below=flags
                cond={"je":eq,"jne":f"(not {eq})","ja":f"(not (or {eq} {below}))"}[op]
                pending.append((int(args,16),copy.deepcopy(m),conditions+[cond],flags))
                conditions=conditions+[f"(not {cond})"]
            elif op=="jmp":
                nxt=int(args,16)
            else:
                p=re.split(r",(?![^()]*\))",args)
                src,dst=p[0],p[-1]
                for operand in p:
                    if "(" not in operand or op=="lea": continue
                    if operand in fields:
                        m.checks.append(f"(= {m.read('%rsi',64)} source)")
                    elif operand in ("(%rax)","0x8(%rax)","0x10(%rax)") and op=="mov" and operand==dst:
                        m.checks.append(f"(= {m.read('%rax',64)} out)")
                    else: raise ValueError("unknown reply memory access "+asm)
                n=32 if op=="cmpl" else next(8*width(x) for x in reversed(p) if x.startswith("%"))
                if op in ("cmp","cmpl","test"):
                    a,b=m.read(src,n),m.read(dst,n)
                    flags=((f"(= {a} {b})",f"(bvult {b} {a})") if op!="test"
                           else (f"(= (bvand {a} {b}) {bv(0,n)})","false"))
                elif op=="sete":
                    m.write(dst,f"(ite {flags[0]} #x01 #x00)",8)
                elif op=="shl":
                    if src!="$0x20" or n!=64: raise ValueError("unexpected shift")
                    m.write(dst,f"(bvshl {m.read(dst,n)} {bv(32,n)})",n)
                    flags=None
                elif op in ("bswap","lea","mov","xor","or"):
                    m.block(code,pc,nxt)
                    if op in ("xor","or"): flags=(f"(= {m.read(dst,n)} {bv(0,n)})","false")
                else: raise ValueError("unknown reply instruction "+asm)
            pc=nxt
    if visited!=set(code): raise ValueError("reply parser has uncovered code")


def caller(client):
    code=instructions(client,"12nitro_client4main","t")
    names,slots=symbols(client),relocations(client)
    def resolved(pc,disp,suffix):
        dest=slots[code[pc][0]+disp]
        if not names[dest].endswith(suffix): raise ValueError("different helper at "+hex(pc))
    block(code,0x5b0dfb,"""mov 0xa0(%rsp),%rax
mov 0xa8(%rsp),%rbp
cmp $0xffffffffffffffff,%rax
je 5b0e80
movups 0xb0(%rsp),%xmm0
movups %xmm0,0x80(%rsp)
mov %rax,0x70(%rsp)
mov %rbp,0x78(%rsp)
xor %eax,%eax
movb $0x0,0x210(%rsp,%rax,1)
movb $0x0,0x211(%rsp,%rax,1)
movb $0x0,0x212(%rsp,%rax,1)
movb $0x0,0x213(%rsp,%rax,1)
add $0x4,%rax
cmp $0x41c,%rax
jne 5b0e2d
cmpb $0x0,0x88(%rsp)
je 5b0eca""")
    body=instructions(client,"8Response4body","T")
    block(body,0x8444d0,"""mov 0x10(%rdi),%rdx
cmp $0xa,%rdx
jb 8444e7
mov 0x8(%rdi),%rax
add $0xfffffffffffffff6,%rdx
add $0xa,%rax
ret""")
    block(code,0x5b0eca,"""lea 0x70(%rsp),%rdi
call *0x426b1b(%rip)
cmp $0x10,%rdx
jne 5b0f83
lea 0x210(%rsp),%rdi
mov %rax,%rsi
call *0x426b08(%rip)
cmpb $0x0,0x210(%rsp)
je 5b0f95
mov 0x218(%rsp),%rax
mov 0x220(%rsp),%r12
mov %rax,0x20(%rsp)
lea 0x210(%rsp),%rdi
mov $0x400,%edx
xor %esi,%esi
call *0x427b00(%rip)
cmp $0x3,%r12
jae 5b1119
lea 0x90(%rsp),%rdi
lea 0x20(%rsp),%rsi
lea 0x210(%rsp),%rcx
mov $0x400,%r8d
mov %r12,%rdx
mov $0x1,%r9d
call *0x426aa4(%rip)
cmpb $0x1,0x90(%rsp)
jne 5b0fce""")
    block(code,0x5b0fce,"""mov 0x98(%rsp),%rax
cmp $0x401,%rax
jae 5b1130
lea 0x210(%rsp),%rsi
xor %edi,%edi
mov %rax,%rdx
call 5aef80""")
    resolved(0x5b0ecf,0x426b1b,"8Response4body")
    resolved(0x5b0eea,0x426b08,"7v3_wire12decode_reply")
    resolved(0x5b0f56,0x426aa4,"15verified_decode6decode")
    resolved(0x5b0fc8,0x426a42,"7process4exit")
    # Follow both outcomes of every cleanup branch. The error reporter's
    # final call to process::exit is nonreturning.
    pending=[0x5b0e80,0x5b0e63,0x5b0f83,0x5b0f95,0x5b0f66]
    seen=set()
    while pending:
        pc=pending.pop()
        if pc in seen: continue
        seen.add(pc)
        nxt,asm=code[pc]
        if pc==0x5b0fc8 or asm in ("ret","ud2"): continue
        op,_,args=asm.partition(" ")
        if op=="call" and args=="5aef80":
            raise ValueError("rejected reply reaches private output")
        if op!="jmp": pending.append(nxt)
        if op.startswith("j"): pending.append(int(args,16))
    if "16release_response" not in names[0x5aef80]:
        raise ValueError("incorrect private output target")


def tables(client,z3):
    code=instructions(client,"11TextDecoder4push","T")
    block(code,0x5c1433,"""lea -0x2505b(%r13),%eax
cmp $0xe,%eax
setb %al
test %bpl,%al
je 5c1452
movq $0x0,0x8(%rbx)
movb $0x0,(%rbx)
jmp 5c1494
cmp $0x25074,%r13d
ja 5c1480
mov %r13d,%eax
lea -0x2bd9b5(%rip),%rdx
mov (%rdx,%rax,4),%ecx
mov 0x4(%rdx,%rax,4),%edx
cmp %ecx,%edx
setb %al
cmp $0xee5b6,%edx
setae %sil
or %al,%sil
je 5c14a6
movl $0x0,0x8(%r15)
movq $0x0,(%r15)
movw $0x301,(%rbx)""")
    block(code,0x5c14c0,"lea -0x22983f(%rip),%r8")
    block(code,0x5c14e7,"lea (%rcx,%r13,1),%rsi\nmovzbl (%r8,%rsi,1),%esi")
    base,data=rodata(client)
    root=Path(__file__).resolve().parents[2]/"models/tokenizer"
    arrays=[]
    for pc,disp,name in ((0x5c145e,-0x2bd9b5,"offsets.bin"),(0x5c14c0,-0x22983f,"bytes.bin")):
        original=(root/name).read_bytes()
        off=code[pc][0]+disp-base
        if off<0 or data[off:off+len(original)]!=original:
            raise ValueError("different tokenizer table "+name)
        arrays.append(original)
    offsets=struct.unpack("<151670I",arrays[0])
    if offsets[0]!=0 or offsets[-1]!=len(arrays[1]) or any(a>b for a,b in zip(offsets,offsets[1:])):
        raise ValueError("invalid token slice")
    # At token boundaries reserve three bytes for the eventual repair of
    # any unfinished scalar. ASCII costs one byte, other bytes at most three.
    # "continuation" may overapproximate the actual UTF-8 continuation test.
    solve(z3,"""(set-logic QF_LIA)
(declare-const pending Int)(declare-const needed Int)(declare-const width Int)
(declare-const continuation Bool)(declare-const ascii Bool)
(assert (and (<= 0 pending 3)(< pending needed)(<= needed 4)(<= 0 width 4)
             (= ascii (= width 1))(=> continuation (not ascii))))
(define-fun continuing () Bool (and (> pending 0) continuation))
(define-fun complete () Bool (= (+ pending 1) needed))
(define-fun remaining () Int (ite continuing (ite complete 0 (+ pending 1)) (ite (> width 1) 1 0)))
(define-fun emitted () Int (ite continuing (ite complete needed 0)
 (+ (ite (> pending 0) 3 0) (ite (= width 1) 1 (ite (= width 0) 3 0)))))
(define-fun reserve ((n Int)) Int (ite (> n 0) 3 0))
(check-sat)
(assert (> (+ emitted (reserve remaining)) (+ (reserve pending) (ite ascii 1 3))))
(check-sat)""",["sat","unsat"])
    for token,(start,end) in enumerate(zip(offsets,offsets[1:])):
        piece=arrays[1][start:end]
        if sum(1 if byte < 128 else 3 for byte in piece) <= 128:
            continue
        # Each em dash starts with a lead (never a continuation), then
        # completes a scalar. The first lead settles any incoming reserve.
        if piece != bytes.fromhex("e2 80 94") * 16:
            raise ValueError(f"unproved token cost for {token}")
    witness=56940
    if arrays[1][offsets[witness]:offsets[witness+1]] != b" " * 128:
        raise ValueError("missing two-token 256-byte witness")



def stdout(client,z3):
    names,slots=symbols(client),relocations(client)
    code=instructions(client,names[0x5aef80],"t")
    block(code,0x5aef80,"test %dil,%dil\nje 5aef9c")
    block(code,0x5aef9c,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x28,%rsp
mov %rdx,%rbx
mov %rsi,%r12
call *0x428922(%rip)
movl $0x1,0xc(%rsp)
lea 0x10(%rsp),%rdi
lea 0xc(%rsp),%rsi
call *0x428912(%rip)
cmpb $0x0,0x10(%rsp)
je 5aefdf
mov 0x18(%rsp),%rax
jmp 5af0f3
mov 0x14(%rsp),%eax
mov %eax,0x8(%rsp)
test %rbx,%rbx
je 5af0e1
lea 0x8(%rsp),%r15
mov 0x4288ec(%rip),%r14
xor %ebp,%ebp
mov %r12,0x20(%rsp)
jmp 5af01e""")
    block(code,0x5af010,"""mov 0x20(%rsp),%r12
cmp %rbx,%rbp
jae 5af0e1
mov %rbx,%r13
sub %rbp,%r13
lea (%r12,%rbp,1),%rsi
mov %r15,%rdi
mov %r13,%rdx
call *%r14
cmp $0x1,%rax
jne 5af060
mov %edx,%r12d
and $0x3,%r12d
lea -0x51e035(%rip),%rcx
movslq (%rcx,%r12,4),%rax
add %rcx,%rax
jmp *%rax""")
    block(code,0x5af060,"""cmp %rdx,%r13
jb 5af102
test %rdx,%rdx
je 5af11e
add %rdx,%rbp
cmp %rbx,%rbp
jb 5af01e
jmp 5af0e1""")
    base,data=rodata(client)
    if tuple(0x91010+i for i in struct.unpack_from("<4i",data,0x91010-base))!=(
            0x5af04e,0x5af0a5,0x5af07c,0x5af09c):
        raise ValueError("different I/O error dispatch")
    # File::write constructs an OS error tagged 2. Only that variant
    # reaches this loop for a failed libc write.
    block(code,0x5af07c,"""mov %rdx,%r13
shr $0x20,%r13
mov %rdx,%r15
call *0x42881c(%rip)
mov %r13d,%edi
call *0x8(%rax)
mov %r15,%rdx
lea 0x8(%rsp),%r15
jmp 5af0a9""")
    block(code,0x5af0a9,"""cmp $0x23,%al
jne 5af0e3
lea -0x2(%r12),%eax
cmp $0x2,%eax
jb 5af010""")
    block(code,0x5af0e1,"""xor %edx,%edx
mov 0x8(%rsp),%edi
mov %rdx,%rbx
call *0x4287d0(%rip)
mov %rbx,%rax""")
    block(code,0x5af102,"""lea -0x50248c(%rip),%rsi
mov $0x21,%edx
mov $0x15,%edi
call *0x42879f(%rip)
mov %rax,%rdx
jmp 5af0e3
movabs $0x1700000003,%rdx
jmp 5af0e3""")
    for slot,suffix in ((0x9d78d8,"6stdout"),(0x9d78e0,"18try_clone_to_owned"),
                        (0x9d78e8,"5Write5write"),(0x9d7fb0,"write"),
                        (0x9d7f90,"__errno_location"),(0x9d80b8,"__libc_fcntl64"),
                        (0x9d78c0,"__libc_close"),(0x9d78a8,"16get_os_functions")):
        if not names[slots[slot]].endswith(suffix): raise ValueError("different output helper")
    clone=instructions(client,names[slots[0x9d78e0]],"T")
    block(clone,0x875197,"""mov %rdi,%rbx
mov (%rsi),%edi
xor %r14d,%r14d
mov $0x406,%esi
mov $0x3,%edx
xor %eax,%eax
call *0x162f07(%rip)
cmp $0xffffffff,%eax
je 8751bb
mov %eax,0x4(%rbx)
jmp 8751ec""")
    block(clone,0x8751ec,"mov %r14d,(%rbx)")
    write=instructions(client,names[slots[0x9d78e8]],"T")
    block(write,0x88b327,"""mov (%rdi),%edi
call *0x14cc81(%rip)
mov %rax,%rbx
mov %rax,%rdx
cmp $0xffffffffffffffff,%rax
jne 88b362
call *0x14cc4f(%rip)
movslq (%rax),%rdx
mov 0x14d0d5(%rip),%rax
mov (%rax),%rax
lea 0x145afb(%rip),%rcx
cmp %rcx,%rax
jne 88b370
shl $0x20,%rdx
or $0x2,%rdx
xor %eax,%eax
cmp $0xffffffffffffffff,%rbx
sete %al""")
    block(write,0x88b370,"""lea 0x145ad9(%rip),%rdi
mov %rdx,%r14
call *0x14d0a8(%rip)
mov %r14,%rdx
jmp 88b35a""")
    os_table=0x9d0e50
    classify=instructions(client,names[slots[os_table+8]],"t")
    block(classify,0x887240,"""dec %edi
mov $0x2b,%al
cmp $0x79,%edi
ja 887256
mov %edi,%eax
lea -0x37b361(%rip),%rcx
movzbl (%rax,%rcx,1),%eax
ret""")
    off=classify[0x88724b][0]-0x37b361-base
    if [i+1 for i in range(122) if data[off+i]==0x23]!=[4]:
        raise ValueError("unexpected retry errno")
    getter=instructions(client,names[slots[0x9d78a8]],"T")
    block(getter,0x95e660,"mov 0x79db9(%rip),%rax\nmov (%rax),%rax\nret")
    solve(z3,"""(set-logic QF_BV)
(declare-const n (_ BitVec 64))(declare-const sent (_ BitVec 64))(declare-const wrote (_ BitVec 64))
(assert (and (bvule n (_ bv1024 64)) (bvult sent n)))
(define-fun left () (_ BitVec 64) (bvsub n sent))
(define-fun next () (_ BitVec 64) (bvadd sent wrote))
(assert (and (bvugt wrote (_ bv0 64)) (bvule wrote left)))
(check-sat)
(assert (not (and (bvugt next sent) (bvule next n) (= (= next n) (= wrote left))
  (= (bvsub n next) (bvsub left wrote)))))
(check-sat)""",["sat","unsat"])


def check(client,z3):
    close(client)
    parser(instructions(client,"7v3_wire12decode_reply","T"),z3)
    caller(client)
    tables(client,z3)
    stdout(client,z3)
    print("all 128-bit replies classified, token tables bound, and private decode/output arguments checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.client,args.z3)
