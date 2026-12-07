"""Prove that the native attention guards admit the bounded V3 cache shape."""
from collections import Counter
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

from check_embedding import SERVICE
from check_rounds import width
from check_attention import VOLATILE
from check_sqrt import disassemble
from check_token import Lift, bv, resize
from check_cache import instructions
from check_wipe import block
from compare_stack_wipe import relocations, symbols


def guards(machine, code, start, end, taken, sites):
    """Lift the block and record the expected outcome of each conditional jump."""
    pc = start
    equal = below = overflow = None
    while pc != end:
        nxt, asm = code[pc]
        op, args = asm.split(maxsplit=1)
        operands = re.split(r",(?![^()]*\))", args.split("#",1)[0].split(" <",1)[0].strip())
        src, dst = operands[0], operands[-1]
        n = next((8*width(x) for x in reversed(operands) if x.startswith("%") and not x.startswith("%xmm")),
                 8 if op == "testb" else 64)
        if op in ("mov","movq","movabs"):
            machine.write(dst, machine.read(src,n), n)
        elif op == "lea":
            address = re.fullmatch(r"(-?0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),([1248]))?\)",src)
            if address is None:
                raise ValueError("unclassified LEA: "+asm)
            offset,base,index,scale = address.groups()
            value = bv(nxt,n) if base == "%rip" else machine.read(base,n)
            if index:
                value = f"(bvadd {value} (bvmul {machine.read(index,n)} {bv(int(scale),n)}))"
            machine.write(dst,f"(bvadd {value} {bv(int(offset or '0',16),n)})",n)
        elif op == "movss" and pc in (0x49477,0x4974d) and dst == "%xmm0":
            pass  # The read-only sqrt operand does not write integer state.
        elif op == "call" and pc == 0x494bc and src == "*%rax":
            machine.checks.append(f"(= {machine.read('%rax',64)} {bv(0x49db0,64)})")
            for register in VOLATILE:
                machine.state.pop(register,None)
            equal = below = overflow = None
        elif op in ("cmp","testb","test"):
            a,b = machine.read(dst,n),machine.read(src,n)
            equal = f"(= {a} {b})" if op == "cmp" else f"(= (bvand {a} {b}) {bv(0,n)})"
            below = f"(bvult {a} {b})" if op == "cmp" else "false"
            overflow = None
        elif op in ("mul","mulq"):
            product = f"(bvmul {resize(machine.read('%rax',64),64,128)} {resize(machine.read(src,64),64,128)})"
            machine.write("%rax",f"((_ extract 63 0) {product})",64)
            machine.write("%rdx",f"((_ extract 127 64) {product})",64)
            overflow = below = f"(distinct {machine.read('%rdx',64)} {bv(0,64)})"
            equal = None
        elif op in ("add","and","shl","or","inc","xor","sub","shr","imul","addq"):
            a,b = machine.read(dst,n),machine.read(src,n)
            operator = {"add":"bvadd","and":"bvand","shl":"bvshl","or":"bvor","inc":"bvadd","xor":"bvxor","sub":"bvsub","shr":"bvlshr","imul":"bvmul","addq":"bvadd"}[op]
            if op == "inc": b = bv(1,n)
            machine.write(dst,f"({operator} {a} {b})",n)
            result = machine.read(dst,n)
            below = f"(bvult {result} {a})" if op == "add" else None
            equal = f"(= {result} {bv(0,n)})"
            overflow = None
        elif op in ("setb","seta","jb","ja","jae","je","jne","jo"):
            if op in ("jb","setb"): condition = below
            elif op in ("ja","seta") and equal and below: condition = f"(not (or {equal} {below}))"
            elif op == "jae" and below: condition = f"(not {below})"
            elif op == "je": condition = equal
            elif op == "jne" and equal: condition = f"(not {equal})"
            elif op == "jo": condition = overflow
            else: condition = None
            if condition is None:
                raise ValueError(f"undefined flags at {pc:x}")
            if op.startswith("set"):
                machine.write(dst,f"(ite {condition} #x01 #x00)",8)
            else:
                sites.add(pc)
                machine.checks.append(f"(= {condition} {taken.get(pc,'false')})")
        else:
            raise ValueError("unclassified guard instruction "+asm)
        pc = nxt


def check_frame(code):
    """Ensure the named local slots in the lift represent disjoint byte intervals."""
    occupied = {}
    for pc,(end,instruction) in code.items():
        if not 0x493a1 <= pc < 0x49bb6:
            continue
        op,args = instruction.split(maxsplit=1)
        if op in ("lea","nopl"): continue
        operands = re.split(r",(?![^()]*\))",args)
        for operand in operands:
            if "%rsp" not in operand:
                continue
            slot = re.fullmatch(r"0x([a-f0-9]+)\(%rsp\)",operand)
            if slot is None:
                raise ValueError("unexpected indexed stack access")
            offset = int(slot[1],16)
            if op == "movaps": size = 16
            elif op in ("movss","subss"): size = 4
            else:
                size = next((width(x) for x in operands if x.startswith("%")),8)
            if offset+size > 0xc8 and (offset not in (0x100,0x108,0x110) or size != 8):
                raise ValueError("access outside locals and incoming arguments")
            for byte in range(offset,offset+size):
                if occupied.setdefault(byte,(offset,size)) != (offset,size):
                    raise ValueError("overlapping attention stack slots")


def weighted_vectors(code, integer_image=False, *, enrolled=False):
    """Follow the unrolled update, treating a packed group as four matching lanes."""
    cache_pair = "%rdi,%rax"
    if enrolled:
        start, end = 0x532da, 0x53680
        score_base, output, cache_pair = "%rdx", "%rdx,%rbp", "%r10,%rax"
        reloads = {0x532f4:"mov 0xf8(%rsp),%rdx"}
    elif integer_image:
        start, end = 0x4944c, 0x497d8
        score_base, output = "%r12", "%rsi,%rdx"
        reloads = {0x49465:"mov 0x58(%rsp),%rdx", 0x4946a:"mov 0xe8(%rsp),%rsi"}
    else:
        start, end = 0x497b1, 0x49b77
        score_base, output = "%rdx", "%rdx,%r14"
        reloads = {0x497c9:"mov 0x108(%rsp),%rdx"}
    pc = block(code,start,f"movss ({score_base},%rcx,4),%xmm5\nshufps $0x0,%xmm5,%xmm5")
    simd = {"%xmm5":"score"}
    outputs = {i:("previous",i) for i in range(0,512,16)}
    accesses = Counter()
    pending = dict(reloads)
    while pc != end:
        here = pc
        pc, instruction = code[pc]
        if here in pending:
            if pending.pop(here) != instruction:
                raise ValueError("unexpected output pointer reload")
            continue
        op,args = instruction.split()
        src,dst = re.split(r",(?![^()]*\))",args)
        if op in ("addps","mulps"):
            simd[dst] = (op,simd[dst],simd[src])
            continue
        if op != "movups":
            raise ValueError("unexpected weighted-value instruction")
        load = dst.startswith("%xmm")
        memory = src if load else dst
        match = re.fullmatch(rf"(0x[0-9a-f]+)?\(({cache_pair}|{output}),4\)",memory)
        if match is None:
            raise ValueError("unexpected weighted-value address")
        offset = int(match[1] or "0",16)
        cache = match[2] == cache_pair
        if not cache and pending:
            raise ValueError("output access before pointer reload")
        accesses[cache,load,offset] += 1
        if load:
            simd[dst] = ("value",offset) if cache else outputs[offset]
        elif cache:
            raise ValueError("store to cache")
        else:
            outputs[offset] = simd[src]
    expected = Counter((cache,load,i) for cache,load in
                       ((True,True),(False,True),(False,False)) for i in range(0,512,16))
    if accesses != expected:
        raise ValueError("incorrect packed load/store coverage")
    for i,result in outputs.items():
        product = ("mulps",("value",i),"score")
        summands = (("previous",i),product) if i < 32 else (product,("previous",i))
        if result != ("addps",*summands):
            raise ValueError(f"incorrect weighted-value lane update at {i}: {result}")


def check(path, z3, missing_record=False):
    if hashlib.sha256(path.read_bytes()).hexdigest() != SERVICE:
        raise ValueError("unexpected service identity")
    _,_,code = disassemble(path,"17decoder_attention3run")
    m = Lift()
    position,layer,head,token = (m.var(name) for name in ("position","layer","head","token"))
    for var,limit in ((position,262),(layer,28),(head,16)):
        m.lines.append(f"(assert (bvult {var} {bv(limit,64)}))")
    m.lines.append(f"(assert (bvule {token} {position}))")
    used = f"(bvmul {bv(2048,64)} (bvadd (bvmul {position} {bv(28,64)}) {layer}))"
    if not missing_record:
        used = f"(bvadd {used} {bv(2048,64)})"
    capacity = 263*28*2048

    sites = set()

    def at(start,end,inputs,taken=None):
        m.state.clear()
        for location,value in inputs.items():
            m.write(location,bv(value,64) if isinstance(value,int) else value,64)
        guards(m,code,start,end,taken or {},sites)

    normalized = instructions(path,"17decoder_attention3run","T")
    check_frame(normalized)
    names,slots = symbols(path),relocations(path)
    for pc,displacement,name in ((0x49686,0x5804a4,"12native_float3exp"),
                                 (0x49713,0x57fdb7,"memset")):
        if not names[slots[code[pc][0]+displacement]].endswith(name):
            raise ValueError("unexpected attention helper")
    block(normalized,0x49390,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0xc8,%rsp""")
    # Six pushes and the local frame put incoming stack arguments 7..9
    # at offsets 0x100, 0x108, 0x110. Pointers are arbitrary bitvectors.
    query,scores,out,cache = (m.var(name) for name in ("query","scores","out","cache"))
    at(0x493a1,0x494a9,{"%rdx":position,"%rsi":layer,"%rcx":query,"%r8":2048,
                         "%r9":scores,"0x100(%rsp)":2048,"0x108(%rsp)":out,
                         "0x110(%rsp)":2048,"(%rdi)":28,"0x8(%rdi)":263,
                         "0x20(%rdi)":2048,"0x28(%rdi)":cache,"0x30(%rdi)":capacity,
                         "0x38(%rdi)":used,"0x40(%rdi)":1})
    def expect(location,value):
        if isinstance(value,int): value = bv(value,64)
        m.checks.append(f"(= {m.read(location,64)} {value})")

    for location,value in {"%rcx":0,"%rdi":16,"%rax":0x49db0,"%r13":28,"%r15":capacity,
                           "0x48(%rsp)":0,"0x8(%rsp)":position,"0x30(%rsp)":scores,
                           "0x38(%rsp)":263,"0x10(%rsp)":2048,"0xa8(%rsp)":16,
                           "0x28(%rsp)":layer,"0x18(%rsp)":used,"0x78(%rsp)":16,
                           "0x90(%rsp)":cache,"0x98(%rsp)":4*28*2048}.items():
        expect(location,value)
    def scaled(base,index,stride,offset=0):
        return f"(bvadd (bvadd {base} (bvmul {index} {bv(stride,64)})) {bv(offset,64)})"
    expect("0xa0(%rsp)",scaled(cache,layer,8192,12))
    expect("%r12",scaled(query,bv(0,64),512,12))
    expect("0x88(%rsp)",f"(bvand (bvadd {position} {bv(1,64)}) {bv(-4,64)})")
    # Generalize only the three head-dependent inputs at the loop header.
    for location,value in {"%rcx":head,"0x48(%rsp)":scaled(bv(0,64),head,64),
                           "%r12":scaled(query,head,512,12)}.items():
        m.write(location,value,64)
    guards(m,code,0x494a9,0x49526,{},sites)
    grouped_head = m.read("%rbx",64)
    kv_head = f"(bvlshr {head} {bv(1,64)})"
    expect("%rbx",scaled(bv(0,64),kv_head,128))
    expect("%rcx",0)
    expect("0x60(%rsp)",f"(bvadd {head} {bv(1,64)})")
    expect("%r13",scaled(out,head,512))
    expect("%rdi",scaled(scaled(cache,layer,8192,12),grouped_head,4))
    expect("%r12",scaled(query,head,512,12))
    for location,value in {"0x50(%rsp)":28,"%r10":layer,"%r9":2048,
                           "%r11":used,"%r15":capacity}.items():
        expect(location,value)
    # At a later score iteration RCX has advanced. All other guard operands
    # here flow from the ABI, descriptor, prologue and sqrt return contract.
    key_start = m.read("%rdi",64)
    key_pointer = scaled(key_start,token,28*2048*4)
    # Prove every 4-byte load fits within its logical word slice for
    # arbitrary buffer bases. The native dot loop uses offsets -12..0
    # from pointers biased by 12 bytes.
    lane = m.var("lane")
    m.lines.append(f"(assert (bvult {lane} {bv(128,64)}))")
    record = scaled(layer,token,28)
    key_index = f"(bvadd {scaled(grouped_head,record,2048)} {lane})"
    query_index = scaled(lane,head,128)
    m.checks.extend([f"(bvult {key_index} {used})",
                     f"(bvult {query_index} {bv(2048,64)})",
                     f"(= {scaled(key_pointer,lane,4,-12)} {scaled(cache,key_index,4)})",
                     f"(= {scaled(m.read('%r12',64),lane,4,-12)} {scaled(query,query_index,4)})"])
    m.write("%rdi",key_pointer,64)
    m.write("%rcx",token,64)
    guards(m,code,0x49526,0x49576,{},sites)
    # The 32 dot iterations have no GPR output except the word index.
    # Their four key/query loads cover successive lanes, and the accumulator
    # stays in SIMD registers until the score store.
    block(normalized,0x49576,"""xorps %xmm1,%xmm1
xor %eax,%eax
nopl 0x0(%rax,%rax,1)
movss -0xc(%rdi,%rax,4),%xmm2
movss -0x8(%rdi,%rax,4),%xmm3
mulss -0xc(%r12,%rax,4),%xmm2
mulss -0x8(%r12,%rax,4),%xmm3
addss %xmm2,%xmm1
movss -0x4(%rdi,%rax,4),%xmm2
mulss -0x4(%r12,%rax,4),%xmm2
addss %xmm1,%xmm3
movss (%rdi,%rax,4),%xmm1
mulss (%r12,%rax,4),%xmm1
addss %xmm3,%xmm2
addss %xmm2,%xmm1
add $0x4,%rax
cmp $0x80,%rax
jne 49580""")
    m.write("%rax",bv(128,64),64)
    guards(m,code,0x495ce,0x495e0,{},sites)
    block(normalized,0x495e0,"""divss %xmm0,%xmm1
mov 0x30(%rsp),%rax
movss %xmm1,(%rax,%rcx,4)""")
    m.write("%rax",m.read("0x30(%rsp)",64),64)
    expect("%rax",scores)
    expect("%rcx",token)
    last_score = f"(= {token} {position})"
    guards(m,code,0x495ee,0x49603,{0x495fd:f"(not {last_score})"},sites)
    next_token = f"(bvadd {token} {bv(1,64)})"
    expect("%rcx",next_token)
    expect("%rdi",scaled(key_start,next_token,28*2048*4))
    for location,value in {"%r10":layer,"%r9":2048,"%r11":used,"%r15":capacity,
                           "%r12":scaled(query,head,512,12)}.items():
        expect(location,value)
    def eq(a,b): return f"(= {a} {b})"
    def add(a,n): return f"(bvadd {a} {bv(n,64)})"
    def run(start,end,taken=None):
        guards(m,code,start,end,taken or {},sites)
    def forget_caller_saved():
        for register in VOLATILE:
            m.state.pop(register,None)

    last = eq(token,position)
    length = add(position,1)
    vector_end = f"(bvand {length} {bv(-4,64)})"
    run(0x49603,0x49634)
    expect("%rdi",scores)
    expect("%rax",-1)
    expect("%r8",position)
    # All private GPR results in this block are discarded below. Its only
    # writes outside registers are four bytes at stack offset 0x24.
    block(normalized,0x49634,"""mov %ecx,%edx
movd %ecx,%xmm0
movss 0x4(%rdi,%rax,4),%xmm1
xor %esi,%esi
ucomiss %xmm0,%xmm1
seta %sil
movd %xmm1,%ecx
neg %esi
mov %esi,0x24(%rsp)
xor %edx,%ecx
and 0x24(%rsp),%ecx
xor %edx,%ecx""")
    for reg in ("rcx","rdx","rsi"):
        m.state.pop(reg,None)
    m.write("%rax",add(token,-1),64)
    m.checks.append(eq(scaled(scores,m.read("%rax",64),4,4),scaled(scores,token,4)))
    run(0x4965b,0x49663,{0x49661:f"(not {last})"})
    expect("%rax",token)
    block(normalized,0x49663,"mov %ecx,0x44(%rsp)\nxorps %xmm2,%xmm2")
    run(0x4966a,0x49671)
    expect("%r15",-1)
    m.write("%r15",add(token,-1),64)
    block(normalized,0x49671,"""movaps %xmm2,0xb0(%rsp)
movss 0x4(%rdi,%r15,4),%xmm0
subss 0x44(%rsp),%xmm0
call *0x5804a4(%rip)
movaps 0xb0(%rsp),%xmm2""")
    forget_caller_saved()
    run(0x49694,0x49699)
    expect("%rdi",scores)
    m.checks.append(eq(scaled(m.read("%rdi",64),m.read("%r15",64),4,4),scaled(scores,token,4)))
    block(normalized,0x49699,"movss %xmm0,0x4(%rdi,%r15,4)\naddss %xmm0,%xmm2")
    run(0x496a4,0x496ae,{0x496ac:f"(not {last})"})
    expect("%r15",token)
    run(0x496ae,0x496c2,{0x496c0:f"(bvuge {length} {bv(4,64)})"})
    expect("%r15",capacity)
    expect("%rcx",length)
    block(normalized,0x496c2,"xor %eax,%eax\njmp 496f3")
    block(normalized,0x496c6,"movaps %xmm2,%xmm0\nshufps $0x0,%xmm2,%xmm0")
    run(0x496cd,0x496d7)
    expect("%rax",0)
    expect("%rdx",vector_end)
    block(normalized,0x496d7,"movups (%rdi,%rax,4),%xmm1\ndivps %xmm0,%xmm1\nmovups %xmm1,(%rdi,%rax,4)")
    run(0x496eb,0x496f3,{0x496f1:eq(vector_end,length)})
    expect("%rax",vector_end)
    m.checks.append(f"(=> (bvult {length} {bv(4,64)}) (= {vector_end} {bv(0,64)}))")
    block(normalized,0x496f3,"movss (%rdi,%rax,4),%xmm0\ndivss %xmm2,%xmm0\nmovss %xmm0,(%rdi,%rax,4)")
    # Only RAX and flags vary on either division loop. Neither survives
    # the memset call. Counter induction for both loops is checked below.
    run(0x49709,0x49713)
    expect("%rdi",scaled(out,head,512))
    expect("%rdx",512)
    expect("%rsi",0)
    block(normalized,0x49713,"call *0x57fdb7(%rip)")
    forget_caller_saved()
    run(0x49719,0x49755)
    expect("%rcx",0)
    m.write("%rcx",token,64)
    run(0x49755,0x497b1)
    expect("%rax",scaled(bv(0,64),record,2048))
    expect("%rdx",scores)
    expect("%rsi",length)
    value_index = add(key_index,1024)
    m.checks.extend([f"(bvult {value_index} {used})",
                     eq(scaled(m.read("%rdi",64),m.read("%rax",64),4),
                        scaled(cache,scaled(add(grouped_head,1024),record,2048),4))])
    expect("%r14",scaled(bv(0,64),head,128))
    expect("0x108(%rsp)",out)
    weighted_vectors(normalized)
    m.write("%rdx",m.read("0x108(%rsp)",64),64)
    run(0x49b77,0x49b86,{0x49b80:f"(not {last})"})
    expect("%rcx",next_token)
    expect("%rsi",layer)
    expect("%r13",28)
    expect("%r10",2048)
    expect("%r15",capacity)
    run(0x49b86,0x49bb1,{0x49bab:f"(distinct {head} {bv(15,64)})"})
    for location,value in {"%rcx":add(head,1),"%rdi":16,"%rax":0x49db0,
                           "%r12":scaled(query,add(head,1),512,12),
                           "0x48(%rsp)":scaled(bv(0,64),add(head,1),64)}.items():
        expect(location,value)
    m.checks.append(eq(m.read("%bpl",8),bv(255,8)))
    def iterations(start,end,branch,index,step,bound,inputs):
        i = m.var(f"index_{start:x}")
        # Keep per-loop hypotheses local to the implication. Small
        # positions have no vector iteration, but still need every guard.
        old_count = len(m.checks)
        at(start,end,{index:i,**inputs},{branch:f"(distinct {add(i,step)} {bound})"})
        hypotheses = f"(and (bvult {i} {bound}) (= (bvand {i} {bv(step-1,64)}) {bv(0,64)}))"
        claims = m.checks[old_count:]+[eq(m.read(index,64),add(i,step)),
                                       f"(bvugt {add(i,step)} {i})",f"(bvule {add(i,step)} {bound})"]
        m.checks[old_count:] = [f"(=> {hypotheses} (and {' '.join(claims)}))"]
    iterations(0x495c2,0x495ce,0x495cc,"%rax",4,bv(128,64),{})
    iterations(0x496e2,0x496eb,0x496e9,"%rax",4,vector_end,{"%rdx":vector_end})
    iterations(0x49701,0x49709,0x49707,"%rax",1,length,{"%rcx":length})
    block(normalized,0x49bb1,"jmp 49d0f")
    block(normalized,0x49d0f,"""mov %ebp,%eax
add $0xc8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    sites.update((0x49bb1,0x496c4))
    actual = {pc for pc,(_,asm) in code.items()
              if 0x49390 <= pc < 0x49bb6 and asm.startswith("j")}
    if sites != actual:
        raise ValueError(f"uncovered normal-path branch sites: {sites ^ actual}")
    script = "\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])
    result = subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    expected = "sat" if missing_record else "unsat"
    if result.stdout.splitlines() != ["sat",expected]:
        raise ValueError("attention guard proof failed: "+result.stdout)
    return len(m.checks)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args = cli.parse_args()
    count = check(args.service,args.z3)
    check(args.service,args.z3,missing_record=True)
    print(f"{count} native attention guard and counter obligations proved; missing append admits a counterexample")
