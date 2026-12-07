"""Verify the borrowed decoder driver from embedding lookup to canonical logits."""
import argparse
from collections import Counter
from pathlib import Path
import re
import struct

from check_activation import residual
from check_borrowed_records import SERVICE
from check_client_reply import solve
from check_layer_value import check_values
from check_token import Lift
from check_cache import instructions
from check_cache_history import staging, commit, history
from check_embedding_entry import check as check_embedding
from check_rotary import run, verify_head_values
from check_stack_wipe import SERVICE as STACK_WIPE, check as check_wipe
from check_weight_slices import DECODER, LOGITS, STACK, WEIGHTS, SIZE, dispatch, load_word, store_word
from check_wipe import block
from compare_response_decoder import Image


def entry(code, image):
    block(code, min(code), """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x2b8,%rsp
mov $0x3,%al
cmp $0x2517f,%rsi
ja 48443
mov $0x4,%al
cmp $0x25180,%rcx
jne 48443
mov %rdi,%r14
mov 0x28(%rdi),%rcx
mov $0x2,%al
mov %rcx,0x80(%rsp)
cmp 0x60(%rdi),%rcx
jae 48443
mov (%r14),%rcx
mov 0x8(%r14),%rdi
mov 0x10(%r14),%rax
test %rcx,%rcx
je 46765
cmp $0x1,%rcx
jne 4678a""")
    block(code, 0x4678a, """mov $0x128c0000,%r8d
cmp $0x128c0000,%rax
jb 484eb
mov %rdx,0x78(%rsp)
lea 0x28(%r14),%rax
mov %rax,0x298(%rsp)
lea 0x68(%r14),%rdx
mov %rdi,0x98(%rsp)
mov %r8,0xa0(%rsp)
mov %rcx,0x90(%rsp)
lea 0x90(%rsp),%rdi
mov $0x400,%ecx
mov %rdx,0x2a0(%rsp)
call *0x583cdc(%rip)""")
    target = image.slots[code[0x467de][0] + 0x583cdc]
    return image.names[target]


def position_setup(code, image, layers):
    table = 0x4a869c
    source = (Path(__file__).resolve().parents[2] / "src/rope_data.rs").read_text()
    words = [int(word, 16) for word in re.findall(r"0x([0-9a-fA-F]{8}),", source)]
    if struct.pack("<262144I", *words) != image.data(".rodata", table, 4 * len(words)):
        raise ValueError("different rotary coefficients")
    program = {}
    for pc, (end, asm) in code.items():
        op, _, args = asm.partition(" ")
        if op in ("data16", "cs") and "nop" not in args:
            raise ValueError("unexpected prefixed instruction")
        program[pc] = end, op, re.split(r",(?![^()]*\))", args)
    helpers = {slot: image.names.get(target) for slot, target in image.slots.items()}
    helpers[0x49190] = image.names[0x49190]
    for pos in range(262):
        regs = {"rsp": STACK, "r14": DECODER}
        stack = {STACK + 0x80: pos}
        run(program, 0x467e4, 0x468a0, regs, stack, Counter())
        if (regs["rax"], regs["rbx"], regs["rbp"]) != (0, DECODER + 0x1068, table + 512 * pos):
            raise ValueError("different initial layer, normalization buffer or rotary row")

        if stack[STACK+0x290] != DECODER+0x1068:
            raise ValueError("different final normalized input")
        for layer, (state, spills, base) in enumerate(layers):
            live = {name: state[name] for name in ("rsp","r14","r11","r15","r13","rbx")}
            live["rbp"] = regs["rbp"]
            frame = {**stack, **spills}
            verify_head_values(program,0x470ed,0x47da5,live,frame,regs["rbp"],helpers,
                               0x49190,STACK+0x30,STACK+0x90,DECODER+0x2068,DECODER+0x4068,
                               base,{0x10:8,0x20:4,0x38:8,0x40:8,0x30:8})
            if tuple(live[r] for r in ("rsp","r14","rbp","r12","r13","rbx","r15")) != (
                    STACK,DECODER,regs["rbp"],DECODER+0x18,layer,DECODER+0x6068,0):
                raise ValueError("different cache or attention live registers")


def layer_dispatch(code, image, on_layer):
    # The position replay supplies the concrete rotary row. This independent
    # value checks its preservation across dispatch and the layer back edge.
    row = 5 << 36
    norm, matrix = 0x49190, 0x48ab0
    if not (image.names[norm].endswith("11transformer4norm")
            and image.names[matrix].endswith("7decoder6matvec")):
        raise ValueError("different projection helper")
    layers = []
    for layer in range(28):
        regs = dict(rsp=STACK, r14=DECODER, rax=layer, rbx=DECODER + 0x1068, rbp=row)
        mem = {}
        for addr, value in ((DECODER, 2), (DECODER + 8, WEIGHTS), (DECODER + 16, SIZE)):
            store_word(mem, addr, value)
        events = []
        dispatch(code, 0x468a0, 0x470ed, regs, mem, events, norm_pc=norm, matrix_pc=matrix,
                 protected=(8, 0x18, 0x48, 0x50, 0x78, 0x80, 0x290, 0x298, 0x2a0, 0x2a8))
        base = 2 * (155582464 + layer * 15730944)
        hidden, normalized, query, key, value = (DECODER + x for x in (0x68,0x1068,0x2068,0x4068,0x5068))
        if events != [
            ("norm", base, 2048, 1024, 1024, hidden, normalized),
            ("matrix", base + 0x800, 0x400000, 1024, 2048, normalized, query),
            ("matrix", base + 0x400800, 0x200000, 1024, 1024, normalized, key),
            ("matrix", base + 0x600800, 0x200000, 1024, 1024, normalized, value),
        ]:
            raise ValueError("different projection weights, dimensions or activation buffers")
        if tuple(load_word(mem, STACK + offset) for offset in (0x30,0x38,0x40)) != (
                2, WEIGHTS + base + 0xc00800, 256):
            raise ValueError("different query-head normalization weights")

        spills = {STACK+i: load_word(mem, STACK+i) for i in (0x28,0x30,0x38,0x40,0x58,0x88)}
        if regs["rbp"] != row:
            raise ValueError("projection changed the rotary row")
        layers.append((regs.copy(), spills, WEIGHTS+base))
        events.extend([("heads",query,key,base+0xc00800,base+0xc00900),
                       ("append",layer,key,value),("attention",layer,query,DECODER+0x6068)])
        # Retain only known live registers and stack slots after head processing,
        # append and attention. Reconstruct the two protected entry spills.
        regs = dict(rsp=STACK, r14=DECODER, rbx=DECODER+0x6068, r15=0, rbp=row)
        mem = {a:v for a,v in mem.items() if a < STACK or any(
            STACK+off <= a < STACK+off+8 for off in (0x28,0x58,0x60,0x68,0x70,0x88))}
        store_word(mem,STACK+0x290,normalized)
        store_word(mem,STACK+0x78,LOGITS)

        def run(start, end):
            dispatch(code,start,end,regs,mem,events,norm_pc=norm,matrix_pc=matrix,
                     protected=(8,0x18,0x48,0x50,0x78,0x80,0x88,0x290,0x298,0x2a0,0x2a8))

        run(0x47e14,0x47e36)
        events.append(("add",hidden,DECODER+0x8068))
        run(0x47eb8,0x480da)
        events.append(("silu",DECODER+0x9068,DECODER+0xc068))
        regs = {r: regs[r] for r in ("rsp","r14","rbp")}
        run(0x48134,0x48187)
        events.append(("add",hidden,DECODER+0x8068))
        run(0x48208,0x468a0 if layer<27 else 0x48224)
        if (regs["rax"],regs["rbx"],regs["rbp"],regs["rsp"],regs["r14"]) != (
                layer+1,normalized,row,STACK,DECODER):
            raise ValueError("different next layer or normalization buffer")
        if layer == 27:
            run(0x48224,0x483f2)
            if regs["r14"] != LOGITS:
                raise ValueError("different logit buffer")
        shapes = [(e[0],e[3],e[4]) for e in events if e[0] in ("norm","matrix")]
        expected = [("norm",1024,1024),("matrix",1024,2048),("matrix",1024,1024),
                    ("matrix",1024,1024),("matrix",2048,1024),("norm",1024,1024),
                    ("matrix",1024,3072),("matrix",1024,3072),("matrix",3072,1024)]
        if layer == 27:
            expected.extend([("norm",1024,1024),("matrix",1024,151936)])
        if shapes != expected:
            raise ValueError("different layer kernel dimensions")
        on_layer(layer,events)
    return layers


def arithmetic(code, image, z3):
    for init, head, end in ((0x47e36,0x47e40,0x47eb8),(0x48187,0x48190,0x48208)):
        block(code,init,"xor %eax,%eax\n" + ("nopl 0x0(%rax,%rax,1)" if init == 0x47e36 else "nopl 0x0(%rax)"))
        if residual(code,head) != end:
            raise ValueError("different residual exit")
    block(code,0x480da,"""mov $0x241a,%ebx
lea 0x46a(%rip),%r12
lea 0x6d3(%rip),%r13
nopl (%rax)
mov (%r14,%rbx,4),%r15d
lea -0x80000000(%r15),%eax
movd %eax,%xmm0
call *%r12
addss 0x46047e(%rip),%xmm0
movd %xmm0,%esi
mov %r15d,%edi
call *%r13
movd %eax,%xmm0
mulss 0x3000(%r14,%rbx,4),%xmm0
movss %xmm0,(%r14,%rbx,4)
inc %rbx
cmp $0x301a,%rbx
jne 480f0""")
    if (not image.names[code[0x480df][0]+0x46a].endswith("12native_float3exp")
            or not image.names[code[0x480e6][0]+0x6d3].endswith("11v3_div_bits")
            or image.data(".rodata",code[0x48102][0]+0x46047e,4) != struct.pack("<f",1.0)):
        raise ValueError("different gate primitive or constant")
    block(code,0x483f2,"xor %eax,%eax\ndata16 data16 cs nopw 0x0(%rax,%rax,1)")
    lift = Lift()
    loc = "(%r14,%rax,4)"
    raw = lift.read(loc,32)
    lift.block(code,0x48400,0x48436)
    result = lift.read(loc,32)
    expected = f"(ite (bvugt (bvand {raw} #x7fffffff) #x7f800000) #x7fc00000 {raw})"
    solve(z3,"\n".join(lift.lines+[f"(assert (distinct {result} {expected}))","(check-sat)"]),["unsat"])
    block(code,0x48436,"""inc %rax
cmp $0x25180,%rax
jne 48400
mov $0xff,%al
add $0x2b8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")


def cache_and_attention(code, image):
    block(code, 0x47da5, """mov $0x400,%ecx
mov $0x400,%r9d
mov %r12,%rdi
mov %r13,%rsi
lea 0x4068(%r14),%rdx
lea 0x5068(%r14),%r8
call 49520
cmp $0xff,%al
jne 48274
sub $0x8,%rsp
mov $0x800,%r8d
mov %r12,%rdi
mov %r13,%rsi
mov 0x88(%rsp),%rdx
lea 0x2068(%r14),%rcx
lea 0xf068(%r14),%r9
push $0x800
push %rbx
push $0x800
call *0x582e10(%rip)
add $0x20,%rsp
cmp $0xff,%al
jne 48274""")
    target = image.slots[code[0x47e02][0] + 0x582e10]
    if (not image.names[target].endswith("17decoder_attention3run")
            or not image.names[0x49520].endswith("13decoder_cache9append_kv")):
        raise ValueError("different cache append or attention call")


def cache_append(old, current, z3):
    name = current.names[0x49520]
    if old.instructions(name) != current.instructions(name):
        raise ValueError("different cache append or linked helper")
    check_wipe(old.path)
    code = instructions(old.path, name, "t")
    staging(code)
    commit(code, z3)
    history(z3)


def check(previous, borrowed, z3):
    old, current = Image(previous, STACK_WIPE), Image(borrowed, SERVICE)
    code = instructions(borrowed, "7decoderNtB4_7Decoder4step", "T")
    scan = entry(code, current)
    if (not scan.endswith("9embedding4scan") or old.instructions(scan) != current.instructions(scan)
            or old.primitive("memset", 196) != current.primitive("memset", 196)):
        raise ValueError("different embedding scan or initialization")
    check_embedding(previous, z3)
    cache_append(old, current, z3)
    cache_and_attention(code, current)
    arithmetic(code, current, z3)
    layers = []
    def driver(path, on_layer):
        layers.extend(layer_dispatch(code,current,on_layer))
    check_values(borrowed,driver)
    position_setup(code,current,layers)
    print("All 24 heads at 262 positions in 28 layers, chronological cache and canonical logits checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stack_wipe", type=Path)
    parser.add_argument("borrowed", type=Path)
    parser.add_argument("z3", type=Path)
    args = parser.parse_args()
    check(args.stack_wipe, args.borrowed, args.z3)
