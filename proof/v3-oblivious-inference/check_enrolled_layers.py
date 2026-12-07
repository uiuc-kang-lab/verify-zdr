"""Check the enrolled BF16 decoder layer driver under ordinary public descriptors."""
from collections import Counter
import re
import struct
from pathlib import Path

from check_activation import residual
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_layer_value import check_values
from check_rotary import run, verify_head_values
from check_weight_slices import DECODER, LOGITS, SIZE, STACK, WEIGHTS, dispatch, load_word, store_word
from check_wipe import block


def program(code):
    result = {}
    for pc,(end,asm) in code.items():
        op,_,args = asm.partition(" ")
        if op in ("cs","data16") and "nop" not in args:
            raise ValueError("unexpected prefixed instruction")
        result[pc] = end,op,re.split(r",(?![^()]*\))",args)
    return result


def heads(image, code):
    import check_rotary as rotary
    table = 0x4b6d54
    source = (Path(__file__).resolve().parents[2]/"src/rope_data.rs").read_text()
    values = [int(x,16) for x in re.findall(r"0x([0-9a-fA-F]{8}),",source)]
    assert struct.pack("<262144I",*values) == image.data(".rodata",table,4*262144)
    # The query/key weight base is opaque in the head replay. Its two
    # explicit loads have no control or tensor-address use: the first forms
    # the key norm descriptor, the second only carries the base to the exit.
    assert [(pc,asm) for pc,(_,asm) in code.items() if 0x519d1<=pc<0x52625
            and re.search(r"(?<![0-9a-f])0x8\(%rsp\)",asm)] == [
                (0x51b63,"mov 0x8(%rsp),%rax"),(0x51c58,"mov 0x8(%rsp),%r15")]
    block(code,0x51b63,"""mov 0x8(%rsp),%rax
add $0xc00900,%rax
mov $0x1e01200,%ecx
mov %rcx,0x38(%rsp)
mov $0x1,%cl
mov %ecx,0x40(%rsp)
mov $0x100,%ecx
movl $0x0,0x10(%rsp)
mov %rax,0x20(%rsp)
mov %rcx,0x28(%rsp)
mov 0x48(%rsp),%rax""")
    assert all(not re.search(r"%r15(?:d|w|b)?\b",asm) for pc,(_,asm) in code.items()
               if 0x51c58<pc<0x52625)
    prog = program(code)
    helpers = {slot:image.names.get(addr) for slot,addr in image.slots.items()}
    helpers[0x54050] = image.names[0x54050]
    frame, decoder, base = rotary.STACK, rotary.DECODER, 4<<40
    writes = {0x38:8,0x40:4,0x10:4,0x20:8,0x28:8,0x18:8}
    invariant = None
    for pos in range(262):
        regs = dict(rsp=frame,r14=decoder)
        stack = {frame+0x90:pos}
        visits = Counter()
        run(prog,0x51108,0x511c0,regs,stack,Counter(),visits=visits)
        row = table + 512*pos
        assert (regs["rax"],regs["r13"],regs["rbp"]) == (0,decoder+0x1068,row)
        stack.update({frame+0x8:base,frame+0x48:2,frame+0x18:2,
                      frame+0x20:base+0xc00800,frame+0x28:256})
        state = {key:regs[key] for key in ("rsp","r14","rbp")}
        verify_head_values(prog,0x519d1,0x52625,state,stack,row,helpers,0x54050,
                           frame+0x18,frame+0xa8,decoder+0x2068,decoder+0x4068,base,writes,visits)
        assert (state["rsp"],state["r14"],state["rbp"],state["r13"],state["r15"],state["rbx"]) == (
                frame,decoder,row,frame+0xa8,base,decoder+0x6068)
        assert stack[frame+0x10] == 0
        if invariant is None:
            invariant = visits
        assert visits == invariant
    return invariant


def check(image):
    code = instructions(image.path,"7decoderNtB4_7Decoder4step","T")
    local = heads(image,code)
    visits = ordinary(image,code,local)
    suffixes = {"9embedding4scan":1,"11transformer4norm":729,"7decoder6matvec":197,
                "memset":700,"memcpy":56,"17decoder_attention3run":28,
                "7v3_math3exp":86016,"15v3_binary32_div11v3_div_bits":86016}
    counts = Counter()
    for pc,count in visits.items():
        op = code[pc][1]
        if not op.startswith("call "):
            continue
        if op == "call *%r12":
            addr = code[0x52634][0]+0x5f1ea
        elif op == "call *%r13":
            addr = code[0x52a24][0]-0x21eb
        elif "*" in op:
            addr = indirect_target(image,code[pc])
        else:
            addr = int(op.split()[1],16)
        suffix, = (s for s in suffixes if image.names[addr].endswith(s))
        counts[suffix] += count
    constants = Path(__file__).with_name("generate_instruction_count.rs").read_text()
    bound, = re.findall(r"^pub const STEP_CALLER:u64=(\d+);$",constants,re.M)
    assert counts == suffixes and (sum(visits.values()),len(visits)) == (int(bound),1054)
    changed = code.copy()
    changed[0x52d9b] = code[0x52d9b][0], "cmp %rax,%rcx"
    try:
        fixed_caller_blocks(changed)
    except ValueError as err:
        assert "cmp %rax,%rcx" in str(err)
    else:
        raise ValueError("accepted modified canonicalization exit")
    return {"caller_instructions":sum(visits.values()),"caller_sites":len(visits),"calls":dict(counts)}


def fixed_caller_blocks(code):
    # Step entry passes its private token only to the valid-range guard and
    # the embedding scan. The BF16 route carries full common buffer bounds.
    assert block(code,0x50fe0,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0xa8,%rsp
mov $0x3,%al
cmp $0x2517f,%rsi
ja 52c2a
mov $0x4,%al
cmp $0x25180,%rcx
jne 52c2a
mov %rdi,%r14
mov 0x28(%rdi),%rcx
mov $0x2,%al
mov %rcx,0x90(%rsp)
cmp 0x60(%rdi),%rcx
jae 52c2a
mov (%r14),%rcx
mov 0x8(%r14),%rdi
mov 0x10(%r14),%rax
test %rcx,%rcx
je 51083
cmp $0x1,%rcx
jne 510a8""") == 0x5105e
    assert block(code,0x510a8,"""mov $0x128c0000,%r8d
cmp $0x128c0000,%rax
jb 52e3f
mov %rdx,0x88(%rsp)
lea 0x28(%r14),%rax
mov %rax,0x98(%rsp)
lea 0x68(%r14),%rdx
mov %rdi,0xb0(%rsp)
mov %r8,0xb8(%rsp)
mov %rcx,0xa8(%rsp)
lea 0xa8(%rsp),%rbx
mov $0x400,%ecx
mov %rbx,%rdi
mov %rdx,0xa0(%rsp)
call *0x58b250(%rip)""") == 0x51108
    # The 8-byte stack adjustment changes the layer and position displacements.
    assert block(code,0x52751,"""sub $0x8,%rsp
mov $0x800,%r8d
lea 0x18(%r14),%rdi
mov 0x70(%rsp),%rsi
mov 0x98(%rsp),%rdx
lea 0x2068(%r14),%rcx
lea 0xf068(%r14),%r9
push $0x800
push %rbx
push $0x800
call *0x58a44d(%rip)
add $0x20,%rsp
cmp $0xff,%al
jne 52bcb""") == 0x52797
    assert block(code,0x527b6,"""xor %eax,%eax
nopl 0x0(%rax,%rax,1)""") == 0x527c0
    assert block(code,0x52acc,"""xor %eax,%eax
xchg %ax,%ax""") == 0x52ad0
    # SiLU consumes private words only in scalar helper arguments and payloads.
    assert block(code,0x52a1e,"""mov $0x241a,%r15d
lea -0x21eb(%rip),%r13
nopl 0x0(%rax,%rax,1)
mov (%r14,%r15,4),%r12d
lea -0x80000000(%r12),%eax
movd %eax,%xmm0
call 543e0
addss 0x4641f3(%rip),%xmm0
movd %xmm0,%esi
mov %r12d,%edi
call *%r13
movd %eax,%xmm0
mulss 0x3000(%r14,%r15,4),%xmm0
movss %xmm0,(%r14,%r15,4)
inc %r15
cmp $0x301a,%r15
jne 52a30""") == 0x52a77
    # The NaN-mask comparison feeds only ADC. The separate RCX comparison branches.
    assert block(code,0x52d57,"""xor %ecx,%ecx
nopl 0x0(%rax)
mov (%r14,%rcx,4),%eax
mov %eax,%edx
and $0x7fffffff,%edx
cmp $0x7f800001,%edx
mov $0x0,%edx
adc $0xffffffff,%edx
mov %edx,0xa8(%rsp)
mov %eax,%edx
xor $0x7fc00000,%edx
and 0xa8(%rsp),%edx
xor %eax,%edx
mov %edx,(%r14,%rcx,4)
inc %rcx
mov $0xff,%al
cmp $0x25180,%rcx
jne 52d60
jmp 52c2a""") == 0x52da9
    assert block(code,0x52c2a,"""add $0x20a8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""") == 0x52c3c


def ordinary(image, code, head_visits):
    fixed_caller_blocks(code)
    visits = Counter()
    def charge(start,end,repeat=1):
        for pc in code:
            if start <= pc < end:
                visits[pc] += repeat

    # Valid token ID, full logit buffer, live BF16 decoder, chronological
    # position <262 and fixed 263-position capacity are the entry contract.
    charge(0x50fe0,0x5105e)
    charge(0x510a8,0x51108)
    assert image.names[indirect_target(image,code[0x51102])].endswith("9embedding4scan")
    assert image.names[0x54050].endswith("11transformer4norm")
    assert image.names[0x53b90].endswith("7decoder6matvec")
    assert image.names[indirect_target(image,code[0x52785])].endswith("17decoder_attention3run")
    assert image.names[0x543e0].endswith("7v3_math3exp")
    assert image.names[code[0x52a24][0]-0x21eb].endswith("15v3_binary32_div11v3_div_bits")

    def layers(path,on_layer):
        regs = dict(rsp=STACK,r14=DECODER,rax=0,rbx=STACK+0xa8,r13=DECODER+0x1068)
        mem = {}
        for addr,word in ((DECODER,2),(DECODER+8,WEIGHTS),(DECODER+16,SIZE),(STACK+0x88,LOGITS)):
            store_word(mem,addr,word)

        def segment(a,b):
            dispatch(code,a,b,regs,mem,events,norm_pc=0x54050,matrix_pc=0x53b90,
                     frame_size=0x20a8,protected=(0,0x30,0x50,0x58,0x60,0x88,0x90,0x98,0xa0),visits=visits)

        for layer in range(28):
            events = []
            base = WEIGHTS+2*(155582464+15730944*layer)
            segment(0x511c0,0x519d1)
            assert [load_word(mem,STACK+i) for i in (8,0x18,0x20,0x28,0x48,0x68)] == [
                base,2,base+0xc00800,256,2,layer]
            # Head semantics are parameterized by the layer base. It is only
            # copied or adjusted by constants; the control and tensor/work
            # offsets are checked independently at every rotary position.
            events.append(("heads",DECODER+0x2068,DECODER+0x4068,
                           base-WEIGHTS+0xc00800,base-WEIGHTS+0xc00900))
            events.append(("append",layer,DECODER+0x4068,DECODER+0x5068))
            events.append(("attention",layer,DECODER+0x2068,DECODER+0x6068))
            # At the ordinary attention return keep only previously verified
            # preserved spills, the live driver pointers and the head flag.
            for addr in list(mem):
                if STACK+0x18<=addr<STACK+0x30 or STACK+0xa8<=addr<STACK+0x20a8:
                    del mem[addr]
            store_word(mem,STACK+0x10,0,4)
            regs = dict(rsp=STACK,rbx=DECODER+0x6068,r13=STACK+0xa8,r14=DECODER,r15=base)
            segment(0x52797,0x527b6)
            assert residual(code,0x527c0) == 0x52838
            events.append(("add",DECODER+0x68,DECODER+0x8068))
            segment(0x52838,0x52a1e)
            events.append(("silu",DECODER+0x9068,DECODER+0xc068))
            # The activation needs only the decoder, uses two pure scalar
            # helpers, and leaves the spills below 0xa8 intact.
            regs = dict(rsp=STACK,r14=DECODER)
            segment(0x52a77,0x52acc)
            assert residual(code,0x52ad0) == 0x52b48
            events.append(("add",DECODER+0x68,DECODER+0x8068))
            segment(0x52b48,0x511c0 if layer<27 else 0x52b61)
            assert regs["rax"] == layer+1
            if layer==27:
                segment(0x52b61,0x52d57)
                assert regs["r14"] == LOGITS
            shapes = [(e[0],e[3],e[4]) for e in events if e[0] in ("norm","matrix")]
            expected = [("norm",1024,1024),("matrix",1024,2048),("matrix",1024,1024),
                        ("matrix",1024,1024),("matrix",2048,1024),("norm",1024,1024),
                        ("matrix",1024,3072),("matrix",1024,3072),("matrix",3072,1024)]
            if layer == 27:
                expected.extend([("norm",1024,1024),("matrix",1024,151936)])
            assert shapes == expected
            on_layer(layer,events)
    check_values(image.path,layers)

    # The replay of the rotary heads includes the public position setup.
    # That setup runs once before layer zero; the 24-head region runs 28 times.
    visits.update({pc:n*(1 if pc<0x511c0 else 28) for pc,n in head_visits.items()})
    charge(0x52625,0x526ad,28)
    charge(0x526b0,0x526d1,28*1024)
    charge(0x526d1,0x526fd,28*1024)
    charge(0x52710,0x52720,28)
    charge(0x52720,0x5272b)
    charge(0x52730,0x52733,27)
    charge(0x52733,0x52797,28)
    for start,loop,end in ((0x527b6,0x527c0,0x52838),(0x52acc,0x52ad0,0x52b48)):
        charge(start,loop,28)
        charge(loop,end,28*64)
    charge(0x52a1e,0x52a30,28)
    charge(0x52a30,0x52a77,28*3072)
    charge(0x52d57,0x52d60)
    charge(0x52d60,0x52da4,151936)
    charge(0x52da4,0x52da9)
    charge(0x52c2a,0x52c3c)
    return visits
