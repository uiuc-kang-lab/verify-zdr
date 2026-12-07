"""Check the reserved worker's linked request read and fixed decoder loop."""
import argparse
import re
from pathlib import Path

from check_attention import flow, register_bytes
from check_cache import instructions
from check_separate_deadlines import SERVICE
from check_exp import check as check_exp
from check_sqrt import check as check_sqrt, disassemble, output
from check_wipe import block
from check_wire import check_codecs
from compare_response_decoder import Image
from standby_worker import FIXED_WORKER


def check_attention_worker(image):
    binary=image.path
    start,_,code=disassemble(binary,"17decoder_attention3run")
    asm=instructions(binary,"17decoder_attention3run","T")
    block(asm,start,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0xc8,%rsp")
    block(asm,0x506761,"add $0xc8,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    for site,slot in ((0x505ecf,0x54bf40),(0x5065f4,0x54bf40),(0x5060d6,0x54bee0),
                      (0x506617,0x54bf40),(0x50663c,0x54bf40),(0x506163,0x54bcd8)):
        if f"# {slot:x} <" not in code[site][1]:
            raise ValueError("different attention call or helper address")
    block(asm,0x505f0c,"call *%rax")
    if not re.search(r"^0*54bcd8\s+\S+\s+R_X86_64_GLOB_DAT\s+0+ memset@GLIBC_2.2.5 \+ 0$",
                     output("readelf","-Wr",binary),re.M):
        raise ValueError("different worker memset import")
    for slot,name in ((0x54bd48,"16slice_index_fail"),(0x54bde0,"18panic_bounds_check")):
        if not image.names[image.slots[slot]].endswith(name):
            raise ValueError("different attention bounds-error edge")
    layout=dict(bias=start-0x49390,panic_slots=(0x54bd48,0x54bde0))
    sites=flow(code,**layout)
    for private in (register_bytes("%rdi"),{0x108}):
        try:
            flow(code,private,**layout)
        except ValueError as err:
            if "private address" not in str(err) and "private memset" not in str(err):
                raise
        else:
            raise ValueError("private attention pointer passed flow analysis")
    print(f"{sites} worker attention instruction sites checked through return or bounds-error entry")


def check(binary):
    image=Image(binary,FIXED_WORKER)
    standby=instructions(binary,image.names[0x4fdef0],"t")
    block(standby,0x4fe977,"mov $0x41c,%edx\nmov %rbx,%rsi\ncall 4ff310\ntest %rax,%rax\nje 4fea0d")
    if "18default_read_exact" not in image.names[0x4ff310]:
        raise ValueError("different request reader")
    block(standby,0x4fea35,"mov $0x25180,%edx\nmov 0xb8(%rsp),%rsi\nmov %rbx,%r8\ncall 4ff270")
    evaluate=instructions(binary,image.names[0x4ff270],"t")
    block(evaluate,0x4ff2ad,"call *0x4cb35(%rip)")
    block(evaluate,0x4ff2cd,"call *0x4cb1d(%rip)")
    block(evaluate,0x4ff2f2,"call *0x4ca08(%rip)")
    for slot,name in ((0x54bd00,"12encode_reply"),(0x54bde8,"14decode_request"),(0x54bdf0,"9v3_decode8generate"),(0x54bdd0,"7Decoder4step")):
        if not image.names[image.slots[slot]].endswith(name):
            raise ValueError("different linked evaluator")
    check_codecs(binary)
    attention=instructions(binary,"17decoder_attention3run","T")
    block(attention,0x5060d6,"call *0x45e04(%rip)")
    block(attention,0x506617,"call *0x45923(%rip)")
    if (not image.names[image.slots[0x54bee0]].endswith("12native_float3exp")
            or not image.names[image.slots[0x54bf40]].endswith("4sqrt5sqrtf")):
        raise ValueError("different linked attention arithmetic")
    check_attention_worker(image)
    exp=check_exp(binary)
    sqrt=check_sqrt(binary)
    print(f"exp: {exp['instructions']} instructions, sqrt: {sqrt['retired_instructions']} instructions per completed call")
    generate=instructions(binary,image.names[image.slots[0x54bdf0]],"T")
    check_round_loop(image,generate)
    print("1052-byte request read and 262 decoder step calls on ordinary completion")


def check_round_loop(image,generate):
    b = min(generate)
    block(generate,b+0x93,f"xor %ebp,%ebp\nmovl $0x0,0xc(%rsp)\nxor %edi,%edi\njmp {b+0x10f:x}")
    block(generate,b+0x102,f"cmp $0x106,%rbp\nje {b+0x26d:x}")
    nxt, call = generate[b+0x180]
    disp, = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",call).groups()
    assert image.names[image.slots[nxt+int(disp,16)]].endswith("7Decoder4step")
    body = [(pc,asm) for pc,(_,asm) in generate.items() if b+0xb0<=pc<b+0x26d]
    # Both score-scan exits reach the single increment. SysV calls preserve RBP.
    branches = [asm for _,asm in body if asm.startswith(("j","call","ret"))]
    if branches != [f"je {b+0x26d:x}",f"je {b+0x127:x}",call,f"je {b+0xb0:x}",
                    f"jne {b+0x1e0:x}",f"jmp {b+0xb0:x}"]:
        raise ValueError("unexpected decoder control flow")
    uses = [asm for _,asm in body if any(r in asm for r in ("%rbp","%ebp","%bpl","%bp"))]
    if uses != ["inc %rbp","cmp 0x10(%rsp),%rbp","cmp $0x106,%rbp","cmp $0x105,%rbp",
                "mov (%rax,%rbp,4),%esi","cmp 0x10(%rsp),%rbp"]:
        raise ValueError(f"different round counter uses: {uses}")
    block(generate,b+0x116,f"cmp $0x105,%rbp\nje {b+0x127:x}")
    block(generate,b+0x1b2,f"cmp $0x1,%r15\nje {b+0xb0:x}")
    block(generate,b+0x1da,"mov $0x1,%ecx")
    block(generate,b+0x25c,f"inc %rcx\ncmp %rcx,%r15\njne {b+0x1e0:x}\njmp {b+0xb0:x}")
    scan = [op for pc,op in body if b+0x1e0<=pc<b+0x25c]
    assert [op for op in scan if "%rcx" in op or "%ecx" in op] == [
        "mov (%r14,%rcx,4),%esi","mov %ecx,%ebx"]
    assert [op for _,op in body if re.search(r"%r15(?:[dwb])?\b",op)] == [
        "mov %r15,%rcx","cmp $0x1,%r15","cmp %rcx,%r15"]



def compare_kernels(binary,service):
    worker=Image(binary,FIXED_WORKER)
    guest=Image(service,SERVICE)
    address_pairs=set()
    for suffix in ("12native_float3exp","4sqrt5sqrtf"):
        views=[]
        refs=[]
        for image in (worker,guest):
            name,=(n for n in image.functions if n.endswith(suffix))
            views.append(image.instructions(name))
            refs.append({site:addr for (fn,site),addr in image.references.items() if fn==name})
        if views[0]!=views[1] or refs[0].keys()!=refs[1].keys():
            raise ValueError("different linked arithmetic or constants in "+suffix)
        address_pairs.update((addr,refs[1][site]) for site,addr in refs[0].items())
        print(f"{suffix}: {len(views[0])} matched instruction sites")
    if any(len({pair[column] for pair in address_pairs})!=len(address_pairs) for column in (0,1)):
        raise ValueError("inconsistent arithmetic constant-address correspondence")
    # Function-relative half-open ranges. Exclude external calls and the
    # panic tails. Internal branch displacements must agree byte for byte.
    ranges={
        "9embedding4scan":[(0,0x51),(0x57,0x189)],
        "7decoder6matvec":[(0,0x405)],
        "9v3_decode8generate":[(0x93,0x180),(0x186,0x26d)],
    }
    for suffix,spans in ranges.items():
        bodies=[]
        for image in (worker,guest):
            name,=(n for n in image.functions if n.endswith(suffix))
            base,_,code=disassemble(image.path,name,kind_expected=image.functions[name])
            parts=[]
            for lo,hi in spans:
                if base+lo not in code or base+hi not in code:
                    raise ValueError("partial kernel instruction")
                for pc,(_,asm) in code.items():
                    if lo<=pc-base<hi and ("(%rip)" in asm or asm.startswith("call")):
                        raise ValueError("unresolved external reference in compared kernel")
                parts.append(image.data(".text",base+lo,hi-lo))
            bodies.append(parts)
        if bodies[0]!=bodies[1]:
            raise ValueError("different machine instructions in "+suffix)
        print(f"{suffix}: {sum(map(len,bodies[0]))} identical code bytes")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    cli.add_argument("--service",type=Path)
    args=cli.parse_args()
    check(args.binary)
    if args.service:
        compare_kernels(args.binary,args.service)
