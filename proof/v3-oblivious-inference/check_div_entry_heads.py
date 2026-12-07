"""Bind the integer decoder entry, embedding row and 24 normalized rotary heads."""
import argparse
from collections import Counter
from pathlib import Path
import re
import struct

from check_cache import instructions
from check_div_norm import check as normalization
from check_embedding_entry import check as embedding
from check_rotary import STACK, DECODER, check_head_sequence, run
from check_wipe import block
from compare_stack_wipe import relocations, rodata, symbols


def entry(code, names, slots):
    block(code,min(code),"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0x1000,%rsp
movq $0x0,(%rsp)
sub $0xb8,%rsp
mov $0x3,%al
cmp $0x2517f,%rsi
ja 489c3
mov $0x4,%al
cmp $0x25180,%rcx
jne 489c3
mov %rdi,%r14
mov 0x28(%rdi),%rcx
mov $0x2,%al
mov %rcx,0x88(%rsp)
cmp 0x60(%rdi),%rcx
jae 489c3
mov (%r14),%rcx
mov 0x8(%r14),%rdi
mov 0x10(%r14),%rax
test %rcx,%rcx
je 470e3
cmp $0x1,%rcx
jne 47108""")
    block(code,0x47108,"""mov $0x128c0000,%r8d
cmp $0x128c0000,%rax
jb 48c23
mov %rdx,0x78(%rsp)
lea 0x28(%r14),%rax
mov %rax,0x98(%rsp)
lea 0x68(%r14),%rdx
mov %rdi,0xc0(%rsp)
mov %r8,0xc8(%rsp)
mov %rcx,0xb8(%rsp)
lea 0xb8(%rsp),%rbx
mov $0x400,%ecx
mov %rbx,%rdi
call *0x5823a3(%rip)""")
    if not names[slots[code[0x47157][0]+0x5823a3]].endswith("9embedding4scan"):
        raise ValueError("different embedding scan target")


def check(old, service, z3):
    normalization(old,service,z3)
    embedding(old,z3)
    code=instructions(service,"7decoderNtB4_7Decoder4step","T")
    names,slots=symbols(service),relocations(service)
    entry(code,names,slots)
    helpers={slot:names.get(dest) for slot,dest in slots.items()}
    helpers[0x48ce0]=names[0x48ce0]
    program={}
    for pc,(end,asm) in code.items():
        op,_,args=asm.partition(" ")
        if op in ("cs","data16") and "nop" not in args:
            raise ValueError("unknown prefixed operation")
        program[pc]=end,op,re.split(r",(?![^()]*\))",args)
    base,data=rodata(service)
    source=(Path(__file__).resolve().parents[2]/"src/rope_data.rs").read_text()
    values=[int(x,16) for x in re.findall(r"0x([0-9a-fA-F]{8}),",source)]
    table=0x4a757c
    if struct.pack("<262144I",*values)!=data[table-base:table-base+4*262144]:
        raise ValueError("different rotary coefficients")
    for pos in range(262):
        stack={STACK+0x88:pos}
        regs={"rsp":STACK,"r14":DECODER}
        run(program,0x4715d,0x47210,regs,stack,Counter())
        if (regs["rax"],regs["r15"],regs["rbp"])!=(0,DECODER+0x1068,table+512*pos):
            raise ValueError("different first layer, normalization destination or coefficient row")
        check_head_sequence(program,regs,stack,regs["rbp"],helpers,integer_image=True)
    print("entry embedding and every one of the 24 normalized heads checked at all 262 positions")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("previous",type=Path)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.previous,args.service,args.z3)
