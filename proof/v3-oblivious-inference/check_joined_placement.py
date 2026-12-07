"""Recover the joined producer's runtime address classes from its compiled constructors."""
import argparse
import json
from pathlib import Path
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_decoder_placement import check_spawn_capture
from check_admitted_ordering import UNPACK_SERVICE
from compare_response_decoder import Image
from joined_service_enrollment import release
from host_task_lifecycle import require
from check_joined_workspace import transfer
from check_timed_poll import dominates
from check_wipe import block


def placement(old,image):
    joined=image.path
    def body(pc):
        return instructions(joined,image.names[pc],"t")
    def linked(code,pc,expected):
        actual=image.names[indirect_target(image,code[pc])]
        require(actual==expected or (expected.startswith("_") and actual.endswith(expected[1:])),
                "different linked capture callee")
        return code[pc][1]
    platform=body(0x1f1c0)
    start=0x1fec6
    entry=0x1fed3
    def stack_placement(code):
        block(code,start,"lea 0x350(%rsp),%r9\nmov $0x1,%ecx\ncall 21380")
    stack_placement(platform)
    altered=dict(platform)
    altered[start]=(platform[start][0],"lea 0x358(%rsp),%r9")
    try:
        stack_placement(altered)
    except ValueError as error:
        require("0x358" in str(error),"unexpected displacement mutation failure")
    else:
        raise ValueError("accepted shifted producer")
    serve=body(0x21380)
    block(serve,0x21391,"mov %r9,%r14")
    block(serve,0x21c84,"mov %r14,%rdi\nmov %r15,%rsi\ncall 22b00")
    # Reverse reachability to the actual exchange, including both outcomes of
    # every conditional. The sole indirect jump is a tailcall out of serve.
    returns={0x214fa}
    reached={0x21c8a}
    while True:
        prior=len(reached)
        for pc,(end,asm) in reversed(serve.items()):
            op,_,arg=asm.partition(" ")
            if op in ("ret","ud2") or pc in returns:
                continue
            edges=[] if op=="jmp" else [end]
            if op.startswith("j"):
                require(not arg.startswith("*"),"unaccounted dispatch")
                edges.append(int(arg,16))
            if any(dest in reached for dest in edges):
                reached.add(pc)
        if len(reached)==prior:
            break
    block(serve,0x214fa,"jmp *0x5bb208(%rip)")
    require(image.names[image.slots[serve[0x214fa][0]+0x5bb208]].endswith("8protocol6failed")
            and min(serve) in reached and
            [pc for pc,(_,op) in serve.items() if pc in reached and
             re.search(r"[, ]%r14(?:d|w|b)?$",op) and not op.startswith(("push ","cmp ","test "))]
             ==[0x21391],"producer clobber on path to exchange")
    exchange=body(0x22b00)
    block(exchange,0x22b0f,"mov %rdi,%r15")
    block(exchange,0x22b4b,"mov %r15,0x1c0(%rsp)")
    block(exchange,0x22b65,f"lea 0x48(%rsp),%rdi\nmov $0x170,%edx\nmov %r14,%rsi\n{linked(exchange,0x22b72,'memcpy')}")
    block(exchange,0x22b7f,"lea 0x28(%rsp),%rdi\ncall 1de90")
    scope=body(0x1de90)
    block(scope,0x1dea4,"mov %rdi,%r15")
    block(scope,0x1def9,f"lea 0x8(%r15),%rsi\nlea 0xb8(%rsp),%rdi\nmov $0x1a0,%edx\n{linked(scope,0x1df0a,'memcpy')}")
    block(scope,0x1df40,"mov 0x248(%rsp),%rax\nmov %rax,0x280(%rsp)")
    block(scope,0x1df7a,"lea 0x270(%rsp),%rax\nmov %rax,(%rsp)\nlea 0x50(%rsp),%rdi\nlea 0x258(%rsp),%rsi\nxor %edx,%edx\nxor %r8d,%r8d\nmov %r14,%r9\ncall 133b0")
    require(0x1c0-0x28-8+0xb8==0x248 and 0x280-0x270==0x10,"capture offset changed")
    for code,site,definitions in ((exchange,0x22b84,(0x22b0f,0x22b4b,0x22b7f)),
                                   (scope,0x1df9b,(0x1dea4,0x1df0a,0x1df40,0x1df48,0x1df7a,0x1df82))):
        for pc in definitions:
            dominates(code,site,(pc,code[pc][0]))
    check_spawn_capture(image,body,linked,0x5c346a,0x1dc30,0x1d8c0)
    worker=body(0x1d8c0)
    block(worker,0x1d8d1,"mov %rdi,%r15")
    block(worker,0x1d972,"mov 0x10(%r15),%r12\nmov 0x11068(%r12),%rax\nmov %rax,0x38(%rsp)\nmov 0x11070(%r12),%r13")
    block(worker,0x1d9be,"lea 0x28(%rsp),%rdi\nmov %r12,%rsi\nmov %rbp,%rdx\nmov %rax,%rcx\nmov 0x38(%rsp),%r8\nmov %r13,%r9")
    linked(worker,0x1d9d4,"_9v3_decode8generate")
    spans=transfer(old,image)
    # Both live allocations use the Linux anonymous-mapping path of malloc:
    # a page-aligned result, then 16 plus a multiple of 16. The embedded
    # scratch is part of the platform stack object, independently of either.
    return dict(platform_call=entry,worker_call=0x1d9d4,producer_mod_16=0,scratch_mod_16=(0x350+0x68)%16,
                cache_bytes=263*28*2048*4,logits_bytes=151936*4,cache_mod_16=0,logits_mod_16=0,
                workspace_instruction_intervals=spans)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("baseline",type=Path)
    cli.add_argument("joined",type=Path)
    args=cli.parse_args()
    print(json.dumps(placement(Image(args.baseline,UNPACK_SERVICE),
                               Image(args.joined,release()["native"]["elf_sha256"])),indent=2))
