"""Compare the reached native transport cursor rules in the real and cover workers."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_client_receipt import transfer
from check_wipe import block
from compare_stack_wipe import symbols, relocations
from development_profiles import COVER_CLIENT, COVER_CLIENTS, LOCAL_RECEIPT_CLIENT, CUT_QUERY_CLIENT, CUT_QUERY_REAL, PREARMED_REAL_CLIENTS, PREARMED_CLIENT


def check(binary, z3, cover):
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    if digest not in (COVER_CLIENTS if cover else PREARMED_REAL_CLIENTS):
        raise ValueError("different transport worker")
    names, slots = symbols(binary), relocations(binary)
    base, reader, request, write_call, read_call, socket_slot = {
        PREARMED_CLIENT: (0x5b81e0,0x5bc4c0,0x5bf210,0x5bf440,0x5bf7b4,0x9e2930),
        COVER_CLIENT: (0x5ba0c0,0x5b9400,0x5b1770,0x5b1913,0x5b1a01,0x9e1018),
        CUT_QUERY_REAL: (0x5becf0,0x5bc870,0x5bf610,0x5bf82d,0x5bfeae,0x9e3278),
        CUT_QUERY_CLIENT: (0x5b9240,0x5baaa0,0x5b5110,0x5b5903,0x5b61f5,0x9e3520),
        LOCAL_RECEIPT_CLIENT: (0x5b5960,0x5b8dc0,0x5bf160,0x5bf303,0x5bf3f1,0x9e2268),
    }[digest]
    def code(pc, part):
        if part not in names[pc]:
            raise ValueError("different transfer helper")
        return instructions(binary,names[pc],"t")
    writer = code(base,"11write_frame")
    read = code(reader,"16read_and_deliver")
    caller = code(request,"__rust_begin_short_backtrace" if digest==CUT_QUERY_REAL else "8protocol7request")
    block(caller,write_call,f"call {base:x}")
    block(caller,read_call,f"call {reader:x}")
    stride = -8 if digest==CUT_QUERY_CLIENT else 8
    adapters = (socket_slot,socket_slot+stride,socket_slot+2*stride)
    if digest==CUT_QUERY_REAL:
        adapters = (socket_slot,0x9e3180,0x9e3178)
    for slot,suffix in zip(adapters,("Write5write","8protocol7io_step","Read4read")):
        if not names[slots[slot]].endswith(suffix):
            raise ValueError("different socket adapter or result classifier")
    if digest == PREARMED_CLIENT:
        worker = code(0x5bb810,"__rust_begin_short_backtrace")
        block(worker,0x5bb853,"""call 5bf210
mov 0x180(%rsp),%edi
call *0x426f03(%rip)
mov 0x20(%rsp),%rcx
mov 0x28(%rsp),%rax
cmp $0xffffffffffffffff,%rcx
je 5bbc77
movups 0x30(%rsp),%xmm0
movups %xmm0,0x10(%rsp)
mov %rcx,(%rsp)
mov %rax,0x8(%rsp)
cmpb $0x0,0x18(%rsp)
jne 5bbb65""")
    # Same loop offsets for write_frame in both executables.
    calls = "call *%r12\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r13"
    if digest==CUT_QUERY_REAL:
        transfer(writer,z3,4,0x5bed6c,0x5bed7f,0x5bed60,0x5bed9e,0x5bed1e,"%r14",
                 {"%r15":"stream","%rsp":"base"},calls,base_offset=12)
        for width in (1081,32):
            transfer(writer,z3,width,0x5bedbf,0x5bedd1,0x5bedb0,0x5bedf3,0x5bed1e,"%r14",
                     {"%r15":"stream","0x10(%rsp)":"base","%rbx":"size"},calls)
        transfer(read,z3,50,0x5bc91f,0x5bc92c,0x5bc910,0x5bc950,0x5bca23,"%rbx",
                 {"%r15":"stream","%r13":"size","%rbp":"base"},
                 "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
        block(read,0x5bc9f0,f"call {base:x}")
        block(caller,0x5bfeae,f"call {reader:x}\nadd $0x20,%rsp\ncmpb $0x3,0x78(%rsp)\njne 5bff61")
        return
    transfer(writer,z3,4,base+0x70,base+0x83,base+0x60,base+0xa2,base+0xee,"%r14",
             {"%r15":"stream","%rsp":"base"},calls,base_offset=12)
    for width in ([1081] if digest==COVER_CLIENT else [1081,32]):
        transfer(writer,z3,width,base+0xbb,base+0xcd,base+0xb0,base+0xeb,base+0xee,"%r14",
                 {"%r15":"stream","0x10(%rsp)":"base","%rbx":"size"},calls)
    if digest in (LOCAL_RECEIPT_CLIENT,CUT_QUERY_CLIENT):
        if digest==CUT_QUERY_CLIENT:
            read_disp,open_fn,hash_slot,hash_disp = 0x4289ae,0x5b8ed0,0x9e3410,0x4287ed
            thread,close_disp,fail = 0x5ba070,0x4293aa,0x5ba171
        else:
            read_disp,open_fn,hash_slot,hash_disp = 0x4293f6,0x5b55f0,0x9e2368,0x429425
            thread,close_disp,fail = 0x5b5eb0,0x42c37a,0x5b5f79
        transfer(read,z3,50,reader+0xaf,reader+0xbc,reader+0xa0,reader+0xe3,reader+0x315,"%r15",
                 {"%r13":"stream","%rbp":"size","%rbx":"base"},
                 f"call *{read_disp:#x}(%rip)\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
        if ("10operations4open" not in names[open_fn]
                or not names[slots[hash_slot]].endswith("7effects4Hash6sha256")):
            raise ValueError("different authenticated open or receipt hash")
        # Hash the 46-byte authenticated body starting after the frame header.
        # Only the successful channel open reaches the framed digest write.
        block(read,reader+0x152,f"""call {open_fn:x}
add $0x20,%rsp
cmp $0x1,%rax
jne {reader+0x1b8:x}
mov %rdx,%r15
add $0xfffffffffffffffc,%rbp
add $0x4,%rbx
lea 0x148(%rsp),%r14
mov %r14,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
call *{hash_disp:#x}(%rip)
mov $0x20,%edx
mov $0x20,%ecx
mov 0x138(%rsp),%rdi
mov %r14,%rsi
call {base:x}
cmp $0xff,%al
je {reader+0x47d:x}""")
        worker = code(thread,"__rust_begin_short_backtrace")
        block(worker,thread+0x44,f"""call {request:x}
mov 0x180(%rsp),%edi
call *{close_disp:#x}(%rip)
mov 0x20(%rsp),%rbx
mov 0x28(%rsp),%r14
cmp $0xffffffffffffffff,%rbx
je {fail:x}""")
    elif cover:
        transfer(read,z3,50,0x5b949f,0x5b94ac,0x5b9490,0x5b94d2,0x5b95d2,"%r14",
                 {"%r13":"stream","%rbp":"size","%r12":"base"},
                 "call *%rbx\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *0x427b66(%rip)\nmov $0x1,%cl")
        # The optimizer inlined both receipt writes into read_and_deliver.
        for width, loop, call, retry, end, classify, displacement in (
            (4,0x5b9590,0x5b95a3,0x5b9580,0x5b95c9,0x427a6e,12),
            (32,0x5b9740,0x5b9756,0x5b9730,0x5b9778,0x4278bb,0x148)):
            transfer(read,z3,width,loop,call,retry,end,0x5b97cc,"%rbx",
                     {"%r13":"stream","%rsp":"base"},
                     f"call *%r15\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *{classify:#x}(%rip)",
                     base_offset=displacement)
    else:
        transfer(read,z3,50,0x5bc56f,0x5bc57c,0x5bc560,0x5bc5a0,0x5bc673,"%rbx",
                 {"%r15":"stream","%r13":"size","%rbp":"base"},
                 "call *%r14\nmov %rax,%rdi\nmov %rdx,%rsi\ncall *%r12\nmov $0x1,%cl")
        block(read,0x5bc640,f"call {base:x}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("client","cover","z3"):
        cli.add_argument(name,type=Path)
    args = cli.parse_args()
    check(args.client,args.z3,False)
    check(args.cover,args.z3,True)
    print("verified 4/1081 send, 50 receive and 4/32 receipt cursor steps for both workers")
