"""Ordered libc calls inside one enrolled framed client's canonical record preparation."""
from collections import Counter
from pathlib import Path
from typing import NamedTuple, Optional

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_emission_trace import Address, check as check_emission
from check_fixed_added_native import check_fill
from check_ordering_trace import check as check_order
from check_record_normalization import frame_layout
from check_tokenizer_memory_calls import check_added, check_preparation_input, preserved, resolver_slots, slot
from check_wipe import block


class Call(NamedTuple):
    operation: str
    destination: Address
    length: int
    source: Optional[Address] = None  # memset always supplies byte zero


def frame(body,locals_size):
    # Relative to the incoming return address, including the six saves.
    pc = block(body,min(body),"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx")
    remaining = locals_size
    while remaining >= 4096:
        pc = block(body,pc,"sub $0x1000,%rsp\nmovq $0x0,(%rsp)")
        remaining -= 4096
    if remaining == 8:
        block(body,pc,"push %rax")
    elif remaining:
        block(body,pc,f"sub ${remaining:#x},%rsp")
    return 48+locals_size


def output_displacements(image,prepare):
    """Offset of read's output relative to its incoming RSP in each request role."""
    result = {}
    for role,reg,work in (("cover","r15",0x128),("genuine","r12",0x138)):
        name = ("19nitro_framed_client13cover_request" if role=="cover" else
                "19nitro_framed_client15genuine_request")
        code = instructions(image.path,name,"t")
        site, = (pc for pc,ins in code.items() if indirect_target(image,ins)==min(prepare))
        before, = (pc for pc,(end,op) in code.items() if end==site and op==f"mov %{reg},%rcx")
        starts = [pc for pc,(_,op) in code.items() if pc<before and op==f"lea {work:#x}(%rsp),%{reg}"]
        start = max(starts)
        for pc,(_,op) in code.items():
            if start<pc<=before:
                assert not op.startswith(("push","pop","j")) and not op.endswith(",%rsp")
        preserved(code,code[start][0]-min(code),before-min(code),reg)
        result[role] = work+8+frame(prepare,0x18)+8
    assert result == {"cover":0x180,"genuine":0x190}
    return result


def select_buffers(body):
    s = min(body)
    block(body,s+0x11,f"""mov %r9,%rbp
mov %r8,0x30(%rsp)
mov %rcx,%r15
mov %rdx,%r14
mov %rsi,%rbx
mov %rdi,%r13
test %rcx,%rcx
je {s+0x3d:x}
lea 0x0(,%r15,4),%rdx
mov %r14,%rdi
xor %esi,%esi""")
    block(body,s+0x3d,"mov %r14,0x20(%rsp)\nmov 0xd8(%rsp),%r14\nmov 0xd0(%rsp),%r12")
    block(body,s+0x4eb,"shl $0x2,%rbp\nmov 0x30(%rsp),%rdi\nxor %esi,%esi\nmov %rbp,%rdx")
    block(body,s+0x4ff,f"test %r14,%r14\nje {s+0x512:x}\nmov %r12,%rdi\nxor %esi,%esi\nmov %r14,%rdx")


def check(image,kernel,read,select):
    """Return each actual call; 'read stack' denotes incoming prepare_read RSP."""
    prepare = kernel("16canonical_record7prepare")
    p = min(prepare)
    assert indirect_target(image,prepare[p+0x6d]) == min(read)
    assert frame(prepare,0x18)==72
    block(prepare,p+0xe,"mov %rcx,%r14")
    block(prepare,p+0x5f,"lea 0x8(%rsp),%rdi\nmov %r15,%rsi\nmov %r12,%rdx\nmov %r14,%rcx")
    preserved(prepare,0x11,0x6a,"r14")
    output_displacements(image,prepare)
    select_buffers(select)
    resolvers = resolver_slots(image)
    check_preparation_input(read,select,resolvers)
    outer = frame_layout(read,set())
    inner = frame_layout(select,{0x51c})
    def calls(body,active):
        return [off for off in active if body[min(body)+off][1].startswith("call ")]
    assert calls(read,outer) == [0x27,0x38,0x5f,0x74,0xa9]
    assert calls(select,inner) == [0x37,0x8c,0x9a,0xc2,0x4f9,0x50c]
    for off in (0x37,0x4f9,0x50c):
        slot(select,off,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")

    order = kernel("13ordered_batch8admitted")
    emit = kernel("13byte_emission15encode_composed")
    fill = kernel("15added_positions4fill")
    added = kernel("11fixed_added8added_at")
    window = kernel("11fixed_added6window")
    s,e,f = min(select),min(emit),min(fill)
    block(select,s+0x8c,f"call {min(order):x}")
    block(select,s+0x9f,f"""mov %r15,0x8(%rsp)
mov 0x20(%rsp),%rcx
mov %rcx,(%rsp)
mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov %r12,%r8
call {e:x}""")
    # On the available canonical path, every tracked child is called once.
    # These replays verify the actual addresses, call order and stack pointer
    # before each ordering/emission call, including zero fill and output copy.
    targets = [min(kernel(suffix)) for suffix in ("19decomposition_batch4pack","19decomposition_batch8scan_all",
               "14combining_scan6lookup","11fixed_order6insert")]
    assert check_order(image,order,*targets,admitted=True) == 13781
    assert check_emission(image,kernel,emit,admitted=True) == 3534
    block(emit,e+0x139,f"""mov %r12,0x40(%rsp)
mov %r12,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %r14,%rcx
call {f:x}""")
    # Disambiguate the equal-sized category and schedule allocations and
    # their exit wipes, which have distinct addresses and instruction paths.
    for off,expected in ((0x66,"lea 0x1988(%rsp),%r15"),(0x14f,"lea 0x21b0(%rsp),%r12"),
                         (0x678,"lea 0x930(%rsp),%r15"),(0x69a,"lea 0x21b0(%rsp),%r14"),
                         (0xb75,"mov %r15,%rdi"),(0xba1,"mov %r14,%rdi"),(0xbbd,"lea 0x1988(%rsp),%r14")):
        block(emit,e+off,expected)
    preserved(emit,0x69f,0xba1,"r14")
    preserved(emit,0x680,0xb75,"r15")
    # No outgoing stack adjustment changes the nested address of the
    # repeated window between prologue and recognition call.
    for code,lo,hi in ((emit,0x3e,0x14a),(fill,0xb,0x7f)):
        assert all(not op.startswith(("push","pop")) and not op.endswith(",%rsp")
                   for pc,(_,op) in code.items() if min(code)+lo<=pc<=min(code)+hi)
    check_fill(fill,min(added))
    block(fill,f+0xb,"mov %rcx,%r14\nmov %rdx,%rbp\nmov %rsi,%rbx\nmov %rdi,%r12")
    block(fill,f+0x59,"mov %r12,%rdi\nmov %rbx,%rsi")
    check_added(added,window,resolvers)

    stack = Address("read stack")
    out = Address("read output")
    read_frame = stack.plus(outer[0x27])
    assert outer[0x27] == outer[0x5f] == outer[0x74] == -frame(read,0x538)
    ids,raw = read_frame.plus(0x18),read_frame.plus(0x433)
    selector = stack.plus(outer[0xa9]-8)
    assert inner[0x37] == inner[0x8c] == inner[0xc2] == -frame(select,0x98)
    body = selector.plus(inner[0xc2])
    # The selector's seventh/eighth arguments are raw base and length.
    assert body.plus(0xd0) == stack.plus(outer[0xa7]-8)
    assert body.plus(0xd8) == stack.plus(outer[0xa2]-8)
    order_frame = body.plus(-8-frame(order,0x11b8))
    emit_frame = body.plus(-8-frame(emit,0x3a28))
    fill_frame = emit_frame.plus(-8-frame(fill,8))
    window_buffer = fill_frame.plus(-8-frame(added,0x118)+0x12)

    def zero(dest,n): return Call("memset",dest,n)
    def copy(dest,source,n): return Call("memcpy",dest,n,source)
    batch,ordered = order_frame.plus(0x540),order_frame.plus(0x18)
    category,schedule,emitted = (emit_frame.plus(i) for i in (0x1988,0x21b0,0x930))
    prefix = (zero(out,1044),zero(ids,1044),zero(raw,261),zero(out,1044),
              zero(batch,3192),zero(ordered,1320),zero(ordered,1320),zero(batch,3192),
              zero(category,2088))
    # All 261 positions reuse the same window frame. Even a non-matching
    # private byte executes the full window copy with the raw allocation base.
    recognition = (zero(window_buffer,262),copy(window_buffer,raw,261),zero(window_buffer,262))
    suffix = (zero(schedule,2088),zero(emitted,1044),copy(out,emitted,1044),zero(emitted,1044),
              zero(schedule,2088),zero(category,2088),zero(ids,1044),zero(raw,261))
    result = prefix + 261*recognition + suffix
    assert Counter((op.operation,op.length) for op in result) == {
        ("memset",1044):6,("memset",261):2,("memset",3192):2,("memset",1320):2,
        ("memset",2088):4,("memset",262):522,("memcpy",261):261,("memcpy",1044):1}
    # The position is not a pointer. The masked remaining length supplied
    # in added_at's RCX may be private and cannot drive the allocation wipe.
    for target,off,bad in ((window,0x1a,"mov %rdx,%rax"),(added,0x24,"mov %r14,%rdx")):
        changed=target.copy()
        pc=min(target)+off
        changed[pc]=target[pc][0],bad
        try:
            check_added(changed if target is added else added,changed if target is window else window,resolvers)
        except ValueError as err:
            assert bad in str(err)
        else:
            raise ValueError("accepted changed libc arguments")
    return result


if __name__=="__main__":
    import argparse
    from check_genuine_frame import DIRECT_CLIENT
    from check_record_normalization import specialized
    from check_record_request_native import symbols
    from check_tokenizer_libc import check as check_libc
    from compare_response_decoder import Image
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    args=parser.parse_args()
    image=Image(args.client,DIRECT_CLIENT)
    code=symbols(image)
    def kernel(suffix): return specialized(image,code,suffix)
    rows=check(image,kernel,kernel("9v3_prompt12prepare_read"),kernel("15encode_selected"))
    assert check_libc(image)==(13,12)
    print(dict(Counter(r.operation for r in rows)), "across",len(rows),"calls")
