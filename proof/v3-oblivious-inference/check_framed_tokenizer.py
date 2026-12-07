"""Bind both v4 request entry points to their fixed-record tokenizer."""
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_refused_records import check_record_copy
from check_preloaded_read_count import check as check_read_count
from check_timed_poll import dominates
from check_tokenizer_memory_calls import resolver_slots, slot
from check_uniform_qualification import routine
from check_wipe import block


def check_entries(image, code):
    reader = routine(image, "19nitro_framed_client14read_preloaded", "4File")
    check_read_count(image)
    prepare = min(code("16canonical_record7prepare"))
    resolvers = resolver_slots(image)
    for cover in (False, True):
        name = "13cover_request" if cover else "15genuine_request"
        caller = instructions(image.path, "19nitro_framed_client"+name, "t")
        check_role(image,caller,cover,min(reader),resolvers,prepare)
        # Preserve instruction count but shift the record pointer one byte.
        offset = 0x228 if cover else 0x266
        pc = min(caller)+offset
        end, op = caller[pc]
        record = 0x1c if cover else 0xbc
        assert op == f"lea {record:#x}(%rsp),%rdi"
        changed = caller.copy()
        changed[pc] = end,f"lea {record+1:#x}(%rsp),%rdi"
        try:
            check_role(image,changed,cover,min(reader),resolvers,prepare)
        except ValueError as error:
            if "lea" not in str(error):
                raise
        else:
            raise ValueError("accepted a shifted framed tokenizer record")


def check_role(image, caller, cover, read, resolvers, prepare):
    b = min(caller)
    record, work, template, output = (0x1c,0x128,0x60,0x53c) if cover else (0xbc,0x138,0x30,0x54c)
    read_at, copy_at, copy_end = (0x102,0x12b,0x1a2) if cover else (0x10b,0x175,0x201)
    handle = 4 if cover else 0x14
    block(caller,b+read_at,f"""lea {work:#x}(%rsp),%rdi
lea {handle:#x}(%rsp),%rsi
call {read:x}
cmpb $0x1,{work:#x}(%rsp)
jne {b+copy_at:x}""")
    check_record_copy(caller,copy_at,copy_end,work+1,("%rsp",record))
    # The fixed buffers are disjoint; a complete local record is the only
    # private input at this call. libc fills exactly the 261 token words.
    cursor = b+copy_end
    if cover:
        end, op = caller[cursor]
        cue = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",op)
        assert cue and image.data(".rodata",end+int(cue[1],16),1) == b"P"
        write = block(caller,end,"lea 0x4(%rsp),%rdi\nmov $0x1,%edx")
        nxt, op = caller[write]
        assert "9write_all" in image.names[int(op.removeprefix("call "),16)]
        cursor = block(caller,nxt,f"mov %rax,%r15\ntest %rax,%rax\njne {b+0x2db:x}")
    else:
        close = block(caller,cursor,"mov 0x14(%rsp),%edi")
        assert "close" in image.names[indirect_target(image,caller[close])]
        cursor = caller[close][0]
    cursor = block(caller,cursor,"xorps %xmm0,%xmm0")
    for offset in reversed(range(template,template+128,16)):
        cursor = block(caller,cursor,f"movaps %xmm0,{offset:#x}(%rsp)")
    start = block(caller,cursor,f"movq $0x0,{template+128:#x}(%rsp)")
    ids, counter = ("%r15","%r12d") if cover else ("%r12","%r13d")
    fill = block(caller,start,f"""lea {work:#x}(%rsp),{ids}
xor {counter},{counter}
mov $0x414,%edx
mov {ids},%rdi
xor %esi,%esi""")
    slot(caller,fill-b,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolvers,"memset_ifunc")
    cursor = block(caller,caller[fill][0],f"lea {record:#x}(%rsp),%rdi")
    if cover:
        cursor = block(caller,cursor,f"lea {output:#x}(%rsp),%rsi\nlea {template:#x}(%rsp),%rdx")
    else:
        cursor = block(caller,cursor,f"lea {output:#x}(%rsp),%rbx\nlea {template:#x}(%rsp),%rdx\nmov %rbx,%rsi")
    call = block(caller,cursor,f"mov {ids},%rcx")
    assert indirect_target(image,caller[call]) == prepare
    success_branch = b+(0x11c if cover else 0x125)
    dominates(caller,call,(success_branch,b+copy_at))
    if cover:
        cue_branch = b+0x1be
        dominates(caller,call,(cue_branch,caller[cue_branch][0]))
