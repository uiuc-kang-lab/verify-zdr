"""Check Unicode decomposition, canonical ordering and composition on the bounded path."""
from pathlib import Path
import re

from check_bpe_workspace import instruction_count
from check_composition_native import addresses, check_composition_flow, check_rounds, transfers
from check_decomposition_native import check_borrowed_scan, check_pack
from check_fixed_order_native import check_insert
from check_ordering_trace import check as check_ordering_trace, check_controls as check_ordering_controls
from check_fixed_suffix import check_suffix_kernel, check_validation
from check_wipe import block
from check_tokenizer_libc import check as check_memory_implementations
from check_tokenizer_memory_calls import check_added, check_emission, check_ordering, check_preparation, resolver_slots


def specialized(image, code, suffix):
    name, = (name for name in image.functions if re.search(suffix+r"(?:\.llvm\.\d+)?$", name))
    return code(name)


def check_classes(image, body):
    # The private scalar arrives in EDI. The recursion bounds arrive in RSI
    # and RDX. Every nonempty interval reads its midpoint and visits both children.
    root = min(body)
    block(body, root+0xd, f"""mov %rdx,%rbx
sub %rsi,%rbx
je {root+0x84:x}
shr $1,%rbx
add %rsi,%rbx
lea 0x0(,%rbx,8),%r14
cmp $0x1950,%r14
jae {root+0x93:x}
mov %rdx,%r15""")
    end, op = body[root+0x2f]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%r13", op)
    table = (Path(__file__).resolve().parents[2]/"models/tokenizer/combining.bin").read_bytes()
    assert disp and len(table) == 810*8 and image.data(".rodata", end+int(disp[1],16), len(table)) == table
    block(body, end, f"""mov %edi,%r12d
mov %rbx,%rdx
call {root:x}
mov %eax,%ebp
lea 0x1(%rbx),%rsi
mov %r12d,%edi
mov %r15,%rdx
call {root:x}""")
    assert transfers(body,root,root+0x93) == [f"je {root+0x84:x}", f"jae {root+0x93:x}",
                                              f"call {root:x}", f"call {root:x}", "ret"]
    assert set(addresses(body,root,root+0x93)) == {"%r14,%r13,1", "%rsp", "%r13,%rbx,8"}


def caller_instructions(body, guards):
    # Summarize each call as its call instruction only.
    local = {pc:(nxt,"call 0" if op.startswith("call ") else op)
             for pc,(nxt,op) in body.items()}
    return instruction_count(local,guards,{0:0})


def frame_layout(body, taken):
    """Resolve RSP relative to caller entry at every PC on the canonical path."""
    base = pc = min(body)
    depth = 0
    offsets = {}
    while pc not in offsets:
        offsets[pc] = depth
        nxt, asm = body[pc]
        op, _, args = asm.partition(" ")
        if op in ("push","pop"):
            assert args != "%rsp"
            depth += -8 if op == "push" else 8
        elif args.endswith(",%rsp"):
            assert op in ("add","sub") and args.startswith("$")
            depth += int(args.split(",")[0][1:], 0) * (1 if op == "add" else -1)
        elif op.startswith("j") and (op == "jmp" or pc-base in taken):
            nxt = int(args,16)
        elif op == "ret":
            assert depth == 0
            return {pc-base: value for pc,value in offsets.items()}
        pc = nxt
    raise ValueError("cycle in straight-line preparation path")


def check_stage_layout(read, select, order, compose, emit):
    s = min(select)
    outer = frame_layout(read,set())
    inner = frame_layout(select,{0x91,0x511})
    assert (len(outer), len(inner)) == (56,77)
    # Addresses below are relative to prepare_read's incoming RSP. The
    # selector sees the two pushed arguments above its own return address.
    frame = outer[0x77]
    selector_entry = outer[0xa9] - 8
    selector_frame = selector_entry + inner[0x87]
    assert frame == -0x568
    assert frame+0x433+261 == -6*8
    assert frame+0x18+261*4 <= frame+0x433
    assert selector_frame+0xd0 == outer[0xa7]-8
    assert selector_frame+0xd8 == outer[0xa2]-8
    assert selector_frame+0x98+6*8 == selector_entry
    block(select,s+0x42,f"""mov 0xd8(%rsp),%r14
mov 0xd0(%rsp),%r9
mov 0x8(%rbx),%rsi
mov 0x10(%rbx),%rdx
cmpl $0x1,(%rbx)
jne {s+0xaa:x}""")
    block(select,s+0x7c,f"""lea 0x20(%rsp),%rdi
mov %rbx,%rcx
mov %rbp,%r8
call {order:x}""")
    # The ordering result's length goes to composition. Its return value
    # goes to emission in RCX. The outgoing stack words hold output and size.
    block(select,s+0x46e,f"""mov 0x28(%rsp),%rdx
mov %rbx,%rdi
mov %rbp,%rsi
call {compose:x}
mov %r15,0x8(%rsp)
mov 0x50(%rsp),%rcx
mov %rcx,(%rsp)
mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0xd0(%rsp),%r8
call {emit:x}""")
    assert all(inner[o] == inner[0x87] for o in (0x42,0x46e,0x479,0x4a6))
    assert all(outer[o] == frame for o in (0x2d,0x38,0x62,0x81,0xa2))


def check_formatter(image, code):
    finish = code("15in_place_format6finish")
    suffix = specialized(image,code,"12fixed_suffix5place")
    read = code("9v3_prompt12prepare_read")
    f,r = min(finish),min(read)
    check_suffix_kernel(image,suffix)
    check_validation(image,min(suffix))
    nxt,asm = finish[f+0x12a]
    disp = re.fullmatch(r"movups (-?0x[0-9a-f]+)\(%rip\),%xmm0",asm)
    assert disp and image.data(".rodata",nxt+int(disp[1],16),16)==b"<|im_start|>user"
    block(finish,nxt,"movups %xmm0,(%rsi)\nmovb $0xa,0x10(%rsi)")
    block(finish,f+0x146,f"""call {min(suffix):x}
mov 0x8(%rsp),%rax
add $0x45,%r14
mov %rbx,(%rax)
mov %r14,0x8(%rax)
jmp {f+0x16d:x}""")
    block(read,r+0x38,f"""call {f:x}
mov 0x18(%rsp),%r13
test %r13,%r13
je {r+0xb4:x}
mov 0x20(%rsp),%rbp""")
    block(read,r+0x77,"mov %r13,0x8(%rsp)\nmov %rbp,0x10(%rsp)\nmovq $0x1,(%rsp)")
    sweep = instruction_count(suffix,{0xd7:(64,65)},{})
    return instruction_count(finish,{0x1c:(1,1),0x11f:(63,64),0x128:(0,1)}, {min(suffix):sweep})


def check_normalization(image, code):
    path = image.path
    assert check_formatter(image,code) == 6551
    order = specialized(image, code, "13ordered_batch9formatted")
    assert check_memory_implementations(image) == (13, 12)
    resolvers = resolver_slots(image)
    check_ordering(order, resolvers)
    check_emission(code("13byte_emission15encode_composed"), resolvers)
    classes = specialized(image, code, "14combining_scan6lookup")
    check_pack(path, order, check_borrowed_scan(image, indexed=True), True)
    check_classes(image, classes)
    insert = check_insert(path)
    pack = code("19decomposition_batch4pack")
    scan = code("19decomposition_batch8scan_all")
    ordering_args = (image, order, min(pack), min(scan), min(classes), insert)
    ordered_count = check_ordering_trace(*ordering_args)
    check_ordering_controls(*ordering_args)
    assert ordered_count == 16185
    assert ordered_count == caller_instructions(order, {0x224:(132,133), 0x24c:(0,1),
                                                      0x288:(164,165), 0x297:(1,1)})
    lookup = min(classes)
    o = min(order)
    # Four potential decomposition parts in each of the 133 template rows.
    block(order, o+0x78, "mov $0x14,%eax")
    block(order, o+0x21a, f"add $0x18,%rax\ncmp $0xc8c,%rax\njne {o+0x80:x}")
    assert transfers(order,o+0x80,o+0x224) == [f"call {lookup:x}", f"call {insert:x}"]*4
    assert set(addresses(order,o+0x80,o+0x224)) == {"%rsp", "%rsp,%rax,1"}
    for offset in (0xb0,0x110,0x170,0x1d0):
        block(order,o+offset,f"mov $0x32a,%edx\nmov %r14d,%edi\nxor %esi,%esi\ncall {lookup:x}")
    # min(public destination capacity, 165) copy iterations.
    block(order,o+0x234,"cmp $0xa5,%r8\nmov $0xa5,%eax\ncmovb %r8,%rax\ntest %r8,%r8")
    block(order,o+0x282,f"inc %rcx\ncmp %rcx,%rax\njne {o+0x260:x}")
    assert not transfers(order,o+0x260,o+0x288)
    assert set(addresses(order,o+0x260,o+0x288)) == {"%rsp,%rcx,8", "%r9,%rcx,4", "%rsp"}
    compose = check_rounds(path,image,lookup,fixed_record=True)
    check_composition_flow(image, code, classes)
    select = specialized(image, code, "15encode_selected")
    check_preparation(code("9v3_prompt12prepare_read"), select, resolvers)
    check_added(code("11fixed_added8added_at"), code("11fixed_added6window"), resolvers)
    start = min(select)
    block(select,start+0x87,f"call {o:x}\ncmpb $0x1,0x20(%rsp)\njne {start+0x46e:x}")
    read = code("9v3_prompt12prepare_read")
    assert caller_instructions(read,{0x45:(0,1)}) == 56
    block(select,start+0x5a,f"""cmpl $0x1,(%rbx)
jne {start+0xaa:x}
cmp $0xa5,%rbp
setae %al
cmp $0x105,%r14
sete %cl
test %cl,%al
mov 0x40(%rsp),%rbx
je {start+0xe8:x}""")
    guards = dict.fromkeys((0x2a,0x5d,0x7a,0x4f2,0x50a),(0,1))
    guards.update({0x91:(1,1),0x511:(1,1)})
    assert caller_instructions(select,guards) == 77
    check_stage_layout(read,select,o,compose,min(code("13byte_emission15encode_composed")))


def emission_instructions(join):
    """Count just the caller, with the canonical success and capacity contracts."""
    base = min(join)
    block(join,base+0x52,f"""movzbl (%r14),%eax
xor %ebx,%ebx
test %al,%al
mov %al,0x7(%rsp)
mov %r12,0x18(%rsp)
jne {base+0x69:x}
mov 0x8(%r14),%rbx""")
    block(join,base+0x8f,f"cmp %r15,%rbx\nja {base+0xd99:x}\ncmp $0x106,%rbx\njae {base+0xdae:x}")
    block(join,base+0xbc8,f"cmpb $0x0,0x7(%rsp)\njne {base+0xd84:x}")
    # Each loop handles three slots at a time. The two counter strides are
    # 48 bytes (added-token rows) and 36 bytes (reducer scratch).
    for initial in (0xd4,0x170):
        block(join,base+initial,"mov $0x28,%eax")
    for offset,reg,stride,limit,back in ((0x125,"rax",48,0x1078,0xe0),
            (0x1c5,"rax",48,0x1078,0x180),(0x66c,"rax",36,0xc3c,0x630),
            (0xb4c,"rbx",36,0xc3c,0xb10)):
        block(join,base+offset,f"add ${stride:#x},%{reg}\ncmp ${limit:#x},%{reg}\njne {base+back:x}")
    block(join,base+0x626,"xor %eax,%eax")
    block(join,base+0x680,"xor %ebx,%ebx")
    guards = dict.fromkeys((0x63,0x92,0x9f,0x1fc,0xbcd),(0,1))
    guards.update(dict.fromkeys((0x12f,0x1cf,0x676,0xb57),(86,87)))
    return caller_instructions(join, guards)
