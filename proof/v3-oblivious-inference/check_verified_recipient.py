"""Replay the staged proof routine in the linked verified recipient."""
import argparse
from pathlib import Path

from canonical_candidate_profile import FIXED_POSITION_RECIPIENT, FIXED_ROUND_RECIPIENT, VERIFIED_RECIPIENT, supervised_evidence
from addressed_reference import digest_size
from check_bpe_workspace import instruction_count
from check_bpe_tables_native import MERGE_DIGEST, check_tables, indirect_target, table
from check_cache import instructions
from check_canonical_input import check_scans
from check_preloaded_recipient import check_envelopes, check_mask
from check_record_request_native import check_record_path, symbols
from check_pack_totals import check as check_pack
from check_wipe import block
from compare_response_decoder import Image


def check_encoder(path):
    code = instructions(path, "7v3_wire14encode_request", "T")
    start = min(code)
    block(code, start, f"""mov %esi,%eax
movl $0x31513356,(%rdx)
mov %esi,%ecx
shr $0x18,%ecx
mov %cl,0x4(%rdx)
mov %esi,%ecx
shr $0x10,%ecx
mov %cl,0x5(%rdx)
mov %ah,0x6(%rdx)
mov %al,0x7(%rdx)
xor %eax,%eax
mov (%rdi,%rax,4),%ecx
bswap %ecx
mov %ecx,0x8(%rdx,%rax,4)
cmp $0x104,%rax
je {start+0x41:x}
mov 0x4(%rdi,%rax,4),%ecx
bswap %ecx
mov %ecx,0xc(%rdx,%rax,4)
add $0x2,%rax
jmp {start+0x20:x}
ret""")
    return instruction_count(code, {0x2f: (1,131)}, {}, take_last=(0x2f,))


def check_merge_lookup(path, image):
    def code(suffix):
        return instructions(path, suffix, "t")

    _, pair = check_tables(image, code, paired=False)
    root = min(pair)
    rows = 151_387
    sites = (("11bounded_bpe7prepare", ((0x55, 0x71),)),
             ("13bpe_neighbors6update", ((0x63, 0x77), (0x8a, 0x9a))))
    for suffix, calls in sites:
        body = code(suffix)
        first = min(body)
        actual = [pc-first for pc, (_, op) in body.items() if op == f"call {root:x}"]
        assert actual == [call for _, call in calls]
        for load, call in calls:
            table(image, body, load, 16 * rows, MERGE_DIGEST)
            args = [op for pc, (_, op) in body.items() if pc < first+call][-6:]
            assert "mov $0x24f5b,%r8d" in args and "xor %ecx,%ecx" in args

    block(pair, root+0x22, "mov %r8,0x20(%rsp)")
    block(pair, root+0x65, "mov %rdi,%r13\nmov %esi,%r15d\nmov %edx,%r12d")
    empty = instruction_count(pair, {0x14: (0, 1)}, {})
    midpoint = instruction_count(pair, {0x14: (1, 1), 0x3a: (0, 1)}, {root: 0})
    # Every nonempty interval removes one midpoint and creates two children.
    # A tree with rows midpoints therefore has rows + 1 empty leaves.
    return rows * midpoint + (rows + 1) * empty


def check_record_dispatch(image, read, fixed_position):
    # The formatted input variant, output, character scratch, and byte scratch
    # must reach the same bounded record specialization for every accepted
    # formatter result. The enclosing proof establishes formatter success.
    code = symbols(image)
    r = min(read)
    call = read[r+0xa9][1]
    selected = image.names[int(call.split()[1], 16)]
    assert "15verified_encode15encode_selected.llvm." in selected
    select = code(selected)
    start = min(select)
    block(read, r+0x81, f"""movq $0x1,(%rsp)
mov %rsp,%rsi
mov $0x105,%ecx
mov $0x105,%r9d
mov %rbx,%rdi
mov %r14,%rdx
lea 0x18(%rsp),%r8
push $0x105
push %r12
call {start:x}""")
    block(select, start+0x11, "mov %r9,%rbp\nmov %r8,0x40(%rsp)\nmov %rcx,%r15")
    block(select, start+0x42, """mov 0xd8(%rsp),%r14
mov 0xd0(%rsp),%r9
mov 0x8(%rbx),%rsi
mov 0x10(%rbx),%rdx""")
    block(select, start+0x5a, f"""cmpl $0x1,(%rbx)
jne {start+0xaa:x}
cmp $0xa5,%rbp
setae %al
cmp $0x105,%r14
sete %cl
test %cl,%al
mov 0x40(%rsp),%rbx
je {start+0xe8:x}""")
    emit = code("13byte_emission15encode_composed")
    formatted_call = select[start+0x87][1]
    formatted = image.names[int(formatted_call.split()[1], 16)]
    assert "13ordered_batch9formatted" in formatted
    block(select, start+0x87, f"""{formatted_call}
cmpb $0x1,0x20(%rsp)
jne {start+0x46e:x}""")
    block(select, start+0x46e, f"""mov 0x28(%rsp),%rdx
mov %rbx,%rdi
mov %rbp,%rsi
call {min(code("17fixed_composition7bounded")):x}""")
    block(select, start+0x47e, f"""mov %r15,0x8(%rsp)
mov 0x50(%rsp),%rcx
mov %rcx,(%rsp)
mov $0x105,%r9d
mov %r13,%rdi
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0xd0(%rsp),%r8
call {min(emit):x}""")
    block(emit, min(emit)+0x3e, """mov %r9,%r15
mov %r8,%r13
mov %rdx,%rbp""")
    record = check_record_path(image, code, ordered=True)
    if fixed_position:
        from check_fixed_record_pack import check as check_fixed
        pin = supervised_evidence(FIXED_POSITION_RECIPIENT)["reference"]["sha256"]
        _, pack, reduction, serialized, _ = check_fixed(image.path, pin)
        assert (record[0], record[2]) == (reduction, serialized)
        support = (pack, 1)
    else:
        support, _ = check_pack(image, code("12ordered_pack4pack"),
                                   code("16record_segmenter5store"), record[1] // 261)
    return record, support


def check(path, ordinary, fixed_position=False):
    profile = FIXED_POSITION_RECIPIENT if fixed_position else VERIFIED_RECIPIENT
    image = Image(path, supervised_evidence(profile)["reference"]["sha256"])
    read = instructions(path, "21v3_verified_recipient12read_request", "t")
    r = min(read)
    block(read, r+0x6d, "mov $0x41,%edx")
    if not image.names[indirect_target(image, read[r+0x72])].endswith("4Read10read_exact"):
        raise ValueError("different fixed-width input reader")
    prepare = instructions(path, "23preloaded_request_proof7prepare", "t")
    p = min(prepare)
    block(read, r+0x24a, f"call {min(prepare):x}")
    select = instructions(path, "23preloaded_request_proof17rejection_padding6select", "t")
    retain = instructions(path, "23preloaded_request_proof15canonical_input6retain", "t")
    block(prepare, p+0x39, """movzbl (%rdi),%eax
xor %r15d,%r15d
cmp $0x41,%al
setb %r14b
cmovae %r15d,%eax
movzbl %al,%esi
mov %rdx,%rdi""")
    block(prepare, p+0x4f, f"""call {min(select):x}
mov %rax,%rbp
mov %edx,%r13d
mov %r12,%rdi
mov %rax,%rsi
call {min(retain):x}
lea 0x18(%rsp),%rdi
mov %r12,%rsi
mov 0x10(%rsp),%r12
mov %rbp,%rdx
mov %r12,%rcx""")
    for pc, suffix in ((p+0x78, "12prepare_read"), (p+0x9d, "14encode_request")):
        if not image.names[indirect_target(image, prepare[pc])].endswith(suffix):
            raise ValueError("different tokenizer or wire encoder")
    block(prepare, p+0x7e, f"""cmpb $0x0,0x18(%rsp)
jne {p+0x8a:x}
mov 0x20(%rsp),%r15d
sete %bpl
and %bpl,%r14b
and %r13b,%r14b
mov %r12,%rdi
mov %r15d,%esi
mov %rbx,%rdx""")
    block(prepare, p+0xa3, """neg %r14b
mov %r14b,0xf(%rsp)
lea 0xf(%rsp),%rax
movzbl 0xf(%rsp),%eax
movd %eax,%xmm0
punpcklbw %xmm0,%xmm0
pshuflw $0x0,%xmm0,%xmm0
pshufd $0x44,%xmm0,%xmm1""")
    for accepted in (True, False):
        check_mask(prepare, accepted, begin=p+0xc7, end=p+0x621, base="rbx", start=0)

    check_scans(select, retain)
    if [op for _, op in prepare.values() if op.startswith("j")] != [f"jne {p+0x8a:x}"]:
        raise ValueError("additional branch in outer input preparation")

    # With the enrolled tables, prepare_read always succeeds on the selected
    # canonical text. Its jne falls through exactly once. Count the tokenizer call
    # instruction and expand the complete wire encoder.
    counts = {min(select): instruction_count(select, {0x11e: (63,64)}, {}),
              min(retain): instruction_count(retain, {0x3a: (135,136)}, {})}
    resolved = dict(prepare)
    for pc in (p+0x78, p+0x9d):
        target = indirect_target(image, prepare[pc])
        counts[target] = check_encoder(path) if pc == p+0x9d else 0
        resolved[pc] = (prepare[pc][0], f"call {target:x}")
    count = instruction_count(resolved, {0x83: (0,1)}, counts)
    reference = supervised_evidence(FIXED_ROUND_RECIPIENT)["reference"]
    if digest_size(ordinary) != (reference["sha256"],reference["bytes"]):
        raise ValueError("different ordinary comparison helper")
    check_envelopes(path, ordinary)
    bounded_read = symbols(image)("9v3_prompt12prepare_read")
    assert min(bounded_read) == indirect_target(image, prepare[p+0x78])
    record, support = check_record_dispatch(image, bounded_read, fixed_position)
    return count, check_merge_lookup(path, image), record, support


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("helper",type=Path)
    parser.add_argument("ordinary",type=Path)
    parser.add_argument("--fixed-position", action="store_true")
    args = parser.parse_args()
    count, lookup, (reduction, stores, serializer), (low, mask) = check(args.helper,args.ordinary,args.fixed_position)
    print(f"Checked {count} outer instructions including both scans and all 1052 masked bytes")
    print(f"Checked {lookup} instructions per full 151387-row merge lookup")
    print(f"Checked 781 merge lookups in {reduction} record-reduction instructions, "
          f"{stores} packing-store instructions and {serializer} serialization instructions")
    if mask == 1:
        print(f"Packing executes {low} instructions")
    else:
        print(f"Packing control flow permits {bin(mask).count('1')} instruction totals "
              f"from {low} to {low + mask.bit_length() - 1}")
