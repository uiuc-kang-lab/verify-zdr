"""Check the complete x86-64 reply-validation block in the release client."""
import argparse
import re
from pathlib import Path

from check_sqrt import disassemble, output


# At entry RSI addresses the 16-byte input, RDI the 12-byte result.
# The write to SIL is after the final input load. RDI is never reassigned.
# Push and pop save RBX. The stack mask and return address use fixed offsets.
EXPECTED = """
push %rbx
mov 0x4(%rsi),%ecx
mov 0xc(%rsi),%eax
mov %ecx,%edx
xor $0x1000000,%edx
xor %r8d,%r8d
or %eax,%edx
sete %r8b
xor %r9d,%r9d
cmp $0x2000000,%ecx
bswap %ecx
mov 0x8(%rsi),%r10d
mov %r10d,%edx
bswap %edx
bswap %eax
sete %r9b
cmpl $0x31413356,(%rsi)
sete %sil
cmp $0x25180,%edx
setb %r11b
cmp $0x25180,%eax
setb %bl
and %r11b,%bl
and %sil,%bl
add $0xa4affe00,%r10d
test $0xfdffffff,%r10d
cmove %r8d,%r9d
and %bl,%r9b
movzbl %r9b,%esi
neg %esi
mov %esi,-0x4(%rsp)
lea -0x4(%rsp),%rsi
mov -0x4(%rsp),%esi
and %esi,%edx
and %esi,%eax
and %esi,%ecx
mov %edx,(%rdi)
mov %eax,0x4(%rdi)
mov %ecx,0x8(%rdi)
pop %rbx
ret
""".strip().splitlines()


# The wire helper stores two physical tokens and preserves the refusal
# bit in EBP. After the tokenizer returns, a register mask selects status
# 3 on refusal. Length and status return in RAX and EDX for every case.
PREPARE = """
push %rbp
push %r15
push %r14
push %rbx
sub $0x18,%rsp
mov %rcx,%rbx
mov %rdx,%r14
mov %rsi,%r15
mov %rdi,%rsi
lea 0xc(%rsp),%rdi
call PARSER
mov 0x14(%rsp),%edx
mov $0x2505b,%eax
mov 0xc(%rsp),%ecx
xor %eax,%ecx
xor 0x10(%rsp),%eax
xor %esi,%esi
xor %ebp,%ebp
test %edx,%edx
setne %sil
sete %bpl
neg %esi
mov %esi,0xc(%rsp)
lea 0xc(%rsp),%rsi
and 0xc(%rsp),%ecx
xor $0x2505b,%ecx
xor %esi,%esi
cmp $0x2,%edx
sete %sil
neg %esi
mov %esi,0xc(%rsp)
lea 0xc(%rsp),%rdx
and 0xc(%rsp),%eax
xor $0x2505b,%eax
mov %ecx,(%r15)
mov %eax,0x4(%r15)
mov $0x2,%esi
mov %r15,%rdi
mov %r14,%rdx
mov %rbx,%rcx
mov $0x1,%r8d
call SLOTS
neg %ebp
mov %ebp,0xc(%rsp)
lea 0xc(%rsp),%rcx
mov %edx,%ecx
xor $0x3,%ecx
and 0xc(%rsp),%ecx
xor %ecx,%edx
cmp $0x3,%edx
mov $0x3,%ecx
cmovae %ecx,%edx
add $0x18,%rsp
pop %rbx
pop %r14
pop %r15
pop %rbp
ret
""".strip()


def shared_answer(code, pc):
    # A successful length through 256, including zero, reaches release_response.
    pc, asm = code[pc]
    if " ".join(asm.split()) != "cmp $0x101,%rax":
        raise ValueError("answer length guard differs")
    pc, asm = code[pc]
    if asm.split()[0] != "jae":
        raise ValueError("answer capacity edge differs")
    for expected in ("lea 0x50(%rsp),%rsi", "xor %edi,%edi", "mov %rax,%rdx"):
        pc, asm = code[pc]
        if " ".join(asm.split()) != expected:
            raise ValueError("release arguments differ")
    _, asm = code[pc]
    if asm.split()[0] != "call" or "12nitro_client16release_response" not in asm:
        raise ValueError("answer edge misses delivery")


def uniform_failure(binary, code, pc):
    # The non-answer edge loads one fixed error vtable and then zeroizes
    # the complete reply buffer and both token words before common cleanup.
    end, asm = code[pc]
    lea = re.fullmatch(r"lea\s+(-?0x[0-9a-f]+)\(%rip\),%rbp\s+#.*", asm)
    if not lea:
        raise ValueError("expected one fixed non-answer vtable")
    table = end + int(lea[1], 16)
    display, = [int(row.split()[0], 16) for row in output("nm", binary).splitlines()
                if "7NoReply" in row and row.endswith("7Display3fmt")]
    if not any(row.split()[0:1] == [f"{table+32:016x}"] and
               row.split()[-2:] == ["R_X86_64_RELATIVE", f"{display:x}"]
               for row in output("readelf", "-Wr", binary).splitlines()):
        raise ValueError("non-answer edge uses a different error type")
    _, asm = code[end]
    if asm.split()[0] != "jmp":
        raise ValueError("expected direct jump to reply cleanup")
    pc = int(asm.split()[1], 16)
    for expected in ("xor %eax,%eax", "data16 data16 data16 cs nopw 0x0(%rax,%rax,1)"):
        pc, asm = code[pc]
        if " ".join(asm.split()) != expected:
            raise ValueError("non-answer wipe entry differs")
    loop = pc
    wipe = [f"movb $0x0,0x{offset:x}(%rsp,%rax,1)" for offset in range(0x50,0x54)]
    for expected in [*wipe, "add $0x4,%rax", "cmp $0x100,%rax", f"jne {loop:x}",
                     "movl $0x0,0x8(%rsp)", "movl $0x0,0xc(%rsp)"]:
        pc, asm = code[pc]
        if " ".join(asm.split(" <")[0].split()) != expected:
            raise ValueError("non-answer reply wipe differs")


def reader_refusal(binary, code, pc):
    from compare_stack_wipe import rodata
    pc, asm = code[pc]
    if " ".join(asm.split()) != "movq $0xffffffffffffffff,0x0(%r13)":
        raise ValueError("expected borrowed reader error")
    pc, asm = code[pc]
    address = re.fullmatch(r"lea\s+(-?0x[0-9a-f]+)\(%rip\),%rax\s+#.*", asm)
    if not address:
        raise ValueError("reader refusal uses a variable message")
    base, data = rodata(binary)
    index = pc + int(address[1],16) - base
    if index < 0 or data[index:index+9] != b"no answer":
        raise ValueError("different reader refusal message")
    for expected in ("mov %rax,0x8(%r13)", "movq $0x9,0x10(%r13)"):
        pc, asm = code[pc]
        if " ".join(asm.split()) != expected:
            raise ValueError("reader refusal result differs")


def delivery_call(binary, entry):
    # Resolve the ordinary caller's indirect CALL through its ELF relocation.
    # Its return address also identifies the measurement's terminal breakpoint.
    slot, = [int(row.split()[0],16) for row in output("readelf","-Wr",binary).splitlines()
             if row.split()[-2:] == ["R_X86_64_RELATIVE",f"{entry:x}"]]
    symbols = [row.split()[-1] for row in output("nm",binary).splitlines() if row.split()]
    finish = [name for name in symbols if "12nitro_client14uniform_decode6finish" in name]
    if finish:
        from addressed_reference import digest
        from check_allocation_free_withheld import CLIENT as WITHHELD_CLIENT
        from check_uniform_decode import CLIENT, check_finish
        from compare_response_decoder import Image
        from check_uniform_qualification import routine
        from check_common_refusal import CLIENT as COMMON_CLIENT, check_gate
        pin = digest(binary)
        if pin == COMMON_CLIENT:
            image = Image(binary, COMMON_CLIENT)
            body = routine(image,finish[0])
            check_gate(image,body,routine(image,"12nitro_client16release_response"))
            return body[min(body)+0xd2][0]
        withheld = pin == WITHHELD_CLIENT
        image = Image(binary,WITHHELD_CLIENT if withheld else CLIENT)
        name, = finish
        body = routine(image,name)
        check_finish(image,body,allocation_free_withheld=withheld)
        return body[min(body)+0xd3][0]
    caller, = [name for name in symbols if name.endswith(("17v3_private_record4main","12nitro_client4main","17v3_addressed_exit4main","17v3_addressed_gate4main","26v3_addressed_balanced_gate4main"))]
    _, _, code = disassemble(binary,caller,kind_expected="t")
    genuine = [name for name in symbols if name.endswith("12nitro_client15genuine_request")]
    if genuine:
        caller, = genuine
        main_calls = [asm.split()[:2] for _,asm in code.values()]
        start, _, code = disassemble(binary,caller,kind_expected="t")
        cover, _, _ = disassemble(binary,"12nitro_client13cover_request",kind_expected="t")
        if any(main_calls.count(["call",f"{target:x}"]) != 1 for target in (start,cover)):
            raise ValueError("shared client entry misses the enrolled role calls")
    rows = list(code.values())
    matches = []
    for i,(end,asm) in enumerate(rows):
        operand = re.fullmatch(r"call\s+\*(-?0x[0-9a-f]+)\(%rip\).*",asm)
        if operand and end + int(operand[1],16) == slot:
            matches.append(i)
    site, = matches
    if caller.endswith("26v3_addressed_balanced_gate4main"):
        from check_balanced_sidecar import check_caller
        check_caller(binary, code, rows[site][0])
        return rows[site][0]
    if caller.endswith(("17v3_addressed_exit4main", "17v3_addressed_gate4main")):
        from check_addressed_exit import check_caller
        check_caller(binary, code, rows[site][0], gated=caller.endswith("17v3_addressed_gate4main"))
        return rows[site][0]
    before = [" ".join(asm.split()) for _,asm in rows[site-2:site]]
    after = [" ".join(asm.split(" <")[0].split()) for _,asm in rows[site+1:site+3]]
    reader = caller.endswith("17v3_private_record4main")
    borrowed = reader and not any(name.endswith("13reply_failure") for name in symbols)
    reader_buffer = "0xd00" if borrowed else "0x4f0"
    arguments = ([f"lea {reader_buffer}(%rsp),%rdx","mov $0x100,%ecx"] if reader else
                 ["mov $0x100,%ecx","mov %rax,%rdi"])
    if before != arguments:
        raise ValueError("unreviewed caller or delivery capacity")
    if after[0] != "test %dl,%dl" or after[1].split()[0] != ("je" if genuine or borrowed else "jne"):
        raise ValueError("first caller decision differs from the answer-presence test")
    if borrowed:
        reader_refusal(binary, code, rows[site+2][0])
        return rows[site][0]
    if genuine:
        shared_answer(code, int(after[1].split()[1], 16))
        uniform_failure(binary, code, rows[site+2][0])
        return rows[site][0]
    failure, _, _ = disassemble(binary, "13reply_failure", kind_expected="t")
    pc = int(after[1].split()[1],16)
    expected = (["movzbl %dl,%esi","mov %rbx,%rdi"] if reader else ["movzbl %dl,%edi"])
    for op in [*expected, f"call {failure:x}"]:
        pc, asm = code[pc]
        if " ".join(asm.split(" <")[0].split()) != op:
            raise ValueError("non-answer edge misses the diagnostic handler")
    return rows[site][0]


def check(binary):
    parser, _, body = disassemble(binary, "7v3_wire17parse_reply_words", kind_expected="t")
    actual = [" ".join(asm.split()) for _, asm in body.values()]
    if actual != EXPECTED:
        raise ValueError("reply validator differs from the audited instruction sequence")
    entry, _, wrapper = disassemble(binary, "7v3_wire19decode_for_delivery")
    slots, _, _ = disassemble(binary, "15verified_decode13prepare_slots", kind_expected="t")
    expected = PREPARE.replace("PARSER", f"{parser:x}").replace("SLOTS", f"{slots:x}").splitlines()
    actual = [" ".join(asm.split(" <")[0].split()) for _, asm in wrapper.values()]
    if actual != expected:
        raise ValueError("reply preparation or its status return differs")
    delivery_call(binary, entry)
    return len(EXPECTED) + len(expected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    print(f"{check(parser.parse_args().binary)} parser and status instructions")
