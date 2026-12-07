"""Bind the formatter's fixed suffix sweep to both staged executable images."""
import argparse
from pathlib import Path
import re

from check_cache import instructions
from check_decomposition_native import compare_encoder
from check_wipe import block
from compare_response_decoder import Image

CLIENT = "878d4d2ad9a6b2719fc866f95af4038292e4cc2335476f761111d0dc2e5300a9"
HELPER = "d72eb152f86c7a608b4d8e23b93d2b25ff3952fbe1b623cd7c3bd3241de08cba"
DIRECT_CLIENT = "0a01533dcf9d2b1c7e14024482fff70a2925763fcd4f669ae1f298e5ac1e7106"
DIRECT_HELPER = "888ab2ed8429f7d968029feba65648c9db57e9ea35e173d214fe08a569add425"
UTF8_CLIENT = "ea6fea467f27c4c984eefdb42317b1c4dc2c14c04e0a3eb5d9d87f3c4a0f2144"
UTF8_HELPER = "45e3b7c7a9171b012f9dcba1fef90922a9a1a34328c94eb509a976b99c0a8b61"
SUFFIX = b"<|im_end|>\n<|im_start|>assistant\n<think>\n\n</think>\n\n"


def check_validation(image, suffix):
    finish = instructions(image.path, "15in_place_format6finish", "t")
    root = min(finish)
    prepare = instructions(image.path, "9v3_prompt12prepare_read", "T")
    block(prepare, min(prepare)+0x2d, f"""lea 0x18(%rsp),%rdi
mov %r12,%rsi
mov %r15,%rdx
call {root:x}""")
    block(finish, root+0x13, f"""mov %rdx,0x10(%rsp)
cmp $0x40,%rdx
jbe {root+0x2c:x}""")
    block(finish, root+0x2c, """sete %r10b
mov $0x3f,%ecx
xor %edi,%edi
xor %r15d,%r15d
xor %r9d,%r9d
nopl (%rax)""")
    # The only data-address registers in the loop are the unchanged input
    # and stack bases, and the countdown. LEA here is register arithmetic.
    ops = set("mov movzbl and test setns lea cmp setb setl sete setne setae or sub cmpb".split())
    accesses = []
    for pc, (_, asm) in finish.items():
        if not root+0x40 <= pc < root+0x11b:
            continue
        op, operands = asm.split(" ", 1)
        if op not in ops or operands.split(",")[-1] in {
            "%rsi","%esi","%si","%sil","%rsp","%esp","%sp","%spl","%rcx","%ecx","%cx","%cl","%ch"
        }:
            raise ValueError(f"unexpected validator instruction {asm}")
        if "(" in asm and op != "lea":
            accesses.append(asm)
    if accesses != ["mov %r9b,0x7(%rsp)", "movzbl 0x11(%rsi,%rcx,1),%r12d",
                    "movzbl 0x12(%rsi,%rcx,1),%eax", "setl 0x6(%rsp)",
                    "cmpb $0xc0,0x13(%rsi,%rcx,1)", "setl 0x5(%rsp)",
                    "cmpb $0xc0,0x14(%rsi,%rcx,1)", "cmp %rcx,0x10(%rsp)",
                    "and 0x7(%rsp),%r11b", "and 0x5(%rsp),%r11b", "and 0x6(%rsp),%r11b"]:
        raise ValueError("different validation accesses")
    block(finish, root+0x11b, f"""add $0xffffffffffffffff,%rcx
jb {root+0x40:x}
test %r10b,%r10b
je {root+0x15d:x}""")
    block(finish, root+0x138, f"""mov %rsi,%rdi
mov %rsi,%rbx
mov 0x10(%rsp),%rsi
mov %rsi,%r14
call {suffix:x}""")


def check_suffix_kernel(image, code):
    start = min(code)
    cursor = block(code, start, "xor %eax,%eax\nlea -0x1(%rsp),%rcx")
    literal = bytearray()
    for reg, width in enumerate((16, 16, 16, 4)):
        cursor, asm = code[cursor]
        op = "movdqa" if width == 16 else "movd"
        load = re.fullmatch(rf"{op} (-?0x[0-9a-f]+)\(%rip\),%xmm{reg}", asm)
        if not load:
            raise ValueError("different suffix literal load")
        literal.extend(image.data(".rodata", cursor + int(load[1], 16), width))
    if literal != SUFFIX:
        raise ValueError("wrong suffix")
    loop = block(code, cursor, "nopw 0x0(%rax,%rax,1)")
    end = block(code, loop, f"""cmp %rax,%rsi
sete %dl
neg %dl
mov %dl,-0x1(%rsp)
movzbl -0x1(%rsp),%edx
movd %edx,%xmm4
punpcklbw %xmm4,%xmm4
pshuflw $0x0,%xmm4,%xmm4
pshufd $0x44,%xmm4,%xmm5
movdqu 0x11(%rdi,%rax,1),%xmm6
movdqu 0x21(%rdi,%rax,1),%xmm7
movdqu 0x31(%rdi,%rax,1),%xmm8
movdqa %xmm5,%xmm9
pandn %xmm6,%xmm9
movdqa %xmm5,%xmm6
pand %xmm0,%xmm6
por %xmm9,%xmm6
movdqu %xmm6,0x11(%rdi,%rax,1)
movdqa %xmm5,%xmm6
pandn %xmm7,%xmm6
movdqa %xmm5,%xmm7
pand %xmm1,%xmm7
por %xmm6,%xmm7
movdqu %xmm7,0x21(%rdi,%rax,1)
movdqa %xmm5,%xmm6
pandn %xmm8,%xmm6
pand %xmm2,%xmm5
por %xmm6,%xmm5
movdqu %xmm5,0x31(%rdi,%rax,1)
movd 0x41(%rdi,%rax,1),%xmm5
movdqa %xmm4,%xmm6
pandn %xmm5,%xmm6
pand %xmm3,%xmm4
por %xmm6,%xmm4
movd %xmm4,0x41(%rdi,%rax,1)
inc %rax
cmp $0x41,%rax
jne {loop:x}
ret""")
    if end != code[max(code)][0]:
        raise ValueError("incomplete suffix kernel check")


def check(binary, checksum, *, direct=False, fixed_utf8=False, validation=check_validation):
    image = Image(binary, checksum)
    (symbol,) = [name for name in image.functions if re.search(r"12fixed_suffix5place(?:\.llvm\.[0-9]+)?$", name)]
    code = instructions(binary, symbol, "t")
    start = min(code)
    check_suffix_kernel(image,code)
    if fixed_utf8:
        validation(image, start)
        return
    if direct:
        prepare = instructions(binary, "9v3_prompt12prepare_read", "T")
        root = min(prepare)
        block(prepare, root+0x11, "mov %rcx,%r14\nmov %rdx,%r15\nmov %rsi,%r12")
        cursor = block(prepare, root+0x2f, f"""cmp $0x40,%r15
ja {root+0x51:x}
lea 0x11(%r12),%rsi
lea 0x18(%rsp),%rdi
mov %r15,%rdx""")
        end, asm = prepare[cursor]
        disp = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)", asm)
        if not disp or not image.names[image.slots[end+int(disp[1],16)]].endswith("8converts9from_utf8"):
            raise ValueError("different in-place UTF-8 validation")
        block(prepare, end, f"mov $0x3,%al\ncmpl $0x1,0x18(%rsp)\njne {root+0x5c:x}")
        # The successful path stores the 17 public prefix bytes and invokes
        # the sweep on the same base that supplied the validation slice.
        for offset, reg, op, expected in ((0x5c, "%eax", "movzbl", b"\n"),
                                          (0x68, "%xmm0", "movups", b"<|im_start|>user")):
            end, asm = prepare[root+offset]
            load = re.fullmatch(rf"{op} (-?0x[0-9a-f]+)\(%rip\),{reg}", asm)
            if not load or image.data(".rodata",end+int(load[1],16),len(expected)) != expected:
                raise ValueError("different prefix constant")
        block(prepare, root+0x63, "mov %al,0x10(%r12)")
        block(prepare, root+0x6f, f"""movups %xmm0,(%r12)
mov %r12,%rdi
mov %r15,%rsi
call {start:x}
add $0x45,%r15""")
        return
    prepare = instructions(binary, "9v3_prompt7prepare", "T")
    call, = [pc for pc, (_, asm) in prepare.items() if asm == f"call {start:x}"]
    block(prepare, call-11, f"""lea 0x20(%rsp),%r13
mov %r13,%rdi
mov %r15,%rsi
call {start:x}
add $0x45,%r15""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "helper", "previous_helper"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--direct-input", action="store_true")
    parser.add_argument("--fixed-utf8", action="store_true")
    args = parser.parse_args()
    client, helper = (DIRECT_CLIENT,DIRECT_HELPER) if args.direct_input else (CLIENT,HELPER)
    if args.fixed_utf8:
        client, helper = UTF8_CLIENT, UTF8_HELPER
    check(args.client, client, direct=args.direct_input, fixed_utf8=args.fixed_utf8)
    check(args.helper, helper, direct=args.direct_input, fixed_utf8=args.fixed_utf8)
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    print("both linked suffix loops and bounded request controls matched")
