"""Check the ordering loops in both linked images and compare request outputs."""
import argparse
from pathlib import Path
import re
import subprocess

from check_cache import instructions
from check_combining_native import check as check_lookup, check_decomposition_capacity
from check_decomposition_native import compare_encoder
from check_wipe import block

CLIENT = "3bd7811f07208252f6c8d98c2140b2907c72ddae9cd5738cd4a91b255a792991"
HELPER = "ecda5b521246b122c2ec11769f365ee63359a59b5b1a077830899244ec49c82b"


def inline_validation(image, suffix):
    code = instructions(image.path, "9v3_prompt12prepare_read", "T")
    root = min(code)
    block(code, root+0x43, "sete %dil\nmov $0x3f,%eax")
    loop = [asm for pc, (_, asm) in code.items() if root+0x60 <= pc < root+0x142]
    if any(asm.startswith(("j", "call", "ret")) for asm in loop):
        raise ValueError("different inlined validator control flow")
    accesses = [asm for asm in loop if "(" in asm and not asm.startswith("lea ")]
    if accesses != ["mov %sil,0xf(%rsp)", "mov 0x10(%rsp),%r8",
                    "movzbl 0x11(%r8,%rax,1),%r13d", "movzbl 0x12(%r8,%rax,1),%r15d",
                    "setl 0xe(%rsp)", "cmpb $0xc0,0x13(%r8,%rax,1)",
                    "cmpb $0xc0,0x14(%r8,%rax,1)", "mov 0x28(%rsp),%r13",
                    "and 0xf(%rsp),%r12b", "and 0xe(%rsp),%r12b"]:
        raise ValueError("different inlined validator accesses")
    block(code, root+0x142, f"add $0xffffffffffffffff,%rax\njb {root+0x60:x}")
    block(code, root+0x175, f"mov %rbp,%rdi\nmov %r13,%rsi\ncall {suffix:x}")


def check_insert(path):
    insert = instructions(path, "11fixed_order6insert", "t")
    entry = min(insert)
    branches = [asm for _, asm in insert.values() if asm.startswith(("j", "call", "ret"))]
    if branches != [f"jne {entry+0x20:x}", f"jne {entry+0x70:x}", "ret"]:
        raise ValueError("insertion control flow changed")
    block(insert, entry+0x59, f"cmp $0xa5,%r10\njne {entry+0x20:x}")
    block(insert, entry+0xc9, f"cmp $0xa5,%r9\njne {entry+0x70:x}")
    block(insert, entry+0x12, "xor %r10d,%r10d")
    block(insert, entry+0x6a, "xor %r9d,%r9d")
    for pc, (_, asm) in insert.items():
        # r9 is reused for a fixed stack address before the second sweep.
        watched = ("%rdi", "%edi", "%r10", "%r10d") if pc < entry+0x62 else ("%rdi", "%edi", "%r9", "%r9d")
        if asm.split(",")[-1] in watched and not asm.startswith(("cmp ", "test ")):
            if pc-entry not in (0x12, 0x6a):
                raise ValueError("unexpected insertion address-register write")
    block(insert, entry+0x3d, "inc %r10")
    block(insert, entry+0xc3, "inc %r9")
    memory = [asm for _, asm in insert.values() if "(" in asm and "nop" not in asm and not asm.startswith("lea ")]
    if memory != [
        "cmp %r8d,0x4(%rdi,%r10,8)", "mov %rax,-0x8(%rsp)", "and -0x8(%rsp),%rax",
        "mov (%rdi,%r9,8),%r11", "mov %rbx,-0x8(%rsp)", "and -0x8(%rsp),%r10",
        "mov %rbx,-0x8(%rsp)", "and -0x8(%rsp),%rbx", "mov %rbx,(%rdi,%r9,8)",
    ]:
        raise ValueError("different insertion memory accesses")
    return entry


def check(path, checksum, validation=inline_validation, batch=None):
    check_lookup(path, checksum, validation)
    lookup = min(instructions(path, "14combining_scan6lookup", "t"))
    entry = check_insert(path)
    if batch is None:
        batch = instructions(path, "13ordered_batch9formatted", "t")
    start = min(batch)
    padded = batch.get(start+0x7c, (None, None))[1] == "xor %r13d,%r13d"
    block(batch, start+(0x7c if padded else 0x7b), "xor %r13d,%r13d")
    block(batch, start+(0x261 if padded else 0x25a), f"add $0x18,%r13\ncmp $0xc78,%r13\njne {start+0x80:x}")
    loop = [asm for pc, (_, asm) in batch.items() if start+0x80 <= pc < start+(0x26c if padded else 0x265)]
    transfers = [asm for asm in loop if asm.startswith(("j", "call", "ret"))]
    if transfers != [f"call {lookup:x}", f"call {entry:x}"] * 4:
        raise ValueError("expected four unconditional lookup and insertion pairs")
    for asm in loop:
        for address in re.findall(r"\(([^)]+)\)", asm):
            if address not in ("%rsp", "%rsp,%r13,1", "%rip"):
                raise ValueError(f"unexpected ordering-loop address in {asm}")
    block(batch, start+0x2a0, f"""cmp {"%r14" if padded else "%rbp"},%rdx
mov $0x0,%esi
sbb %esi,%esi
mov 0x28(%rsp,%rdx,8),%edi
mov %esi,0x8(%rsp)
mov (%r9,%rdx,4),%esi
xor %esi,%edi
and 0x8(%rsp),%edi
xor %esi,%edi
mov %edi,(%r9,%rdx,4)
inc %rdx
cmp %rdx,%rax
jne {start+0x2a0:x}""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("client", "helper", "previous_helper"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check_decomposition_capacity()
    check(args.client, CLIENT)
    check(args.helper, HELPER)
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    marks = ["\u0315", "\u0300", "\u0301", "\u0327"]
    for first in marks + ["a", "\0"]:
        for second in marks + ["b"]:
            prompt = (first + second) * 15
            reference, candidate = (subprocess.check_output([exe], input=prompt.encode())
                                    for exe in (args.previous_helper, args.helper))
            if not any(reference) or candidate != reference:
                raise ValueError("changed encoding on repeated combining-mark input")
    print("fixed-order machine loops and bounded encoder controls matched")
