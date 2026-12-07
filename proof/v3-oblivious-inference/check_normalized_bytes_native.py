"""Check the normalized UTF-8 placement schedule in both linked binaries."""
import argparse
from pathlib import Path
import re

from check_cache import instructions
from check_combining_native import check as check_combining, check_decomposition_capacity
from check_composition_native import addresses, check_rounds, transfers
from check_decomposition_native import compare_encoder
from check_fixed_order_native import check_insert
from check_wipe import block
from compare_response_decoder import Image

CLIENT = "f8743af02809ac6870a7d2f87df8b79b59e1bd27677fdc0948a7a9ec4137b258"
HELPER = "595977b55e473bb6614524ef90e47476a392f549e934abe47607d7a233f7f46d"


def check(path, checksum):
    image = Image(path, checksum)
    check_combining(path, checksum)
    classes = min(instructions(path, "14combining_scan6lookup", "t"))
    insertion = check_insert(path)
    order = instructions(path, "13ordered_batch9formatted", "t")
    o = min(order)
    block(order, o+0x7c, "xor %r13d,%r13d")
    block(order, o+0x261, f"add $0x18,%r13\ncmp $0xc78,%r13\njne {o+0x80:x}")
    if transfers(order, o+0x80, o+0x26c) != [f"call {classes:x}", f"call {insertion:x}"]*4:
        raise ValueError("different canonical ordering schedule")
    if set(addresses(order, o+0x80, o+0x26c)) != {"%rsp", "%rsp,%r13,1"}:
        raise ValueError("different canonical ordering accesses")
    block(order, o+0x2c2, f"inc %rdx\ncmp %rdx,%rax\njne {o+0x2a0:x}")
    compose = check_rounds(path, image, classes)

    placement = instructions(path, "22fixed_normalized_bytes5place", "t")
    encoder = instructions(path, "22fixed_normalized_bytes7bounded", "t")
    check_byte_placement(placement, encoder)
    e = min(encoder)
    (symbol,) = [name for name in image.functions if re.search(r"15encode_selected(?:\.llvm\.[0-9]+)?$", name)]
    caller = instructions(path, symbol, "t")
    c = min(caller)
    block(caller,c+0xdd,f"""cmp $0xa4,%rbp
jbe {c+0x4c6:x}
call {compose:x}
cmp $0x105,%r13
jne {c+0x4cb:x}
lea 0x60(%rsp),%rdi
mov $0x105,%r9d
mov %rbx,%rsi
mov %rbp,%rdx
mov %rax,%rcx
mov 0x18(%rsp),%r8
call {e:x}""")


def check_placement(placement):
    p = min(placement)
    block(placement, p+0x3a, f"""xor %r13d,%r13d
mov %rsp,%r14
cmp %r13,%rsi
je {p+0x105:x}
movzbl (%rdi,%r13,1),%r15d""")
    block(placement, p+0xe2, f"""mov %r15b,(%rdi,%r13,1)
inc %r13
cmp $0x105,%r13
jne {p+0x40:x}""")
    if transfers(placement,p,p+0x105) != [f"je {p+0x105:x}", f"jne {p+0x40:x}", "ret"]:
        raise ValueError("different placement control flow")
    if set(addresses(placement,p,p+0x105)) != {"%rsp", "%rdi,%r13,1"}:
        raise ValueError("different placement addresses")


def check_byte_placement(placement, encoder):
    check_placement(placement)
    p = min(placement)
    e = min(encoder)
    block(encoder, e+0x2c, "xor %edx,%edx\nxor %ecx,%ecx")
    block(encoder, e+0x40, f"""cmp %rcx,0x20(%rsp)
je {e+0x273:x}
mov 0x38(%rsp),%rax
mov %rcx,0x10(%rsp)
mov 0x10(%rsp),%rcx
mov (%rax,%rcx,4),%ecx""")
    block(encoder, e+0x1ed, f"call {p:x}\nmov 0x10(%rsp),%rcx")
    block(encoder, e+0x229, f"inc %rcx\ncmp $0xa5,%rcx\njne {e+0x40:x}")
    if transfers(encoder,e,e+0x239) != [f"je {e+0x273:x}", f"call {p:x}", f"jne {e+0x40:x}"]:
        raise ValueError("different encoder control flow")
    if set(addresses(encoder,e,e+0x239)) != {"%rsp", "%rax,%rcx,4"}:
        raise ValueError("different encoder addresses")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("client", "helper", "previous_helper"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    check_decomposition_capacity()
    check(args.client, CLIENT)
    check(args.helper, HELPER)
    compare_encoder(args.helper, args.previous_helper, padded=True, formatted=True)
    print("both normalized-byte schedules and bounded request controls matched")
