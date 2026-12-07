"""Check the post-request socket close in the pinned V3 client."""
import argparse
import hashlib
from pathlib import Path

from check_cache import instructions
from check_wipe import block
from check_sqrt import output
from compare_stack_wipe import relocations, symbols
from development_profiles import REPLY_CLOSE_CLIENT


def check(client):
    if hashlib.sha256(client.read_bytes()).hexdigest() != REPLY_CLOSE_CLIENT:
        raise ValueError("different V3 client")
    code = instructions(client,"12nitro_client4main","t")
    block(code,0x5b0dce,"""lea 0xa0(%rsp),%rdi
lea 0xc(%rsp),%rsi
lea 0x760(%rsp),%rcx
mov $0x41c,%r8d
mov %r12,%rdx
call 5b6030
mov 0xc(%rsp),%edi
call *0x426ac5(%rip)
mov 0xa0(%rsp),%rax
mov 0xa8(%rsp),%rbp
cmp $0xffffffffffffffff,%rax
je 5b0e80""")
    if "8protocol7request" not in symbols(client)[0x5b6030]:
        raise ValueError("different request target")
    slot = code[0x5b0df5][0]+0x426ac5
    close = relocations(client)[slot]
    # The libc entry has multiple aliases at the same address.
    symbol_lines = output("nm","-n",client).splitlines()
    if f"{close:016x} T __libc_close" not in symbol_lines:
        raise ValueError("different close target")
    libc = instructions(client," __libc_close","T")
    block(libc,close,"""sub $0x10,%rsp
movslq %edi,%rdi
xor %r9d,%r9d
xor %r8d,%r8d
push $0x3
xor %ecx,%ecx
xor %edx,%edx
xor %esi,%esi
call 8e2590
add $0x18,%rsp
ret""")
    if not any(line.split() == ["00000000008e2590", kind, "__syscall_cancel"]
               for line in symbol_lines for kind in ("T","t")):
        raise ValueError("different libc syscall adapter")
    print("request return passes the stream descriptor to libc close before inspecting the reply")


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    check(cli.parse_args().client)
