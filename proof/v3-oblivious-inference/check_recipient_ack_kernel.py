"""Replay AF_UNIX ACK chunk sizing in the common service-bound guest kernel."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from check_guest_sleep_remainder import ELF_SHA256, text_symbol
from check_recipient_wait_runtime import Code
from check_recipient_completion_order import require

ACK_BYTES = 27


def check(kernel):
    elf = kernel.read_bytes()
    require(sha256(elf).hexdigest() == ELF_SHA256, "different guest kernel")
    return check_body(kernel, elf)


def check_body(kernel, elf):
    def symbol(i, name):
        return text_symbol(elf, i, name)
    send = symbol(69839, "unix_stream_sendmsg")
    recv = symbol(69851, "unix_stream_recvmsg")
    read = symbol(69847, "unix_stream_read_generic")
    actor = symbol(69727, "unix_stream_read_actor")
    create = symbol(69827, "unix_create1")
    init = symbol(59761, "sock_init_data")
    init_uid = symbol(59759, "sock_init_data_uid")
    copy = symbol(60231, "skb_copy_datagram_from_iter")

    queue = symbol(59917, "skb_queue_tail")
    copy_out = symbol(60251, "skb_copy_datagram_iter")
    dispatch = symbol(78461, "__x86_indirect_thunk_rax")

    def inspect(start, size, rows):
        code = Code(kernel, [(start,start+size)])
        code.operands([(start + offset, op, args) for offset, op, args in rows])
    inspect(create,0x80,[(0x3b,"mov","$0xffffffff82996b20,%rcx"),(0x72,"call",hex(init))])
    inspect(init,0x4c,[(0x22,"call",hex(init_uid)),(0x47,"call",hex(init_uid))])
    inspect(init_uid,0xd2,[(0xbe,"mov","0x1247288(%rip),%eax"),(0xcb,"mov","%eax,0x14c(%rbx)")])
    address = init_uid + 0xc4 + 0x1247288
    data = subprocess.check_output(["objdump","-s",f"--start-address={address}",
                                    f"--stop-address={address+4}",kernel],text=True)
    initial = re.search(rf"^ {address:x} ([0-9a-f]{{8}}) ",data,re.M)
    require(initial, "missing kernel send buffer default")
    sndbuf = int.from_bytes(bytes.fromhex(initial[1]),"little")

    inspect(send,0x4e2,[
        (0x1f,"mov","%rdx,-0x70(%rbp)"),(0xb2,"and","$0x1,%ecx"),
        (0x102,"mov","-0x70(%rbp),%rbx"),(0x113,"mov","%ebx,-0x78(%rbp)"),
        (0x118,"xor","%r13d,%r13d"),(0x130,"jmp",hex(send+0x295)),
        (0x295,"mov","-0x78(%rbp),%r12d"),(0x29e,"sub","%r13d,%r12d"),
        (0x2a1,"test","$0x8000000,%eax"),(0x2a6,"je",hex(send+0x135)),
        (0x139,"mov","$0x8ec0,%edx"),(0x148,"mov","0x14c(%rdi),%eax"),
        (0x14e,"sar","$1,%eax"),(0x150,"sub","$0x40,%eax"),
        (0x153,"cmp","%edx,%eax"),(0x155,"cmovg","%edx,%eax"),
        (0x158,"cmp","%eax,%r12d"),(0x15b,"cmovg","%eax,%r12d"),
        (0x1c7,"testb","$0x8,0x47(%rax)"),(0x1cb,"jne",hex(send+0x3b0)),
        (0x1e7,"mov","%r12d,%ecx"),(0x1ec,"mov","%r12d,0x70(%rbx)"),
        (0x1fa,"call",hex(copy)),(0x202,"test","%eax,%eax"),(0x204,"jne",hex(send+0x439)),
        (0x252,"lea","0xd8(%r14),%rdi"),(0x259,"add","%r12d,%r13d"),
        (0x25c,"call",hex(queue)),(0x278,"mov","-0x70(%rbp),%rcx"),
        (0x27c,"movslq","%r13d,%rax"),(0x27f,"cmp","%rcx,%rax"),
        (0x282,"jae",hex(send+0x465)),(0x473,"and","$0x1,%ecx"),
        (0x478,"je",hex(send+0x4a0)),(0x4b6,"je",hex(send+0x307)),
        (0x31e,"mov","%r13d,%eax"),
    ])
    inspect(recv,0x86,[(0x36,"mov","0x28(%rdi),%rax"),(0x3a,"movq",f"${hex(actor)},-0x38(%rbp)"),
                      (0x46,"mov","%rdx,-0x18(%rbp)"),(0x4a,"cmp","$0xffffffff82996b20,%rax"),
                      (0x50,"je",hex(recv+0x73)),(0x78,"lea","-0x38(%rbp),%rdi"),
                      (0x7c,"call",hex(read))])
    inspect(read,0xa74,[
        (0x3f,"mov","0x20(%rdi),%rax"),(0x69,"mov","%rax,-0x88(%rbp)"),
        (0xd2,"xor","%r15d,%r15d"),(0x15b,"mov","0xd8(%rcx),%r13"),
        (0x4b6,"mov","0x44(%r13),%edx"),(0x4ba,"mov","0x70(%r13),%eax"),
        (0x4c5,"add","%r15d,%edx"),(0x4c8,"sub","%edx,%eax"),
        (0x4ca,"mov","-0x88(%rbp),%edx"),(0x4d0,"cmp","%edx,%eax"),
        (0x4d2,"cmovbe","%eax,%edx"),(0x4da,"mov","%edx,%r12d"),
        (0x4fd,"mov","%r12d,%edx"),(0x506,"mov","(%rcx),%rax"),
        (0x509,"call",hex(dispatch)),(0x51a,"mov","%eax,%r12d"),
        (0x328,"mov","-0x90(%rbp),%eax"),(0x32e,"test","%eax,%eax"),
        (0x330,"cmovne","%eax,%r12d"),(0x34e,"mov","%r12d,%eax"),
        (0x9f1,"add","%r14d,0x44(%r13)"),(0xa28,"mov","0x44(%r12),%eax"),
        (0xa2d,"cmp","%eax,0x70(%r12)"),(0xa5b,"cmpq","$0x0,-0x88(%rbp)"),
        (0xa63,"jne",hex(read+0x142)),(0xa69,"jmp",hex(read+0x2d9)),
        (0x538,"add","%r12d,-0x90(%rbp)"),(0x53f,"sub","%rax,-0x88(%rbp)"),
    ])
    inspect(actor,0x2c,[(0xc,"mov","%edx,%ebx"),(0x12,"mov","%ebx,%ecx"),
                       (0x18,"call",hex(copy_out)),(0x1d,"test","%eax,%eax"),
                       (0x1f,"cmove","%ebx,%eax")])
    require(sndbuf == 212992 and min(ACK_BYTES, (sndbuf >> 1)-64, 0x8ec0) == ACK_BYTES,
            "default stream chunk cannot hold entire ACK")
    return dict(initial_sndbuf=sndbuf, required_sndbuf=2*(ACK_BYTES+64),
                successful_ack_skb_bytes=ACK_BYTES, fresh_skb_successful_copy_bytes=ACK_BYTES)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kernel",type=Path)
    print(json.dumps(check(parser.parse_args().kernel),sort_keys=True))
