"""Bind the enrolled authenticated clock call to its glibc and guest vDSO instruction counts."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from check_genuine_frame import DIRECT_CLIENT
from check_guest_vdso_clock import audit, enrolled_elf, extract
from check_recipient_wait_runtime import Code, require


def wrapper(code):
    code.operands([
        (0xa7ecd9,"call","*0x42cbe9(%rip)"),(0xde5b00,"mov","0xc5021(%rip),%rax"),
        (0xde5b07,"test","%rax,%rax"),(0xde5b0c,"sub","$0x8,%rsp"),
        (0xde5b10,"call","*%rax"),(0xde5b12,"test","%eax,%eax"),
        (0xde5b16,"xor","%eax,%eax"),(0xde5b18,"add","$0x8,%rsp"),
        (0xde5b20,"mov","$0xe4,%eax"),(0xde5b27,"test","%eax,%eax"),
        (0xde5b2b,"xor","%eax,%eax")])
    mapped=code.path(0xde5b00,{0xde5b0a:("je",False),0xde5b14:("jne",False)},calls=[0xde5b10])
    direct=code.path(0xde5b00,{0xde5b0a:("je",True),0xde5b29:("jne",False)},syscalls=[0xde5b25])
    return mapped,direct


def check(client,bzimage):
    require(sha256(client.read_bytes()).hexdigest()==DIRECT_CLIENT,"different client")
    reloc=subprocess.check_output(["readelf","-Wr",client],text=True)
    require(re.search(r"^0*eab8c8\s+\w+\s+R_X86_64_RELATIVE\s+de5b00$",reloc,re.M),"different client clock relocation")
    code=Code(client,[(0xa7ecd9,0xa7ecdf),(0xde5b00,0xde5b70)])
    costs=wrapper(code)
    spec=Path(__file__).with_name("authenticated_entry.rs").read_text()
    enrolled=tuple(int(re.search(r"pub const "+k+r":u64=(\d+);",spec)[1])
                   for k in ("MAPPED_CLOCK","DIRECT_CLOCK"))
    require(costs==enrolled,"different glibc clock counts")
    for pc,change in ((0xde5b10,("call","*%rsi")),(0xde5b0a,("jne","de5b20")),
                      (0xde5b20,("mov","$0xe5,%eax"))):
        original=code.rows[pc]
        code.rows[pc]=change
        try:
            wrapper(code)
        except ValueError:
            pass
        else:
            raise ValueError("accepted mutated glibc clock")
        finally:
            code.rows[pc]=original
    audit(extract(enrolled_elf(bzimage)))
    return costs


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("client",type=Path)
    p.add_argument("bzimage",type=Path)
    args=p.parse_args()
    print("Successful mapped and direct glibc instruction counts",check(args.client,args.bzimage))
