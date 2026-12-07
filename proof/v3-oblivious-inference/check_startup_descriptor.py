"""Bind both signed startup transcripts and the enrolled F_DUPFD_CLOEXEC return to the Verus model."""
import argparse
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import struct

from startup_census import PIN, unpack, verify_pair
from check_genuine_frame import DIRECT_CLIENT
from check_recipient_slot_count import Image, STACK, machine, step, substitute

TABLE=Path(__file__).with_name("startup_descriptor_table.rs")


def encode(rows):
    groups=defaultdict(list)
    for i,key in enumerate(rows):
        groups[key].append(i)
    lines=["//! Exact common rows from check_startup_descriptor.py.","use vstd::prelude::*;","verus! {",
           "pub open spec fn row(i:nat)->(u16,u8,u8) {"]
    for (nr,kind,outcome),group in groups.items():
        indices=" || ".join(f"i=={i}" for i in group)
        lines.append(f"    if {indices} {{ ({nr},{kind},{outcome}) }} else")
    return "\n".join(lines+["    { (65535,255,255) }","}","}",""])


def native_alias(image):
    m=machine(image,0xa77b30,0xde98a0)
    for address,target in {**image.relative,**image.irelative}.items():
        m.put(address,8,target)
    m.put(0xeb4a58,1,1) # attested terminal syscall frame uses the single-thread path
    m.setreg("rsp",STACK-0x800)
    pc=0xa79336
    alias=None
    for _ in range(250):
        if pc==0xde982e:
            if image.load(pc,2,5)!=bytes.fromhex("0f05") or [m.get(reg) for reg in ("rax","rdi","rsi","rdx")]!=[72,0,1030,3]:
                raise ValueError("different fcntl duplication")
            # Every legitimate successful fd in the helper's table, 3..1023.
            a=m.a
            value=a.variable(m.cpu.symbolizeRegister(m.r.rax))
            alias=a.ite(a.land([a.bvuge(value,a.bv(3,64)),a.bvult(value,a.bv(1024,64))]),value,a.bv(3,64))
            m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(alias),m.r.rax)
            m.cpu.symbolizeRegister(m.r.rcx)
            m.cpu.symbolizeRegister(m.r.r11)
            pc+=2
        elif pc==0xdb4ec5:
            if image.load(pc,2,5)!=bytes.fromhex("0f05") or alias is None or m.get("rax")!=0 or m.get("rdx")!=65:
                raise ValueError("different private read")
            m.require(m.cpu.getRegisterAst(m.r.rdi)==alias,"first read lost the returned descriptor")
            return
        else:
            pc=step(m,pc,((STACK-0x1000,STACK),))
    raise ValueError("did not reach verified input operation")


def read_rows(path,expected_digest):
    report=unpack(path.read_bytes())
    if sha256(report).hexdigest()!=expected_digest:
        raise ValueError("syscall rows do not match the verified signed report")
    inner=report[13:]
    n=int.from_bytes(inner[6:8],"big")
    return list(struct.iter_unpack(">HBB",inner[16:16+4*n]))


def check(archive,client,verifier,service_verifier):
    signed=verify_pair(archive,verifier,service_verifier)
    l,r=[read_rows(archive/arm/"reply.bin",signed[arm]["report_sha256"]) for arm in ("admitted","refused")]
    if l!=r or len(l)!=73 or encode(l)!=TABLE.read_text():
        raise ValueError("signed syscall rows differ from the formal table")
    image=Image(client)
    if sha256(image.data).hexdigest()!=DIRECT_CLIENT:
        raise ValueError("different enrolled native client")
    native_alias(image)
    for pc,old,new,why in [(0xd440cf,"be06040000","be01000000","fcntl duplication"),
                           (0xde982e,"0f05","9090","fcntl duplication"),
                           (0xa79373,"8b442434","8b442430","returned descriptor")]:
        try:
            native_alias(substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new)))
        except ValueError as err:
            if why not in str(err):
                raise
        else:
            raise ValueError("accepted changed descriptor operation")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("client","guest_verifier","service_verifier"):
        p.add_argument(key,type=Path)
    args=p.parse_args()
    check(PIN.parent,args.client,args.guest_verifier,args.service_verifier)
    print("Verified both signed 73-row transcripts and native fcntl-to-read descriptor flow")
