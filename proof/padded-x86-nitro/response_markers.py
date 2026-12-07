"""Verify the image-relative control-flow notices used by the fixed response sender."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from entropy import HERE, Machine, RELOCS, STACK
from stream_route import SLOTS, SYSCALL, accepted, reg
from decrypt_decision import branch
from triton import EXCEPTION, Instruction

ENTER_RECORD, BEFORE_SEAL, BEFORE_WRITE = 0x19f6a, 0x1ac0c, 0x19f8b
SEAL, WRITE = 0x4fb00, 0x1b4e0
OUTPUT, PLAIN, CHANNEL = 0x64000000, 0x64020000, 0x64040000


def path(m, pc, end, reads=None, writes=None, limit=128):
    """Count retired instructions strictly before end, rejecting an intervening syscall."""
    for length in range(limit):
        if pc == end:
            return length
        if m.raw[pc:pc+2] == b"\x0f\x05":
            raise ValueError("unexpected earlier syscall")
        if reads is None:
            pc = m.step(pc)
            continue
        m.setreg("rip", pc)
        ins = Instruction(pc,m.raw[pc:pc+15])
        if m.cpu.processing(ins) != EXCEPTION.NO_FAULT:
            raise ValueError(f"unsupported instruction at {pc:#x}")
        for accesses,regions in ((ins.getLoadAccess(),reads),(ins.getStoreAccess(),writes)):
            for cell,_ in accesses:
                address = cell.getAddress()
                if cell.getLeaAst() is not None:
                    m.fixed(cell.getLeaAst())
                if not any(lo<=address and address+cell.getSize()<=hi for lo,hi in regions):
                    raise ValueError(f"unexpected memory access at {pc:#x} to {address:#x}")
        pc = m.get("rip")
    raise ValueError("marker did not reach target")


def prepare(raw):
    m = Machine(raw)
    m.setreg("rsp", STACK)
    if m.step(ENTER_RECORD) != 0x1ab20 or m.fixed(m.mem(STACK-8,8)) != 0x19f6f:
        raise ValueError("wrong record invocation")
    # The record transport proof supplies the two flag tests. Check their
    # actual destinations against the precise point consumed by the actuator.
    m.setreg("rsi",CHANNEL)
    # The first test spends the send direction. Its fall-through tests the
    # independent poison flag before entering the preparation path.
    used = m.arbitrary(CHANNEL+0x120)
    path(m,0x1abef,0x1abfd)
    branch(m,0x1abfd,used!=0,0x1ac83,0x1ac03,(),"used gate")
    poisoned = m.arbitrary(CHANNEL+0x122)
    path(m,0x1ac03,0x1ac0a)
    branch(m,0x1ac0a,poisoned!=0,0x1ac83,BEFORE_SEAL,(),"pre-seal gate")
    m.put(0x9b1890,8,SEAL)
    m.setreg("rsp",STACK)
    m.put(STACK+0x60,8,61454)
    m.put(STACK+0x18,8,PLAIN)
    m.setreg("rsi",CHANNEL)
    m.setreg("r12",61474)
    m.setreg("r14",OUTPUT)
    stack = [(STACK-64,STACK+0x68)]
    distance = path(m,BEFORE_SEAL,SEAL,stack+[(0x9b1890,0x9b1898)],stack)
    sp = m.get("rsp")
    if ([m.get(k) for k in ("rdi","rsi","rdx","r8","r9")] != [CHANNEL+128,CHANNEL,0,0,PLAIN]
            or [m.fixed(m.mem(sp+i,8)) for i in (8,16,24)] != [61454,OUTPUT+4,61470]):
        raise ValueError("changed pre-seal operands")
    return distance


def publish(raw):
    # Keep the accepted FD symbolic, including its physical pointer chain.
    m, fd, wrapper = accepted(raw)
    m.setreg("rsp",STACK)
    m.put(STACK+0x20,8,wrapper)
    m.setreg("rbp",OUTPUT)
    m.setreg("r12",61474)
    # The worker saved the seal result in bl across the channel destructor.
    # Its zero case exits without reaching the success marker.
    result = m.a.variable(m.cpu.symbolizeRegister(m.r.bl))
    path(m,0x19f7d,0x19f7f)
    branch(m,0x19f7f,result==0,0x19fc2,0x19f81,(),"seal result gate")
    path(m,0x19f81,BEFORE_WRITE)
    stack = [(STACK-256,STACK+0x28)]
    descriptor = m.fixed(m.mem(wrapper,8))
    reads = stack+[(wrapper,wrapper+8),(descriptor,descriptor+4)]
    reads.extend((slot,slot+8) for slot in (0x9b1e78,0x9b19d0))
    to_writer = path(m,BEFORE_WRITE,WRITE,reads,stack)
    if [m.get(k) for k in ("rdi","rsi","rdx","rcx")] != [wrapper,OUTPUT+4,61470,61470]:
        raise ValueError("changed response writer")
    to_head = path(m,WRITE,0x1b550,reads,stack)
    # Re-enter the exact same header loop state with each possible live cursor.
    # The qualified retry proof preserves this state across short and interrupted writes.
    sp = m.get("rsp")
    owner = m.get("r15")
    methods = [m.get(k) for k in ("r12","r13")]
    header = (61470).to_bytes(4,"big")
    expected = [m.a.bv(b,8) for b in header]
    m.equal(sp+12,expected,"wrong public response header")
    for used in range(4):
        m.setreg("rsp",sp)
        m.setreg("r15",owner)
        for name,value in zip(("r12","r13"),methods):
            m.setreg(name,value)
        m.setreg("r14",used)
        to_kernel = path(m,0x1b550,SYSCALL,reads,stack)
        if [m.get(k) for k in ("rax","rsi","rdx","r10","r8","r9")] != [44,sp+12+used,4-used,0x4000,0,0]:
            raise ValueError("wrong header attempt")
        m.require(reg(m,"rdi")==fd,"wrong accepted connection")
        m.equal(m.get("rsi"),expected[used:],"wrong offered header suffix")
    return {"to_writer":to_writer,"writer_to_header_loop":to_head,"header_loop_to_syscall":to_kernel}


def check(service):
    raw = service.read_bytes()
    sha = lambda data: hashlib.sha256(data).hexdigest()
    names = ["response_markers.py","response_dispatch.rs","model-record-evidence.json",
             "stream-route-evidence.json","record-transport-evidence.json","image-evidence.json"]
    digest = sha(raw)
    for name in names[2:5]:
        receipt = json.loads((HERE/name).read_bytes())
        if receipt["service_sha256"] != digest:
            raise ValueError("different measured service")
        for source, expected in receipt["inputs_sha256"].items():
            if sha((HERE/source).read_bytes()) != expected:
                raise ValueError("changed prerequisite "+source)
    if digest != json.loads((HERE/names[5]).read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured image")
    reloc = subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in (RELOCS|SLOTS|{0x9b1890:SEAL}).items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",reloc,re.M):
            raise ValueError("different measured relocation")
    rust = (HERE/"response_dispatch.rs").read_text()
    for name,value in [("ENTER_RECORD",ENTER_RECORD),("BEFORE_SEAL",BEFORE_SEAL),("BEFORE_WRITE",BEFORE_WRITE)]:
        if re.findall(rf"^pub const {name}:usize=(0x[0-9a-f]+);$",rust,re.M) != [hex(value)]:
            raise ValueError("different actuator marker")
    seal = prepare(raw)
    writer = publish(raw)
    rejected = []
    for address,previous,new,probe,reason in (
        (0x1ac23,0x8d,0x8b,prepare,"unexpected memory access at 0x1ac22 to 0x64000004"),
        (0x1ac25,4,0,prepare,"changed pre-seal operands"),
        (0x19f93,4,0,publish,"changed response writer"),
        (0x1b518,0xc8,0xc9,publish,"wrong public response header"),
    ):
        if raw[address] != previous:
            raise ValueError("changed control site")
        try:
            probe(raw[:address]+bytes([new])+raw[address+1:])
        except ValueError as error:
            if str(error)!=reason:
                raise
        else:
            raise ValueError("accepted changed worker")
        rejected.append(hex(address))
    return {"service_sha256":digest,"seal_marker_to_aead":seal,"publication_distances":writer,
            "header_hex":(61470).to_bytes(4,"big").hex(),"rejected_changes":rejected,
            "inputs_sha256":{name:sha((HERE/name).read_bytes()) for name in names}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2))
