"""Verify padded record admission, role validation, formatting and padding scan."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from chacha_block import HERE, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, branch, run
from entropy import Machine
from record_transport import OPEN_RECORD, SEND_RECORD, CHANNEL, PLAIN, WIRE
from sha256_digest import store

KIND, RECORD = PLAIN+0x40000, PLAIN+0x50000
CLEAR, COPY, ACCEPT, PACK, UNPACK = 0xa807a, 0xa8023, 0x65350, 0x650d0, 0x65170
SLOTS = {0x9b1490:CLEAR, 0x9b1ec8:COPY, 0x9b1bb0:ACCEPT, 0x9b1350:PACK, 0x9b1ed8:UNPACK}
REGIONS = ((OPEN_RECORD, 0x1ab13), (SEND_RECORD, 0x1acbe), (PACK, 0x653ed))
STACK_WRITES = ((STACK-0x100, STACK),)


class Trace:
    def __init__(self, raw, entry):
        self.m = Machine(raw)
        self.a = self.m.a
        self.pc = entry
        self.writes = STACK_WRITES
        self.m.setreg("rsp", STACK)
        self.m.put(STACK, 8, RETURN)
        for slot,target in SLOTS.items():
            self.m.put(slot, 8, target)

    def word(self, bits):
        return self.a.variable(self.m.cpu.newSymbolicVariable(bits))

    def until(self, site):
        run(self.m, self.pc, site, REGIONS, self.writes)
        self.pc = site

    def edge(self, site, pred, yes, no, take=False):
        self.until(site)
        branch(self.m, site, pred, yes, no, self.writes, f"record guard {site:#x}")
        self.pc = yes if take else no

    def operands(self, names, values):
        actual = [reg(self.m, n) for n in names.split()]
        expected = [self.a.bv(v, n.getBitvectorSize()) if isinstance(v,int) else v for n,v in zip(actual,values)]
        equal(self.m, actual, expected, "record helper operands")

    def returned(self):
        self.pc = self.m.ret()


def entry(raw, sending, role, skip_first, skip_second):
    t = Trace(raw, SEND_RECORD if sending else OPEN_RECORD)
    m, a = t.m, t.a
    cap = t.word(32)
    scratch, other, source = (t.word(64) for _ in range(3))
    n = a.zx(32,cap) + 13 + role
    m.put(KIND,1,role)
    src, dst = (RECORD, WIRE) if sending else (WIRE, RECORD)
    for r,v in (("rdi",CHANNEL),("rsi",KIND),("rcx",src),("r9",PLAIN)):
        m.setreg(r,v)
    set_reg(m,"rdx",a.zx(32,cap))
    set_reg(m,"r8",source)
    store(m,STACK+8,scratch)
    m.put(STACK+16,8,dst)
    store(m,STACK+24,other)

    guards = ((0x1ab50,0x1ab60,0x1ab52),(0x1ab6d,0x1ab7d,0x1ab6f)) if sending else (
        (0x1a981,0x1a997,0x1a983),(0x1a99f,0x1a9ba,0x1a9a1))
    for (site,yes,no),skip,pointer,length in zip(guards,(skip_first,skip_second),(PLAIN,dst),(scratch,other)):
        t.edge(site,length==0,yes,no,skip)
        if not skip:
            t.until(CLEAR)
            t.operands("rdi rsi rdx",[pointer,0,length])
            t.returned()

    legal = a.land([a.bvuge(cap,a.bv(1,32)),a.bvule(cap,a.bv(61440,32))])
    if sending:
        t.edge(0x1ab88,a.lnot(legal),0x1acad,0x1ab8e)
        t.edge(0x1aba8,a.lor([scratch!=n,other!=n+20]),0x1acad,0x1abae)
        t.until(ACCEPT)
        t.operands("rdi esi rdx rcx",[KIND,cap,src,source])
        t.returned()
        t.edge(0x1abc9,reg(m,"al")==0,0x1acad,0x1abcf)
        t.until(PACK)
        t.operands("rdi esi rdx rcx r8 r9",[KIND,cap,src,source,PLAIN,scratch])
        t.returned()
        t.until(0x1abea)
        t.operands("r14 r12",[WIRE,other])
    else:
        t.edge(0x1a9c7,legal,0x1a9e0,0x1a9c9,True)
        t.edge(0x1a9fb,a.bvult(other,n-4),0x1a9cb,0x1a9fd)
        t.operands("rbp",[0])
        t.edge(0x1aa08,scratch!=n,0x1a9cb,0x1aa0a)
        t.edge(0x1aa19,source!=n+20,0x1a9cb,0x1aa1b)
        header = a.concat([m.arbitrary(WIRE+i) for i in range(4)])
        t.edge(0x1aa28,a.zx(32,header)!=scratch+16,0x1a9c9,0x1aa2a)
        t.operands("r13 rbx rsi",[WIRE,source,scratch])
    equal(m,[m.mem(STACK-0x58+(0x18 if sending else 0x10),8),m.mem(STACK+8,8)],
          [a.bv(PLAIN,64),scratch],"record scratch handoff")
    equal(m,[m.mem(STACK-0x58+0x20,8)], [a.bv(CHANNEL,64)], "record guard changed channel")


def validate(raw, role, unpacking, empty_body):
    t = Trace(raw, UNPACK if unpacking else ACCEPT)
    m, a = t.m, t.a
    m.put(KIND,1,role)
    cap = t.word(32)
    m.setreg("rdi",KIND)
    set_reg(m,"rsi",a.zx(32,cap))
    if unpacking:
        m.setreg("rdx",PLAIN)
        record = PLAIN+4
        n = a.zx(32,a.concat([m.arbitrary(PLAIN+i) for i in range(4)]))
        # Every admitted scratch has at least four bytes.
        size = a.zx(32,cap)+13+role
        set_reg(m,"rcx",size)
        t.edge(0x65178,size==1,0x652f3,0x6517e)
        t.edge(0x65181,size==0,0x6530a,0x65187)
        t.edge(0x6518b,a.bvule(size,a.bv(2,64)),0x6531b,0x65191)
        t.edge(0x65195,size==3,0x65330,0x6519b)
        t.edge(0x651af,a.bvule(n,size-4),0x651bb,0x651b1,True)
    else:
        record = RECORD
        n = t.word(64)
        set_reg(m,"rcx",n)
        m.setreg("rdx",record)
    tag, status = m.arbitrary(record), m.arbitrary(record+9)
    expected = [m.arbitrary(KIND+i) for i in range(1,9)]
    actual = [m.arbitrary(record+i) for i in range(1,9)]
    h = 9+role
    invalid = a.lor([a.bvult(n,a.bv(h,64)),a.bvugt(n,a.zx(32,cap)+h)])
    if role:
        bad = 0x652d4 if unpacking else 0x653ea
        start = 0x65209 if unpacking else 0x65384
        t.edge(0x651dc if unpacking else 0x6536b,invalid,bad,0x651e2 if unpacking else 0x6536d)
        t.edge(0x651e5 if unpacking else 0x65370,tag!=2,bad,0x651eb if unpacking else 0x65372)
        t.edge(0x651f2 if unpacking else 0x65378,a.bvugt(status,a.bv(3,8)),bad,0x651f8 if unpacking else 0x6537a)
        t.edge(0x651ff if unpacking else 0x6537e,n==10,start,0x65201 if unpacking else 0x65380,empty_body)
        if not empty_body:
            t.edge(0x65203 if unpacking else 0x65382,status!=0,bad,start)
        if unpacking:
            checks = (0x65211,0x6521f,0x6522d,0x6523b,0x65249,0x65257,0x65261,0x6526b)
        else:
            checks = (0x6538b,0x65394,0x6539d,0x653a6,0x653af,0x653b8,0x653c1)
        for i,site in enumerate(checks):
            width = 6 if raw[site]==0x0f else 2
            t.edge(site,actual[i]!=expected[i],bad,site+width)
        if not unpacking:
            t.until(RETURN)
            equal(m,[reg(m,"al")],[a.ite(actual[7]==expected[7],a.bv(1,8),a.bv(0,8))],"last identifier byte")
    elif unpacking:
        t.edge(0x65285,invalid,0x652d4,0x65287)
        t.edge(0x6528a,tag!=1,0x652d4,0x6528c)
    else:
        t.edge(0x653e1,invalid,0x653ea,0x653e3)
        t.until(RETURN)
        equal(m,[reg(m,"al")],[a.ite(tag==1,a.bv(1,8),a.bv(0,8))],"request record tag")
    if unpacking:
        t.edge(0x65293,a.bvuge(n+4,size),0x652b3,0x65295)
        t.until(0x652a0)
        t.operands("r10 rdi rcx rdx rsi rax",[PLAIN,n+4,size,n,PLAIN+4,0])


def padding(raw):
    t = Trace(raw, 0x652a0)
    m, a = t.m, t.a
    # Arbitrary cursor of a bounded padded slice. Give the base an offset
    # that places this iteration's accessed byte at PLAIN for every cursor.
    cursor = a.zx(32,t.word(32))
    size = a.zx(32,t.word(32))
    set_reg(m,"rdi",cursor)
    set_reg(m,"rcx",size)
    set_reg(m,"r10",a.bv(PLAIN,64)-cursor)
    m.setreg("rax",0)
    byte = m.arbitrary(PLAIN)
    t.edge(0x652a5,byte!=0,0x651b3,0x652ab)
    t.edge(0x652b1,a.bvult(cursor+1,size),0x652a0,0x652b3)
    t.operands("rdi rcx r10 rax",[cursor+1,size,a.bv(PLAIN,64)-cursor,0])

    t = Trace(raw, 0x652b3)
    m, a = t.m, t.a
    n, capacity = a.zx(32,t.word(32)), t.word(64)
    m.setreg("rsi",PLAIN+4)
    m.setreg("r8",RECORD)
    set_reg(m,"rdx",n)
    set_reg(m,"r9",capacity)
    m.put(STACK+24,8,RETURN)
    t.edge(0x652b6,a.bvult(capacity,n),0x652de,0x652b8)
    t.until(COPY)
    t.operands("rdi rsi rdx",[RECORD,PLAIN+4,n])
    t.returned()
    t.until(RETURN)
    t.operands("rax rdx",[1,n])


def pack(raw, role):
    t = Trace(raw,PACK)
    m, a = t.m, t.a
    cap, length = t.word(32), a.zx(48,t.word(16))
    size = a.zx(32,cap)+13+role
    set_reg(m,"r9",size)
    set_reg(m,"rcx",length)
    m.setreg("rdx",RECORD)
    m.setreg("r8",PLAIN)
    t.writes += ((PLAIN,PLAIN+4),)
    t.until(CLEAR)
    t.operands("rdi rsi rdx",[PLAIN,0,size])
    # The memset contract supplies the zero header and padding. The bounded
    # stores and the exact final memcpy below account for every later write.
    m.put(PLAIN,4,0)
    t.returned()
    t.edge(0x6510b,a.bvugt(length+4,size),0x6512a,0x6510d)
    t.until(COPY)
    t.operands("rdi rsi rdx",[PLAIN+4,RECORD,length])
    equal(m,[a.concat([m.mem(PLAIN+i) for i in range(4)])],[a.extract(31,0,length)],"encoded length")
    if m.get("rsp")!=STACK or m.fixed(m.mem(STACK,8))!=RETURN:
        raise ValueError("incorrect pack tail call")


def unpack_handoff(raw):
    t = Trace(raw,0x1aa97)
    m = t.m
    frame = STACK-0x58
    m.setreg("rsp",frame)
    m.put(frame+0x18,8,KIND)
    m.put(frame+0x10,8,PLAIN)
    cap, size, capacity = t.word(32), t.word(64), t.word(64)
    set_reg(m,"r12",t.a.zx(32,cap))
    set_reg(m,"rbp",size)
    m.setreg("r14",RECORD)
    store(m,frame+0x70,capacity)
    t.until(UNPACK)
    t.operands("rdi esi rdx rcx r8 r9",[KIND,cap,PLAIN,size,RECORD,capacity])
    result, length = t.word(64), t.word(64)
    t.returned()
    set_reg(m,"rax",result)
    set_reg(m,"rdx",length)
    t.until(CLEAR)
    t.operands("rdi rsi rdx",[PLAIN,0,size])
    t.returned()
    t.until(RETURN)
    t.operands("rax rdx",[result,length])


def rejects(raw):
    # All size/format failures in the checked entries return a refusal.
    for site, frame, register in ((0x653ea,0,"al"),(0x651b1,24,"rax"),(0x652d4,24,"rax"),
                                  (0x1a9c9,0x58,"rax"),(0x1acad,0x58,"al")):
        t = Trace(raw,site)
        t.m.setreg("rsp",STACK-frame)
        t.until(RETURN)
        t.operands(register,[0])
    # The other early open failures already zeroed rbp before branching.
    t = Trace(raw,0x1a9cb)
    t.m.setreg("rbp",0)
    t.m.setreg("rsp",STACK-0x58)
    t.until(RETURN)
    t.operands("rax",[0])


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    receipt = json.loads((HERE/"record-transport-evidence.json").read_bytes())
    if digest!=receipt["service_sha256"]:
        raise ValueError("different measured service")
    for name in ("memset-evidence.json","memcpy-evidence.json"):
        helper = json.loads((HERE/name).read_bytes())
        if helper["service_sha256"] != digest:
            raise ValueError("different service in record buffer helper proof")
        for source, expected in helper["inputs_sha256"].items():
            if hashlib.sha256((HERE/source).read_bytes()).hexdigest() != expected:
                raise ValueError("changed record buffer helper proof input")
    relocations = subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in SLOTS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocations,re.M):
            raise ValueError("different record helper relocation")
    for role in (0,1):
        pack(raw, role)
        for sending in (False,True):
            for first in (False,True):
                for second in (False,True):
                    entry(raw,sending,role,first,second)
        for unpacking in (False,True):
            for empty in ((True,False) if role else (False,)):
                validate(raw,role,unpacking,empty)
    unpack_handoff(raw)
    padding(raw)
    rejects(raw)
    controls = []
    for offset, original, replacement, probe, diagnostic in (
        (0x6538a, 1, 2, lambda changed: validate(changed,1,False,False), "record guard"),
        (0x650fe, 2, 1, lambda changed: pack(changed,0), "encoded length"),
    ):
        if raw[offset] != original:
            raise ValueError("different mutation origin")
        changed = raw[:offset]+bytes([replacement])+raw[offset+1:]
        try:
            probe(changed)
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError("accepted changed record codec")
        controls.append(hex(offset))
    sources = ("record_format.py", "record_transport.py", "record-transport-evidence.json",
               "memset-evidence.json", "memcpy-evidence.json",
               "chacha_block.py", "chacha_bulk.py", "decrypt_decision.py", "entropy.py",
               "sha256_digest.py")
    return {"service_sha256": digest, "rejected_changes": controls,
            "inputs_sha256": {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                              for name in sources}}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2))
