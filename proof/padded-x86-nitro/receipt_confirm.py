"""Verify receipt framing, digest selection and confirmation in the measured worker."""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import re
import socket
import subprocess

from capstone import Cs, CS_ARCH_X86, CS_MODE_64, CS_GRP_JUMP
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_REG_RIP
from chacha_block import HERE, STACK, equal
from chacha_bulk import reg, set_reg
from decrypt_decision import RETURN, run
from native_noise_flights import measured_image
from record_format import Trace
from sha256_digest import ENTRY as REFERENCE, END as REFERENCE_END, store

CONFIRM, SAME, HASH = 0x1b5e0,0x1b9f0,0x21f70
FRAME, STREAM, WIRE = STACK-0x88,0x62000000,0x63000000
REGIONS = ((CONFIRM,0x1b72e),(SAME,0x1ba1b))


def digest_code(raw):
    # Compare both complete linked routines. RIP-relative operands must name
    # the same constants or helpers. Direct branches must join matching sites.
    cs = Cs(CS_ARCH_X86,CS_MODE_64)
    cs.detail = True
    def decode(start,end):
        seq = list(cs.disasm(raw[start:end],start))
        if sum(i.size for i in seq)!=end-start:
            raise ValueError("incomplete SHA-256 disassembly")
        return seq
    old = decode(REFERENCE,REFERENCE_END)
    new = decode(HASH,0x221ea)
    extra = next(i for i in new if i.address==0x221d6)
    if extra.bytes!=bytes.fromhex("4889d8") or raw[extra.address+3:0x221ea]!=bytes.fromhex(
            "4881c4200100005b415c415d415e415fc3"):
        raise ValueError("different receipt digest epilogue")
    new.remove(extra)
    if len(old)!=len(new):
        raise ValueError("different receipt digest instruction count")
    mapped = {x.address:y.address for x,y in zip(old,new)}
    for x,y in zip(old,new):
        lhs,rhs = bytearray(x.bytes),bytearray(y.bytes)
        if x.group(CS_GRP_JUMP) and x.operands[0].type==X86_OP_IMM:
            if y.operands[0].type!=X86_OP_IMM or mapped[x.operands[0].imm]!=y.operands[0].imm:
                raise ValueError("receipt digest branch")
            offset,width = x.imm_offset,x.imm_size
        elif any(op.type==X86_OP_MEM and op.mem.base==X86_REG_RIP for op in x.operands):
            if x.address+x.size+x.disp != y.address+y.size+y.disp:
                raise ValueError("receipt digest operand target")
            offset,width = x.disp_offset,x.disp_size
        else:
            offset,width = 0,0
        lhs[offset:offset+width] = rhs[offset:offset+width] = bytes(width)
        if lhs!=rhs:
            raise ValueError(f"receipt digest instruction {y.address:#x}")
    return len(old)


class Receipt(Trace):
    def until(self, site):
        run(self.m,self.pc,site,REGIONS,self.writes)
        self.pc = site


def decision(raw):
    t = Receipt(raw,CONFIRM)
    m,a = t.m,t.a
    size = a.zx(32,t.word(32))+4
    owner = t.word(64)
    store(m,STREAM,owner)
    m.put(0x9b1f60,8,HASH)
    m.setreg("rdi",STREAM)
    m.setreg("rsi",WIRE)
    set_reg(m,"rdx",size)
    t.until(0x1b63c)
    t.operands("r15 rbp r12 r13",[owner,0,0x1d320,0x21910])
    equal(m,[m.mem(FRAME,8),m.mem(FRAME+8,8)],[a.bv(WIRE,64),size],"saved response")
    # The linked read-loop proof supplies exactly the accepted socket prefix
    # at the checked stack offsets, also across short reads and EINTR.
    header = a.concat([m.arbitrary(FRAME+0x38+i) for i in range(4)])
    t.pc = 0x1b66e
    legal = a.land([a.bvuge(header,a.bv(1,32)),a.bvule(header,a.bv(32,32))])
    t.edge(0x1b67c,legal,0x1b68f,0x1b67e,True)
    t.until(0x1b6ab)
    t.operands("r15 rbx r14 r12 r13",[owner,0,a.zx(32,header),0x1d320,0x21910])
    payload = [m.arbitrary(FRAME+0x10+i) for i in range(32)]
    t.pc = 0x1b6da
    t.edge(0x1b6e0,header!=32,0x1b67e,0x1b6e2)
    t.until(HASH)
    t.operands("rdi rsi rdx",[FRAME+0x38,WIRE+4,size-4])
    digest = [m.arbitrary(FRAME+0x38+i) for i in range(32)]
    t.returned()
    t.until(SAME)
    t.operands("rdi rsi",[FRAME+0x10,FRAME+0x38])
    t.until(RETURN)
    match = a.land([x==y for x,y in zip(payload,digest)])
    equal(m,[reg(m,"al")],[a.ite(match,a.bv(1,8),a.bv(0,8))],"receipt equality")
    t = Receipt(raw,0x1b67e)
    t.m.setreg("rsp",FRAME)
    t.until(RETURN)
    t.operands("al",[0])


def body_step(raw, result_class, complete=False):
    t = Receipt(raw,0x1b6ab)
    m,a = t.m,t.a
    m.setreg("rsp",FRAME)
    t.writes = ((FRAME-8,FRAME),)
    # The admitted header value is 1..32. EBP retains its original wire order
    # while R14 holds the decoded length and RBX counts accepted payload bytes.
    total = a.zx(59,t.word(5))+1
    remaining = a.zx(59,t.word(5))+1
    remaining = a.ite(a.bvule(remaining,total),remaining,total)
    cursor = total-remaining
    raw_header = a.extract(31,0,total << 24)
    set_reg(m,"rbp",a.zx(32,raw_header))
    set_reg(m,"rbx",cursor)
    set_reg(m,"r14",total)
    owner = t.word(64)
    set_reg(m,"r15",owner)
    m.setreg("r12",0x1d320)
    m.setreg("r13",0x21910)
    t.until(0x1d320)
    t.operands("rdi rsi rdx",[owner,FRAME+0x10+cursor,remaining])
    t.returned()
    tag,value = reg(m,"rax"),reg(m,"rdx")
    t.until(0x21910)
    t.operands("rdi rsi",[tag,value])
    t.returned()
    m.setreg("rax",{"data":0,"eof":0,"interrupted":1,"error":2}[result_class])
    amount = remaining if complete else a.zx(59,t.word(5))+1
    set_reg(m,"rdx",a.bv(0,64) if result_class=="eof" else amount)
    if result_class=="data":
        t.edge(0x1b6d8,a.bvult(cursor+amount,total),0x1b6ab,0x1b6da,not complete)
        t.operands("rbx",[cursor+amount])
    else:
        t.until(0x1b6ab if result_class=="interrupted" else 0x1b67e)
        t.operands("rbx",[cursor])
    t.operands("ebp r14 r15",[raw_header,total,owner])


def native(base):
    ptr = ctypes.c_void_p
    confirm = ctypes.CFUNCTYPE(ctypes.c_ubyte,ptr,ptr,ctypes.c_size_t)(base+CONFIRM)
    cases = 0
    journal = (HERE/"session/public-frames.bin").read_bytes()
    frames = []
    while journal:
        size = int.from_bytes(journal[:4],"big")
        if size==0 or len(journal)<size+4:
            raise ValueError("short captured frame")
        frames.append(journal[:size+4])
        journal = journal[size+4:]
    if len(frames)!=7:
        raise ValueError("different captured session")
    pairs = []
    for size in (1,56,64,61470):
        ciphertext = bytes((3*i+size)%256 for i in range(size))
        sent = size.to_bytes(4,"big")+ciphertext
        digest = hashlib.sha256(ciphertext).digest()
        receipt = (32).to_bytes(4,"big")+digest
        pairs.append((sent,receipt))
    pairs.append((frames[5],frames[6]))
    for sent,receipt in pairs:
        digest = hashlib.sha256(sent[4:]).digest()
        if receipt != (32).to_bytes(4,"big")+digest:
            raise ValueError("unexpected reference receipt")
        trials = [(receipt,True),(receipt+b"extra",True)]
        trials.extend((receipt[:i],False) for i in range(36))
        for i in range(32):
            changed = bytearray(receipt)
            changed[i+4] ^= 1
            trials.append((bytes(changed),False))
        trials.extend((n.to_bytes(4,"big")+digest,False) for n in (*range(32),33,2**32-1))
        trials.append(((32).to_bytes(4,"big")+hashlib.sha256(sent).digest(),False))
        for data,expected in trials:
            server,client = socket.socketpair()
            with server,client:
                client.sendall(data)
                client.shutdown(socket.SHUT_WR)
                fd = ctypes.c_int(server.fileno())
                owner = ctypes.pointer(fd)
                actual = confirm(ctypes.byref(owner),sent,len(sent))
                if actual!=int(expected):
                    raise ValueError("native receipt decision")
                if len(data)>=4:
                    width = int.from_bytes(data[:4],"big")
                    consumed = 4 + (width if 1<=width<=32 else 0)
                    if server.recv(128) != data[consumed:]:
                        raise ValueError("incorrect receipt read extent")
            cases += 1
    return cases


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    support = ("sha256-digest-evidence.json","stream-route-evidence.json","model-record-evidence.json")
    for name in support:
        contract = json.loads((HERE/name).read_bytes())
        if contract["service_sha256"]!=digest or any(hashlib.sha256((HERE/f).read_bytes()).hexdigest()!=h
                                                    for f,h in contract["inputs_sha256"].items()):
            raise ValueError(f"different proof input in {name}")
    reloc = subprocess.check_output(["readelf","-rW",service],text=True)
    if not re.search(r"^0*9b1f60\s+\w+\s+R_X86_64_RELATIVE\s+21f70$",reloc,re.M):
        raise ValueError("different receipt hash relocation")
    count = digest_code(raw)
    decision(raw)
    for outcome in ("data","eof","interrupted","error"):
        body_step(raw,outcome)
    body_step(raw,"data",complete=True)
    rejected = []
    for site,probe,diagnostic in ((0x1b6f8,decision,"record helper operands"),
                                  (0x1ba05,decision,"receipt equality"),
                                  (0x21fa7,digest_code,"operand target")):
        changed = bytearray(raw)
        changed[site] ^= 1
        try:
            probe(bytes(changed))
        except ValueError as error:
            if diagnostic not in str(error):
                raise
        else:
            raise ValueError("accepted changed receipt routine")
        rejected.append(hex(site))
    with measured_image(raw,reloc,()) as base:
        cases = native(base)
    sources = (*support,"session/public-frames.bin","receipt_confirm.py","record_format.py","native_noise_flights.py",
               "sha256_digest.py","chacha_block.py","chacha_bulk.py","decrypt_decision.py","entropy.py")
    return dict(service_sha256=digest,equivalent_digest_instructions=count,native_cases=cases,
                rejected_changes=rejected,inputs_sha256={s:hashlib.sha256((HERE/s).read_bytes()).hexdigest()
                                                         for s in sources})


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2))
