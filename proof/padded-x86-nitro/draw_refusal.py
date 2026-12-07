"""Follow failed x86 GetRandom fills through the measured worker's protocol return."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from entropy import HERE, Machine, RANDOM, RELOCS, RNG, STACK
from request_wire import trace

CHUNK = 0x58100000
DOCUMENT = 0x58200000
OFFER = 0x58300000
ERROR = 0x58400000
RETURN = 0x58500000
EXTRA = {0x9b1f38:0x65c80, 0x9b1968:0x218d0}

# Worker blocks reachable before the selected draw and after its refusal.
# Calls outside these blocks have explicit contracts in worker().
BLOCKS = (
    (0x14888,0x148c8), (0x1492c,0x1495c), (0x14b32,0x14b78),
    (0x14bb1,0x14bd5), (0x14dfc,0x14e0c), (0x1afe0,0x1b096),
    (0x1b164,0x1b180), (0x1ba20,0x1ba86), (0x1bb43,0x1bb80),
    (0x16980,0x16d00), (0x176ed,0x179cc), (0x4f700,0x4f783),
    (0x4fd20,0x4fe10), (0x21c20,0x21eca), (0x4ee80,0x4eefd), (0x21680,0x219f0),
)


def worker(raw, role, prefix, failure):
    m = Machine(raw)
    for slot, target in EXTRA.items():
        m.put(slot, 8, target)
    base = STACK-8
    started = base+0x228
    m.setreg("rsp", base)
    m.put(base+0x9b8, 8, RETURN)
    if role == "static":
        m.setreg("rbx", base+0x60)
        m.put(base+0x60, 8, RNG)
        m.put(base+0x68, 8, 0x9acad8)
        pc = 0x14888
    else:
        m.setreg("r13", started)
        m.setreg("r14", OFFER)
        m.setreg("r15", 4669)
        for offset, value in ((0,4493),(8,DOCUMENT),(16,4493),(24,RNG),(32,0x9acad8)):
            m.put(started+offset, 8, value)
        m.put(started+24+0x153, 1, 4)
        pc = 0x14b32
    m.put(RNG, 4, 73)
    m.put(RNG+4, 1, int(failure=="poisoned"))
    for i in range(prefix):
        m.arbitrary(CHUNK+i)
    second = [m.arbitrary(base+0x170+i) for i in range(48)] if role=="ephemeral" else []
    requests = 0
    errors = 0
    scratch = None
    cleared = False
    freed = []
    for _ in range(3500):
        if pc == RETURN:
            break
        if pc == 0x21c20:
            scratch = m.get("rsi")
            if m.get("rdi") != RNG or m.get("rdx") != 32:
                raise ValueError("different fill recipient")
        if pc == 0x4fd46:
            m.equal(scratch, [m.a.bv(0,8)]*32, "failed fill left a partial seed")
            cleared = True
        if pc == 0x148b6:
            if m.fixed(m.mem(started,8)) != 2**64-1:
                raise ValueError("failed static draw returned an offer")
        if pc == 0x14b57 and m.fixed(m.mem(base+0x5cb)) != 2:
            raise ValueError("failed ephemeral draw returned a channel")
        if pc == 0x22390:
            out = m.get("rdi")
            if failure=="poisoned" or m.get("esi")!=73 or m.fixed(m.mem(m.get("rdx"),8))!=RANDOM:
                raise ValueError("unexpected NSM request")
            if prefix and requests==0:
                n = prefix
            elif requests==int(bool(prefix)):
                n = 0 if failure=="empty" else None
            else:
                raise ValueError("retried after failed fill")
            requests += 1
            if n is None:
                m.put(out,8,0x8000000000000007)
                for i in range(4):
                    m.arbitrary(out+8+i)
            else:
                for offset, value in ((0,RANDOM),(8,n),(16,CHUNK if n else 1),(24,n)):
                    m.put(out+offset,8,value)
            pc = m.ret()
        elif pc == 0xa8023:
            dst,src,n = (m.get(reg) for reg in ("rdi","rsi","rdx"))
            if n not in (224,416) and (n!=prefix or src!=CHUNK or dst!=scratch):
                raise ValueError("unexpected copy")
            for i in range(n):
                m.assign(dst+i, m.mem(src+i))
            pc = m.ret()
            m.setreg("rax", dst)
        elif pc == 0x1d150:
            ptr = m.get("rdi")
            size = m.get("rsi")
            if m.get("rdx")!=1 or (ptr,size) not in ((CHUNK,prefix),(DOCUMENT,4493),(OFFER,4669)):
                raise ValueError("unexpected deallocation")
            if ptr==CHUNK:
                m.equal(ptr, [m.a.bv(0,8)]*prefix, "retained a partial random chunk")
            freed.append(ptr)
            pc = m.ret()
        elif pc == 0x12d00:
            # The accepted first flight returned a peer word. Its payload
            # authentication and the responder stage are checked in provider_handoff.py.
            out = m.get("rdi")
            m.put(out,1,1)
            for i in range(32):
                m.arbitrary(out+1+i)
            pc = m.ret()
        elif pc in (0x1b9f0,0x65c80,0x1cd60,0x12a00,0x11ca0,0x1bce0):
            target = pc
            pc = m.ret()
            if target==0x1b9f0:
                m.setreg("rax",1)
        elif pc == 0x218d0:
            if m.get("edi")!=4:
                raise ValueError("different protocol error")
            errors += 1
            pc = m.ret()
            m.setreg("rax",ERROR)
        elif any(lo<=pc<hi for lo,hi in BLOCKS):
            pc = m.step(pc)
        else:
            raise ValueError("unexpected operation at "+hex(pc))
    else:
        raise ValueError("failed draw did not return")
    expected = ([CHUNK] if prefix else []) + ([DOCUMENT,OFFER] if role=="ephemeral" else [])
    if freed!=expected or not cleared or errors!=1 or m.get("rax")!=ERROR or m.fixed(m.mem(RNG+4))!=1:
        raise ValueError("different worker refusal")
    if requests != int(failure!="poisoned")+int(bool(prefix)):
        raise ValueError("wrong device request count")
    if second:
        m.equal(base+0x170, second, "wrote second flight after refusal")


def check(service):
    raw = service.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs = subprocess.check_output(["readelf","-rW",service],text=True)
    for slot,target in (RELOCS | EXTRA).items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different worker relocation")
    for role in ("static","ephemeral"):
        worker(raw, role, 0, "poisoned")
        for prefix in range(32):
            for failure in ("empty","error"):
                worker(raw, role, prefix, failure)
    rejected = []
    for name, role, address, prior, changed, expected in (
        ("return_present_offer","static",0x1b167,255,254,"failed static draw returned an offer"),
        ("return_ready_channel","ephemeral",0x1bb53,2,1,"failed ephemeral draw returned a channel"),
    ):
        if raw[address]!=prior:
            raise ValueError("different control origin")
        try:
            worker(raw[:address]+bytes([changed])+raw[address+1:], role, 31, "error")
        except ValueError as exc:
            if str(exc)!=expected:
                raise
        else:
            raise ValueError("accepted "+name)
        rejected.append(name)
    wire = [trace(raw,0,error=e,random_reply=True) for e in (90,5)]
    return {"service_sha256":digest, "worker_cases":130, "partial_prefix_range":[0,31],
            "rejected_changes":rejected, "wire":wire, "inputs_sha256":{p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                    for p in (Path(__file__),HERE/"entropy.py",HERE/"request_wire.py")}}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service", type=Path)
    print(json.dumps(check(parser.parse_args().service),indent=2,sort_keys=True))
