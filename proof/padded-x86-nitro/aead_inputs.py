"""Check the two detached AVX2 methods' authentication input loops."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from triton import MemoryAccess
from chacha_block import HERE, Machine, OUTPUT, STACK, STATE, equal
from decrypt_decision import step, branch, MAX_PAYLOAD
from poly1305_handoff import CPU

# Each loop has a zero-size branch, a header, a back edge, and a counter/cursor.
CASES = {
    "open_aad": (0x53c2e,(0x53c72,0x53c80,0x53c91,"r12","rsi","r14","r13"),
                 (0x53c9c,0x53cc0,0x53cd4,"r12","r15","r14","r13"),0x53d27,0x53d87),
    "open_body": (0x53d87,(0x53db2,0x53dc0,0x53dd1,"r15","rsi","r13","r14"),
                  (0x53ddc,0x53e00,0x53e11,"r15","rsi","r12","r14"),0x53e67,0x53ec2),
    "seal_aad": (0x54676,(0x546ba,0x546d0,0x546e0,"r15","rsi","rbx","r12"),
                 (0x546eb,0x54710,0x54723,"r15","r13","rbx","r12"),0x54777,0x547d7),
    "seal_body": (0x547eb,(0x5481b,0x54830,0x54841,"r15","rsi","r13","r12"),
                  (0x54851,0x54870,0x54881,"r15","rsi","r12","r13"),0x548d2,0x54931),
}
FRAME = STACK-8
WRITES=((FRAME-32,FRAME+0x60),)
RELOCS={0x9b1490:0xa807a,0x9b1ec8:0xa8023,0x9b1938:0x56e20}
RETURN=0x60000000


def reach(m,pc,end,stores=WRITES):
    for _ in range(100):
        if pc==end:
            return
        if not any(lo<=pc<hi for lo,hi in ((0x53c2e,0x53ec2),(0x54676,0x54931),(0x56e20,0x56e83))):
            raise ValueError(f"unexpected authentication path at {pc:#x}")
        pc=step(m,pc,stores)
    raise ValueError("authentication path exceeded instruction bound")


def ptr(m,name):
    return m.cpu.getRegisterAst(getattr(m.r,name))


def set_reg(m,name,value):
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(value),getattr(m.r,name))


def store(m,addr,value,size=8):
    m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(value),MemoryAccess(addr,size))


def fresh(m,bits):
    return m.a.variable(m.cpu.newSymbolicVariable(bits))


def loop(m,pc,spec,exit_pc,base,amount,stride,skip):
    guard,head,back,counter,cursor,target_reg,scratch=spec
    target=0x56e30 if stride==64 else 0x56e20
    reach(m,pc,guard)
    equal(m,[ptr(m,counter)],[amount],"loop entry byte count")
    fall=guard+2
    # The branch destination may be the common tail after a zero chunk.
    branch(m,guard,amount==m.a.bv(0,64),exit_pc,fall,WRITES,"empty chunk")
    if skip:
        # At the zero successor the count is zero. Other incoming registers
        # still have the values calculated by the measured prefix.
        m.setreg(counter,0)
        return exit_pc
    reach(m,fall,head)
    equal(m,[ptr(m,cursor)],[base],"first block pointer")
    # Prove one arbitrary transition for every positive stride-aligned count.
    # Calls consume one block/group and preserve SysV callee-saved registers.
    # Execute the actual last iteration separately to establish exit registers.
    for general in (True,False):
        current=fresh(m,64) if general else base+amount-stride
        remaining=fresh(m,64) if general else m.a.bv(stride,64)
        set_reg(m,cursor,current)
        set_reg(m,counter,remaining)
        preserve=[r for r in ("rbx","rbp","r12","r13","r14","r15") if r not in (scratch,counter,cursor)]
        before=[ptr(m,r) for r in preserve]
        for r in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11",scratch):
            if r!=cursor:
                set_reg(m,r,fresh(m,64))
        call_slot=((FRAME-8,FRAME),)
        reach(m,head,target,call_slot)
        if m.get("rdi")!=STATE:
            raise ValueError("wrong authentication state")
        equal(m,[ptr(m,"rsi")],[current],"absorbed block pointer")
        reach(m,m.ret(),back,call_slot)
        equal(m,[ptr(m,cursor),ptr(m,counter)],[current+stride,remaining-stride],"loop transition")
        branch(m,back,remaining!=m.a.bv(stride,64),head,back+2,WRITES,"loop back edge")
        equal(m,[ptr(m,r) for r in preserve],before,"loop preserved registers")
        equal(m,[ptr(m,scratch)],[current+stride],"loop lookahead")
        if m.get(target_reg)!=target:
            raise ValueError("changed loop target")
    # amount is a byte count divisible by stride. Repeated subtraction reaches
    # zero after exactly amount/stride calls, consuming consecutive input.
    reach(m,back+2,exit_pc)
    return exit_pc


def phase(raw,name,skip_group,skip_block,rem):
    start,group,single,pad_guard,end=CASES[name]
    opening=name.startswith("open")
    aad=name.endswith("aad")
    m=Machine(raw)
    a=m.a
    m.setreg("rsp",FRAME)
    m.put(CPU,1,1)
    for slot,target in RELOCS.items():
        m.put(slot,8,target)
    group_bits=57 if aad else 32
    q=fresh(m,group_bits)
    groups=a.bv(0,64) if skip_group else a.zx(64-group_bits,a.ite(q==a.bv(0,group_bits),a.bv(1,group_bits),q))
    b=fresh(m,2)
    singles=a.bv(0,64) if skip_block else a.zx(62,a.ite(b==a.bv(0,2),a.bv(1,2),b))
    large=groups*64
    small=singles*16
    length=large+small+rem
    # Symbolic slice bases cover every nonwrapping placement in valid memory.
    base=fresh(m,64)
    other_size=fresh(m,64)
    tag_or_result=fresh(m,64)
    m.setreg("rbx" if opening else "r14",STATE)
    if aad:
        set_reg(m,"r9" if opening else "rdi",tag_or_result)
        set_reg(m,"rsi" if opening else "rdx",base)
        set_reg(m,"rdx" if opening else "rcx",length)
        set_reg(m,"r8" if opening else "r9",other_size)
        m.put(FRAME+(0x20 if opening else 0x18),8,OUTPUT)
    else:
        store(m,FRAME+0x38,tag_or_result)
        set_reg(m,"r14" if opening else "r12",length)
        m.setreg("r15",CPU)
        store(m,FRAME+0x28,length)
        store(m,FRAME+(0x20 if opening else 0x18),base)
        store(m,FRAME+(0x18 if opening else 0x20),other_size)
    # Actual zero branches skip the next loop setup, whose entry precedes
    # its own guard. Read these direct destinations from the case layout.
    group_end={"open_aad":0x53c93,"open_body":0x53dd3,"seal_aad":0x546e2,"seal_body":0x54843}[name]
    block_end={"open_aad":0x53d13,"open_body":0x53e53,"seal_aad":0x54763,"seal_body":0x548c3}[name]
    pc=loop(m,start,group,group_end,base,large,64,skip_group)
    pc=loop(m,pc,single,block_end,base+large,small,16,skip_block)
    reach(m,pc,pad_guard)
    # Some zero-padding guards use a near rather than short jump.
    pc=step(m,pad_guard,WRITES)
    if not rem:
        if pc!=end:
            raise ValueError("unexpected padding of aligned input")
    else:
        reach(m,pc,0xa807a)
        if (m.get("rdi"),m.get("esi"),m.get("rdx"))!=(FRAME+0x40+rem,0,16-rem):
            raise ValueError("incorrect zero-padding extent")
        for i in range(rem,16):
            m.put(FRAME+0x40+i,1,0)
        reach(m,m.ret(),0xa8023)
        equal(m,[ptr(m,"rsi")],[base+large+small],"tail source")
        if m.get("rdi")!=FRAME+0x40 or m.get("rdx")!=rem:
            raise ValueError("incorrect tail copy extent")
        data=[m.arbitrary(FRAME+0x40+i) for i in range(rem)]
        reach(m,m.ret(),0x551e0)
        if (m.get("rdi"),m.get("rsi"),m.get("edx"))!=(STATE,FRAME+0x40,0):
            raise ValueError("incorrect padded-block mode")
        m.equal(FRAME+0x40,data+[a.bv(0,8)]*(16-rem),"padded block value")
        reach(m,m.ret(),end)
    equal(m,[m.mem(FRAME+0x38,8)],[tag_or_result],"saved tag or result address")
    if m.get("rsp")!=FRAME:
        raise ValueError("incorrect phase return frame")
    if aad:
        equal(m,[ptr(m,"r14" if opening else "r12"),m.mem(FRAME+0x28,8)],[other_size]*2,"next payload length")
        equal(m,[m.mem(FRAME+(0x18 if opening else 0x20),8)],[length],"saved associated-data length")
        if (m.fixed(m.mem(FRAME+(0x20 if opening else 0x18),8))!=OUTPUT
                or m.get("rbx" if opening else "r14")!=STATE or m.get("r15")!=CPU):
            raise ValueError("incorrect next CPU selector")
        if not opening:
            reach(m,end,0x54c80)
            if m.get("rdi")!=STATE+0x240 or m.get("rsi")!=OUTPUT:
                raise ValueError("incorrect encryption placement")
            equal(m,[ptr(m,"rdx")],[other_size],"encryption length")
            if m.ret()!=CASES["seal_body"][0]:
                raise ValueError("incorrect ciphertext phase continuation")
    else:
        equal(m,[ptr(m,"r14" if opening else "r15"),m.mem(FRAME+(0x18 if opening else 0x20),8)],
              [length,other_size],"length-block inputs")
        if m.get("r15" if opening else "r12")!=CPU or m.get("rbx" if opening else "r14")!=STATE:
            raise ValueError("incorrect length-block state")


def entry(raw,opening):
    m=Machine(raw)
    a=m.a
    m.setreg("rsp",STACK)
    arguments=("rsi","rdx","r8","r9") if opening else ("rdi","rdx","rcx","r9")
    saved={r:fresh(m,64) for r in arguments}
    for r,v in saved.items():
        set_reg(m,r,v)
    payload=saved["r8" if opening else "r9"]
    set_reg(m,"r8" if opening else "r9",payload)
    m.setreg("rcx" if opening else "r8",OUTPUT)
    m.setreg("rdi" if opening else "rsi",STATE)
    pc=0x53980 if opening else 0x54370
    guard=0x539b1 if opening else 0x543a1
    writes=((STACK-1024,STACK),)
    while pc<guard:
        pc=step(m,pc,writes)
    branch(m,guard,a.bvule(payload,a.bv(MAX_PAYLOAD,64)),0x53c2e if opening else 0x54676,
           0x539b7 if opening else 0x543a7,writes,"detached size guard")
    equal(m,[ptr(m,r) for r in arguments],list(saved.values()),"preserved detached arguments")
    frame=m.get("rsp")
    if (m.get("rbx" if opening else "r14")!=STATE or
        m.fixed(m.mem(frame+(0x20 if opening else 0x18),8))!=OUTPUT):
        raise ValueError("incorrect detached prologue")


def parallel(raw,buffered):
    m=Machine(raw)
    m.setreg("rsp",FRAME)
    m.put(FRAME,8,RETURN)
    m.put(STATE+0x220,8,buffered)
    m.setreg("rdi",STATE)
    m.setreg("rsi",OUTPUT)
    if buffered==0:
        reach(m,0x56e30,0x55790)
        if (m.get("rdi"),m.get("rsi"))!=(STATE,OUTPUT):
            raise ValueError("incorrect direct group")
        return
    pc=0x56e30
    for i in range(4):
        reach(m,pc,0x551e0)
        if (m.get("rdi"),m.get("rsi"),m.get("edx"))!=(STATE,OUTPUT+16*i,0):
            raise ValueError("incorrect buffered group")
        pc=m.ret()
    if pc!=RETURN or m.get("rsp")!=FRAME+8:
        raise ValueError("incorrect buffered group return")


def padding_helpers(raw,n):
    m=Machine(raw)
    m.setreg("rsp",FRAME)
    m.put(FRAME,8,RETURN)
    m.setreg("df",0)
    block=FRAME+0x40
    for i in range(16):
        m.arbitrary(block+i)
    source=[m.arbitrary(OUTPUT+i) for i in range(n)]
    for pc,dst,src,count in ((0xa807a,block+n,0,16-n),(0xa8023,block,OUTPUT,n)):
        m.setreg("rsp",FRAME)
        m.setreg("rdi",dst)
        m.setreg("rsi",src)
        m.setreg("rdx",count)
        steps=0
        while pc!=RETURN:
            if not 0xa8023<=pc<=0xa8109 or steps>100:
                raise ValueError("unexpected padding helper path")
            pc=step(m,pc,((dst,dst+count),))
            steps+=1
    m.equal(block,source+[m.a.bv(0,8)]*(16-n),"linked padding helpers")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    path=parser.parse_args().service
    raw=path.read_bytes()
    digest=hashlib.sha256(raw).hexdigest()
    if digest!=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]["sha256"]:
        raise ValueError("different measured service")
    relocs=subprocess.check_output(["readelf","-rW",path],text=True)
    for slot,target in RELOCS.items():
        if not re.search(rf"^0*{slot:x}\s+\w+\s+R_X86_64_RELATIVE\s+{target:x}$",relocs,re.M):
            raise ValueError("different AEAD helper relocation")
    for opening in (True,False):
        entry(raw,opening)
    for buffered in range(4):
        parallel(raw,buffered)
    for n in range(1,16):
        padding_helpers(raw,n)
    result=dict(service_sha256=digest,phases={},buffered_counts=list(range(4)),padding_lengths=list(range(1,16)))
    for name in CASES:
        count=0
        for skip_group in (False,True):
            for skip_block in (False,True):
                for rem in range(16):
                    phase(raw,name,skip_group,skip_block,rem)
                    count+=1
        result["phases"][name]=count
    rejected=[]
    for addr,old,new,case,reason in ((0x53c83,64,32,"open_aad","loop transition"),
                                     (0x548ed,0,1,"seal_body","incorrect zero-padding extent")):
        changed=bytearray(raw)
        if changed[addr]!=old:
            raise ValueError("unexpected AEAD mutation site")
        changed[addr]=new
        try:
            phase(bytes(changed),case,False,False,9)
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
        else:
            raise ValueError("accepted changed authenticated input")
        rejected.append(hex(addr))
    result["rejected_mutations"]=rejected
    result["inputs_sha256"]={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in
        ("aead_inputs.py","decrypt_decision.py","poly1305_handoff.py","chacha_block.py","entropy.py")}
    print(json.dumps(result,indent=2))
