"""Replay the enrolled reader with arbitrary nonnegative kernel returns, including EOF."""
import argparse
import hashlib
import re
from pathlib import Path
import sys

from fixed_pipe_reads import DEMANDS, IMAGE, PIN

PRIOR = Path(__file__).resolve().parent.parent/"padded-x86-nitro"


def replay(image, counts, interrupts=(), fault=None, expired=False):
    from chacha_block import Machine,STACK,STATE
    from decrypt_decision import step
    from triton import MemoryAccess
    # Decode from the actual executable region. Supply only lookahead
    # padding at its end; no instruction may start in those added bytes.
    start=0x1000
    code=image.load(start,0x1d2,5)
    m = Machine(bytes(start)+code+bytes(15))
    pc = 0x1000
    table = 0x2000
    m.cpu.setConcreteMemoryAreaValue(table,image.load(table,16,4))
    end = 0x60000000
    fd = 17
    now = 21_000_000_006
    deadline = now + (-1 if expired else 1_000_001)
    m.put(STACK,8,end)
    for reg,value in (("rsp",STACK),("rdi",fd),("rsi",STATE),("rdx",deadline),("rcx",int(counts))):
        m.setreg(reg,value)
    spans = ((STACK-128,STACK),(STATE,STATE+4480))
    todo = list(interrupts)
    traces = []
    clocks = []
    got = []
    num = 0
    reached_error = None
    while pc != end:
        num += 1
        if num > 1024:
            raise ValueError("fixed-read instruction bound exceeded")
        if not start<=pc<start+len(code):
            raise ValueError("read control escaped enrolled text")
        if image.load(pc,2,5) != bytes.fromhex("0f05"):
            pc = step(m,pc,spans)
            continue
        op = m.get("rax")
        i = len(got)
        base = STATE+1120*i
        rdi,rsi = m.get("rdi"),m.get("rsi")
        rdx = m.get("rdx") if op!=228 else None
        if op == 228:
            if rdi!=1 or rsi not in (base+1024,base+1040,STACK-72,base+1056,base+1072,base-1120+1072):
                raise ValueError("different monotonic clock destination")
            m.put(rsi,8,21)
            m.put(rsi+8,8,6)
            clocks.append(rsi)
            m.setreg("rax",0)
        else:
            name={0:"read",7:"poll",16:"ioctl"}[op]
            traces.append((name,i))
            if name=="read" and ((rdi,rsi,rdx)!=(fd,base,DEMANDS[i]) or clocks[-1]!=base+1056):
                raise ValueError("different physical read demand, address or bracket")
            if name=="ioctl" and ((rdi,rsi,rdx)!=(fd,0x541b,base+1096) or clocks[-1]!=base+1024):
                raise ValueError("different pipe occupancy probe")
            if name=="poll" and ((rdi,rsi,rdx)!=(STACK-80,1,0 if expired else 2)
                    or m.fixed(m.mem(rdi,4))!=fd or m.fixed(m.mem(rdi+4,2))!=1 or clocks[-1]!=STACK-72):
                raise ValueError("different public poll deadline or descriptor")
            if todo and todo[0]==(name,i):
                todo.pop(0)
                m.setreg("rax",(1<<64)-4)
            elif fault and (name,i)==fault[:2]:
                reached_error=fault[2]
                if name=="poll" and reached_error==-71:
                    m.put(rdi+6,2,32)
                    m.setreg("rax",1)
                else:
                    value=0 if name=="poll" and reached_error==-110 else reached_error
                    m.setreg("rax",value%(1<<64))
            elif name=="ioctl":
                m.arbitrary(base+1096)
                m.setreg("rax",0)
            elif name=="poll":
                # Includes data-ready, final HUP, and data with HUP.
                k=m.arbitrary(STACK-100)
                one=m.a.bv(1,16)
                mask=m.a.ite(k==m.a.bv(0,8),one,m.a.ite(k==m.a.bv(1,8),m.a.bv(16,16),m.a.bv(17,16)))
                m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(mask),MemoryAccess(rdi+6,2))
                m.setreg("rax",1)
            else:
                arbitrary=m.a.variable(m.cpu.symbolizeRegister(m.r.rax))
                # Truncation and remainder yield every Linux read length
                # from zero to the public demand, including short positives.
                value=m.a.zx(48,m.a.bvurem(m.a.extract(15,0,arbitrary),m.a.bv(DEMANDS[i]+1,16)))
                m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(value),m.r.rax)
                got.append(value)
        # Linux syscall destroys RCX and R11 and preserves the other inputs.
        m.cpu.symbolizeRegister(m.r.rcx)
        m.cpu.symbolizeRegister(m.r.r11)
        pc+=2
    if todo or m.get("eax")!=(reached_error or 0)%(1<<32):
        raise ValueError("different terminal read classification")
    if reached_error is not None:
        if fault is None or traces[-1]!=fault[:2]:
            raise ValueError("error path continued probing")
        return num
    kinds=["ioctl","poll","read"] if counts else ["poll","read"]
    expected=[]
    for i in range(4):
        for k in kinds:
            expected.extend([(k,i)]*(1+interrupts.count((k,i))))
    if traces!=expected or len(got)!=4:
        raise ValueError("different physical syscall schedule")
    expected_clocks=[]
    for i in range(4):
        base=STATE+1120*i
        if counts:
            expected_clocks.append(base+1024)
        expected_clocks.extend([base+1040]+[STACK-72]*(1+interrupts.count(("poll",i)))+[base+1056,base+1072])
        m.require(m.mem(base+1088,8)==got[i],"different fixed return slot")
        for name,off in (("read",1108),("poll",1104),("ioctl",1112)):
            if m.fixed(m.mem(base+off,4))!=interrupts.count((name,i)):
                raise ValueError("different interruption report")
    if clocks!=expected_clocks:
        raise ValueError("different clock schedule")
    return num


def check(path=IMAGE):
    sys.path.append(str(PRIOR))
    from native_poly1305 import Image
    image=Image(path)
    results={}
    for counts in (False,True):
        base=replay(image,counts)
        if replay(image,counts,expired=True)!=base:
            raise ValueError("expired-but-ready path changed count")
        extra={}
        for name in (("poll","read","ioctl") if counts else ("poll","read")):
            costs={replay(image,counts,[(name,i)])-base for i in range(4)}
            delta,=costs
            extra[name]=delta
            if replay(image,counts,[(name,1)]*2)!=base+2*delta:
                raise ValueError("unexpected repeated interruption cost")
        for failure in (("poll",2,-110),("poll",2,-71),("poll",2,-9),("read",2,-11)):
            replay(image,counts,fault=failure)
        if counts:
            replay(image,counts,fault=("ioctl",1,-9))
        results["with_count" if counts else "without_count"]=dict(instructions=base,retry=extra)
    # Replace the post-read signed-error jump with a zero jump. This would
    # suppress some post-EOF probes while leaving ordinary positive reads alone.
    orig=image.data
    pos=image.offset(0x1160,1,5)
    if orig[pos]!=0x78:
        raise ValueError("missing EOF mutation site")
    image.data=orig[:pos]+bytes([0x74])+orig[pos+1:]
    try:
        replay(image,True)
    except ValueError as err:
        if str(err)!="data-dependent address or control flow":
            raise
    else:
        raise ValueError("accepted an EOF-dependent read schedule")
    if hashlib.sha256(orig).hexdigest()!=PIN:
        raise ValueError("different fixed-read ELF")
    proof = Path(__file__).with_name("fixed_read_count.rs").read_text()
    declared = {name:int(value) for name,value in re.findall(r"pub const (\w+):u64=(\d+);", proof)}
    observed = {"BASE":results["without_count"]["instructions"], "WITH_COUNT":results["with_count"]["instructions"]}
    for syscall,delta in results["with_count"]["retry"].items():
        observed["RETRY_"+syscall.upper()] = delta
        if syscall != "ioctl":
            assert results["without_count"]["retry"][syscall] == delta
    if observed != declared:
        raise ValueError("fixed reader model differs from the enrolled ELF")
    return results


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image",type=Path,nargs="?",default=IMAGE)
    print(check(parser.parse_args().image))
