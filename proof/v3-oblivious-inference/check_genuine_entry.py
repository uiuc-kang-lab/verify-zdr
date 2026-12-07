"""Replay the enrolled client's authenticated return through genuine role dispatch."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from triton import Instruction, MemoryAccess

from check_genuine_frame import DIRECT_CLIENT
from check_genuine_request_count import arbitrary, require
from check_recipient_slot_count import Image, OUTPUT, STACK, machine, step, substitute

START, GENUINE = 0xa79e93, 0xa79270
CLOCK, LOOKUP, FREE, COPY = 0xde5b00, 0xd59c10, 0xa84698, 0xdc04c0
RELEASE, ENTRY_WINDOW = 0xa7ecc0, 0xa7eaf0
FRAME = STACK-0x1000
SECOND = 1_000_000_000


def replay(image, now, cutoff, auth_tag=0):
    release = now+SECOND
    require(0<=now and release<cutoff<2**64,"need an open authenticated entry window")
    decimal = str(cutoff).encode("ascii")
    m=machine(image,START,0xa7ed66)
    for addr,target in {**image.relative,**image.irelative}.items():
        m.put(addr,8,target)
    require(auth_tag in (0,1),"authentication did not return an established session")
    for name in ("rax","rbx","rcx","rdx","rsi","rdi","rbp","r8","r9","r10","r11","r12","r13","r14","r15"):
        m.cpu.symbolizeRegister(getattr(m.r,name))
    m.setreg("rsp",FRAME)
    # Successful session contents, including all Noise state, may be unrelated.
    # Only its public success discriminant is classified before it is moved.
    arbitrary(m,FRAME,0x400)
    m.put(FRAME+0x1b3,1,auth_tag)
    session=[m.mem(FRAME+0x90+j) for j in range(0x130)]
    fd=m.mem(FRAME+0x1c,4)
    pcs=[]
    external=[]
    allocated={}
    pc=START
    while pc!=GENUINE:
        require(START<=pc<=0xa7a02d or RELEASE<=pc<RELEASE+image.sizes[RELEASE]
                or ENTRY_WINDOW<=pc<ENTRY_WINDOW+image.sizes[ENTRY_WINDOW],
                f"left accepted public entry at {pc:x}")
        require(len(pcs)<1100,"public entry replay did not terminate")
        site=pc
        pcs.append(pc)
        pc=step(m,pc,((FRAME-0x100,FRAME+0x400),))
        if site in (0xa79ed6,0xa7a011):
            require(pc==COPY,"different session copy target")
            dest,src,size=(m.get(r) for r in ("rdi","rsi","rdx"))
            expected=(0x2c0,0x98,0x11b) if site==0xa79ed6 else (0x90,0x2b8,0x130)
            require((dest-FRAME,src-FRAME,size)==expected,"different session copy arguments")
            for i in range(size):
                m.assign(dest+i,m.mem(src+i))
            pc=m.ret()
            m.setreg("rax",dest)
            external.append("memcpy")
        elif site==0xa7ecd9:
            require(pc==CLOCK and m.get("rdi")==1 and m.get("rsi")==m.get("rsp")+8,
                    "different clock or destination")
            addr=m.get("rsi")
            m.put(addr,8,now//SECOND)
            m.put(addr+8,8,now%SECOND)
            pc=m.ret()
            m.setreg("rax",0)
            external.append("clock_gettime")
        elif site in (0xa7eb0b,0xa79fb1):
            require(pc==LOOKUP,"different public environment lookup")
            key=m.cpu.getConcreteMemoryAreaValue(m.get("rsi"),m.get("rdx"))
            expected,value=(b"V3_CHECKPOINT_MONOTONIC_NS",decimal) if site==0xa7eb0b else (b"V3_TRUSTED_CLIENT_ROLE",b"genuine")
            require(key==expected,"different environment key")
            addr=m.get("rdi")
            data=OUTPUT if site==0xa7eb0b else OUTPUT+0x100
            m.cpu.setConcreteMemoryAreaValue(data,value)
            # Rust String may have spare capacity. Preserve, then free, exactly
            # the same allocation size, universally over all admissible sizes.
            raw_cap=m.a.variable(m.cpu.symbolizeMemory(MemoryAccess(addr+8,8)))
            minimum=m.a.bv(len(value),64)
            cap=m.a.ite(m.a.bvuge(raw_cap,minimum),raw_cap,minimum)
            m.cpu.assignSymbolicExpressionToMemory(m.cpu.newSymbolicExpression(cap),MemoryAccess(addr+8,8))
            allocated[data]=cap
            for offset,word in ((0,0),(16,data),(24,len(value))):
                m.put(addr+offset,8,word)
            pc=m.ret()
            external.append(expected.decode())
        elif site==0xa7ec4e:
            require(pc==FREE and (m.get("rdi"),m.get("rdx"))==(OUTPUT,1),
                    "different public environment cleanup")
            m.require(m.cpu.getRegisterAst(m.r.rsi)==allocated.pop(OUTPUT),"incorrect public string capacity at free")
            pc=m.ret()
            external.append("dealloc")
    require(external==["memcpy","clock_gettime","V3_CHECKPOINT_MONOTONIC_NS",
                       "dealloc","V3_TRUSTED_CLIENT_ROLE","memcpy"],"different external boundaries")
    require(m.get("rdx")==FRAME+0x90 and m.get("rdi")==FRAME+0x1c0 and
            m.get("rcx")==release//SECOND and m.get("r8")==release%SECOND,"changed genuine release/session arguments")
    m.require(m.cpu.getRegisterAst(m.r.esi)==fd,"different stream descriptor at dispatch")
    m.equal(FRAME+0x90,session,"authenticated session changed before first private read")
    return pcs


def check_digit_step(image, checked):
    # Inductive step for each base-10 digit. In a canonical u64 conversion
    # no prefix exceeds the final number, so 10*prefix+digit fits throughout.
    start,end=(0xa7ec08,0xa7ec3b) if checked else (0xa7ebd0,0xa7ebf3)
    m=machine(image,start,end+8)
    a=m.a
    index_register=m.r.r10 if checked else m.r.rdx
    index=a.variable(m.cpu.symbolizeRegister(index_register))
    base=a.bv(OUTPUT,64)-index
    m.cpu.assignSymbolicExpressionToRegister(m.cpu.newSymbolicExpression(base),m.r.r8)
    m.setreg("r9",10)
    prefix=a.variable(m.cpu.symbolizeRegister(m.r.rax))
    remaining=a.variable(m.cpu.symbolizeRegister(m.r.rcx))
    byte=m.arbitrary(OUTPUT)
    digit=a.zx(56,byte)-48
    limit=(2**64-1)//10
    valid=a.land([a.bvuge(byte,a.bv(48,8)),a.bvule(byte,a.bv(57,8)),
                  a.lor([a.bvult(prefix,a.bv(limit,64)),
                         a.land([prefix==a.bv(limit,64),a.bvule(digit,a.bv(5,64))])])])
    pc=start
    while pc<end:
        target=step(m,pc,(),branch=True)
        width=len_instruction(m,pc)
        following=pc+width
        m.require(a.lor([a.lnot(valid),target==a.bv(following,64)]),"valid decimal digit takes error edge")
        pc=following
    target=step(m,end,(),branch=True)
    expected=a.ite(remaining+index+1==a.bv(0,64),a.bv(end+2,64),a.bv(start,64))
    m.require(target==expected,"decimal cursor has wrong loop bound")
    m.require(a.lor([a.lnot(valid),m.cpu.getRegisterAst(m.r.rax)==prefix*10+digit]),"wrong accumulated value")
    m.require(m.cpu.getRegisterAst(index_register)==index+1,"decimal cursor does not advance")


def len_instruction(m,pc):
    ins=Instruction(pc,m.raw[pc:pc+15])
    m.cpu.disassembly(ins)
    return ins.getSize()


def check_deadline_math(image):
    m=machine(image,0xa7ec57,0xa7ec93)
    a=m.a
    cutoff=a.variable(m.cpu.symbolizeRegister(m.r.rax))
    magic=0x44b82fa09b5a53
    for pc in (0xa7ec57,0xa7ec5a,0xa7ec5e,0xa7ec68,0xa7ec6b):
        step(m,pc,())
    product=a.zx(64,a.bvlshr(cutoff,a.bv(9,64)))*a.bv(magic,128)
    quotient=a.zx(11,a.extract(127,75,product))
    m.require(m.cpu.getRegisterAst(m.r.rdx)==quotient,"different compiled nanoseconds quotient")
    # t = floor(cutoff/512) is below 2^55. With D=1e9/512,
    # t*magic/2^75 = t/D + t*error/(D*2^75). The excess is <1/D,
    # so the integer part is precisely floor(t/D) for every u64 cutoff.
    divisor=SECOND//512
    error=magic*divisor-2**75
    require(SECOND%512==0 and 0<=error and (2**55-1)*error<2**75,"invalid reciprocal proof")
    m.setreg("rbx",OUTPUT)
    release_sec=a.variable(m.cpu.symbolizeMemory(MemoryAccess(OUTPUT,8)))
    release_nsec=a.variable(m.cpu.symbolizeMemory(MemoryAccess(OUTPUT+8,8)))
    step(m,0xa7ec6f,())
    step(m,0xa7ec72,())
    different=step(m,0xa7ec75,(),branch=True)
    m.require((different==a.bv(0xa7ec91,64))==(release_sec!=quotient),"different same-second test")
    earlier=step(m,0xa7ec91,(),branch=True)
    m.require((earlier==a.bv(0xa7ec87,64))==a.bvslt(release_sec,quotient),"different seconds ordering")
    for pc in (0xa7ec77,0xa7ec7e):
        step(m,pc,())
    remainder=cutoff-quotient*SECOND
    m.require(m.cpu.getRegisterAst(m.r.rcx)==remainder,"different nanosecond remainder")
    # The comparison below is valid for any remainder, including the value
    # just proved. Quantify it independently to keep division out of the SMT
    # check for the signed JGE flags.
    compared=a.variable(m.cpu.symbolizeRegister(m.r.rcx))
    step(m,0xa7ec81,())
    accepted=step(m,0xa7ec85,(),branch=True)
    m.require((accepted==a.bv(0xa7ec87,64))==a.bvslt(release_nsec,compared),"different subsecond ordering")


def cost(now,cutoff):
    digits=len(str(cutoff))
    body=141+11*digits if digits<=16 else 139+14*digits
    return body+3*int((now+SECOND)//SECOND==cutoff//SECOND)


def check_controls(image):
    for replay_changed,pc,old,new,expected in [
        (lambda im:replay(im,1,3*SECOND),0xa79e93,"440fb6a424b3010000","440fb6a424b2010000","data-dependent"),
        (lambda im:replay(im,1,3*SECOND),0xa7a001,"488db424b8020000","488db424b0020000","session copy"),
        (lambda im:replay(im,1,3*SECOND),0xa79fe1,"b967656e75","b967656e74","left accepted"),
        (lambda im:check_digit_step(im,False),0xa7ebe6,"498d0441","498d0401","accumulated value"),
        (lambda im:check_digit_step(im,True),0xa7ec32,"49ffc2","49ffca","loop bound"),
        (check_deadline_math,0xa7ec6b,"48c1ea0b","48c1ea0a","nanoseconds quotient"),
    ]:
        modified=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            replay_changed(modified)
        except ValueError as err:
            if expected not in str(err):
                raise
        else:
            raise ValueError(f"accepted modified public entry code at {pc:x}")


def check(path,now,cutoff,output=None):
    image=Image(path)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    check_deadline_math(image)
    check_digit_step(image,False)
    check_digit_step(image,True)
    check_controls(image)
    # Cover both successful time comparisons and both parsing loops at every
    # feasible decimal width. The symbolic digit lemma above handles values
    # between representatives, including checked multiplication at the u64 edge.
    for digits in range(10,21):
        sample=10**(digits-1)+SECOND+123
        for sample_clock in (0,sample-SECOND-1):
            require(len(replay(image,sample_clock,sample))==cost(sample_clock,sample),
                    "wrong authenticated entry count for public class")
    require(len(replay(image,0,2**64-1))==cost(0,2**64-1),"maximum u64 deadline")
    pcs=replay(image,now,cutoff)
    require(len(pcs)==cost(now,cutoff),"public count formula failed")
    require(pcs==replay(image,now,cutoff,1),"success tag selected a different schedule")
    encoded=b"".join(pc.to_bytes(8,"little") for pc in pcs)
    if output is not None:
        output.write_bytes(encoded)
    return {"instructions":len(pcs),"cutoff_decimal_digits":len(str(cutoff)),
            "pc_sha256":sha256(encoded).hexdigest()}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--clock-ns",type=int,default=1234567890)
    parser.add_argument("--cutoff-ns",type=int,default=211234567890)
    parser.add_argument("--pc-sequence",type=Path,help="write ELF instruction addresses as little-endian u64 words")
    args=parser.parse_args()
    print(json.dumps(check(args.client,args.clock_ns,args.cutoff_ns,args.pc_sequence),indent=2))
