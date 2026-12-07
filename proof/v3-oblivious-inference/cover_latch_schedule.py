"""Compare the enrolled cover owner's response and real publication in the client ELF."""
import argparse
from hashlib import sha256
from pathlib import Path

from check_child_start import native_row
from check_complete_auth_entry import VDATA,VDSO,enrolled_elf,extract
from check_genuine_entry import DIRECT_CLIENT,Image,require
from check_notification_release import grant
from check_recipient_slot_count import Machine,substitute

SP, DISPATCH, LATCH, TLS = 0x53000000,0x54000000,0x55000000,0x56000000
TARGET=210_100_000_000
COVER, GENUINE=0xa78447,0xa78a3b
CAP_FAIL, LATE_C, DONE_C=0xa784a8,0xa7eded,0xa784d1
LATE_G, DONE_G=0xa78b25,0xa78abc
FD=12


def trace(image,vdso,role,ready,owner,delta,initial):
    m=Machine(b"")
    writable=[(SP-2048,SP+512),(LATCH,LATCH+1)]
    readable=writable+[(DISPATCH,DISPATCH+16),(TLS,TLS+0x400),(VDATA,VDATA+64)]
    for slot in (0xeab8c8,0xeabbb8,0xeabc30,0xeac060,0xeac068):
        m.put(slot,8,image.relative[slot])
        readable.append((slot,slot+8))
    m.put(0xeaab28,8,VDSO+0xd10)
    m.put(0xeb4a58,1,0)
    readable.extend([(0xeaab28,0xeaab30),(0xeb4a58,0xeb4a59)])
    m.setreg("fs",TLS)
    m.put(TLS+16,8,TLS)
    m.put(TLS+0x308,4,0)
    m.setreg("rsp",SP)
    m.put(DISPATCH,8,LATCH)
    m.put(DISPATCH+8,8,TARGET)
    m.put(LATCH,1,initial)
    secs,ns=divmod(TARGET+delta-1,10**9)
    for offset,size,value in ((0,4,2),(4,4,1),(8,8,100),(24,4,1),(28,4,0),(48,8,secs),(56,8,ns)):
        m.put(VDATA+offset,size,value)
    cap=0 if ready is None else ready
    if role==COVER:
        m.put(SP+0xb4,4,FD)
        m.put(SP+0x50,8,(1<<64)-1 if ready is None else 26)
        m.put(SP+0x78,1,cap)
        m.put(SP+0xa0,8,DISPATCH)
    else:
        m.setreg("r14",DISPATCH)
        m.put(SP+0x81,1,cap)
    rows=[]
    calls=[]
    pc=role
    while pc not in (DONE_C,DONE_G,CAP_FAIL,LATE_C,LATE_G):
        require(len(rows)<700,"unexpected cover/publication path")
        code=vdso[pc-VDSO:pc-VDSO+15] if VDSO<=pc<VDSO+len(vdso) else image.load(pc,15,5)
        if pc==VDSO+0xa0d:
            require(code[:2]==bytes.fromhex("0f31"),"different clock counter")
            m.setreg("rax",101)
            m.setreg("rdx",0)
            m.setreg("rip",pc+2)
            rows.append((pc,[],[]))
        elif code[:2]==bytes.fromhex("0f05"):
            nr=m.get("rax")
            require(role==COVER and pc==0xdb8e8c and m.get("rdi")==FD and m.get("rdx")==1,
                    "unexpected owner operation")
            buf=m.get("rsi")
            if not calls and nr==1:
                require(buf==SP+0xb0 and m.fixed(m.mem(buf))==cap,"different owner eligibility query")
            elif calls==[1] and nr==0:
                require(buf==SP+0x13,"different owner decision destination")
                m.put(buf,1,owner)
            else:
                raise ValueError("wrong owner order")
            calls.append(nr)
            rows.append((pc,[],[]))
            grant(m,pc,1)
        else:
            if pc in (0xa78aaa,0xa7ee65):
                require(m.get("rax")==TARGET+delta,"different monotonic sample")
            rows.append(native_row(m,code,pc,readable,writable))
        pc=m.get("rip")
    require(calls==([1,0] if role==COVER else []),"missing owner call")
    if pc==DONE_C:
        require(m.get("rax")==0,"cover latch returned an error")
    return pc,m.fixed(m.mem(LATCH)),rows


def all_owner_replies(image):
    # Exactly three instructions decode the byte and compare it unsigned to
    # the previously written cap. Exhaust both caps and every possible byte.
    m=Machine(b"")
    m.setreg("rsp",SP)
    for cap in (0,1):
        m.setreg("rbx",cap)
        for reply in range(256):
            m.put(SP+0x13,1,reply)
            pc=0xa7849f
            for expected in (0xa7849f,0xa784a4,0xa784a6):
                require(pc==expected,"different cover owner reply check")
                native_row(m,image.load(pc,15,5),pc,[(SP,SP+32)],[])
                pc=m.get("rip")
            require(pc==(0xa784c1 if reply<=cap else CAP_FAIL),"invalid owner privilege")


def check(client,kernel):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    # Both enclosing scopes call the same (non-inlined) dispatcher constructor.
    for site in (0xa781df,0xa789bb):
        code=image.load(site,5,5)
        require(code[0]==0xe8 and site+5+int.from_bytes(code[1:],"little",signed=True)==0xa7ef80,
                "different public dispatcher start")
    all_owner_replies(image)
    successful={}
    for ready in (None,0,1):
        for owner in (0,1,2,255):
            for delta in (-1,0,1):
                for initial in (0,1,2,3):
                    end,slot,rows=trace(image,vdso,COVER,ready,owner,delta,initial)
                    cap=0 if ready is None else ready
                    expected=(CAP_FAIL if owner>cap else
                              LATE_C if delta>=0 or initial!=2 else DONE_C)
                    require(end==expected and slot==(owner if expected==DONE_C else initial),
                            "cover cap, deadline, or atomic-slot refinement failed")
                    if expected==DONE_C:
                        successful[(ready,owner)]=rows
    for bit in (0,1):
        for delta in (-1,0,1):
            for initial in (0,1,2,3):
                end,slot,rows=trace(image,vdso,GENUINE,bit,0,delta,initial)
                ok=delta<0 and initial==2
                require(end==(DONE_G if ok else LATE_G) and slot==(bit if ok else initial),
                        "genuine deadline or atomic-slot refinement failed")
                if ok:
                    successful[("genuine",bit)]=rows
    require(successful[(0,0)]==successful[(1,0)]==successful[(1,1)],"different present cover paths")
    require(successful[("genuine",0)]==successful[("genuine",1)],"different genuine bit paths")
    extra=successful[(0,0)]
    require(sum(row[0]==0xa7845f for row in extra)==1 and
            [row for row in extra if row[0]!=0xa7845f]==successful[(None,0)],
            "different absent cover-record work")
    # Controls bypass the outer executable hash; each changed predicate must
    # independently produce an incorrect release decision at its boundary.
    for role,site,old,new,ready,owner,delta,initial,wanted in (
        (COVER,0xa784a6,"7619","7219",0,0,-1,2,CAP_FAIL),
        (COVER,0xa7ee69,"7682","7282",1,1,0,2,DONE_C),
        (GENUINE,0xa78ab3,"b002","b003",1,0,-1,2,LATE_G)):
        changed=substitute(image,site,bytes.fromhex(old),bytes.fromhex(new))
        require(trace(changed,vdso,role,ready,owner,delta,initial)[0]==wanted,
                "publication mutation did not change the selected path")
    for key in ((None,0),(0,0),(1,1),("genuine",1)):
        rows=successful[key]
        syscalls=[i+1 for i,row in enumerate(rows) if row[0]==0xdb8e8c]
        expected={(None,0):(354,[79,202]),(0,0):(355,[80,203]),(1,1):(355,[80,203]),
                  ("genuine",1):(84,[])}
        require((len(rows),syscalls)==expected[key],"changed coordinator count or owner call site")
        print(f"{key}: {len(rows)} instructions, owner syscall ordinals {syscalls}")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel)
