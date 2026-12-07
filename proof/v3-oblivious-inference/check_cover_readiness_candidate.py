"""Verify the candidate cover coordinator from its frozen record to publication."""
import argparse
from hashlib import sha256
from pathlib import Path

from check_child_start import native_row
from check_complete_auth_entry import VDATA,VDSO,enrolled_elf,extract
from check_genuine_entry import DIRECT_CLIENT,Image,arbitrary,require
from check_notification_release import grant
from check_recipient_slot_count import Machine,substitute
from cover_latch_schedule import DISPATCH,FD,LATCH,SP,TARGET,TLS
from test_direct_frame_write import native_loop

CANDIDATE="e684dad6e6d4a07ad3f9f87b665b73504f626016eddf8dbd6722f9412fc3dc59"
SLOT=0x57000000
START,ACCEPT,INVALID,UNAVAILABLE=0xa7a558,0xa7a685,0xa7a661,0xa741cd


def trace(image,vdso,present,cap,owner,delta,initial):
    m=Machine(b"")
    writable=[(SLOT,SLOT+56),(LATCH,LATCH+1),(SP-2048,SP+512)]
    readable=writable+[(TLS,TLS+0x400),(DISPATCH,DISPATCH+16),(VDATA,VDATA+64),
                       (0xeb9e08,0xeb9e10),(0xeb48d0,0xeb48d4),(0xeb5c58,0xeb5c59),
                       (0xeabd28,0xeabd30)]
    for address in (0xeacac8,0xeacc58,0xeacc48,0xeacd70,0xeacc08,0xeacd20,0xead260,0xead268,0xeacb10):
        m.put(address,8,image.relative[address])
        readable.append((address,address+8))
    m.put(0xeabd28,8,VDSO+0xd10)
    m.setreg("rsp",SP)
    m.setreg("r13",SLOT)
    m.setreg("r15",DISPATCH)
    m.setreg("fs",TLS)
    m.put(TLS+16,8,TLS)
    m.put(SLOT,8,0)
    arbitrary(m,SLOT+8,40)
    m.put(SLOT+8,8,26 if present else (1<<64)-1)
    m.put(SLOT+48,1,cap)
    saved=[m.mem(SLOT+8+i) for i in range(40)]
    m.put(DISPATCH,8,LATCH)
    m.put(DISPATCH+8,8,TARGET)
    m.put(LATCH,1,initial)
    secs,ns=divmod(TARGET+delta-1,10**9)
    for off,width,value in ((0,4,2),(4,4,1),(8,8,100),(24,4,1),(28,4,0),(48,8,secs),(56,8,ns)):
        m.put(VDATA+off,width,value)
    pc=START
    rows=[]
    calls=[]
    while pc not in (ACCEPT,INVALID,UNAVAILABLE):
        require(len(rows)<700,"unexpected coordinator path")
        if pc==0xa7a568:
            m.equal(SP+0xa0,saved,"freeze altered the record representation")
            require(m.fixed(m.mem(SP+0xc8))==cap and m.fixed(m.mem(SLOT+48))==0 and
                    m.fixed(m.mem(SLOT+8,8))==(1<<64)-1,"freeze corrupted readiness or retained the record")
        if pc==0xa74246:
            require(m.get("rax")==TARGET+delta,"different fast clock sample")
        code=vdso[pc-VDSO:pc-VDSO+15] if VDSO<=pc<VDSO+len(vdso) else image.load(pc,15,5)
        if pc==VDSO+0xa0d:
            require(code[:2]==bytes.fromhex("0f31"),"different counter")
            m.setreg("rax",101)
            m.setreg("rdx",0)
            m.setreg("rip",pc+2)
            rows.append((pc,[],[]))
        elif code[:2]==bytes.fromhex("0f05"):
            nr=m.get("rax")
            args=[m.get(r) for r in ("rdi","rsi","rdx")]
            if not calls and nr==72:
                require(args==[0,1030,3],"different owner fd duplication")
                result=FD
            elif calls==[72] and nr==1:
                require(args==[FD,SP+0xa0,1] and m.fixed(m.mem(args[1]))==cap,"different initialized readiness")
                result=1
            elif calls==[72,1] and nr==0:
                require(args==[FD,SP+0x13,1],"different owner reply buffer")
                m.put(args[1],1,owner)
                result=1
            else:
                raise ValueError("unexpected coordinator kernel call")
            calls.append(nr)
            rows.append((pc,[],[]))
            grant(m,pc,result)
        else:
            rows.append(native_row(m,code,pc,readable,writable))
        pc=m.get("rip")
    require(calls==[72,1,0],"incomplete owner exchange")
    return pc,m.fixed(m.mem(LATCH)),rows


def check(client,kernel,baseline):
    image=Image(client)
    require(sha256(image.data).hexdigest()==CANDIDATE,"different candidate client")
    require(sha256(baseline.read_bytes()).hexdigest()==DIRECT_CLIENT,"different enrolled baseline")
    require(native_loop(client)==native_loop(baseline),"different genuine direct writer")
    vdso=extract(enrolled_elf(kernel))
    traces={}
    for present,cap in ((False,0),(True,0),(True,1)):
        for owner in (0,1,2,255):
            for delta in (-1,0,1):
                for old in (0,1,2,3):
                    end,slot,rows=trace(image,vdso,present,cap,owner,delta,old)
                    expected=INVALID if owner>cap else UNAVAILABLE if delta>=0 or old!=2 else ACCEPT
                    require(end==expected and slot==(owner if expected==ACCEPT else old),
                            "candidate changed the publication decision")
                    route=("invalid" if owner>cap else "late" if delta>=0 else
                           "closed" if old!=2 else "accepted")
                    require(traces.setdefault(route,rows)==rows,"record-presence-dependent PC or memory address")
    wrong=substitute(image,0xa7db88,bytes.fromhex("410fb64630"),bytes.fromhex("410fb64608"))
    try:
        trace(wrong,vdso,False,0,0,-1,2)
    except ValueError as err:
        require(str(err)=="freeze corrupted readiness or retained the record","unexpected readiness control")
    else:
        raise ValueError("readiness load from record field survived")
    ref=traces["accepted"]
    markers=[(i+1,pc) for i,(pc,_,_) in enumerate(ref) if pc in (0xa7db88,0xa7a611,0xdba08c,0xa74251)]
    require(len(ref)==482 and markers==[(33,0xa7db88),(133,0xa7a611),(207,0xdba08c),
                                        (330,0xdba08c),(476,0xa74251)],"changed candidate cut or count")
    print("482 instructions from freeze setup through latch return; 350 after owner fd duplication")
    print("owner write/read at 207/330; atomic publication at 476")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("baseline",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.baseline)
