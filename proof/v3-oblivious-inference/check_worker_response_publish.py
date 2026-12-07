"""Join response materialization and worker publication without reseeding the qualifier ABI."""
import argparse
from hashlib import sha256
from pathlib import Path

from check_complete_auth_entry import VDSO,VDATA,enrolled_elf,extract
from check_checkpoint_spawn_entry import DEADLINE
from check_worker_response_runtime import BODY,CAPTURE,STACK,Runtime,layout
from check_worker_response_return import DIRECT_CLIENT,END,Image,Machine,native_row,require,run,setup

SLOT=CAPTURE+0x800


def expected_fields(m,body,code,used,admission,early):
    a=m.a
    tag,count,one,two=(a.concat([m.mem(body+i+j) for j in range(4)]) for i in (10,14,18,22))
    def eq(x,n):
        return x==a.bv(n,x.getBitvectorSize())
    eos=a.lor([eq(one,151643),eq(one,151645)])
    valid=a.land([a.bvult(one,a.bv(151936,32)),a.bvult(two,a.bv(151936,32)),
                  a.lor([a.land([eq(count,1),eos,eq(two,0)]),a.land([eq(count,2),a.lnot(eos)])])])
    ready=a.land([eq(admission,1),eq(code,0),eq(used,26),
                  eq(tag,0x56334131),a.lor([eq(count|one|two,0),valid])])
    return a.ite(ready,a.bv(1,8),a.bv(0,8)) if early else a.bv(0,8)


def publish(image,vdso,matching,early):
    m=Machine(b"")
    rr=[]
    for typ,perms,off,base,_,size,memsz,_ in image.loads:
        if typ==1 and perms&4:
            rr.append((base,base+memsz))
            if size:
                m.cpu.setConcreteMemoryAreaValue(base,image.data[off:off+size])
    for addr,target in image.relative.items():
        m.put(addr,8,target)
    buffers=layout(BODY)
    setup(m,STACK,CAPTURE,BODY,buffers,11)
    m.assign(CAPTURE+0x158,m.arbitrary(CAPTURE+0x158)&m.a.bv(1,8))
    m.put(CAPTURE,8,DEADLINE);m.put(CAPTURE+8,8,SLOT)
    m.put(SLOT,4,0);m.put(SLOT+4,1,0);m.put(SLOT+8,8,(1<<64)-1)
    secs,nanos=divmod(DEADLINE-(1000 if early else 0),10**9)
    for addr,n,value in ((0xeaab28,8,VDSO+0xd10),(VDATA,4,2),(VDATA+4,4,1),
                         (VDATA+8,8,100),(VDATA+24,4,1),(VDATA+28,4,0),
                         (VDATA+48,8,secs),(VDATA+56,8,nanos)):
        m.put(addr,n,value)
    ready=expected_fields(m,BODY,m.mem(STACK+0x79),m.mem(STACK+0x80,8),m.mem(CAPTURE+0x158),early)
    allocator=Runtime(m,image,STACK,BODY,buffers,matching)
    prefix,_=run(m,image,STACK,CAPTURE,BODY,buffers,11,allocator)
    obj=[m.mem(STACK+0x108+i) for i in range(40)]
    ww=[(STACK-1024,STACK+0x600),(SLOT,SLOT+64)]
    rr+=[*ww,(CAPTURE,CAPTURE+0x160),(BODY,BODY+26),(VDATA,VDATA+128)]
    pc=m.get("rip")
    require(pc==END,"changed join boundary")
    tail=[]
    while pc!=0xa7317e:
        require(len(tail)<1500,"publication did not return")
        code=vdso[pc-VDSO:pc-VDSO+15] if VDSO<=pc<VDSO+len(vdso) else image.load(pc,15,5)
        if pc==VDSO+0xa0d:
            require(code[:2]==bytes.fromhex("0f31"),"different timestamp site")
            m.setreg("rax",101);m.setreg("rdx",0);m.setreg("rip",pc+2)
            tail.append((pc,[],[]))
        else:
            tail.append(native_row(m,code,pc,rr,ww))
        pc=m.get("rip")
    require(m.get("rax")==0 and m.fixed(m.mem(SLOT,4))==0,"publication failed or lock retained")
    m.require(m.mem(SLOT+48)==ready,"different published eligibility")
    m.equal(SLOT+8,obj,"different published response including padding")
    return prefix,tail


def check(client,kernel):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    ref=None
    for matched in (False,True):
        for early in (False,True):
            prefix,tail=publish(image,vdso,matched,early)
            require(ref is None or ref==tail,"different worker publication schedule")
            ref=tail
            print(matched,early,len(prefix),len(tail),len(prefix)+len(tail),flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel)
