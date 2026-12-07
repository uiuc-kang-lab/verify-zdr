"""Join an ordinary completed worker response to cutoff and notification on the same record."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from check_checkpoint_spawn_entry import DEADLINE
from check_child_start import native_row
from check_complete_auth_entry import execute,enrolled_elf,extract,VDATA,VDSO
from check_genuine_entry import DIRECT_CLIENT,Image,require
from check_notification_release import Release,save,restore
from check_recipient_slot_count import substitute
from check_worker_publication_table import validate
from check_worker_clone import BASE,PAGE,STACK_SIZE


class Published(Release):
    def __init__(self,vdso,admit,rseq,late=False,valid=True):
        super().__init__(vdso,admit,rseq,int(admit and valid and not late))
        self.late=late
        self.valid=valid

    def materialize(self,m,image,stack,capture,body,rr,ww):
        for off,n,value in ((0,8,26),(8,8,body),(16,8,26),(24,8,26),(32,1,0)):
            m.put(stack+0x108+off,n,value)
        for off in range(33,40):
            m.arbitrary(stack+0x108+off)
        for i,b in enumerate(bytes(10)+(b"V3A1" if self.valid else b"xxxx")+(2).to_bytes(4,"big")+bytes(8)):
            m.put(body+i,1,b)
        for off in (20,21,24,25):
            m.arbitrary(body+off)

    def worker(self,m,image,vdso,readable,writable,slot):
        parent=save(m)
        # Worker ABI at the qualification call after successful read_and_deliver.
        # Address-normalized live operands on a disjoint worker stack and response allocation.
        stack=BASE+STACK_SIZE-16*PAGE
        tls=BASE+PAGE+STACK_SIZE-0x940
        require(m.fixed(m.mem(tls+0x2d0,4))==31338,"different worker lifetime")
        start_arg=m.fixed(m.mem(tls+0x640,8))
        capture=m.fixed(m.mem(start_arg+8,8))+32
        body=0x79300000
        bounds=[(stack-PAGE,stack+PAGE),(body,body+26)]
        require(all(hi<=body or body+26<=lo for lo,hi in readable+writable),"response buffer alias")
        rr=readable+bounds
        ww=writable+bounds
        m.setreg("rsp",stack)
        m.setreg("r13",capture)
        m.setreg("fs",tls)
        require(m.fixed(m.mem(capture,8))==DEADLINE and m.fixed(m.mem(capture+8,8))==slot
                and m.fixed(m.mem(capture+0x158))==int(self.admitted),"different original worker capture")
        self.materialize(m,image,stack,capture,body,rr,ww)
        require(m.fixed(m.mem(slot,4))==0 and m.fixed(m.mem(slot+4))==0 and
                m.fixed(m.mem(slot+8,8))==(1<<64)-1,"different publication prestate")
        response=[m.mem(stack+0x108+i) for i in range(40)]
        secs,nanos=divmod(DEADLINE if self.late else DEADLINE-1000,1000000000)
        m.put(VDATA+48,8,secs);m.put(VDATA+56,8,nanos)
        pc=0xa73121
        rows=[]
        stamps=[]
        while pc!=0xa7317e:
            require(len(rows)<1500,"worker publication did not return")
            if pc==0xa71bbd:
                stamps.append(m.get("rax"))
            code=vdso[pc-VDSO:pc-VDSO+15] if VDSO<=pc<VDSO+len(vdso) else image.load(pc,15,5)
            if pc==VDSO+0xa0d:
                require(code[:2]==bytes.fromhex("0f31"),"different worker clock counter")
                m.setreg("rax",101);m.setreg("rdx",0);m.setreg("rip",pc+2)
                rows.append((pc,[],[]))
            else:
                rows.append(native_row(m,code,pc,rr,ww))
            pc=m.get("rip")
        require(len(stamps)==1 and (stamps[0]<DEADLINE)==(not self.late),"different worker cutoff sample")
        require(m.get("rax")==0 and m.fixed(m.mem(slot,4))==0 and m.fixed(m.mem(slot+48))==self.slot,
                "different worker readiness or unlock")
        m.equal(slot+8,response,"different published response")
        self.worker_rows=rows
        restore(m,parent)


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    ref=None
    for admit,late,valid,rseq in ((True,False,True,False),(False,False,True,False),
                                  (True,True,True,False),(True,False,False,False),(True,False,True,True)):
        pub=Published(vdso,admit,rseq,late,valid)
        _,_,(dispatch,events,parent)=execute(image,vdso,0,False,continuation=pub)
        require(events==[44,3],"missing accepted datagram")
        rows=(pub.worker_rows,parent,dispatch)
        require(ref is None or ref==rows,"different publication PC/address schedule")
        ref=rows
        print(pub.slot,*map(len,rows),flush=True)
    validate(dict(zip(("worker","parent","dispatch"),ref)))
    if output:
        output.write_text(json.dumps(dict(zip(("worker","parent","dispatch"),ref)),separators=(",",":"))+"\n")
    for pc,old,new in ((0xa83f38,"20d8","08d8"),(0xa71bc4,"4420e5","4408e5")):
        changed=substitute(image,pc,bytes.fromhex(old),bytes.fromhex(new))
        try:
            execute(changed,vdso,0,False,continuation=Published(vdso,False,False))
        except ValueError as error:
            require(str(error)=="different worker readiness or unlock",f"unexpected mutation result: {error}")
        else:
            raise ValueError("altered worker qualification passed")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
