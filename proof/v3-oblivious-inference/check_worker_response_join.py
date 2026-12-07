"""Feed the materialized response to the live enrolled coordinator and dispatcher."""
import argparse
from hashlib import sha256
from pathlib import Path

from check_complete_auth_entry import execute,enrolled_elf,extract
from check_worker_publication import Published
from check_worker_response_return import DIRECT_CLIENT,Image,require,run,setup
from check_worker_response_runtime import Runtime,layout
from check_worker_response_table import check as check_table


class Materialized(Published):
    def __init__(self,vdso,admit,rseq,late=False,valid=True,*,matching=False):
        super().__init__(vdso,admit,rseq,late,valid)
        self.matching=matching

    def materialize(self,m,image,stack,capture,body,rr,ww):
        tls=m.get("fs")
        require(m.get("r13")==capture and m.fixed(m.mem(tls+0x2d0,4))==31338,"different live response worker")
        context=[m.mem(capture+i) for i in range(0x159)]
        key=m.fixed(m.mem(0xebdfa8,8))
        require(key!=0 and m.fixed(m.mem(0xeb4a58))==0,"different live allocator class")
        buffers=layout(body)
        # Successful delivery is the starting ABI. Pin the fixture's materialized
        # words only in its delivered backing, before running any post-return code.
        setup(m,stack,capture,body,buffers,11,0,26)
        for i,b in enumerate(bytes(10)+(b"V3A1" if self.valid else b"xxxx")+(2).to_bytes(4,"big")+bytes(8)):
            m.put(body+i,1,b)
        for i in (20,21,24,25):
            m.arbitrary(body+i)
        runtime=Runtime(m,image,stack,body,buffers,self.matching,tls=tls,key=key)
        self.delivery_rows,_=run(m,image,stack,capture,body,buffers,11,runtime)
        require(m.get("rip")==0xa73121 and m.get("fs")==tls and m.get("r13")==capture,
                "lost live worker at qualifier")
        m.equal(capture,context,"worker capture changed during response cleanup")


def check(client,kernel):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    classes={}
    reference=None
    for admit,late,valid,rseq,matching in ((True,False,True,False,False),(False,False,True,False,False),
                                          (True,True,True,False,True),(True,False,False,True,True)):
        fixture=Materialized(vdso,admit,rseq,late,valid,matching=matching)
        _,_,(dispatch,events,parent)=execute(image,vdso,0,False,continuation=fixture)
        require(events==[44,3],"different public notification")
        tail=(fixture.worker_rows,parent,dispatch)
        require(reference is None or tail==reference,"different publication/coordination schedule")
        reference=tail
        prefix=classes.setdefault(matching,fixture.delivery_rows)
        require(fixture.delivery_rows==prefix and len(prefix)==(6949 if matching else 6935),
                "different response schedule")
        print(admit,not late,valid,matching,fixture.slot,
              len(prefix),*(len(rows) for rows in tail),flush=True)
    check_table({"miss":classes[False],"match":classes[True]})


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel)
