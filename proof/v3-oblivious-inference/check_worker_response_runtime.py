"""Replay all five frees and successful close on a continuous worker allocator state."""
import argparse
import json
from hashlib import sha256
from pathlib import Path

from check_worker_response_return import (BODY,BUFFERS,CAPTURE,STACK,DIRECT_CLIENT,END,Image,Machine,require,
                                          native_row,run,setup,store)

TLS,CACHE,REGION=0x74f01000,0x78001000,0x78000000
ARENA=REGION+0x40
KEY=0x78b87190325374fc

def chunk(n):
    return max(32,(n+8+15)&~15)


def layout(body):
    # Adjacent live chunks in the worker's allocation order.
    out={}
    ptr=body
    for name in ("receive_scratch","response_wire","request_wire","send_scratch","request_record"):
        n=BUFFERS[name][1]
        ptr-=chunk(n)
        out[name]=(ptr,n)
    return out


class Runtime:
    def __init__(self,m,image,stack,body,buffers,matching,*,tls=TLS,key=KEY):
        self.counts=[]
        self.globals=[(0xeb4150,8,0),(0xeb4188,8,64),(0xeb4198,8,7),(0xebdfa8,8,key),
                      (0xeb4a58,1,0),(0xebdfcc,4,0),(0xebdfd0,1,128)]
        all_chunks=list(buffers.values())+[(body,26)]
        heap_low=min(addr for addr,_ in all_chunks)-16
        top=body-16+chunk(26)
        self.readable=[(stack-1024,stack+0x600),(tls-64,tls+0x400),(CACHE,CACHE+640),
                       (REGION,REGION+8),(ARENA,ARENA+0x900),(heap_low,top+32),
                       *((a,a+n) for a,n,_ in self.globals)]
        self.writable=[(stack-1024,stack+0x600),(tls-56,tls-52),(CACHE,CACHE+640),
                       (ARENA,ARENA+0x900),(heap_low,top+32)]
        m.setreg("fs",tls)
        for addr,size,value in self.globals:
            m.put(addr,size,value)
        for addr,size in all_chunks:
            m.put(addr-8,8,chunk(size)|5)
        for addr,value in ((REGION,ARENA),(tls-40,CACHE),(tls+0x10,tls),
                           (ARENA+0x60,top),(ARENA+0x70,ARENA+0x60),(ARENA+0x78,ARENA+0x60),
                           (ARENA+0x888,0x100000),(top+8,0x40001)):
            m.put(addr,8,value)
        m.put(ARENA+4,4,2)
        m.put(ARENA,4,0)
        m.put(tls+0x308,4,0)
        m.put(0xeac0d8,8,image.relative[0xeac0d8])
        self.readable.append((0xeac0d8,0xeac0e0))
        ptr=buffers["response_wire"][0]+8
        raw=m.mem(ptr,8)
        key=m.a.bv(key,64)
        store(m,ptr,key if matching else m.a.ite(raw==key,raw^m.a.bv(1,64),raw))

    def __call__(self,m,image,pc,name,fd):
        end=m.fixed(m.mem(m.get("rsp"),8))
        rows=[]
        while pc!=end:
            require(len(rows)<1400,f"unresolved allocator/close continuation {pc:x}")
            code=image.load(pc,15,5)
            if code[:2]==bytes.fromhex("0f05"):
                require(name=="close" and m.get("rax")==3 and m.get("rdi")==fd,"unexpected syscall")
                m.setreg("rax",0);m.setreg("rcx",pc+2);m.cpu.symbolizeRegister(m.r.r11)
                m.setreg("rip",pc+2)
                rows.append((pc,[],[]))
            else:
                rows.append(native_row(m,code,pc,self.readable,self.writable))
            pc=m.get("rip")
        self.counts.append((name,len(rows)))
        return rows


def specimen(image,matching,code=None,used=None):
    m=Machine(b"")
    for slot in (0xeab918,0xeab878,0xeab888):
        m.put(slot,8,image.relative[slot])
    buffers=layout(BODY)
    setup(m,STACK,CAPTURE,BODY,buffers,11,code,used)
    runtime=Runtime(m,image,STACK,BODY,buffers,matching)
    rows,calls=run(m,image,STACK,CAPTURE,BODY,buffers,11,runtime)
    require(len(rows)==6153+sum(n for _,n in runtime.counts),"different composed retirement")
    return rows,runtime.counts


def check(client,output=None):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    schedules={}
    for matched in (False,True):
        rows,counts=specimen(image,matched)
        require(specimen(image,matched,3,10)==(rows,counts),"status-only wire changed the runtime schedule")
        expected=[74,88 if matched else 74,173,200,200,61]
        require([n for _,n in counts]==expected and
                sum(pc==0xdb98b0 for pc,_,_ in rows)==int(matched),"different allocator match evidence")
        require(sum(pc==0xdb8e8c for pc,_,_ in rows)==1,"repeated close")
        schedules["match" if matched else "miss"]=rows
        print(matched,len(rows),counts,flush=True)
    if output:
        output.write_text(json.dumps(schedules,separators=(",",":"))+"\n")
    return schedules


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("--rows-out",type=Path)
    args=cli.parse_args()
    check(args.client,args.rows_out)
