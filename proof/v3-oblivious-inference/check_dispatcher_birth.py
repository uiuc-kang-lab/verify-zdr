"""Replay the genuine notification thread's creation on its parent's live state."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from check_clone_interleaving import CHILD_STACK_WORD
from check_complete_auth_entry import execute, enrolled_elf, extract
from check_genuine_entry import DIRECT_CLIENT, Image, require
from check_startup_conflicts import ARENA, CHILD_TLS, SameParent, disjoint_region, frontier, kernel_rows, merge
from check_dispatcher_birth_table import validate
from check_child_start import Child
from check_recipient_slot_count import substitute
from check_worker_clone import CLONE, PAGE, STACK_SIZE, run_pthread

DISPATCH_STACK=0x69000000


class Birth(SameParent):
    def __init__(self,vdso,admit,rseq,child,mutation=None):
        super().__init__(vdso,admit,rseq)
        self.second_child=child
        self.mutation=mutation

    def extend(self,m,image,readable,writable):
        super().extend(m,image,readable,writable)
        arg=m.get("rcx")
        cap=m.fixed(m.mem(arg+8,8))
        # dispatcher() just verified these are timer, observer, CPU and dispatcher.
        captured=[m.mem(cap+i) for i in range(32,60)]
        if self.mutation:
            pc,before,after=self.mutation
            image=substitute(image,pc,bytes.fromhex(before),bytes.fromhex(after))
        kernel=[]
        trace,events=run_pthread(m,image,readable,writable,self.second_child,
                                 second_stack=DISPATCH_STACK,kernel_rows=kernel,
                                 on_clone=getattr(self,"save_parent",None))
        require(events==[9,10,14,435],"different notification creation syscalls")
        tcb=DISPATCH_STACK+PAGE+STACK_SIZE-0x940
        require(m.fixed(m.mem(tcb+0x640,8))==arg and m.fixed(m.mem(tcb+0x2d0,4))==31339,
                "different notification task identity")
        m.equal(cap+32,captured,"changed notification arguments")
        return trace,kernel


def check(client,kernel,output):
    image=Image(client)
    require(sha256(image.data).hexdigest()==DIRECT_CLIENT,"different enrolled client")
    vdso=extract(enrolled_elf(kernel))
    result={}
    kernels={}
    for child in (False,True):
        name="child" if child else "parent"
        for rseq in (False,True):
            ref=None
            kernel_ref=None
            for admit in (False,True):
                _,_,(rows,syscalls)=execute(image,vdso,0,False,continuation=Birth(vdso,admit,rseq,child))
                require(ref is None or ref==rows,"different private dispatcher birth")
                require(kernel_ref is None or kernel_ref==syscalls,"different private kernel buffers")
                ref=rows
                kernel_ref=syscalls
            key=name+("_registered" if rseq else "_disabled")
            pc=[row[0] for row in ref]
            print(key,len(ref),pc.index(CLONE),flush=True)
            require(pc.index(CLONE)==893 and len(pc)==(900 if child else 928),"different dispatcher retirement")
            result[key]=ref
            kernels[key]=kernel_ref
    for enabled in (False,True):
        suffix="_registered" if enabled else "_disabled"
        p,c=(result[who+suffix] for who in ("parent","child"))
        k=kernels["parent"+suffix]
        require(k==kernels["child"+suffix] and p[:894]==c[:894],"different second birth point")
        require(not frontier(p[894:],c[894:]),"conflicting second birth continuations")
        _,_,(first,events)=execute(image,vdso,0,False,continuation=Child(vdso,False,enabled))
        first=merge(first,kernel_rows(image,first,events,enabled))
        require(disjoint_region(first,DISPATCH_STACK,DISPATCH_STACK+PAGE+STACK_SIZE),
                "first worker touches second stack mapping")
        second=merge(p,{i:(r,w) for i,_,r,w in k})
        require(disjoint_region(second,CHILD_STACK_WORD,CHILD_STACK_WORD+8),
                "creator touches first worker trampoline")
        require(disjoint_region(c[894:],CHILD_STACK_WORD,CHILD_STACK_WORD+8),
                "dispatcher touches first worker trampoline")
        require(disjoint_region(second,*ARENA),"creator touches the first worker's mapped arena")
        require(disjoint_region(second,CHILD_TLS-256,CHILD_TLS-224),"creator touches first worker rseq")
        require(not frontier(second,first),"second creation conflicts with first worker startup")
    for pc,before,after,message in (
            (0xdb5932,"48897808","48897800","different surviving first worker"),
            (0xdb38af,"48c7442410000f3d00","48c7442410000e3d00","different clone3 sharing/TID"),
            (0xdeb873,"4c89c7","4c89cf","different child TLS/argument")):
        try:
            execute(image,vdso,0,False,continuation=Birth(vdso,True,True,True,(pc,before,after)))
        except ValueError as err:
            require(message in str(err),f"unexpected mutated second birth result: {err}")
        else:
            raise ValueError("altered second birth accepted")
    validate(result)
    if output:
        output.write_text(json.dumps(result,separators=(",",":"))+"\n")
        output.with_suffix(".kernel.json").write_text(json.dumps(kernels,separators=(",",":"))+"\n")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--trace",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.trace)
