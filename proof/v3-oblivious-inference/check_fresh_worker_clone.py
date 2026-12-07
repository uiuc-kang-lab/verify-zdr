"""Execute the scalar fresh lookup and projected worker birth in one machine."""
import argparse
import json
from pathlib import Path

from check_clone_interleaving import render, TABLE
from check_checkpoint_lookup import Lookup, pinned_image
from check_complete_auth_entry import execute, enrolled_elf, extract
from check_genuine_entry import require
from check_worker_clone import CLONE, prepare_pthread, run_pthread


class FreshWorker(Lookup):
    def __init__(self,vdso,admitted,child):
        super().__init__(vdso,admitted,True)
        self.child=child
        self.projections=None

    def prepare(self,m,readable,writable):
        super().prepare(m,readable,writable)
        prepare_pthread(m,readable,writable)

    def extend(self,m,image,readable,writable):
        prefix,lookup=super().extend(m,image,readable,writable)
        pthread,events=run_pthread(m,image,readable,writable,self.child,None if self.child else self)
        require(events==[13,14,9,10,14,435],"different worker construction syscalls")
        return prefix,lookup,pthread


def check(client,kernel,output):
    image=pinned_image(client)
    require(any((kind,base,filesz,memsz,align)==(7,0xe39760,0x78,0xcc,8)
                for kind,_,_,base,_,filesz,memsz,align in image.loads),"different executable PT_TLS")
    vdso=extract(enrolled_elf(kernel))
    sequences={}
    for match in (False,True):
        projection={}
        shared=None
        tails={}
        for child in (False,True):
            ref=None
            for admit in (False,True):
                worker=FreshWorker(vdso,admit,child)
                _,_,parts=execute(image,vdso,0,match,continuation=worker)
                if not child:
                    require(shared is None or shared==worker.projections,"different shared-memory projections")
                    shared=worker.projections
                require(ref is None or ref==parts,"different admission-dependent fresh worker trace")
                ref=parts
            prefix,lookup,pthread=ref
            require(len(prefix)==4048+14*int(match) and len(lookup)==1830,"different lookup cut")
            tails["child" if child else "parent"]=pthread[1002:]
            projection[child]=[pc for pc,_,_ in pthread]
            require(projection[child].index(CLONE)==1001 and len(pthread)==(1008 if child else 1036),
                    "different projected worker schedule")
            name=("match" if match else "miss")+("_child" if child else "_parent")
            sequences[name]=[pc for pc,_,_ in prefix+lookup+pthread]
        require(shared==tails,"different fresh shared and separate thread traces")
        require(render({"parent":projection[False],"child":projection[True]},shared)==TABLE.read_text(),
                "different fresh birth PC or memory partition")
        require(projection[True][:1002]==projection[False][:1002],"different pre-birth schedule")
    if output:
        output.write_text(json.dumps(sequences,separators=(",",":"))+"\n")
    print({k:len(v) for k,v in sequences.items()})


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("kernel",type=Path)
    cli.add_argument("--pcs",type=Path)
    args=cli.parse_args()
    check(args.client,args.kernel,args.pcs)
