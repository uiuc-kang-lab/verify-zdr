"""Observe initialization's parent seed transaction and the selected 48-byte draw."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows


def trace(args,runner,path,cpu,wire):
    cuts=(0x444fc0,0x445004,0x445008,0x4ef4cc,0x4ef690,0x4ef6ac,0x4ef6b4,0x4ef6bc,0x4ef6c8,0x4ef6ec,0x4ef6f8,0x4ef714,0x4ef718,0x4ef73c,
          0x4ef8a4,0x4efad4,0x4efad8,0x4efb08,0x4efe84,0x4efec0,0x4ef3e0,
          0x4ef45c,0x4ef460,0x4ef464,0x4efb1c,0x4f0074,0x4f0278,0x4f0344,0x4f240c,0x4f02d0)
    process=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain",
                            "-dfilter",",".join(f"{p:#x}+4" for p in cuts),"-D",path,runner],
                           input=wire,capture_output=True,timeout=150)
    require((process.returncode,process.stdout,process.stderr)==(1,b"",b""),"archive signature verdict")
    rows=list(trace_rows(path))
    matches=[(i,r) for i,(pc,r) in enumerate(rows) if pc==0x445004 and r[9]==0x4f0d20 and r[2]==48 and r[6]==0]
    require(len(matches)==1,"ambiguous original private EVP dispatch")
    index,entry=matches[0];private,buf=entry[0],entry[1]
    def one(pc,pred,begin,end):
        hits=[(i,r) for i,(addr,r) in enumerate(rows[begin:end],begin) if addr==pc and pred(r)]
        require(len(hits)==1,f"unmatched archive site {pc:#x}, count={len(hits)}")
        return hits[0]
    before,inst=one(0x4ef8a4,lambda r:r[0]==private,0,index)
    entropy,ask=one(0x4efad4,lambda r:r[0]==private,before,index)
    seed,seed_call=one(0x4efec0,lambda r:r[24]==private and r[9]==0x4ef3e0,entropy,index)
    parent=seed_call[0]
    require(parent!=private,"different live child and parent")
    nested,par=one(0x4ef45c,lambda r:r[0]==parent,seed,index)
    allocated=par[1]
    returned,rr=one(0x4ef460,lambda r:r[22]==parent,nested,index)
    imported,material=one(0x4efb08,lambda r:r[0]==private,returned,index)
    cleanup,release=one(0x4efb1c,lambda r:r[0]==private,imported,index)
    require(rr[0]==1 and par[2]==material[2]==release[2] and allocated==material[1]==release[1],
            "parent's published allocation not forwarded unchanged")
    require(par[5]!=0 and par[6]==8 and seed_call[6]!=0 and seed_call[7]==8,
            "missing original parent address-sized additional input")
    start,state=one(0x4ef4cc,lambda r:r[0]==private and r[1]==buf,index,len(rows))
    guard,g=one(0x4ef6f8,lambda r:r[19]==private,start,len(rows))
    generate,actual=one(0x4ef73c,lambda r:r[0]==private and r[1]==buf,guard,len(rows))
    finish,reply=one(0x445008,lambda r:r[0]==1,generate,len(rows))
    require(tuple(state[j] for j in range(2,7))==(48,0,0,0,0) and actual[8]==0x4f1fa8,
            "original 48-byte generator forwarding")
    _,ids=one(0x4ef690,lambda r:r[19]==private,start,guard)
    _,limit=one(0x4ef6ac,lambda r:r[19]==private,start,guard)
    _,interval=one(0x4ef6bc,lambda r:r[19]==private,start,guard)
    causes=[]
    if ids[8]!=ids[26]:causes.append("process ID")
    if limit[8]!=0:
        _,counts=one(0x4ef6b4,lambda r:r[19]==private,start,guard)
        if counts[9]>=counts[8]:causes.append("request count")
    def signed(n):return (n+(1<<63))%(1<<64)-(1<<63)
    if signed(interval[28])>0:
        _,clock=one(0x4ef6c8,lambda r:r[19]==private,start,guard)
        if signed(clock[25])<signed(clock[8]) or signed(clock[25]-clock[8])>=signed(interval[28]):
            causes.append("clock")
    _,epochs=one(0x4ef6ec,lambda r:r[19]==private,start,guard)
    if epochs[0]%(1<<32)!=epochs[8]:causes.append("parent epoch")
    require(g[8]==1 and bool(causes),"reseed gate did not match the captured operative operands")
    reseed,ra=one(0x4f0074,lambda r:r[0]==private,guard,generate)
    ent,ea=one(0x4f0278,lambda r:r[0]==private,reseed,generate)
    acquire,src=one(0x4efec0,lambda r:r[24]==private and r[9]==0x4ef3e0,ent,generate)
    child_parent=src[0]
    gen,pg=one(0x4ef45c,lambda r:r[0]==child_parent,acquire,generate)
    pgret,pr=one(0x4ef460,lambda r:r[22]==child_parent,gen,generate)
    use,material2=one(0x4f0344,lambda r:r[0]==private and r[8]==0x4f1ecc,pgret,generate)
    hand,update=one(0x4f240c,lambda r:r[0]==private and r[30]==0x4f0348,use,generate)
    rel,free=one(0x4f02d0,lambda r:r[0]==private,hand,generate)
    ret,replied=one(0x4ef718,lambda r:r[19]==private,rel,generate)
    require(tuple(ra[j] for j in range(1,6))==(0,0,0,0,0) and ea[2]==256
            and pg[2]==32 and pg[6]==8 and pr[0]==1 and child_parent==parent and replied[0]==1,
            "reseed uses a separate original nested parent request")
    require(pg[1]==material2[1]==update[1]==free[1] and pg[2]==material2[2]==update[2]==free[2]
            and all(update[j]==0 for j in range(3,7)), "reseed seed span at original CTR update or cleanup")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),instantiate_parent_seed_bytes=par[2],
                parent_strength_bits=par[3],parent_additional_bytes=par[6],
                child_input_is_parent_returned_allocation=True,child_generate_bytes=actual[2],
                child_additional_bytes=actual[4],child_generate_guard=g[8],observed_guard_causes=causes,
                request_reseed_interval=limit[8],time_reseed_interval_seconds=signed(interval[28]),
                cached_parent_epoch=epochs[8],queried_parent_epoch=epochs[0]%(1<<32),
                child_reseeds_during_draw=1,parent_reseed_seed_bytes=pg[2],
                parent_allocation_reaches_child_update_and_cleanup=True,reseed_status=replied[0])


def run(args,root,work,client):
    source=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("original_reached_archive",source)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    fn=module.archive
    return FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)(args,root,work,client)
