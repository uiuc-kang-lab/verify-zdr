"""Follow object identity and byte counts on the public certificate and COSE fixtures."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows

READY, COMMON, GET, SRC = 0x4f6d90, 0x4ef8a4, 0x4efd84, 0x4f7154
POOL, SVC, ALGO, ISSUE = 0x4f7d00, 0x5632f8, 0x4f1cf8, 0x4ef45c
PCS=(0x4efde0,READY,COMMON,GET,SRC,POOL,SVC,ALGO,ISSUE,0x445004,0x4efad8,0x4efb0c,0x4efb44,
     0x4efec0,0x4f7d2c,0x4f7d78,0x4f7db4,0x4f7ddc,0x446eac,0x446efc,0x4f71bc,
     0x4ef3e0,0x4f1fa8,0x4ef740,0x4ef460,0x4f7de0,0x4f7248,0x4f6d0c,0x4f6d68)

def trace(args,runner,path,cpu,wire):
    try:
        p=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                          ",".join(hex(pc)+"+4" for pc in PCS),"-D",path,runner],
                         input=wire,capture_output=True,timeout=120)
        require((p.returncode,p.stdout,p.stderr)==(1,b"",b""),"different original signature verdict")
        rows=list(trace_rows(path))
    finally:
        path.unlink(missing_ok=True)
    def hits(pc,lo,hi,pred=lambda r:True):
        return [(i,r) for i,(at,r) in enumerate(rows[lo:hi],lo) if at==pc and pred(r)]
    def one(pc,lo,hi,pred=lambda r:True):
        h=hits(pc,lo,hi,pred)
        require(len(h)==1,"expected one original call "+hex(pc)+" got "+str(len(h)))
        return h[0]
    draw,d=one(0x445004,0,None,lambda r:r[9]==0x4f0d20 and r[2]==48)
    child=d[0]
    child_init,ci=one(ALGO,0,draw,lambda r:r[0]==child)
    issued,issue=one(ISSUE,0,child_init,lambda r:r[1]==ci[1] and r[2]==48)
    primary=issue[0]
    parent_init,i=one(ALGO,0,issued,lambda r:r[0]==primary)
    start,common=one(COMMON,0,parent_init,lambda r:r[0]==primary)
    base,src=one(SRC,start,parent_init)
    new,n=one(0x4f6d0c,0,start)
    _,allocated=one(0x4f6d68,new,start)
    _,ready=one(READY,new,start)
    require(n[1]==0 and ready[0]==allocated[0]==src[0] and len({src[0],primary,child})==3,
            "source is not the distinct root provider")
    _,strength=one(0x4efde0,start,base)
    require(strength[9]==256 and strength[10]==1024,"different source strength metadata")
    _,dispatch=one(0x4efec0,start,base)
    require(dispatch[9]==SRC and dispatch[0]==src[0] and [src[j] for j in range(2,8)]==[384,48,2**32-2,0,dispatch[6],8],
            "different source request")
    acquire,ac=one(POOL,base,parent_init)
    _,width=one(0x4f7d2c,acquire,parent_init)
    _,weak=one(0x4f7d78,acquire,parent_init)
    call,k=one(SVC,acquire,parent_init,lambda r:r[8]==278)
    _,status=one(0x4f7db4,call,parent_init)
    _,available=one(0x4f7ddc,call,parent_init)
    mixed,m=one(0x446eac,call,parent_init)
    writes=hits(0x446efc,mixed,parent_init)
    _,publication=one(0x4f71bc,mixed,parent_init)
    _,ret=one(0x4efad8,base,parent_init)
    _,success=one(0x4efb0c,parent_init,issued,lambda r:r[19]==primary)
    _,clean=one(0x4f7248,parent_init,issued)
    require(ac[0]==m[0] and width[0]==k[1]==status[0]==ret[0]==publication[21]==clean[2]==48
            and weak[23]==k[2]==0 and available[0]==384 and not hits(0x4f7de0,base,parent_init),
            "source did not fill directly through Linux")
    require(m[1]==dispatch[6] and m[2]==8 and [(r[8],r[9],r[10]) for _,r in writes]==[(j+1,j,k[0]) for j in range(8)]
            and i[1]==k[0]==publication[0]==clean[1] and clean[0]==src[0] and [i[j] for j in range(2,7)]==[48,0,0,0x305898,29]
            and success[0]==1,"mixed bytes, primary input and cleanup disagree")
    _,final=one(0x4efb44,parent_init,issued,lambda r:r[19]==primary)
    gen,g=one(0x4f1fa8,issued,child_init,lambda r:r[0]==primary)
    _,ok=one(0x4ef740,gen,child_init,lambda r:r[19]==primary)
    require(not hits(0x4f1fa8,parent_init,issued,lambda r:r[0]==primary) and g[1]==ci[1]==issue[1]
            and (g[2],g[4],ci[2],ci[4],ci[6],ok[0])==(48,8,48,0,29,1)
            and common[2]==0 and final[8]==2,"different first primary generation or counter")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),accepted_signature=True,distinct_source_primary_child=True,
                syscall=278,flags=0,source_strength_parameter=1024,primary_requested_strength=256,requested_bytes=48,returned_bytes=48,credited_bits=384,
                mixed_offsets=list(range(8)),same_allocation_at_primary=True,separate_nonce_bytes=0,personalization_bytes=29,
                primary_epoch=final[8],first_primary_output_fills_child=True)

def run(args,root,work,client):
    p=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("frozen_archive",p)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    impl=mod.archive
    return FunctionType(impl.__code__,impl.__globals__|{"trace":trace},impl.__name__,impl.__defaults__,impl.__closure__)(args,root,work,client)
