"""Observe one ordered source signature, reseed, private draw and range consumption."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows

PC=(0x3cbefc,0x3cb934,0x3c9998,0x3d4da8,0x3d4e00,0x3ac9f0,0x3ac6b0,
    0x445004,0x4f0344,0x4f2c48,0x4f2c68,0x3f09a0,0x4f0348,0x4f0db4,0x4f02d0,
    0x41f080,0x560a74,0x4ef718,0x4ef73c,0x4f21d0,0x4f22b0,0x437a84,0x4f2614,
    0x3f0d00,0x4ef740,0x445008,0x3ac6b4,0x3ac800,0x3ac804,0x3aca08,0x3aca0c,
    0x3d4e14,0x3d4e18,0x3d4e38,0x3d4ef0,0x3c999c)


def trace(args,runner,path,cpu,wire):
    run=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                        ",".join(hex(p)+"+4" for p in PC),"-D",path,runner],input=wire,capture_output=True,timeout=120)
    require((run.returncode,run.stdout,run.stderr)==(1,b"",b""),"source archive verifier status")
    rows=list(trace_rows(path))
    def one(pc,start=0,end=None,pred=lambda r:True):
        found=[(i,r) for i,(at,r) in enumerate(rows[start:end],start) if at==pc and pred(r)]
        require(len(found)==1,"expected one "+hex(pc)+": "+str(len(found)));return found[0]
    top,_=one(0x3cbefc);cb,_=one(0x3cb934,top);bl,bcall=one(0x3c9998,cb)
    _,blind=one(0x3d4da8,bl);rb,range_args=one(0x3d4e00,bl);dest=range_args[0]
    br,bn=one(0x3ac9f0,rb);require(blind[0]==bcall[0] and blind[1]==bcall[1] and blind[2]==bcall[2]
                         and bn[1]==dest and bn[2]==384 and bn[0]==2,"same native blinder/range destination")
    pr,requested=one(0x3ac6b0,br);buf=requested[1]
    ev,issued=one(0x445004,pr,pred=lambda r:r[9]==0x4f0d20 and r[2]==48 and r[1]==buf)
    child=issued[0];re,seed=one(0x4f0344,ev,pred=lambda r:r[0]==child)
    done,ret=one(0x4f0348,re,pred=lambda r:r[19]==child)
    one_ec,ec=one(0x4f2c48,re,done);one_ct,ct=one(0x4f2c68,one_ec,done)
    _,ske=one(0x3f09a0,one_ec,one_ct);_,skt=one(0x3f09a0,one_ct,done)
    require(ret[0]==1 and ec[0]!=ct[0] and seed[1]!=buf and seed[2]==32 and seed[8]==0x4f1ecc
            and ske[0]==skt[0]==ec[3]==ct[3] and ske[1]==skt[1]==256 and ske[2]!=skt[2],"same reseed key material")
    pe,_=one(0x4f0db4,done,pred=lambda r:r[30]==0x4f03ec)
    cl,release=one(0x4f02d0,pe);finish,ok=one(0x4ef718,cl)
    wipe,clear=one(0x41f080,cl,finish);_,free=one(0x560a74,wipe,finish)
    require(ok[0]==1 and release[0]==child and release[1]==clear[0]==free[0]==seed[1]
            and release[2]==clear[1]==32,"parent-seed allocation carried to cleanup")
    gen,g=one(0x4ef73c,finish,pred=lambda r:r[0]==child and r[1]==buf);gr,gret=one(0x4ef740,gen)
    iv,ivargs=one(0x4f21d0,gen,gr);st,evp=one(0x4f22b0,iv,gr);out,k=one(0x437a84,st,gr)
    es,estate=one(0x4f2614,out,gr);_,pad=one(0x3f0d00,es,gr)
    require(g[2]==48 and g[3]==g[4]==0 and ivargs[0]==ct[0]==evp[0] and evp[1]==evp[3]==buf
            and k[0]==k[1]==buf and k[2]==3 and k[3]==skt[2] and estate[0]==ec[0] and pad[3]==ske[2]
            and pad[2]==48 and gret[0]==1,"reseed schedules at original generation operations")
    end,_=one(0x445008,gr,pred=lambda r:r[0]==1);back,_=one(0x3ac6b4,end)
    imp,raw=one(0x3ac800,back);res,imp_result=one(0x3ac804,imp)
    cmp_at,cmp_args=one(0x3aca08,res);comp,cmp_result=one(0x3aca0c,cmp_at)
    test,op=one(0x3d4e14,comp);nz,nonzero=one(0x3d4e18,test);field,to_field=one(0x3d4e38,nz)
    _,_ =one(0x3d4ef0,field);_,p=one(0x3c999c,field)
    require(raw[0]==buf and raw[1]==48 and raw[2]==imp_result[0]==cmp_args[0]==dest and cmp_result[0]&0x80000000
            and op[0]==dest and nonzero[0]==0 and to_field[1]==to_field[2]==dest and p[0]==1,"same BIGNUM survives compare/zero test into field arithmetic")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),reseed_seed_bytes=32,draw_bytes=48,
                same_reseed_schedules_at_ctr_and_ecb=True,cleared_parent_seed=True,same_output_span_at_import=True,
                same_imported_bignum_at_field_encoding=True,range_comparisons=1,signature_status=1)


def run(args,root,work,client):
    p=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("archive_helper",p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    fn=m.archive
    return FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)(args,root,work,client)
