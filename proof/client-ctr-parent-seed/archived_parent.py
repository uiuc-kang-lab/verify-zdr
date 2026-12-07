"""Trace the archived child's own 48-byte input back to the specific parent's AES stream."""
import hashlib,importlib.util,subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows

GET,GEN,ALG,UPD=0x4ef3e0,0x4ef4cc,0x4f1fa8,0x4f240c
KEXP,ECB,CTR=0x3f09a0,0x3f0d00,0x437a84
PCS=sorted({0x445004,0x4f1cf8,0x4efb0c,0x4ef45c,0x4ef460,0x4efad8,0x4ef6f8,0x4ef73c,0x4ef740,
            0x4ef714,GET,GEN,ALG,UPD,0x4f2614,0x4f28f0,0x4f2f90,0x4f2df0,0x4f2e1c,0x4f2e3c,
            0x4f2e68,0x4f2e9c,0x4f2c48,0x4f2c68,0x4f21d0,0x4f22b0,KEXP,ECB,CTR})


def trace(args,runner,path,cpu,wire):
    p=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                     ",".join(hex(pc)+"+4" for pc in PCS),"-D",path,runner],input=wire,capture_output=True,timeout=120)
    require((p.returncode,p.stdout,p.stderr)==(1,b"",b""),"original signature verdict")
    rows=list(trace_rows(path))
    def hits(pc,lo=0,hi=None,predicate=lambda r:True):
        return [(i,r) for i,(at,r) in enumerate(rows[lo:hi],lo) if at==pc and predicate(r)]
    def one(pc,lo=0,hi=None,predicate=lambda r:True):
        result=hits(pc,lo,hi,predicate);require(len(result)==1,"expected one original event "+hex(pc)+": "+str(len(result)));return result[0]
    draw,args48=one(0x445004,predicate=lambda r:r[9]==0x4f0d20 and r[2]==48)
    child=args48[0];init,ca=one(0x4f1cf8,0,draw,lambda r:r[0]==child);seed=ca[1]
    _,child_ok=one(0x4efb0c,init,draw,lambda r:r[19]==child)
    req,issue=one(0x4ef45c,0,init,lambda r:r[1]==seed and r[2]==48)
    parent,address=issue[0],issue[5]
    first,sc=one(GET,0,req,lambda r:r[0]==parent and r[2]==384 and r[3]==48)
    give,ok=one(0x4ef460,req,init);end,ret=one(0x4efad8,give,init,lambda r:r[19]==child)
    require(parent!=child and seed!=args48[1] and (issue[3],issue[4],issue[6])==(256,0,8)
            and ok[0]==child_ok[0]==1 and ret[0]==ca[2]==48 and ca[3]==ca[4]==0 and ca[5]==0x305898
            and ca[6]==29 and sc[4]==0xfffffffe and sc[5]==0,"matched returning parent and child")
    _,g=one(GEN,req,give);guard,choose=one(0x4ef6f8,req,give)
    call,cb=one(0x4ef73c,guard,give);_,actual=one(ALG,call,give);_,success=one(0x4ef740,call,give)
    require(not hits(0x4ef714,guard,give) and choose[8]==0 and
            all(t[0]==parent and t[1]==seed and t[2]==48 for t in (g,cb,actual))
            and g[5]==actual[3]==address and actual[4]==8 and success[0]==1,"wrong parent common/algorithm route")
    updates=hits(UPD,call,give);require(len(updates)==2,"parent update count")
    pre,pre_args=updates[0];post,pos=updates[1]
    require(pre_args[0]==pos[0]==parent and (pre_args[1],pre_args[2],pos[1],pos[2])==(address,8,0,1),"wrong parent additional input/sentinel")
    first_batch,bc=one(0x4f2614,pre,post)
    epre=hits(ECB,pre,post);require([r[2] for _,r in epre]==[48,48,48,48,16,16,16],"parent DF physical block count")
    fptr=epre[1][1][3];eptr=epre[0][1][3]
    require(fptr!=eptr and all(r[3]==fptr and r[0]==r[1] for _,r in epre[1:4]) and
            all(r[3]==eptr for _,r in epre[4:]),"wrong DF or preupdate ECB schedule")
    work_ec,ec=one(0x4f2c48,pre,post);work_ct,ct=one(0x4f2c68,work_ec,post)
    _,einit=one(KEXP,work_ec,work_ct);_,cinit=one(KEXP,work_ct,post)
    require(ec[0]==bc[0]!=ct[0] and einit[2]==eptr!=cinit[2] and ec[3]==ct[3]==einit[0]==cinit[0]
            and einit[1]==cinit[1]==256,"different working parent key")
    blocks=hits(CTR,work_ct,post);used=0
    for _,r in blocks:
        require(r[3]==cinit[2] and r[0]==r[1]==seed+16*used and r[2] in (1,2,3),"physical parent CTR output or schedule")
        used+=r[2]
    require(used==3,"parent physical output width")
    _,end_ec=one(ECB,post,give);r1,new_ec=one(0x4f2c48,post,give);r2,new_ct=one(0x4f2c68,r1,give)
    _,ek=one(KEXP,r1,r2);_,ck=one(KEXP,r2,give)
    require(end_ec[3]==eptr and end_ec[2]==48 and new_ec[0]==ec[0] and new_ct[0]==ct[0]
            and ek[0]==ck[0]==ec[3] and ek[2]==eptr and ck[2]==cinit[2],"successor key publication")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),signature_status=1,parent_request_bits=384,parent_generate_strength=256,
                additional_bytes=8,reseed_before_parent_output=False,sentinel_len=1,
                parent_AES_blocks=21,issued_three_blocks_from_one_table=True,child_received_same_allocation=True)


def run(args,root,work,client):
    spec=importlib.util.spec_from_file_location("frozen_archived_verify",root/"proof/client-p384-blinding-reserve/observations.py")
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);fn=m.archive
    return FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)(args,root,work,client)
