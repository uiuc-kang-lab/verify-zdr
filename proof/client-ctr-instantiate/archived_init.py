"""Bind measured initialization to the same child and schedule at the subsequent reseed."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows
from instance import BCC,EXPAND,PERS,ENTRY

SETUP=(0x4f36e0,0x4f3700,0x4f374c)
REKEY=(0x4f1d5c,0x4f2e1c,0x4f2c48,0x4f2c68)
BATCH=[0x4f2614]+[j-4 for j in BCC]+[j-4 for j in EXPAND]
HW,KEXP,CACHE=0x3f0d00,0x3f09a0,0x407898
PCS=sorted({*SETUP,*REKEY,*BATCH,HW,KEXP,CACHE,0x445004,0x4efad4,0x4efad8,0x4efb0c,ENTRY,
            0x4f0344,0x4f0348,0x41f080,0x560a74,0x4ef45c})


def trace(args,runner,path,cpu,wire):
    p=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                      ",".join(hex(pc)+"+4" for pc in PCS),"-D",path,runner],input=wire,capture_output=True,timeout=120)
    require((p.returncode,p.stdout,p.stderr)==(1,b"",b""),"original signature verdict")
    rows=list(trace_rows(path))
    def one(pc,start=0,end=None,pred=lambda r:True):
        hits=[(i,r) for i,(t,r) in enumerate(rows[start:end],start) if t==pc and pred(r)]
        require(len(hits)==1,"different archive count at "+hex(pc)+": "+str(len(hits)))
        return hits[0]
    draw,g=one(0x445004,pred=lambda r:r[9]==0x4f0d20 and r[2]==48)
    child=g[0]
    start,inp=one(ENTRY,end=draw,pred=lambda r:r[0]==child)
    stop,result=one(0x4efb0c,start,draw,pred=lambda r:r[19]==child)
    require((inp[2],inp[3],inp[4],inp[5],inp[6],inp[30],result[0])==(48,0,0,PERS,29,0x4efb0c,1),"original seed/personalization")
    settings=[one(pc,end=start,pred=lambda r:r[19]==child) for pc in SETUP]
    (_,ec),(_,ct),(fixed,df)=settings
    require(len({ec[0],ct[0],df[0]})==3 and ec[1]==df[1]!=ct[1] and ec[3]==ct[3]==0 and df[3]==0x3058b5,
            "actual child ECB, CTR and fixed BCC contexts")
    seed,request=one(0x4efad4,fixed,start,pred=lambda r:r[0]==child)
    returned,reply=one(0x4efad8,seed,start,pred=lambda r:r[19]==child)
    require((request[2],request[3],request[4],request[5],reply[0])==(384,48,0xfffffffe,0,48),"original combined seed request")
    _,pg=one(0x4ef45c,seed,returned,pred=lambda r:r[1]==inp[1])
    require(pg[0]!=child and (pg[2],pg[3],pg[4],pg[6])==(48,256,0,8),"parent generates into actual initial seed allocation")
    _,fixed_exp=one(KEXP,fixed,seed)
    require(fixed_exp[0]==df[3] and fixed_exp[1]==256,"fixed BCC key expansion")
    installs=[(i,r) for i,(pc,r) in enumerate(rows[start:stop],start) if pc in REKEY]
    physical=[(i,r) for i,(pc,r) in enumerate(rows[start:stop],start) if pc==KEXP]
    widths=[r for pc,r in rows[start:stop] if pc==CACHE]
    require([rows[i][0] for i,r in installs]==list(REKEY) and [r[0] for _,r in installs]==[ec[0]]*3+[ct[0]]
            and len(physical)==len(widths)==4 and [r[8] for r in widths]==[0,32,32,0],"uncached/cached rekey order")
    for (site,r),(impl,t) in zip(installs,physical):
        require(site<impl and t[0]==r[3] and t[1]==256,"physical initial rekey source")
    ekey=physical[0][1][2];tkey=physical[3][1][2]
    require(all(t[2]==ekey for _,t in physical[:3]) and tkey!=ekey and fixed_exp[2] not in (ekey,tkey)
            and installs[0][1][3]==installs[2][1][3]==installs[3][1][3],"fixed or initialized schedule origin")
    events=[(pc,r) for pc,r in rows[start:stop] if pc in BATCH or pc==HW]
    require([pc for pc,r in events]==[j for pc in BATCH for j in (pc,HW)],"all native AES updates and physical calls")
    for n in range(len(BATCH)):
        a,t=events[2*n][1],events[2*n+1][1]
        bcc=1<=n<=7
        require(a[0]==(df[0] if bcc else ec[0]) and t[0]==a[3] and t[1]==a[1] and
                t[2]==a[4]==(48 if n<8 else 16) and t[3]==(fixed_exp[2] if bcc else ekey) and t[4]==1,
                "same live hardware BCC/expansion schedule")
    wipe,w=one(0x41f080,stop,draw,pred=lambda r:r[0]==inp[1]);one(0x560a74,wipe,draw,pred=lambda r:r[0]==inp[1])
    require(w[1]==48,"entire original seed released")
    re,r=one(0x4f0344,draw,pred=lambda t:t[0]==child);end,rr=one(0x4f0348,re,pred=lambda t:t[19]==child)
    j,evp=one(0x4f2614,re,end);h=next(t for at,t in rows[j+1:end] if at==HW)
    require(r[2]==32 and rr[0]==1 and evp[0]==ec[0] and h[3]==ekey and h[2]==48,"same child and initial table at next reseed")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),seed_bytes=48,signature_status=1,
                setup_contexts=3,parent_generate_strength=256,combined_input_cleaned=True,prior_key_widths=[t[8] for t in widths],
                physical_AES_blocks=sum(r[2]//16 for pc,r in events if pc==HW),same_ECB_table_at_next_reseed=True)


def run(args,root,work,client):
    p=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("public_signature_runner",p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);fn=m.archive
    return FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)(args,root,work,client)
