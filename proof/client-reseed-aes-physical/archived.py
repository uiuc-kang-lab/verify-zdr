"""Locate the eight ECB operations and three physical key installs on each original reseed."""
import hashlib
import importlib.util
import subprocess
from types import FunctionType
from execution import require
from import_replay import trace_rows
from provider import BLOCK_UPDATE,HW_ECB,ECB,EXPAND,TABLE

UPDATES=(0x4f2614,0x4f28f0,0x4f2f90,0x4f3028,0x4f2df0,0x4f2e3c,0x4f2e68,0x4f2e9c)
INSTALLS=(0x4f2e1c,0x4f2c48,0x4f2c68)


def trace(args,runner,path,cpu,wire):
    pcs=(*UPDATES,*INSTALLS,0x445004,0x4f240c,0x4f0348,0x4038c8,0x50dc70,0x50dca4,0x50dcf8,
         0x50de7c,0x50de80,HW_ECB,ECB,0x4905f0,0x490684,0x4906d4,EXPAND,0x49070c,0x490610)
    p=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain","-dfilter",
                      ",".join(hex(pc)+"+4" for pc in pcs),"-D",path,runner],input=wire,capture_output=True,timeout=100)
    require((p.returncode,p.stdout,p.stderr)==(1,b"",b""),"archived signature verdict")
    rows=list(trace_rows(path))
    [(i,private)]=[(j,r[0]) for j,(pc,r) in enumerate(rows) if pc==0x445004 and r[9]==0x4f0d20 and r[2]==48]
    [(i,_)]=[(j,r) for j,(pc,r) in enumerate(rows[i:],i) if pc==0x4f240c and r[0]==private and r[30]==0x4f0348]
    [(k,_)]=[(j,r) for j,(pc,r) in enumerate(rows[i:],i) if pc==0x4f0348 and r[19]==private]
    body=rows[i+1:k];starts=[j for j,(pc,r) in enumerate(body) if pc in (*UPDATES,*INSTALLS)]
    wanted=[*UPDATES[:5],INSTALLS[0],*UPDATES[5:],*INSTALLS[1:]]
    require([body[j][0] for j in starts]==wanted,"original reseed operation list")
    algorithms=[];installs=[];counter_inputs=[]
    for j,end in zip(starts,starts[1:]+[len(body)]):
        pc,src=body[j];sub=body[j+1:end];ds=dict(sub)
        if pc in UPDATES:
            require([c for c,_ in sub]==[0x4038c8,0x50dc70,0x50dca4,0x50dcf8,0x50de7c,0x50de80,HW_ECB,ECB],"different block route")
            evp,hw,leaf=ds[0x4038c8],ds[HW_ECB],ds[ECB]
            n=48 if pc in UPDATES[:5] else 16
            require(evp[9]==BLOCK_UPDATE and evp[1]==src[1] and evp[4]==src[3] and src[4]==evp[5]==n
                    and evp[3]==n+16 and ds[0x50dc70][9]&10==10 and ds[0x50dca4][8]==0
                    and ds[0x50dcf8][8]==0 and ds[0x50de7c][8]==TABLE and ds[0x50de80][8]==HW_ECB,"original ready provider fields")
            require(hw[0]==evp[0] and hw[1]==src[1] and hw[2]==src[3] and hw[3]==n
                    and leaf[0]==src[3] and leaf[1]==src[1] and leaf[2]==n and leaf[3]==evp[0]+192
                    and leaf[4]==1 and leaf[30]==0x51189c,"different hardware ECB key/input")
            equal=leaf[0]==leaf[1]
            require(equal or leaf[0]+n<=leaf[1] or leaf[1]+n<=leaf[0],"unproved overlapping buffers")
            algorithms.append(evp[0]);counter_inputs.append(equal)
        else:
            require([c for c,_ in sub]==[0x4905f0,0x490684,0x4906d4,EXPAND,0x49070c,0x490610],"different key installation")
            alg,leaf=ds[0x4905f0],ds[EXPAND]
            expected_mode=5 if pc==INSTALLS[-1] else 1
            require(ds[0x490684][10]==expected_mode and ds[0x4906d4][11]&4==4,"wrong hardware install mode")
            require(alg[1]==src[3]==leaf[0] and alg[2]==32 and leaf[1]==256 and leaf[2]==alg[0]+192
                    and leaf[30]==0x49070c and ds[0x49070c][0]==0,"changed expanded key input or storage")
            installs.append((alg[0],src[3]))
    require(len(set(algorithms[1:5]))==1 and algorithms[1]!=algorithms[0] and
            algorithms[5:]==[algorithms[0]]*3 and [t[0] for t in installs[:2]]==[algorithms[0]]*2 and
            installs[2][0] not in algorithms and installs[1][1]==installs[2][1],"changed expander/child context or key")
    return dict(input_sha256=hashlib.sha256(wire).hexdigest(),ecb_lengths=[48]*5+[16]*3,in_place=counter_inputs,
                expanded_key_bits=[256]*3,used_expansion_schedule=True,final_contexts_share_raw_key=True)


def run(args,root,work,client):
    p=root/"proof/client-p384-blinding-reserve/observations.py"
    spec=importlib.util.spec_from_file_location("historical_archive",p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);fn=m.archive
    return FunctionType(fn.__code__,fn.__globals__|{"trace":trace},fn.__name__,fn.__defaults__,fn.__closure__)(args,root,work,client)
