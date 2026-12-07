"""Concrete semantics for the selected ARM64 Advanced SIMD lane operations."""
import re

MASK=(1<<64)-1

def emulate(run,pc,raw):
    ins=next(run.image.decoder.disasm(raw,pc))
    op=ins.mnemonic;a=ins.op_str.split(", ")
    def pair(v):
        z=run.get(v.split(".")[0])
        return [z&MASK,z>>64]
    def put(v,lanes):run.put(v.split(".")[0],(lanes[0]&MASK)|((lanes[1]&MASK)<<64))
    vec=lambda t,typ:bool(re.fullmatch(r"v[0-9]+\."+typ,t))
    s32=(1<<32)-1
    def words(v):
        raw=run.get(v.split(".")[0])
        return [raw&s32,(raw>>32)&s32]
    def putw(v,values):
        run.put(v.split(".")[0],(values[0]&s32)|((values[1]&s32)<<32))
    if op=="dup" and vec(a[0],"2s") and a[1].startswith("w"):
        x=run.get("x"+a[1][1:])&s32;putw(a[0],[x,x])
    elif op=="movi" and (vec(a[0],"2s") or vec(a[0],"2d")) and a[1].startswith("#"):
        x=int(a[1][1:],0);(putw if vec(a[0],"2s") else put)(a[0],[x,x])
    elif op in ("add","sub") and all(vec(t,"2s") for t in a):
        u,v=words(a[1]),words(a[2]);putw(a[0],[(x+y if op=="add" else x-y) for x,y in zip(u,v)])
    elif op=="cmlt" and all(vec(t,"2s") for t in a[:2]) and a[2]=="#0":
        putw(a[0],[s32 if x>>31 else 0 for x in words(a[1])])
    elif op=="sshll" and vec(a[0],"2d") and vec(a[1],"2s") and a[2]=="#0":
        put(a[0],[(x^(1<<31))-(1<<31) for x in words(a[1])])
    elif op=="csetm" and re.fullmatch(r"[xw][0-9]+",a[0]) and a[1] in ("lo","hs"):
        c=run.get("c")
        v=MASK if a[0][0]=="x" else (1<<32)-1
        run.put("x"+a[0][1:],v if c==(a[1]=="hs") else 0)
    elif op=="mrs" and a[1]=="nzcv":
        run.put(a[0],sum(run.get(fl)<<bit for fl,bit in zip("nzcv",(31,30,29,28))))
    elif op=="msr" and a[0]=="nzcv":
        v=run.get(a[1])
        for fl,bit in zip("nzcv",(31,30,29,28)):run.put(fl,(v>>bit)&1)
    elif op=="dup" and vec(a[0],"2d") and a[1].startswith("x"):
        x=run.get(a[1]);put(a[0],[x,x])
    elif op=="mov" and all(vec(t,"16b") for t in a):
        put(a[0],pair(a[1]))
    elif op=="ext" and all(vec(t,"16b") for t in a[:3]) and a[3]=="#8":
        put(a[0],[pair(a[1])[1],pair(a[2])[0]])
    elif op in ("orr","and") and all(vec(t,"16b") for t in a):
        x,y=pair(a[1]),pair(a[2])
        put(a[0],[(v|w if op=="orr" else v&w) for v,w in zip(x,y)])
    elif op=="neg" and all(vec(t,"2d") for t in a):
        put(a[0],[-v for v in pair(a[1])])
    elif op=="ushl" and all(vec(t,"2d") for t in a):
        def shift(x,s):
            k=((s&255)^128)-128
            return 0 if abs(k)>=64 else x<<k if k>=0 else x>>-k
        put(a[0],[shift(x,s) for x,s in zip(pair(a[1]),pair(a[2]))])
    elif op=="fmov" and a[0].startswith("x") and a[1].startswith("d"):
        run.put(a[0],pair("v"+a[1][1:])[0])
    elif op=="mov" and a[0].startswith("x") and re.fullmatch(r"v[0-9]+\.d\[[01]\]",a[1]):
        run.put(a[0],pair(a[1])[int(a[1][-2])])
    else:return False
    run.put("pc",pc+4);run.aliases[ins.mnemonic+" "+ins.op_str]+=1
    return True
