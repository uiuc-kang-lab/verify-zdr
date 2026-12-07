"""Compare complete decoded byte-bearing words and stopped source rows on both archived ARM64 services."""
from collections import Counter
import importlib.util
import json
import subprocess
import sys

MAX=2**32-1
CASES=(("honest","max"),("honest","cortex-a53"),("model-answer","max"))
WEIGHTS=(1,2,3)


def require(ok,message):
    if not ok: raise ValueError(message)


def load(label,path):
    spec=importlib.util.spec_from_file_location(label,path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod


def stats(root,exe):
    sys.path.insert(0,str(root/"proof/ideal-attestation"))
    import native_relay_stopping as nr
    actual=[nr.archived(case,cpu) for case,cpu in CASES]
    prev=load("retained_native_bytes",root/"proof/native-conditioned-prefix/archive.py")
    mk=load("compiled_public_table",root/"proof/online-application-prefix-driver/fixtures.py")
    require(tuple(nr.native.PROFILES)==("original","framed"),"changed image roles")
    ids={};atoms=[]
    def intern(t):
        key=tuple(t[k] for k in ("kind","phase","source","destination","bytes"))
        if key not in ids:ids[key]=len(atoms);atoms.append(t)
        return ids[key]
    words=[tuple(intern(t) for t in w) for w in actual]
    codes=[prev.packed(t) for t in atoms]
    require(words[0]==words[1] and words[0][0]!=words[2][0],"changed full-byte archive")
    require(prev.prefix(tuple(codes[i] for i in words[0]),tuple(codes[i] for i in words[2]))==77,"changed public length fork")
    a,b=(bytes.fromhex(actual[i][0]["bytes"]) for i in (0,2))
    off=next(i for i,(x,y) in enumerate(zip(a,b)) if x!=y);require(off==4,"first changed byte moved")
    training={}
    for k in (2,0):
        w=words[k]
        for j,atom in enumerate(w): training[(w[:j],codes[atom])]=atom
    tables=[];sources=[]
    for n,rows in [(0,[0,1,2]),(1,[0,1,2]),(1,[0,1]),(1,[2])]:
        source=[(words[i][n:],WEIGHTS[i]) for i in rows];sources.append(source)
        tables.append(mk.build([(tuple((codes[x],False) for x in w),q) for w,q in source]))
    fields=[len(atoms)]
    for t in atoms:
        fields.extend((("read","write").index(t["kind"]),prev.PHASES.index(t["phase"]),
                       prev.ADDRESSES.index(t["source"]),prev.ADDRESSES.index(t["destination"]),t["bytes"]))
    fields.append(len(words))
    for w in words: fields.extend([len(w),*w])
    fields.append(len(tables))
    for total,table in tables:
        fields.extend((total,max(map(len,table)),len(table)))
        for row in table:
            fields.append(len(row))
            for q,c,code,terminal,present in row:
                require(not terminal,"false terminal")
                fields.extend((q,c,code,present))
    cases=[]
    # Held complete bytes, the current literal rule, and the fixed public model are common to each tested fiber.
    for name,drv,src,n,limit,at,byte,nbits in (
        ("immediate",0,0,0,0,0,0,180),("first_only",0,0,0,1,0,0,180),("before_fork",0,0,0,77,0,0,180),
        ("all",0,0,0,MAX,0,0,180),("stop_on_short_byte",0,0,0,MAX,1,a[off],180),
        ("stop_on_model_byte",0,0,0,MAX,1,b[off],180),("horizon",0,0,0,MAX,0,0,2),
        ("independent_short_length_future",1,0,1,MAX,0,0,180),("independent_model_length_future",1,2,1,MAX,0,0,180),
        ("conditional_short",2,0,1,MAX,0,0,180),("conditional_model",3,2,1,MAX,0,0,180)):
        for mode in (0,1):cases.append((name,drv,src,n,limit,at,byte,nbits,mode))
    fields.append(len(cases))
    for _,drv,src,n,limit,at,byte,nbits,mode in cases:fields.extend((drv,src,n,limit,at,off,byte,nbits,mode))
    p=subprocess.run([exe],input=" ".join(map(str,fields)),text=True,capture_output=True,timeout=150)
    require(p.returncode==0,p.stderr)
    lines=iter(p.stdout.splitlines());result={};checks=0
    for name,drv,src,n,limit,at,byte,nbits,mode in cases:
        held=words[src][:n];source=sources[drv];total=tables[drv][0]
        def stop(h):
            data=bytes.fromhex(atoms[h[-1]]["bytes"]) if h and len(h)==at else b""
            return len(h)>=limit or (len(data)>off and data[off]==byte)
        def fold(w,sim):
            h=held;bad=None;missing=False;end="stopped"
            for i,token in enumerate(w):
                if stop(h):break
                if i>=nbits:end="horizon";break
                supplied=training.get((h,codes[token]))
                if supplied!=token and bad is None:bad=n+i
                if sim and supplied is None:missing=True;break
                h=h+(supplied if sim else token,)
            else:
                if not stop(h):end="exhausted" if nbits>len(w) else "horizon"
            return ("missing" if missing else "decoded",end,int(stop(h)),0,h),bad
        expected=Counter();native=Counter();err=Counter()
        for w,q in source:
            answer,_=fold(w,True); expected[answer]+=q
            true,bad=fold(w,False);native[true]+=q
            if bad is not None:err[bad]+=q
        got=Counter()
        for j in range(total+1):
            tag,end,rule,terminal,*sequence=next(lines).split()
            v=tuple(map(int,sequence[0].split(","))) if sequence else ()
            if j==total:require((tag,end,int(rule),int(terminal),v)==("reject","-",0,0,held),"initializer lost full prior");continue
            require(v[:n]==held,"lost retained bytes")
            got[tag,end,int(rule),int(terminal),v]+=1;checks+=1
        require(got==expected,"nonidentical Rust full-byte stopped words at "+name)
        gap=sum(max(q-got[out],0) for out,q in native.items())
        require(gap<=sum(err.values()),"uncounted first differing row")
        summary={"total":total,"first_bad":[[i,q] for i,q in sorted(err.items())],"full_vote_gap":gap,
                 "missing":sum(q for key,q in got.items() if key[0]=="missing"),"retained_items":n}
        if name in result:require(result[name]==summary,"fixed tape biased the uniform rank")
        result[name]=summary
    require(next(lines,None) is None,"extra driver rows")
    for k in ("first_only","before_fork","all","stop_on_short_byte","stop_on_model_byte"):
        require(result[k]["first_bad"]==[[0,3]] and result[k]["full_vote_gap"]==3,"lost early payload distinguisher")
    require(result["all"]["missing"]==3 and result["immediate"]["first_bad"]==[],"late mismatch or immediate stop miscount")
    for k in ("independent_short_length_future","independent_model_length_future"):
        require(result[k]["missing"]==3,"length resampling lost its correlation cost")
    for k in ("conditional_short","conditional_model"):
        require(result[k]["first_bad"]==[] and result[k]["full_vote_gap"]==0 and result[k]["missing"]==0,"conditioned recovery failed")
    return {"case_names":[a+"/"+b for a,b in CASES],"weights":list(WEIGHTS),"complete_events":list(map(len,words)),
            "common_length_events":77,"common_full_events":0,"first_frame_byte_offset":off,
            "first_frame_bytes":[a[off],b[off]],"fixed_tapes_per_case":2,"complete_rank_checks":checks,
            "initializer_rejection_checks":len(cases),"cases":result}
