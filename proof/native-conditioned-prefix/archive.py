"""Compare the erased acquisition and conditional driver against independent chronological archives."""
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

PHASES=("first","second","request","response","receipt")
ADDRESSES=("relay","original/client","original/service","framed/client","framed/service")
CASES=(("honest","max"),("honest","cortex-a53"),("model-answer","max"))
WEIGHTS=(1,2,3)
NO_STOP=2**32-1


def check(ok,message):
    if not ok:
        raise ValueError(message)


def canonical(obj):
    return hashlib.sha256(json.dumps(obj,separators=(",",":"),sort_keys=True).encode()).hexdigest()


def packed(t):
    n=len(bytes.fromhex(t["bytes"]))
    k=("read","write").index(t["kind"]);phase=PHASES.index(t["phase"])
    src=ADDRESSES.index(t["source"]);dst=ADDRESSES.index(t["destination"])
    check(n<65536,"archived transfer too large")
    return ((((k*8+phase)*8+src)*8+dst)*65536+n)


def prefix(a,b):
    return next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))


def replay(root,exe):
    sys.path.insert(0,str(root/"proof/ideal-attestation"))
    import native_relay_stopping as native
    check(tuple(native.native.PROFILES)==("original","framed"),"different native context order")
    words=[native.archived(case,cpu) for case,cpu in CASES]
    check(words[0]==words[1] and prefix(words[0],words[2])==0,"changed full-byte observations")
    codes=[tuple(packed(t) for t in w) for w in words]
    fork=prefix(codes[0],codes[2])
    check(fork==77 and [len(bytes.fromhex(w[fork]["bytes"])) for w in (words[0],words[2])]==[38,51],"changed conditional fork")
    check(all(w[fork]["phase"]=="request" and w[fork]["source"]=="framed/client" and
              w[fork]["destination"]=="relay" and w[fork]["kind"]=="read" for w in (words[0],words[2])),"wrong addressed branch")
    path=root/"proof/online-application-prefix-driver/fixtures.py"
    spec=importlib.util.spec_from_file_location("verified_parent_tables",path)
    parent=importlib.util.module_from_spec(spec);spec.loader.exec_module(parent)
    total,table=parent.build([(tuple((x,False) for x in w),q) for w,q in zip(codes,WEIGHTS,strict=True)])
    cap=max(map(len,table));data=[total,cap,len(table)]
    for bs in table:
        data.append(len(bs))
        for n,child,code,terminal,present in bs:
            check(not terminal,"archive exhaustion has no terminal marker")
            data.extend((n,child,code,present))
    data.append(len(words));role_counts={}
    for (case,cpu),word in zip(CASES,words,strict=True):
        data.append(len(word))
        counts=Counter()
        for t in word:
            k=("read","write").index(t["kind"]);phase=PHASES.index(t["phase"])
            src=ADDRESSES.index(t["source"]);dst=ADDRESSES.index(t["destination"])
            counts[t["source"] if t["kind"]=="read" else t["destination"]]+=1
            data.extend((k,phase,src,dst,t["bytes"]))
        check(set(counts)==set(ADDRESSES[1:]),"selected native relay lost an endpoint")
        role_counts[case+"/"+cpu]=dict(sorted(counts.items()))
    cases=[]
    for idx,w in enumerate(codes):
        # Every archived boundary acquires and hands off the same watch. Also exercise
        # short coin supplies, a rule closing exactly at the handoff and three prior tapes.
        cases.extend((idx,n,NO_STOP,0,max(map(len,codes))+1) for n in range(len(w)+1))
        for q in (0,1,2):
            for before,stop,limit in [(77,80,20),(78,NO_STOP,0),(77,77,0),(len(w),NO_STOP,1),(77,NO_STOP,1)]:
                cases.append((idx,before,stop,q,limit))
    data.append(len(cases))
    for c in cases:data.extend(c)
    run=subprocess.run([exe],input=" ".join(map(str,data)),text=True,capture_output=True,timeout=80)
    check(run.returncode==0,run.stderr)
    lines=iter(run.stdout.splitlines());histograms=0;outcomes=Counter();work=0;maps={}
    for idx,n,stop,mode,horizon in cases:
        target=codes[idx][:n]
        eligible=[(w,q) for w,q in zip(codes,WEIGHTS,strict=True) if w[:n]==target]
        mass=sum(q for _,q in eligible)
        tag,actual,size,pairs=next(lines).split()
        check((tag,int(actual),int(size))==("start",mass,n),"wrong acquired cohort")
        orig=[tuple(map(int,v.split(":"))) for v in pairs.split(",")]
        check(len(orig)==mass and len({j for j,k in orig})==mass and sorted(k for j,k in orig)==list(range(mass)),"non-bijective posterior")
        if n==78 and stop==NO_STOP and horizon==0:maps[f"{idx}/{mode}"]=orig
        obtained=Counter()
        for _ in range(mass):
            tag,end,reads,ru,sz,*tokens=next(lines).split();tokens=tuple(map(int,tokens));reads=int(reads)
            check(tag=="out" and len(tokens)==int(sz) and tokens[:n]==target,"earlier observations lost")
            check(reads==len(tokens)-n+int(end=="exhausted") and reads<=horizon,"impossible number of resumed queries")
            check(int(ru)==(len(tokens)>=stop) and end in ("stop","horizon","exhausted"),"wrong publication")
            obtained[(end,tokens)]+=1;outcomes[end]+=1;work+=reads
        want=Counter()
        for w,q in eligible:
            k=min(len(w),stop,n+horizon)
            reason="stop" if k>=stop else "exhausted" if k==len(w) and k<n+horizon else "horizon"
            want[(reason,w[:k])]+=q
        check(want==obtained,"conditional native word law differs");histograms+=1
    check(next(lines,None) is None,"extra Rust output")
    check(maps["0/0"]!=maps["0/1"] and maps["0/0"]!=maps["2/0"],"different fixed flip or prefix did not change root preimages")
    return {"context_role_order":list(native.native.PROFILES),"cases":[c+"/"+p for c,p in CASES],"assigned_weights":list(WEIGHTS),"lengths":list(map(len,words)),
            "full_byte_shared_events_short_vs_answer":0,"addressed_length_shared_events_short_vs_answer":fork,
            "next_event":{"kind":"read","phase":"request","source":"framed/client","destination":"relay","bytes":[38,51]},
            "root_tickets":total,"after_77":6,"after_78":{"short":3,"model_answer":3},
            "histograms":histograms,"conditional_outcomes":dict(sorted(outcomes.items())),"resumed_queries":work,
            "all_boundaries":sum(len(w)+1 for w in words),"endpoint_event_counts":role_counts,
            "full_token_sha256":{c+"/"+p:canonical(w) for (c,p),w in zip(CASES,words,strict=True)},
            "length_token_sha256":{c+"/"+p:canonical(w) for (c,p),w in zip(CASES,codes,strict=True)},
            "root_preimages_at_78":maps}
