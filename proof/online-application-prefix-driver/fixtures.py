"""Compile compact weighted words to public interval tables, then replay the verified Rust."""
from collections import Counter
import importlib.util
import json
from pathlib import Path
import subprocess

MAX = 2**32 - 1
NATIVE = "proof/paired-socket-prefix-projection/evidence.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def build(population):
    """Positive rows determine the supported edges in the original #429 support order."""
    groups = {}
    for word, mass in population:
        require(type(mass) is int and 0 <= mass <= MAX, "invalid input mass")
        if not mass:
            continue
        for i in range(len(word) + 1):
            prefix = word[:i]
            cell = groups.setdefault(prefix, Counter())
            cell[word[i] if i < len(word) else None] += mass
    total = sum(q for _, q in population)
    require(total <= MAX, "input exceeds compact rank range")
    ordered = [()] + [prefix for prefix in groups if prefix]
    index = {h:i for i,h in enumerate(ordered)}
    table = []
    for h in ordered:
        bands = []
        for e, width in groups.get(h, {}).items():
            if e is None:
                bands.append((width,0,0,0,0))
            else:
                bands.append((width,index[h+(e,)],e[0],int(e[1]),1))
        table.append(bands)
    # Check every layout cell by scanning the original words directly. This also
    # detects unreachable node aliases, reordering, duplicate edges and bad widths.
    for h, row in zip(ordered, table, strict=True):
        eligible = [(w,q) for w,q in population if q and w[:len(h)] == h]
        distinct = list(dict.fromkeys(w[len(h)] if len(w)>len(h) else None for w,_ in eligible))
        require(len(row)==len(distinct) and sum(b[0] for b in row)==sum(q for _,q in eligible), "wrong row width")
        for (n, child, token, terminal, present), edge in zip(row,distinct,strict=True):
            count=sum(q for w,q in eligible if (w[len(h)] if len(w)>len(h) else None)==edge)
            require(n==count and (bool(present)==(edge is not None)), "wrong interval")
            if edge is not None:
                require((token,bool(terminal))==edge and ordered[child]==h+(edge,), "wrong public successor")
    return total, table


def terminal_cut(word, depth, token):
    seen=()
    for event in word:
        if len(seen)>=depth or (seen and (seen[-1][0]==token or seen[-1][1])):
            break
        seen+=(event,)
    rule = len(seen)>=depth or bool(seen and seen[-1][0]==token)
    terminal = bool(seen and seen[-1][1])
    return ("stopped" if rule or terminal else "exhausted",rule,terminal,seen)


def replay(exe,total,table,cases):
    band_bound=max((len(row) for row in table),default=0)
    data=[total,band_bound,len(table)]
    for row in table:
        data.append(len(row))
        for band in row:
            data.extend(band)
    data.append(len(cases))
    for rank,depth,token,bits in cases:
        data.extend((rank,depth,token,len(bits),*bits))
    p=subprocess.run([exe],input=" ".join(map(str,data)),text=True,capture_output=True,check=True)
    found=[]
    for line in p.stdout.splitlines():
        why,turns,checks,rule,terminal,*items=line.split()
        seen=tuple((int(item.split(",")[0]),item.split(",")[1]=="1") for item in items)
        found.append(((why,rule=="1",terminal=="1",seen),int(turns),int(checks)))
    require(len(found)==len(cases), "missing native results")
    for (_,q,n),case in zip(found,cases,strict=True):
        require(q<=len(case[3]) and n<=q*band_bound,"exceeded query or scan budget")
    return found


def profile(exe,words,weights):
    # Intern every public token losslessly, leaving the genuine EOF flag as its own field.
    symbols = {}
    paths=[]
    for word in words.values():
        path=[]
        for token,terminal in word:
            key=symbols.setdefault(token,len(symbols)+1)
            path.append((key,terminal))
        paths.append(tuple(path))
    inverse={code:token for token,code in symbols.items()}
    for i,w in enumerate(words.values()):
        require(tuple((inverse[k],end) for k,end in paths[i])==w,"lossy public alphabet")
    source=list(zip(paths,weights,strict=True))
    total,table=build(source)
    h=max(map(len,paths))+1
    forks=[p[16][0] for p in paths]
    require(len(set(forks))==3, "changed public fork")
    cases=[]; groups=[]
    for depth,token in [(0,MAX),(16,MAX),(17,MAX),(MAX,MAX),(MAX,forks[1])]:
        expected=Counter()
        for word,q in source:
            expected[terminal_cut(word,depth,token)]+=q
        for bits in ((0,)*h,(1,)*h,tuple(i%2 for i in range(h))):
            start=len(cases)
            cases.extend((j,depth,token,bits) for j in range(total))
            groups.append((start,expected))
    results=replay(exe,total,table,cases)
    for i,want in groups:
        require(Counter(x for x,_,_ in results[i:i+total])==want,"Rust stopped histogram differs from archived weighted words")
    # The 17th operation under the all-zero and all-one tapes differs for a fixed root rank.
    rank_changed=any(results[6*total+j][0]!=results[7*total+j][0] for j in range(total))
    require(rank_changed,"fresh flips never changed the reached branch")
    require(all(q==0 and n==0 for _,q,n in results[:3*total]),"touched table or coin after immediate stop")
    return {"weights":list(weights),"root_tickets":total,"rows":len(table),"bands":sum(map(len,table)),
            "max_bands_per_row":max(map(len,table)),"depth_budget":h,"independent_fixed_tapes":3,
            "checked_executions":len(results),"max_bit_queries":max(q for _,q,_ in results),
            "max_band_comparisons":max(n for _,_,n in results),"changed_path_at_fixed_rank":rank_changed,
            "u32_rejected":2**32%total,"u32_copies_per_rank":2**32//total}


def vectors(root,exe,peer):
    verify_path=(root/"proof/paired-receipt-policy-law/fixture.py")
    spec=importlib.util.spec_from_file_location("actual_socket_words",verify_path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    words=mod.recover(json.loads((root/NATIVE).read_bytes()))
    result={cpu:profile(exe,words[cpu],weights) for cpu,weights in (("max",(5,3,2)),("cortex-a53",(2,8,10)))}
    a=(1,False);b=(2,True)
    # Empty input word, duplicate positive rows, zero mass and early genuine terminal.
    law=[((),2),((a,b),1),((a,b),2),((b,),0)]
    total,table=build(law)
    masks=[tuple((v>>i)&1 for i in range(3)) for v in range(8)]
    cases=[(j,MAX,MAX,bits) for bits in masks for j in range(total)]
    values=replay(exe,total,table,cases)
    expected=Counter({terminal_cut((),MAX,MAX):2,terminal_cut((a,b),MAX,MAX):3})
    for i in range(0,len(cases),total):
        require(Counter(x for x,_,_ in values[i:i+total])==expected,"mixed exhaustion or repeated rows")
    too_short=replay(exe,total,table,[(j,MAX,MAX,(0,)) for j in range(total)])
    require(Counter(x[0] for x,_,_ in too_short)=={"exhausted":2,"horizon":3},"horizon fabricated a terminal")
    invalid=replay(exe,5,[[(2,0,0,0,0)]],[(4,MAX,MAX,(0,))])[0]
    require(invalid[0][0]=="invalid" and invalid[1:]==(1,1),"unallocated interval accepted")
    return result,{"tapes":len(masks),"root":total,"exhausted":2,"terminal":3,"short_horizon":3,"invalid_row":"invalid"}
