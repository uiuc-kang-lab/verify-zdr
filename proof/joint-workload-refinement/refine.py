"""Construct a joint endpoint refinement and price one outer application comparison."""
import argparse
from collections import Counter, defaultdict, deque
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import re
import sys

from stage import APP,ISSUED,PINS,load,sha

def need(ok,why):
    if not ok:raise ValueError(why)

def exact(obj,keys,label):
    need(type(obj) is dict and set(obj)==set(keys),"different "+label+" fields")
def num(v,label):
    need(type(v) is int and v>=0,label+" requires a nonnegative integer")
    return v
def array(x,label):
    need(type(x) is list,"missing "+label+" list")
    return x
def key(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=True,separators=(",",":"),allow_nan=False)
def hashed(x):return sha256(key(x).encode()).hexdigest()
def hashref(x,label):
    need(type(x) is str and re.fullmatch("[0-9a-f]{64}",x),label+" requires a SHA-256 reference")
def token(s,label):
    need(type(s) is str and s and len(s)<=256,"invalid "+label)
def hexb(x):
    need(type(x) is str and len(x)%2==0 and re.fullmatch("[0-9a-f]*",x),"noncanonical hexadecimal byte word")
    return x
def address(x):
    need(type(x) is list and len(x)==2 and all(type(i) is int and 0<=i<2**64 for i in x),"invalid slot/incarnation")
    return tuple(x)
def action(x):
    need(type(x) is dict,"missing host action")
    phase=x.get("op")
    if phase=="checkpoint":
        exact(x,("address","op","size"),"checkpoint")
        need(num(x["size"],"checkpoint size")<2**64,"size outside native domain")
    elif phase=="finish":
        exact(x,("address","op","stop"),"finish");need(type(x["stop"]) is bool,"invalid stop flag")
    else:raise ValueError("unknown host operation")
    address(x["address"])

def observer(o):
    exact(o,("program","signal_on_record","stop_after_signal","test_record","prefix_test"),"common observer")
    for ab in array(o["program"],"common program"):
        exact(ab,("zero","one"),"signalled choice");action(ab["zero"]);action(ab["one"])
    for k in ("signal_on_record","test_record"):
        exact(o[k],("address","status"),"record predicate"); address(o[k]["address"])
        need(num(o[k]["status"],"status")<256,"invalid status")
    need(type(o["stop_after_signal"]) is bool,"invalid environment stop")
    # A null prefix guard admits any public prefix.
    need(o["prefix_test"] is None or type(o["prefix_test"]) is list,"invalid prefix predicate")

def record_seen(h,predicate):
    return any(r["kind"]=="record" and r["address"]==predicate["address"] and len(r["bytes"])>=20
               and int(r["bytes"][18:20],16)==predicate["status"] for turn in h for r in turn["private"])

def observed_step(row,chosen,signal):
    exact(row,("action","kind","client","server","private"),"complete addressed activation")
    action(row["action"]);need(key(row["action"])==key(chosen),"action does not follow common host and signal")
    need(row["kind"] in ("quiet","cut","complete","stop","failure"),"unknown reached event")
    cl,sr=hexb(row["client"]),hexb(row["server"])
    private=array(row["private"],"private replies")
    for v in private:
        need(type(v) is dict and v.get("kind") in ("connected","record","closed"),"unknown private reply variant")
        exact(v,("address","kind","bytes") if v["kind"]=="record" else ("address","kind"),"private reply")
        address(v["address"])
        if v["kind"]=="record":hexb(v["bytes"])
    return {"signal":"01" if signal else "00","address":list(chosen["address"]),"client":cl,"server":sr,"private":private}

def history(o,turns,horizon,entries=None):
    # Explicit finite deterministic program, public signal selected using prior private deliveries.
    need(len(turns)<=horizon,"history longer than application horizon")
    boards={}
    if entries is not None:
        owners=set()
        for item in array(entries,"registered bank"):
            exact(item,("address","owner"),"registration");addr=address(item["address"]);n=num(item["owner"],"physical owner")
            need(n<2**64 and addr[0] not in boards and n not in owners,"non-injective registration")
            boards[addr[0]]=(addr[1],"fresh");owners.add(n)
    h=[]
    for i,row in enumerate(turns):
        signalled=record_seen(h,o["signal_on_record"])
        need(i<len(o["program"]) and not (signalled and o["stop_after_signal"]),"activity after observer stop")
        chosen=o["program"][i]["one" if signalled else "zero"]
        obs=observed_step(row,chosen,signalled)
        if entries is not None:
            slot,inc=address(chosen["address"]); old=boards.get(slot)
            selected=old is not None and old[0]==inc and ((old[1]=="fresh" and chosen["op"]=="checkpoint" and chosen["size"]<=4)
                             or (old[1]=="held" and chosen["op"]=="finish"))
            if not selected:
                need(row["kind"]=="quiet" and not (obs["client"] or obs["server"] or obs["private"]),"wrong quiet activation or owner")
            elif chosen["op"]=="checkpoint":
                need(row["kind"] in ("cut","failure"),"wrong checkpoint outcome")
                if row["kind"]=="cut":
                    need(len(obs["client"])//2==chosen["size"] and not (obs["server"] or obs["private"]),"different retained header")
                    boards[slot]=(inc,"held")
                else: del boards[slot]
            else:
                permitted=("stop","failure") if chosen["stop"] else ("complete","failure")
                need(row["kind"] in permitted,"wrong resume outcome")
                if row["kind"]=="stop":need(not (obs["client"] or obs["server"] or obs["private"]),"extra output after checkpoint stop")
                if row["kind"]=="complete":
                    need(len(obs["private"])==1 and obs["private"][0]["kind"]=="record"
                         and address(obs["private"][0]["address"])==(slot,inc),"completion sent to another private recipient")
                del boards[slot]
        h.append(obs)
    return h

def test(o,prefix,h):
    return int((o["prefix_test"] is None or key(o["prefix_test"])==key(prefix)) and record_seen(h,o["test_record"]))

@lru_cache(None)
def libraries(root):
    for k,v in PINS.items():need(sha(root/k)==v,"different selected parent "+k)
    sys.path.insert(0,str(root/"proof/release-workload-estimate"))
    import application_workload as w
    folder=root/"proof/ideal-attestation"
    sys.path.insert(0,str(folder))
    import measured_prefix_kernel as kernel
    return w,kernel

def point(s,h,bits):
    return key([s,h,bits])
def source_tables(x,k,d,o,limit):
    measurement=d["measurement"]; nm=k.evaluate(measurement,project=False)
    p=x.application["prefix"]; need(key(p)==key({name:nm[name] for name in ("total","matched_open","bad")}),"measured prefix marginal differs from workload")
    gates={key(r["history"]):r["handoff"] for r in measurement["gate"]}
    live={key([r["state"],r["history"]]):r["weight"] for r in nm["matched_endpoints"] if gates[key(r["history"])]}
    bits=x.horizon["bits_per_round"]*x.horizon["suffix_rounds"]
    need(bits<=limit,"enumerating fair suffix atoms exceeds local bound")
    kstars=tuple("".join(b) for b in product("01",repeat=bits))
    tables={};dense={}
    exact(d["ordinary"],("left","right"),"two independent outer experiments")
    for arm in ("left","right"):
        expected={point(r["state"],r["history"],word):r["weight"] for r in nm["actual"][arm] for word in kstars}
        rows={};causal={}
        for it in array(d["ordinary"][arm],"outer population"):
            exact(it,("state","prefix","bits","steps","origin_sha256"),"outer ticket")
            hashref(it["origin_sha256"],"ordinary execution")
            ident=point(it["state"],it["prefix"],it["bits"])
            need(ident in expected and ident not in rows,"missing or duplicate ordinary ticket selection")
            opened=gates[key(it["prefix"])]
            steps=array(it["steps"],"outer activations")
            need(opened or not steps,"closed prefix continued")
            observed=history(o,steps,x.horizon["suffix_rounds"])
            # The ordinary #564 sampler has a full fixed round tape. Only its
            # environment (including program exhaustion) can end it earlier.
            if opened and len(steps)<min(x.horizon["suffix_rounds"],len(o["program"])):
                need(o["stop_after_signal"] and record_seen(observed,o["signal_on_record"]),"premature end of the ordinary fair suffix")
            width=x.horizon["bits_per_round"]
            for j,r in enumerate(observed):
                prefix=key([it["state"],it["prefix"],it["bits"][:(j+1)*width],j])
                need(causal.setdefault(prefix,key(r))==key(r),"ordinary draw used a later fair bit")
            rows[ident]={"prefix":it["prefix"],"history":observed,"vote":test(o,it["prefix"],observed),"weight":expected[ident]}
        need(rows.keys()==expected.keys(),"incomplete ordinary source or reference marginal")
        tables[arm]=rows
        if arm=="right":
            for ident,item in rows.items():
                state,h,_=json.loads(ident);matched=live.get(key([state,h]),0)
                need(matched<=item["weight"],"matched reference mass exceeds marginal")
                for label,weight in (("matched",matched),("other",item["weight"]-matched)):
                    if weight:dense[(ident,label)]=weight
    return tables,dense,nm

def transport(supply,demand,allowed):
    """Integer bipartite max-flow; reverse edges can reassign an earlier choice."""
    src,cut=("s",),("t",);edges=defaultdict(dict);total=sum(supply.values())
    need(sum(demand.values())==total,"refinement totals differ")
    def add(a,b,c):
        edges[a][b]=c;edges[b][a]=0
    for i,v in supply.items():add(src,("a",i),v)
    for j,v in demand.items():add(("b",j),cut,v)
    for i,j in allowed:add(("a",i),("b",j),total)
    sent=0
    while sent<total:
        prev={src:None};todo=deque([src])
        while todo and cut not in prev:
            a=todo.popleft()
            for b,c in edges[a].items():
                if c>0 and b not in prev:prev[b]=a;todo.append(b)
        need(cut in prev,"no complete joint refinement of the supplied endpoint laws")
        b=cut;amount=total-sent
        while b!=src:
            a=prev[b];amount=min(amount,edges[a][b]);b=a
        b=cut
        while b!=src:
            a=prev[b];edges[a][b]-=amount;edges[b][a]+=amount;b=a
        sent+=amount
    return {(i,j):edges[("b",j)][("a",i)] for i,j in allowed if edges[("b",j)][("a",i)]}

def bank(b,o,horizon):
    exact(b,("id","prefix","entries","steps","origin_sha256"),"bank trial")
    token(b["id"],"bank ID");hashref(b["origin_sha256"],"retained bank/trial")
    array(b["prefix"],"public prefix")
    obs=history(o,array(b["steps"],"bank tape"),horizon,b["entries"])
    return {"prefix":b["prefix"],"history":obs,"vote":test(o,b["prefix"],obs),"tape_length":len(b["steps"])}

def evaluate(root,d,prices=None,*,max_bits=16):
    exact(d,("workload","selection","measurement","observer","ordinary","packet_links","banks","target","pairs","association"),"joint experiment")
    w,k=libraries(root);x=w.prepare(root,d["workload"]);o=d["observer"];observer(o)
    exact(d["selection"],("profile","client_sha256","service_sha256","game_sha256","horizon","observer_sha256","packet_arm","edge"),"joined subject")
    expect={k:x.profile[k] for k in ("profile","client_sha256","service_sha256","game_sha256")}
    expect.update(horizon=x.horizon,observer_sha256=hashed(o),packet_arm="dummy",edge="outer_reference_to_issued")
    need(key(d["selection"])==key(expect),"different profile, horizon, observer or edge")
    exact(d["association"],("ordinary_model","issued_model","actual_conditional_packet_link","common_coarse_observer"),"joint correspondence")
    for v in d["association"].values():hashref(v,"external correspondence")
    sources,split,pre=source_tables(x,k,d,o,num(max_bits,"enumeration limit"))
    original=sources["right"];pkt={r["id"]:r for r in x.arms["dummy"]["rows"]}
    banks={}
    for b in array(d["banks"],"bank trials"):
        v=bank(b,o,x.horizon["suffix_rounds"]);need(b["id"] not in banks,"duplicate bank identity");banks[b["id"]]=v
    target={}
    for t in array(d["target"],"independent target population"):
        exact(t,("bank","weight"),"target atom");idx=t["bank"];m=num(t["weight"],"target weight")
        need(idx in banks and idx not in target and m>0,"duplicate or missing target bank atom")
        target[idx]=m
    W=x.weight;M=sum(target.values());need(M>0,"empty target population")
    factor=M//gcd(W,M);right_factor=W//gcd(W,M)
    packet_weights=Counter();shards=Counter();supply=Counter()
    for z in array(d["packet_links"],"reference/packet joint histogram"):
        exact(z,("state","prefix","bits","class","packet","weight"),"packet transport cell")
        p=point(z["state"],z["prefix"],z["bits"]);cl=z["class"];i=z["packet"];n=num(z["weight"],"packet-link weight")
        need(n>0 and (p,cl) in split and i in pkt,"invalid matched class, original packet or zero link")
        shards[p,cl]+=n;packet_weights[i]+=n;supply[p,cl,i]+=n*factor
    need(shards==split and packet_weights=={i:r["weight"] for i,r in pkt.items()},"incorrect matched-open or complete dummy-packet marginal")
    # This transport fixes the source/packet association before matching the
    # independently supplied target. It is never consulted by either policy.
    allowed={};variants={}
    for rel in array(d["pairs"],"admissible bank couplings"):
        exact(rel,("left","right"),"bank pair")
        left,right=rel["left"],rel["right"];need(left in banks and right in target,"unknown proposed bank pair")
        a,b=banks[left],banks[right];need(key(a["prefix"])==key(b["prefix"]) and a["tape_length"]==b["tape_length"],"incompatible paired tape or prefix")
        variants.setdefault((key([a["prefix"],a["history"]]),right),left)
    for sid in supply:
        p,cl,i=sid;a=original[p];word=key([a["prefix"],a["history"]])
        active=cl=="matched" and pkt[i]["first_refusal"] is None
        for j in target:
            b=banks[j];same=word==key([b["prefix"],b["history"]])
            if active and (word,j) in variants:allowed[sid,j]=variants[word,j]
            elif not active and same:allowed[sid,j]=None
    flows=transport(supply,{j:n*right_factor for j,n in target.items()},allowed)
    cells=[];U=0;strata=Counter();selcols=Counter();ds=Counter();ts=Counter()
    for (sid,j),n in flows.items():
        p,cl,i=sid;a=original[p];b=banks[j];ds[sid]+=n;ts[j]+=n
        eligible=cl=="matched" and pkt[i]["first_refusal"] is None;cut=pkt[i]["first_refusal"] is not None
        label=cl+("/refused" if cut else "/survived");strata[label]+=n
        different=key([a["prefix"],a["history"]])!=key([b["prefix"],b["history"]])
        need(not different or eligible,"non-eligible edge changed the complete history")
        U+=n*int(different);selcols[i]+=n
        cells.append({"source":json.loads(p),"class":cl,"packet":i,"target":j,"left_bank":allowed[sid,j],
                      "weight":n,"different":different})
    need(ds==supply and ts=={j:n*right_factor for j,n in target.items()} and
         selcols=={i:r["weight"]*factor for i,r in pkt.items()},"constructed transport lost a marginal")
    yes={side:sum(r["weight"]*r["vote"] for r in rows.values()) for side,rows in sources.items()}
    issued=sum(n*banks[i]["vote"] for i,n in target.items())
    need(abs(yes["right"]*factor-issued*right_factor)<=U,"same-observer edge test exceeds impact mass")
    priced=w.evaluate(x,prices);out=priced["ordinary_application"];whole=W*factor
    bound=None
    if out is not None:
        C=out["absolute_gap_tickets_upper"]
        need(abs(yes["left"]-yes["right"])<=C,"ordinary finite votes contradict applicable priced bound")
        value=min(whole,C*factor+U)
        need(abs(yes["left"]*factor-issued*right_factor)<=value,"full experiment exceeds adjacent estimate")
        bound={"parent_original_gap_tickets":C,"common_gap_tickets":value,"fair_guess_upper":str(Fraction(whole+value,2*whole))}
    return {"profile":x.profile["profile"],"subject_sha256":hashed(d),"selected_game_sha256":x.profile["game_sha256"],
          "ordinary_weight":W,"independent_target_weight":M,"source_scale":factor,"target_scale":right_factor,"common_weight":whole,
          "cells":cells,"strata":dict(strata),"ordinary_accepts":yes,"issued_accepts":issued,
          "signed_original_packet_allowance":None if out is None or out["packet"] is None else out["packet"]["game_gap_tickets_upper"],
          "matched_open_prefix_weight":pre["matched_open"],"first_refusal_weight":[x.arms[s]["first_refusal_weight"] for s in ("real","dummy")],
          "new_right_edge_impact_weight":U,"right_edge_gap_upper":str(Fraction(U,whole)),
          "application":bound,"production_epsilon":None}

def main():
    c=argparse.ArgumentParser(description=__doc__);c.add_argument("experiment",type=Path);c.add_argument("--prices",type=Path)
    c.add_argument("--sources",type=Path,default=Path(__file__).resolve().parents[2]);c.add_argument("--max-bits",type=int,default=16)
    args=c.parse_args()
    try:
        w,_=libraries(args.sources.resolve())
        v=evaluate(args.sources.resolve(),w.read(args.experiment),w.read(args.prices) if args.prices else None,max_bits=args.max_bits)
    except (ValueError,KeyError,TypeError,OSError) as err:c.exit(2,str(err)+"\n")
    print(json.dumps(v,sort_keys=True,indent=2))
if __name__=="__main__":main()
