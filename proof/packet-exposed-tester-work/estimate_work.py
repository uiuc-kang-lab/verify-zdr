"""Price one full-block distinguisher for each original signed integrity time coordinate."""
import argparse
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT="proof/packet-exposed-integrity/evidence.json"
EXPOSED="8ead72efe1ccc38d692d5cb4cfe035c02305a015b964c9802baade553efa564b"
GUARD="proof/packet-uniform-size-guard/evidence.json"
GUARD_SHA="18ec66930e6e171eb239b65fc90358cb12a3b3bca15e065762a01ff530ea00a0"
METRICS=("zero","stream","xor","mac","auth_bytes","compare_tag","lookup_bytes","seal_return","replay_return")
FEES=("fixed","turn","seal","open",*METRICS)
def require(ok,reason):
    if not ok:raise ValueError(reason)
def sha(path):return sha256(path.read_bytes()).hexdigest()
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def actions(p,d,a):
    empty=dict.fromkeys(METRICS,0)
    blocks=lambda x:(a+15)//16+(x+15)//16+1
    return {"seal":dict(empty,zero=1,stream=(p+63)//64,xor=p,mac=blocks(p),auth_bytes=a+p,seal_return=p+16),
            "novel":dict(empty,zero=1,mac=blocks(d),auth_bytes=a+d,compare_tag=1,lookup_bytes=28+a+d),
            "replay":dict(empty,lookup_bytes=28+a+d,replay_return=p),"malformed":empty}

def report(root,workload,mode):
    require(mode in ("source_sized","provider_sized"),"unsupported size domain")
    require(sha(root/ROOT)==EXPOSED and sha(root/GUARD)==GUARD_SHA,"different signed parent")
    receipt=json.loads((root/ROOT).read_bytes())
    path=root/"proof/packet-exposed-integrity/bounds.py"
    require(sha(path)==receipt["inputs_sha256"]["proof/packet-exposed-integrity/bounds.py"],"different exposed calculator")
    parent=load("exposed_predecessor",path)
    sys.path.insert(0,str(root/"proof/packet-blind-integrity"))
    import estimate
    source=estimate.frontier(root);baseline=source.template(workload,root)
    exposed=parent.report(root,workload);rows=[];weighted=dict.fromkeys(FEES,0)
    for prior in exposed["rows"]:
        i=prior["leaf"];e=prior[mode];w=prior["weight"];q=prior["dec"]
        p,d,a=e["plaintext_max"],e["candidate_wire_max"]-16,e["ad_bytes"]
        by=actions(p,d,a)
        vector={k:by["seal"][k]+q*max(by[j][k] for j in ("novel","replay","malformed")) for k in METRICS}
        vector.update(fixed=1,turn=q+2,seal=1,open=q)
        require(vector["zero"]+vector["stream"]==e["block_query_upper"],"changed probed block domain")
        time=baseline["leaves"][i]["arguments"][0]
        require(time["argument"]==prior["time"],"changed signed time coordinate")
        for k in FEES:weighted[k]+=w*vector[k]
        rows.append({"leaf":i,"weight":w,"opens":q,"signed_time":time,"bounds":vector,"branches":by,
                     "full_block_query_cap":e["block_query_upper"],"peak_saved_packet_bytes":28+a+2*p})
    domain=sha256(json.dumps([EXPOSED,GUARD_SHA,baseline["scope_sha256"],mode,rows],sort_keys=True,separators=(",",":")).encode()).hexdigest()
    return {"work_scope_sha256":domain,"game_sha256":baseline["game_sha256"],"mode":mode,
            "rows":rows,"weighted_coordinate_caps":weighted,"deployment_rates":None,"full_block_advantages":None}

def price(data,certificate):
    require(type(certificate) is dict and set(certificate)=={"work_scope_sha256","unit","basis","rates"}
            and certificate["work_scope_sha256"]==data["work_scope_sha256"],"different work domain")
    require(all(type(certificate[k]) is str and certificate[k].strip() for k in ("unit","basis")),
            "need timing units and cost basis")
    rates=certificate["rates"]
    require(type(rates) is dict and set(rates)==set(FEES),"incomplete resource rates")
    c={}
    for k,v in rates.items():
        require(type(v) in (str,int),"cost requires an exact upper bound")
        c[k]=Fraction(v);require(c[k]>=0,"negative rate")
    outputs=[]
    for row in data["rows"]:
        charge=lambda action:sum((row["branches"][action][k]*c[k] for k in METRICS),Fraction(0))
        q=row["opens"]
        add=c["fixed"]+(q+2)*c["turn"]+c["seal"]+q*c["open"]+charge("seal")+q*max(charge(j) for j in ("malformed","replay","novel"))
        val=row["signed_time"]["upper"]
        outputs.append({"leaf":row["leaf"],"alias":row["signed_time"]["argument"],"additional_upper":str(add),
                        "total_upper":None if val is None else str(Fraction(val)+add)})
    return {"unit":certificate["unit"],"basis":certificate["basis"],"per_leaf":outputs}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("workload",type=Path);p.add_argument("--sources",type=Path,default=HERE.parents[1])
    p.add_argument("--mode",choices=("source_sized","provider_sized"),default="source_sized");p.add_argument("--rates",type=Path)
    a=p.parse_args();doc=report(a.sources.resolve(),json.loads(a.workload.read_bytes()),a.mode)
    if a.rates:doc["conditional_time"]=price(doc,json.loads(a.rates.read_bytes()))
    print(json.dumps(doc,indent=2,sort_keys=True))
if __name__=="__main__":main()
