"""Derive five blind-integrity byte/work envelopes at the bounded packet interface."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
import sys

from stage_work import load

HERE=Path(__file__).resolve().parent
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
# The checker reconstructs every typed binder (including branch copies) from
# CryptoVerif's proof tree and validates these maxima against the Verus article.
SLOTS={
 0:(74,"payload1_enc_rcvd_1","c_init2resp_recv",16,32),
 23:(110,"payload2_enc_rcvd_1","c_resp2init_recv",16,32),
 24:(106,"ciphertext_data_rcvd_2","c_N_init_recv",61466,0),
 25:(101,"payload2_enc_rcvd_1","c_resp2init_recv",16,32),
 26:(97,"ciphertext_data_rcvd_2","c_N_init_recv",61466,0),
}
BASIS=("fixed","observer_resumes_and_length_checks","block_zero_calls","mac_blocks","full_tag_comparisons",
       "candidate_wire_bytes","associated_data_bytes")

def require(ok,why):
    if not ok:raise ValueError(why)

def api(root):
    path=root/"proof/packet-blind-integrity"
    raw=(path/"evidence.json").read_bytes()
    require(sha256(raw).hexdigest()=="dbdf19b99744b6a400390bc84c63a3bdb7a628583ea75a773f3f95a9757229a0",
            "different blind integrity theorem")
    pin=json.loads(raw)["inputs_sha256"]["proof/packet-blind-integrity/estimate.py"]
    require(sha256((path/"estimate.py").read_bytes()).hexdigest()==pin,"changed original estimator")
    sys.path.insert(0,str(path))
    return load("source_blind_integrity",path/"estimate.py")

def bounds(workload,root):
    blind=api(root);source=blind.frontier(root)
    w=deepcopy(workload); lengths=w["lengths"]
    # A tighter claim for one of these five variables needs independent proof.
    # Steer the calculation back to the theorem's universal source cap.
    incoming=blind.plan(root,workload,source)
    for row in incoming["rows"]:
        game,field,port,cap,ad=SLOTS[row["leaf"]]
        slot=f"maxlength(game {game}: {field})"
        require(row["received_wire"]["argument"]==slot and row["associated_data"]["upper"]==ad,"changed signed length field")
        lengths[slot]=cap
    plan=blind.plan(root,w,source)
    require(plan["selected_game_sha256"]==GAME,"changed signed process")
    rows=[]; aggregate=dict.fromkeys(BASIS,0)
    for row in plan["rows"]:
        i=row["leaf"];game,field,port,cap,ad=SLOTS[i];q=row["decrypt_queries"]
        work=dict(zip(BASIS,(1,q,q,row["max_mac_blocks"],q,q*cap,q*ad)))
        for key,val in work.items():aggregate[key]+=row["coefficient"]*val
        rows.append({"leaf":i,"game":game,"public_input":port,"bound_variable":field,
            "max_received_bytes":cap,"max_ad_bytes":ad,"decryption_cap":q,"weight":row["coefficient"],
            "inherited_time":row["inherited_time"],"max_reduction_work":work,
            "blind_certificate_domain":row["domain_sha256"]})
    return {"schema":"packet-blind-work-v1","selected_game_sha256":GAME,"scope_sha256":plan["scope_sha256"],
        "condition":"one size-bounded public program in each intermediate game",
        "rows":rows,"weighted_reduction_work":aggregate,"workload_with_proved_size_caps":w,
        "one_block_advantage_for_each_leaf":None,"deployment_time_units":None}


def price(report,rates):
    # Unit upper bounds may each conservatively cover overlapping work. Require
    # nonnegative costs and explicit accounting for all residual work in fixed/
    # per-resumption. Nothing in a benchmark alone licenses worst-case rates.
    require(type(rates) is dict and set(rates)=={"scope_sha256","units","basis","rate_upper"}
        and rates["scope_sha256"]==report["scope_sha256"] and type(rates["units"]) is str and rates["units"].strip()
        and type(rates["basis"]) is str and rates["basis"].strip(),"different or unspecified time domain")
    prices=rates["rate_upper"]
    require(type(prices) is dict and set(prices)==set(BASIS),"incomplete operation rates")
    values={}
    for name,val in prices.items():
        require(type(val) in (str,int),"expected an exact nonnegative rate")
        values[name]=Fraction(val);require(values[name]>=0,"negative rate")
    result=[]
    for row in report["rows"]:
        overhead=sum((values[k]*n for k,n in row["max_reduction_work"].items()),Fraction())
        prior=row["inherited_time"]["upper"]
        result.append({"leaf":row["leaf"],"overhead_upper":str(overhead),
                    "original_alias":row["inherited_time"]["argument"],
                    "total_upper":None if prior is None else str(overhead+Fraction(prior))})
    return {"units":rates["units"],"supplied_rate_basis":rates["basis"],"conditional":result}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("workload",type=Path)
    p.add_argument("--sources",type=Path,default=HERE.parents[1]);p.add_argument("--rates",type=Path)
    a=p.parse_args();root=a.sources.resolve();source=api(root).frontier(root)
    out=bounds(source.read(a.workload),root)
    if a.rates:out["assumed_runtime"]=price(out,source.read(a.rates))
    print(json.dumps(out,sort_keys=True,indent=2))

if __name__=="__main__":main()
