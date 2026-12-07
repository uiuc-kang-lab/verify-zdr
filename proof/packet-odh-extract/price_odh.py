"""Substitute a timed caller-chosen-salt DH-Extract envelope and single-key HMAC envelopes."""
import argparse
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PARENT="proof/packet-hash-collision/evidence.json"
PIN="656b55bb215ae59dda3990a39d73bdc1fbccb54a2aa8f62481185e021d9d2c17"
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
EXTRACT="HMAC-SHA256-caller-salt-on-hidden-DH-vs-consistent-independent-PRKs-with-both-full-related-HKDF-oracles"
HMAC="HMAC-SHA256-single-uniform-32-byte-key-vs-lazy-random-function"
FILTER="typed G8 DH; public equivalent-target filter; both full related oracles; faithful 32-byte salt and group representation"
def need(ok,why):
    if not ok:raise ValueError(why)

def sha(p):return sha256(p.read_bytes()).hexdigest()
def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def predecessor(root):
    need(sha(root/PARENT)==PIN,"different hash-collision predecessor")
    r=json.loads((root/PARENT).read_bytes())
    for name,pin in r["inputs_sha256"].items():need(sha(root/name)==pin,"different hash-collision source")
    a=module("odh_hash_predecessor",root/"proof/packet-hash-collision/price_hash.py")
    return a,a.predecessor(root)
def plan(p,env):
    sheet=env["sheet"];x=sheet["leaves"][18];t,q,s=x["arguments"];counts=sheet["counts"]
    n=counts["n_S"];target=n+2;side=n+1
    need(sheet["game_sha256"]==GAME and x["leaf"]==18 and x["primitive"]=="pPRF_ODH" and x["original_call"]=="pPRF_ODH(time_1, n_S + 2, 1 + n_S)"
         and t["argument"]=="time_1" and t["kind"]=="time" and q["value"]==target and s["value"]==side
         and x["coefficient"]==2*counts["#c_config_initiator"]*counts["n_C"] and x["source_value"] is None,
         "changed Game 9 signed PRF-ODH call")
    extract={"primitive":EXTRACT,"slot":None,"prk_queries":target,"full_related_queries":side,
        "local_hmac_calls":2*target,"local_sha256_blocks":8*target}
    expansion=[]
    for i in range(target):
        local=3*side+2*(target-i-1)
        expansion.append({"primitive":HMAC,"slot":i,"challenge_queries":2,"challenge_message_bytes":[1,33],
                          "dh_exponents_sampled":2,"public_powers":2,"side_dh_evaluations":side,"local_hmac_calls":local,
                          "local_sha256_blocks":4*local,"local_random_bytes_excluding_setup":32*(target+i-1)})
    row={"leaf":18,"game":9,"signed_call":x["original_call"],"weight":x["coefficient"],"time":"time_1",
         "time_upper":t["upper"],"quota":[target,side],"extract":extract,"expand":expansion}
    row["domain_sha256"]=p.digest([PIN,env["domain"],x["scope_sha256"],row])
    return row
def template(row):return {"leaf":18,"domain_sha256":row["domain_sha256"],"claim":None}
def accepted(p,env,row,item):
    p.fields(item,("leaf","domain_sha256","claim"))
    need(type(item["leaf"]) is int and item["leaf"]==18 and item["domain_sha256"]==row["domain_sha256"],"different ODH leaf")
    c=item["claim"]
    if c is None:return None
    p.fields(c,("filter","dh_distribution_sha256","public_equivalence_sha256","typed_conversion_sha256","extract","expand"))
    need(c["filter"]==FILTER,"both related oracles required")
    for key in ("dh_distribution_sha256","public_equivalence_sha256","typed_conversion_sha256"):p.identifier(c[key])
    need(row["time_upper"] is not None,"signed time unpriced")
    need(type(c["expand"]) is list and len(c["expand"])==len(row["expand"]),"missing HMAC tester slot")
    total=Fraction(0)
    for req,u in zip([row["extract"]]+row["expand"],[c["extract"]]+c["expand"],strict=True):
        extraction=req["slot"] is None
        keys=("through_target_queries","through_both_related_queries") if extraction else ("through_queries","through_message_bytes")
        p.fields(u,("primitive","slot","domain_sha256","unit","both_orientations","overhead_upper","overhead_evidence_sha256",
                    "through_time","advantage_evidence_sha256","upper")+keys)
        need(u["primitive"]==req["primitive"] and type(u["slot"]) is type(req["slot"]) and u["slot"]==req["slot"] and
             u["unit"]==env["scenario"]["time_unit"] and u["both_orientations"] is True and u["domain_sha256"]==row["domain_sha256"],
             "different primitive, slot or time unit")
        p.identifier(u["overhead_evidence_sha256"]);p.identifier(u["advantage_evidence_sha256"])
        need(p.rational(u["through_time"])>=p.rational(row["time_upper"])+p.rational(u["overhead_upper"]),"tester time not covered")
        if extraction:need(p.natural(u[keys[0]])>=row["quota"][0] and p.natural(u[keys[1]])>=row["quota"][1],"DH-Extract oracle budget not covered")
        else:need(p.natural(u[keys[0]])>=2 and p.natural(u[keys[1]])>=33,"HMAC oracle budget not covered")
        total+=p.probability(u["upper"])
    return min(Fraction(1),total)
def evaluate(pre,env,fees=None,certificate=None,privacy=None,hkdf=None,hashes=None,odh=None,target="1"):
    a,old=pre;p=old[-1];row=plan(p,env)
    before=a.evaluate(old,env,fees,certificate,privacy,hkdf,hashes,target)
    bound=accepted(p,env,row,template(row) if odh is None else odh)
    prev=next(x["signed_leaf_upper"] for x in before["leaf_charges"] if x["leaf"]==18)
    if bound is not None and (prev is None or bound<Fraction(prev)):
        basis=p.plan(env,fees);cert=deepcopy(certificate) if certificate is not None else p.blank(basis)
        original=next(x for x in basis["leaves"] if x["leaf"]==18)
        slot=next(x for x in cert["claims"] if x["leaf"]==18)
        slot["claim"]={"domain_sha256":original["domain_sha256"],"evidence_sha256":p.digest([PIN,row,odh]),"orientations":"both_signed_orientations",
                       "upper":str(bound),"through":[{"argument":r["argument"],"maximum":r["required"]} for r in original["axes"]]}
        before=a.evaluate(old,env,fees,cert,privacy,hkdf,hashes,target)
    before["odh_extraction_reduction"]=row;return before
def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("mode",choices=("plan","template","evaluate"));cli.add_argument("scenario",type=Path)
    cli.add_argument("--sources",type=Path,default=HERE.parents[1]);cli.add_argument("--target",default="1")
    for k in ("fees","certificate","privacy","hkdf","hashes","odh"):cli.add_argument("--"+k,type=Path)
    c=cli.parse_args();root=c.sources.resolve();pre=predecessor(root);p=pre[1][-1];env=p.environment(root,p.load_json(c.scenario));row=plan(p,env)
    def optional(f):return p.load_json(f) if f else None
    out=evaluate(pre,env,*(optional(x) for x in (c.fees,c.certificate,c.privacy,c.hkdf,c.hashes,c.odh)),c.target) if c.mode=="evaluate" else (row if c.mode=="plan" else template(row))
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=="__main__":main()
