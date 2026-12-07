"""Price the seven signed Noise HKDF PRF terms with timed one-key HMAC envelopes."""
import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
PARENTS={
    "proof/packet-traffic-privacy/evidence.json":"9cdeb089d7c9c5e32fc8e139ceba3aad6fd836fb08980d57d024a195599ec455",
    "proof/noise-packets/source_transport_handoff_evidence.json":"58d45950b5ca9794e322d9f8fb0aefd4b5e6d6787405ea8827d9fb5519b0e8a7",
    "proof/noise-packets/packet_hash_carrier_evidence.json":"b5a821e13ec889b0ce2cda568994f7a41daeecbaf5754bb96e527b008c681a7b",
}
# (selected predecessor game, probability alias, substitution, local slot expression, coefficient source)
ROWS={1:(62,"time_15","HKDF2","1","#c_resp2init_recv"),2:(58,"time_14","HKDF2","1","#c_resp2init_recv"),
      4:(53,"time_12","HKDF2","1","#c_init2resp_recv"),5:(49,"time_11","HKDF2","1","#c_init2resp_recv"),
      6:(45,"time_10","HKDF2","1","#c_init2resp_recv"),10:(30,"time_7","HKDF1","n_S + 1","#c_config_initiator"),
      13:(26,"time_5","HKDF1","1 + n_S","#c_init2resp_recv")}
PRIMITIVE="HMAC-SHA256-single-uniform-32-byte-key-vs-lazy-random-function"
SCOPE="both represented HKDF1/HKDF2 domains; independent uniform key and bijective two-word output"

def need(ok,why):
    if not ok:raise ValueError(why)

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj);return obj

def verify_inputs(root):
    records={}
    for name,pin in PARENTS.items():
        path=root/name
        need(sha(path)==pin,"different parent "+name)
        records[name]=json.loads(path.read_bytes())
    return records

def predecessor(root):
    r=verify_inputs(root)
    path=root/"proof/packet-traffic-privacy"
    for file,h in r["proof/packet-traffic-privacy/evidence.json"]["inputs_sha256"].items():
        need(sha(root/file)==h,"different privacy calculator source")
    traffic=module("hkdf_prior_privacy",path/"price_traffic.py")
    old,p=traffic.predecessor(root)
    return traffic,old,p

def testers(q):
    yield {"phase":"extract","slot":None,"challenge_queries":q,"query_bytes":[0,32],"local_hmac_calls":2*q,
           "local_sha256_blocks":8*q,"random_bytes":0}
    for j in range(q):
        tail=q-j-1
        yield {"phase":"expand","slot":j,"challenge_queries":2,"query_bytes":[1,33],"local_hmac_calls":2*tail,
               "local_sha256_blocks":8*tail,"random_bytes":32*(q+j-1)}

def plan(p,env):
    sheet=env["sheet"]
    need(sheet["game_sha256"]==GAME,"different signed packet game")
    rows=[]
    for i,(game,alias,hk,slots,port) in ROWS.items():
        x=sheet["leaves"][i];t,n=x["arguments"];q=1 if slots=="1" else 1+sheet["counts"]["n_S"]
        need(x["leaf"]==i and x["primitive"]=="Pprf" and x["original_call"]==f"Pprf({alias}, {slots})"
             and t["argument"]==alias and t["kind"]=="time" and n["kind"]=="integer" and n["value"]==q
             and x["coefficient"]==2*sheet["counts"][port] and x["source_value"] is None,"different signed HKDF position")
        row={"leaf":i,"original_call":x["original_call"],"game":game,"selected":hk,"time":alias,"time_upper":t["upper"],
             "weight":x["coefficient"],"local_queries":q,"tests":list(testers(q)),"primitive":PRIMITIVE,
             "generic_scope":SCOPE,"multiple_input_encoding_fidelity_required":q>1}
        row["domain_sha256"]=p.digest([PARENTS,env["domain"],x["scope_sha256"],row]);rows.append(row)
    return rows

def template(rows):
    return [{"leaf":r["leaf"],"domain_sha256":r["domain_sha256"],"claims":None} for r in rows]

def accepted(p,env,row,item):
    p.fields(item,("leaf","domain_sha256","claims"))
    need(type(item["leaf"]) is int and item["leaf"]==row["leaf"] and item["domain_sha256"]==row["domain_sha256"],"different HKDF leaf")
    c=item["claims"]
    if c is None:return None
    p.fields(c,("scope","uniform_key_and_output_interpretation_sha256","input_encoding_fidelity_sha256","testers"))
    need(c["scope"]==SCOPE,"generic Pprf scope missing")
    p.identifier(c["uniform_key_and_output_interpretation_sha256"])
    if row["multiple_input_encoding_fidelity_required"] or c["input_encoding_fidelity_sha256"] is not None:
        p.identifier(c["input_encoding_fidelity_sha256"])
    need(type(c["testers"]) is list and len(c["testers"])==len(row["tests"]),"missing extraction or expansion slot")
    need(row["time_upper"] is not None,"unpriced signed adversary time")
    total=Fraction(0)
    for req,claim in zip(row["tests"],c["testers"],strict=True):
        p.fields(claim,("domain_sha256","primitive","phase","slot","unit","both_directions","through_queries","through_message_bytes",
                        "through_time","overhead_upper","overhead_evidence_sha256","advantage_evidence_sha256","upper"))
        need(claim["domain_sha256"]==row["domain_sha256"] and claim["primitive"]==PRIMITIVE and claim["phase"]==req["phase"]
             and type(claim["slot"]) is type(req["slot"]) and claim["slot"]==req["slot"] and claim["both_directions"] is True
             and claim["unit"]==env["scenario"]["time_unit"],"different HMAC tester or time unit")
        p.identifier(claim["overhead_evidence_sha256"]);p.identifier(claim["advantage_evidence_sha256"])
        need(p.natural(claim["through_queries"])>=req["challenge_queries"] and p.natural(claim["through_message_bytes"])>=max(req["query_bytes"]),
             "insufficient HMAC oracle coverage")
        need(p.rational(claim["through_time"])>=p.rational(row["time_upper"])+p.rational(claim["overhead_upper"]),
             "insufficient time for the complete tester")
        total+=p.probability(claim["upper"])
    return min(Fraction(1),total)

def evaluate(traffic,old,p,env,fees=None,certificate=None,privacy=None,hkdf=None,target="1"):
    rows=plan(p,env);new=template(rows) if hkdf is None else hkdf
    need(type(new) is list and len(new)==len(rows),"expected exactly seven HKDF entries")
    # Validate the original claims, including existing direct bounds, before refinement.
    before=traffic.evaluate(old,p,env,fees,certificate,privacy,target)
    basis=p.plan(env,fees);cert=deepcopy(certificate) if certificate is not None else p.blank(basis)
    axi={r["leaf"]:r for r in basis["leaves"]};slots={c["leaf"]:c for c in cert["claims"]}
    for row,input_ in zip(rows,new,strict=True):
        upper=accepted(p,env,row,input_)
        if upper is None:continue
        i=row["leaf"];prior=next(x for x in before["leaf_charges"] if x["leaf"]==i)["signed_leaf_upper"]
        if prior is not None and Fraction(prior)<=upper:continue
        original=axi[i]
        need(original["primitive"]=="Pprf","unexpected primitive replacement")
        slots[i]["claim"]={"domain_sha256":original["domain_sha256"],"evidence_sha256":p.digest([PARENTS,row,input_]),
            "orientations":"both_signed_orientations","upper":str(upper),
            "through":[{"argument":x["argument"],"maximum":x["required"]} for x in original["axes"]]}
    out=traffic.evaluate(old,p,env,fees,cert,privacy,target)
    out["hkdf_hmac_testers"]=rows
    return out

def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("mode",choices=("plan","template","evaluate"));cli.add_argument("scenario",type=Path)
    cli.add_argument("--sources",type=Path,default=HERE.parents[1]);cli.add_argument("--fees",type=Path);cli.add_argument("--certificate",type=Path)
    cli.add_argument("--privacy",type=Path);cli.add_argument("--hkdf",type=Path);cli.add_argument("--target",default="1")
    a=cli.parse_args();root=a.sources.resolve();traffic,old,p=predecessor(root);env=p.environment(root,p.load_json(a.scenario));r=plan(p,env)
    if a.mode=="evaluate":
        load=lambda x:p.load_json(x) if x else None
        out=evaluate(traffic,old,p,env,load(a.fees),load(a.certificate),load(a.privacy),load(a.hkdf),a.target)
    else:out=r if a.mode=="plan" else template(r)
    print(json.dumps(out,indent=2,sort_keys=True))

if __name__=="__main__":main()
