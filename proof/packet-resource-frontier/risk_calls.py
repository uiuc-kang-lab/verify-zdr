"""Calculate per-call expenses and an exact application security target from the selected signed game."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm, prod
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
APPLICATION_RECEIPT="ff6a0946417dcdedeabf57fc55a46ab73cece210a1b55745d71549a1eb4cb66e"
MODES=("schedule","declared","population")
def require(ok,text):
    if not ok:raise ValueError(text)
def natural(x,name):
    require(type(x) is int and x>=0,"expected a natural number for "+name)
    return x
def fields(x,keys,name):
    require(type(x) is dict and set(x)==set(keys),"different "+name+" fields")
def read(p):
    def dictionary(kv):
        result={}
        for k,v in kv:
            require(k not in result,"duplicate JSON key "+k)
            result[k]=v
        return result
    return json.loads(Path(p).read_bytes(),object_pairs_hook=dictionary)
def modules(root):
    sys.path.insert(0,str(root/"proof/noise-packets"))
    import packet_advantage_inputs as risk
    import packet_runtime_envelope as rt
    return risk,rt
def ratio(x,risk):return risk.ratio(x)
def key(x,risk):return risk.digest(x)

def game_values(root,risk,game):
    def locked(relative,pin):
        raw=(root/relative).read_bytes()
        require(sha256(raw).hexdigest()==pin,"changed selected receipt "+relative)
        return json.loads(raw)
    app=locked("proof/issuer-packet-application-bound/evidence.json",APPLICATION_RECEIPT)
    carrier=locked("proof/noise-packets/packet_hash_carrier_evidence.json",
                   "b5a821e13ec889b0ce2cda568994f7a41daeecbaf5754bb96e527b008c681a7b")
    parent="proof/noise-packets/packet_exponent_law_evidence.json"
    scalar=locked(parent,carrier["parents_sha256"][parent])
    require(game==app["selected_game_sha256"]==carrier["game_sha256"]==scalar["game_sha256"],"different signed game")
    return {**{n:ratio(x,risk) for n,x in scalar["conditional_upper"].items()},
            risk.RECIPROCAL:Fraction(1,int(carrier["carrier_cardinality"]))}

def workload(w,risk):
    fields(w,("budget","basis","application","runtime","lengths"),"workload")
    budget=w["budget"];fields(budget,("epochs","attempts","commands"),"budget")
    args=budget["epochs"],budget["attempts"],budget["commands"]
    require(args[2] is not None,"the original packet instance needs a finite command horizon")
    domain,calls,terms=risk.scope(*args)
    require((len(calls),len(terms),len(domain["time_aliases"]))==(38,45,35),"changed signed expression dimensions")
    machine=risk.resources.specialize(*args)
    names=list(risk.COUNTS[:7]);setup=set(risk.resources.SETUP)
    maxima={name:domain["outer_resource_caps"][name] for name in names}
    app=w["application"];fields(app,("A","B","W","dL","dR","left_limit","right_limit","target_correct"),"application")
    for name in ("A","B","W","dL","dR","left_limit","right_limit"):natural(app[name],name)
    require(min(app[n] for n in ("A","B","W"))>0,"positive population weights required")
    goal=ratio(app["target_correct"],risk)
    require(Fraction(1,2)<=goal<=1,"target correct probability must be between 1/2 and 1")
    basis=w["basis"]
    require(type(basis) is dict and basis.get("mode") in MODES,"unknown traffic count basis")
    mode=basis["mode"]
    if mode=="schedule":fields(basis,("mode",),"schedule basis")
    elif mode=="declared":
        fields(basis,("mode","caps"),"declared basis");fields(basis["caps"],names,"traffic cap")
        for name in names:
            n=natural(basis["caps"][name],name)
            require(n<=maxima[name],"per-port cap exceeds the selected schedule");maxima[name]=n
    else:
        fields(basis,("mode","real","dummy"),"complete positive-support game log basis")
        cap=dict.fromkeys(names,0)
        for arm in ("real","dummy"):
            rows=basis[arm];require(isinstance(rows,list),"expected complete game log rows")
            mass=0
            for row in rows:
                fields(row,("calls","weight"),"game log row");m=natural(row["weight"],"row weight");log=row["calls"]
                require(isinstance(log,list),"expected forwarded call sequence")
                counts=Counter();total=0
                for call in log:
                    fields(call,("port","context","session"),"addressed call")
                    name=call["port"];require(isinstance(name,str) and (name in setup or "#"+name in maxima),"unknown forwarded port")
                    context=natural(call["context"],"call context");session=natural(call["session"],"call session")
                    if m:
                        require(context<domain["outer_resource_caps"]["n_C"] and session<domain["outer_resource_caps"]["n_S"],
                                "address outside predeclared reduction replication indices")
                    counts[name]+=1;total+=1
                if m:
                    require(total<=args[2],"positive row exceeds the complete command horizon")
                    for ch,hi in machine["setup_caps"].items():require(counts[ch]<=hi,"excess setup forwards")
                    for name,hi in maxima.items():
                        require(counts[name[1:]]<=hi,"positive row exceeds machine cap")
                        cap[name]=max(cap[name],counts[name[1:]])
                mass+=m
            require(mass==app["W"],"incomplete normalized "+arm+" game population")
        maxima=cap
    caps=[maxima[n] if n in maxima else domain["outer_resource_caps"][n] for n in risk.COUNTS]
    weights=[0]*len(calls)
    for coeff,powers,j in terms:weights[j]+=coeff*prod(caps[i]**exp for i,exp in powers)
    return args,domain,calls,weights,caps

def arguments(call):
    if "(" not in call:return []
    body=call[call.index("(")+1:-1];out=[];start=0;depth=0
    for i,ch in enumerate(body):
        if ch=="(":depth+=1
        elif ch==")":depth-=1
        elif ch=="," and not depth:out.append(body[start:i].strip());start=i+1
    require(depth==0,"unbalanced primitive call")
    out.append(body[start:].strip());return out

def time_bounds(document,rt,risk,args,caps):
    if document is None:return None
    # Validate operation names, their signed intervals and the original program domain first.
    original=rt.evaluate(document)
    require(document["domain"]["budget"]=={"epochs":args[0],"attempts":args[1],"public_commands":args[2]},
            "runtime costs belong to another packet program")
    dom,aliases=rt.domain(*args)
    costs={name:(ratio(v["lower"],risk),ratio(v["upper"],risk)) for name,v in document["operation_cost"].items()}
    out={}
    for alias,terms in aliases.items():
        val=Fraction()
        for polynomial,tree in terms:
            n=rt.polynomial_value(polynomial,caps)
            low,high=rt.cost_range(tree,costs,dom["outer_resource_caps"]["n_M"])
            val+=n*(low if n<0 else high)
        out[alias]=str(max(0,val))
        require(Fraction(out[alias])<=Fraction(original["runtime_upper"][alias]),"narrowed runtime exceeds original domain")
    return out

def template(w,root):
    risk,rt=modules(root);args,domain,calls,coeff,caps=workload(w,risk)
    times=time_bounds(w["runtime"],rt,risk,args,caps)
    lengths=w["lengths"];require(isinstance(lengths,dict),"expected maxima for printed length terms")
    slots={a for c in calls for a in arguments(c) if a.startswith("maxlength(")}
    require(set(lengths)<=slots,"unknown symbolic message length")
    for name,num in lengths.items():natural(num,name)
    token={"game":domain["game_sha256"],"signed_resource_domain":domain,"caps":caps,"runtime_inputs":w["runtime"],"lengths":lengths}
    scope=key(token,risk);rows=[];game_risks=game_values(root,risk,domain["game_sha256"])
    for i,(call,coefficient) in enumerate(zip(domain["primitive_calls"],coeff)):
        name=call.split("(",1)[0];coords=[]
        for arg in arguments(call):
            if re.fullmatch(r"time_[0-9]+",arg):
                coord={"kind":"time","upper":None if times is None else times[arg]}
            elif re.fullmatch(r"\d+(?: \+ \d+)*",arg):coord={"kind":"integer","value":sum(map(int,arg.split(" + ")))}
            elif arg=="length(empty_bitstring)":coord={"kind":"bytes","upper":0}
            elif arg=="length(hashoutput_to_bitstring)":coord={"kind":"bytes","upper":32}
            elif arg=="-inf":coord={"kind":"absent"}
            elif arg in slots:coord={"kind":"bytes","upper":lengths.get(arg)}
            elif arg=="Z_t":coord={"kind":"clamped_exponent"}
            else:raise ValueError("unsupported primitive argument "+arg)
            coords.append({"argument":arg,**coord})
        known=game_risks.get(name)
        rows.append({"leaf":i,"primitive":name,"call":call,"original_call":calls[i],"coefficient":coefficient,"arguments":coords,
                "scope_sha256":key([scope,i,call,coords],risk),"source_value":None if known is None else str(known)})
    return {"schema":"fv-zdr-packet-resource-frontier-v1","game_sha256":domain["game_sha256"],"application_receipt_sha256":APPLICATION_RECEIPT,"scope_sha256":scope,
            "counts":dict(zip(risk.COUNTS,caps)),"basis":w["basis"]["mode"],"runtime_upper":times,"leaves":rows}

def assumptions(sheet):
    return {"scope_sha256":sheet["scope_sha256"],"bounds":[{"leaf":r["leaf"],"scope_sha256":r["scope_sha256"],
            "needed_for_numeric":r["coefficient"]>0,"upper":None} for r in sheet["leaves"] if r["source_value"] is None]}

def evaluate(w,root,certificate=None):
    risk,_=modules(root);sheet=template(w,root);expected=assumptions(sheet)
    cert=expected if certificate is None else certificate;fields(cert,("scope_sha256","bounds"),"primitive certificate")
    require(cert["scope_sha256"]==expected["scope_sha256"],"certificate domain differs")
    require(isinstance(cert["bounds"],list),"expected ordered leaf bounds")
    require(len(cert["bounds"])==len(expected["bounds"]),"missing or duplicate active primitive")
    supplied={}
    for row,exp in zip(cert["bounds"],expected["bounds"]):
        fields(row,exp,"per-call estimate");i=row["leaf"]
        require(type(i) is int and i==exp["leaf"] and row["scope_sha256"]==exp["scope_sha256"] and row["needed_for_numeric"] is exp["needed_for_numeric"],"altered primitive call scope or order")
        if row["upper"] is not None:supplied[i]=ratio(row["upper"],risk)
    known=Fraction();unknown=0;families=Counter();parts=Counter();missing=[];values=[]
    for r in sheet["leaves"]:
        k=r["coefficient"];name=r["primitive"];families[name]+=k
        val=Fraction(r["source_value"]) if r["source_value"] is not None else supplied.get(r["leaf"])
        if val is None and k:unknown+=k;missing.append(r["leaf"])
        elif val is not None:known+=k*val;parts[name]+=k*val
        # Coefficient zero needs no estimate to compute this envelope. Packet certified
        # still requires an actual valid assignment; document this distinction in the output.
        values.append(val)
    app=w["application"];a,b,m=app["A"],app["B"],app["W"];unit=a*b;den=2*unit*m
    base=unit*m+b*app["dL"]+a*app["dR"]+unit*(app["left_limit"]+app["right_limit"])
    goal=ratio(app["target_correct"],risk);k=(goal*den-base)//unit
    threshold=None if k<0 or k>=m else Fraction(k+1,m)
    room=None if threshold is None else threshold-known
    status=("already_trivial" if goal==1 else "outer_terms_exceed_target" if k<0 else
            "all_packet_allowances_fit" if k>=m else "known_estimates_exceed_budget" if room<=0 else
            "unresolved_estimates" if unknown else "fits")
    result={"selected_game_sha256":sheet["game_sha256"],"application_receipt_sha256":APPLICATION_RECEIPT,
            "deployment_laws_and_estimates_verified":False,"domain_sha256":sheet["scope_sha256"],"counts":sheet["counts"],"count_basis":sheet["basis"],
            "primitive_coefficients":dict(sorted(families.items())),"known_contributions":{n:str(v) for n,v in sorted(parts.items())},
            "known_upper_subtotal":str(known),"unresolved_active_leaves":missing,"unresolved_coefficient_sum":unknown,
            "target_correct":str(goal),"application_weight":m,"fair_guess_denominator":den,"before_packet_numerator":base,
            "permitted_packet_tickets_before_clipping":k,"signed_sum_strict_upper":None if threshold is None else str(threshold),
            "unresolved_sum_strict_upper":None if room is None else str(room),
            "common_unresolved_risk_strict_upper":str(room/unknown) if room is not None and room>0 and unknown else None,
            "status":status,"packet_allowance":None,"conditional_guess_upper":None,"assignment":None}
    if not missing:
        eps=min(m,(m*known).__floor__());result.update(packet_allowance=eps,conditional_guess_upper=str(min(Fraction(1),Fraction(base+unit*eps,den))))
        if all(v is not None for v in values):
            common=lcm(*(v.denominator for v in values));result["assignment"]={"counts":list(sheet["counts"].values()),
                "den":common,"nums":[int(v*common) for v in values]}
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("mode",choices=("inspect","assumptions","evaluate"))
    ap.add_argument("workload",type=Path);ap.add_argument("--assumptions",type=Path);ap.add_argument("--sources",type=Path,default=HERE.parents[1])
    a=ap.parse_args();w=read(a.workload);root=a.sources.resolve()
    if a.mode=="evaluate":out=evaluate(w,root,read(a.assumptions) if a.assumptions else None)
    else:
        require(a.assumptions is None,"use --assumptions with evaluate");out=template(w,root)
        if a.mode=="assumptions":out=assumptions(out)
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=="__main__":main()
