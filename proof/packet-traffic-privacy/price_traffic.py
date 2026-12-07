"""Price the two signed traffic privacy terms using four timed ChaCha PRF testers."""
import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
GAME = "9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
PARENTS = {
    "packet-empty-handshake-privacy": "f688b80a329868164762346e0712a14d41cbe68fb95bb5df98cb866456a00588",
    "packet-exposed-tester-work": "7df90828e48211d3cd603eade50e702f1447f0ead4350ced65e1bc86f93650be",
    "packet-uniform-size-guard": "18ec66930e6e171eb239b65fc90358cb12a3b3bca15e065762a01ff530ea00a0",
}
ROWS = {34: (122,"plaintext_4","time_35","request_send"),35: (127,"plaintext_7","time_36","response_send")}
AD_MAX = 2**64-1
DOMAIN = "RFC8439-all-supported-AD-or-public-equal-domain-rejection"
PRF = "ChaCha20-IETF-full-block-vs-random"

def need(test, reason):
    if not test:
        raise ValueError(reason)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def module(name, path):
    spec = importlib.util.spec_from_file_location(name,path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def parents(root):
    rec = {}
    for name,pin in PARENTS.items():
        path = root/"proof"/name/"evidence.json"
        need(sha(path)==pin, "changed parent "+name)
        rec[name] = json.loads(path.read_bytes())
        need(rec[name]["selected_game_sha256"]==GAME, "different signed game")
        for file,digest in rec[name]["inputs_sha256"].items():
            need(sha(root/file)==digest,"changed input "+file)
    return rec

def work(n,ad):
    return {"full_block_queries":1+(n+63)//64,"poly1305_blocks":1+(n+15)//16+(ad+15)//16,
            "mac_input_bytes":n+ad,"payload_bytes":n,"wire_bytes":n+16}

def plan(p,env):
    rec=parents(env["root"])
    sheet=env["sheet"]
    need(sheet["game_sha256"]==GAME and sheet["counts"]["n_M"]==1,"requires one encryption slot per local key")
    output=[]
    for i,(g,binder,alias,channel) in ROWS.items():
        r=sheet["leaves"][i]
        expr=f"maxlength(game {g}: {binder})"
        need(r["leaf"]==i and r["primitive"]=="P_enc" and r["source_value"] is None
             and r["original_call"]==f"P_enc({alias}, n_M, {expr})" and r["call"]==f"P_enc({alias}, 1, {expr})"
             and r["coefficient"]==2*sheet["counts"]["#c_init2resp_recv"], "changed signed traffic cell")
        t,count,m=r["arguments"]
        need(t["kind"]=="time" and t["argument"]==alias and count=={"argument":"1","kind":"integer","value":1}
             and m["kind"]=="bytes" and m["argument"]==expr, "different signed axes")
        cap=rec["packet-uniform-size-guard"]["ranges"][channel][1]
        if m["upper"] is not None:
            cap=min(cap,p.natural(m["upper"]))
        row={"leaf":i,"call":r["original_call"],"weight":r["coefficient"],"time_alias":alias,"signed_time_upper":t["upper"],
             "plaintext_upper":cap,"generic_ad_upper":AD_MAX,"concrete_sender_work":work(cap,0),
             "generic_test_work":work(cap,AD_MAX),"primitive":PRF,"generic_domain":DOMAIN}
        row["domain_sha256"]=p.digest([PARENTS,env["domain"],r["scope_sha256"],row])
        output.append(row)
    return output

def blank(plan):
    return [{"leaf":r["leaf"],"domain_sha256":r["domain_sha256"],"claims":None} for r in plan]

def transfer(p,env,r,cell):
    p.fields(cell,("leaf","domain_sha256","claims"))
    need(type(cell["leaf"]) is int and cell["leaf"]==r["leaf"] and cell["domain_sha256"]==r["domain_sha256"],"different privacy leaf or workload")
    if cell["claims"] is None:
        return None
    claims=cell["claims"]
    p.fields(claims,("interpretation_sha256","ad_scope","raw","zero"))
    p.identifier(claims["interpretation_sha256"])
    need(claims["ad_scope"]==DOMAIN,"finite AD claim cannot price generic P_enc")
    need(r["signed_time_upper"] is not None,"signed time remains unresolved")
    total=Fraction(0)
    for side in ("raw","zero"):
        cap=claims[side]
        p.fields(cap,("subject_sha256","primitive","mode","both_directions","unit","work_evidence_sha256","overhead_upper",
                      "prf_evidence_sha256","through_time","through_queries","upper"))
        need(cap["primitive"]==PRF and cap["mode"]==side and cap["both_directions"] is True
             and cap["unit"]==env["scenario"]["time_unit"]
             and cap["subject_sha256"]==r["domain_sha256"],"different tester subject, time unit or orientation")
        p.identifier(cap["work_evidence_sha256"]);p.identifier(cap["prf_evidence_sha256"])
        t=p.rational(r["signed_time_upper"])+p.rational(cap["overhead_upper"])
        need(p.rational(cap["through_time"])>=t,"insufficient signed time plus complete tester overhead")
        need(p.natural(cap["through_queries"])>=r["generic_test_work"]["full_block_queries"],"too few full-block queries")
        total+=p.probability(cap["upper"])
    return min(Fraction(1),total)

def evaluate(up,p,env,costs=None,cert=None,privacy=None,target="1"):
    rows=plan(p,env); covers=blank(rows) if privacy is None else privacy
    need(type(covers) is list and len(covers)==2,"expected two signed traffic cells")
    prev=up.evaluate(p,env,costs,cert,target)
    assignment=env["source"].assumptions(env["sheet"])
    out=deepcopy(prev)
    delta=Fraction(0)
    for r,c in zip(rows,covers,strict=True):
        i=r["leaf"];upper=transfer(p,env,r,c)
        if upper is None:continue
        old=next(x for x in out["leaf_charges"] if x["leaf"]==i)
        if old["signed_leaf_upper"] is not None:
            earlier=Fraction(old["signed_leaf_upper"])
            if earlier<=upper:continue
            delta-=r["weight"]*earlier
        delta+=r["weight"]*upper
        old.update(primitive_upper=str(upper),signed_leaf_upper=str(upper),justification="two one-key full-block PRF testers")
    for x,dst in zip(out["leaf_charges"],assignment["bounds"],strict=True):
        need(x["leaf"]==dst["leaf"],"different original assignment ordering")
        dst["upper"]=x["signed_leaf_upper"]
    app=env["source"].evaluate(env["scenario"]["workload"],env["root"],assignment)
    subtotal=Fraction(prev["conditional_guarded_intercept"])+delta
    missing=app["unresolved_active_leaves"];weight=app["unresolved_coefficient_sum"]
    goal=p.probability(target);room=goal-subtotal
    upper=None if missing else min(Fraction(1),subtotal)
    cuts=prev["original_first_refusal_upper"]
    out.update(conditional_guarded_intercept=str(subtotal),unresolved_active_leaves=missing,unresolved_coefficient_sum=weight,
        guarded_residual_to_target=str(room),common_missing_advantage_strict_upper=str(room/weight) if room>0 and weight else None,
        guarded_packet_upper=str(upper) if upper is not None else None,guarded_application=app if upper is not None else None,
        guarded_strict_target_certified=upper is not None and upper<goal,traffic_privacy_testers=rows)
    if upper is not None:
        need(Fraction(app["known_upper_subtotal"])==subtotal,"signed expression disagrees")
    if cuts is not None:
        refusal=sum(map(Fraction,cuts));out["original_residual_to_target"]=str(room-refusal)
        if upper is not None:
            g=min(Fraction(1),upper+refusal)
            a=env["scenario"]["workload"]["application"];eps=(g*a["W"]).__floor__()
            guess=min(Fraction(1),Fraction(app["before_packet_numerator"]+a["A"]*a["B"]*eps,app["fair_guess_denominator"]))
            out.update(original_packet_upper=str(g),original_strict_target_certified=g<goal,original_packet_allowance=eps,
                       original_conditional_guess_upper=str(guess))
    return out

def predecessor(root):
    parents(root)
    u=module("traffic_empty_pricing",root/"proof/packet-empty-handshake-privacy/price.py")
    return u,u.pricing(root)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("mode",choices=("plan","template","evaluate"));a.add_argument("scenario",type=Path)
    a.add_argument("--sources",type=Path,default=HERE.parents[1]);a.add_argument("--fees",type=Path)
    a.add_argument("--certificate",type=Path);a.add_argument("--privacy",type=Path);a.add_argument("--target",default="1")
    args=a.parse_args();root=args.sources.resolve();up,p=predecessor(root)
    env=p.environment(root,p.load_json(args.scenario));rows=plan(p,env)
    if args.mode=="plan":result=rows
    elif args.mode=="template":result=blank(rows)
    else:
        load=lambda x:p.load_json(x) if x else None
        result=evaluate(up,p,env,load(args.fees),load(args.certificate),load(args.privacy),args.target)
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=="__main__":main()
