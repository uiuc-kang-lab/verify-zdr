"""Apply the two proved zero handshake bounds to the original packet certificate."""
import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
PRICING="proof/packet-primitive-certificates/evidence.json"
PRICING_SHA="340bd50d5498d683e4c8a131ccd462d6c19175acf91d4100da6de2d019f75e84"
GAME="9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215"
CELLS={36:("time_37",132,"payload2_1","#c_init2resp_recv"),37:("time_38",136,"payload1_1","#c_config_initiator")}

def need(ok,message):
    if not ok:raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj)
    return obj

def pricing(root):
    path=root/PRICING
    need(sha(path)==PRICING_SHA,"different primitive certificate")
    record=json.loads(path.read_bytes())
    need(record["selected_game_sha256"]==GAME,"different signed packet process")
    for name,h in record["inputs_sha256"].items():
        need(sha(root/name)==h,"different certificate source "+name)
    return module("empty_handshake_prior",path.parent/"pricing.py")

def slots(sheet):
    need(sheet["game_sha256"]==GAME and len(sheet["leaves"])==38,"different signed frontier")
    for i,(alias,game,who,port) in CELLS.items():
        row=sheet["leaves"][i]
        expr=f"maxlength(game {game}: {who})"
        call=f"P_enc({alias}, 1, {expr})"
        need(row["leaf"]==i and row["primitive"]=="P_enc" and row["call"]==call and row["original_call"]==call
             and row["source_value"] is None and row["coefficient"]==2*sheet["counts"][port],"different encryption leaf")
        t,n,m=row["arguments"]
        need(t["argument"]==alias and t["kind"]=="time" and n=={"argument":"1","kind":"integer","value":1}
             and m["kind"]=="bytes" and m["argument"]==expr,"different oracle envelope")

def evaluate(p,env,fees=None,cert=None,target="1"):
    slots(env["sheet"])
    prior=p.evaluate(env,fees,cert,target)
    result=dict(prior); charges=[];saved=Fraction(0)
    source=env["source"]; assigned=source.assumptions(env["sheet"])
    for old,dst in zip(prior["leaf_charges"],assigned["bounds"],strict=True):
        item=dict(old);i=item["leaf"]
        need(i==dst["leaf"],"original coefficient alignment")
        if i in CELLS:
            if old["signed_leaf_upper"] is not None:
                saved+=old["weight"]*Fraction(old["signed_leaf_upper"])
            item.update(primitive_upper="0",signed_leaf_upper="0",justification="one encryption of the empty bitstring")
        dst["upper"]=item["signed_leaf_upper"]
        charges.append(item)
    app=source.evaluate(env["scenario"]["workload"],env["root"],assigned)
    missing=app["unresolved_active_leaves"]
    need(missing==[i for i in prior["unresolved_active_leaves"] if i not in CELLS],"changed another active leaf")
    intercept=Fraction(prior["conditional_guarded_intercept"])-saved
    goal=p.probability(target);room=goal-intercept;weights=app["unresolved_coefficient_sum"]
    guard=None if missing else min(Fraction(1),intercept)
    result.update(conditional_guarded_intercept=str(intercept),leaf_charges=charges,
        unresolved_active_leaves=missing,unresolved_coefficient_sum=weights,guarded_residual_to_target=str(room),
        common_missing_advantage_strict_upper=str(room/weights) if room>0 and weights else None,
        guarded_packet_upper=None if guard is None else str(guard),guarded_strict_target_certified=guard is not None and guard<goal,
        guarded_application=None if guard is None else app)
    if guard is not None:
        need(Fraction(app["known_upper_subtotal"])==intercept,"different signed sum")
    cuts=result["original_first_refusal_upper"]
    if cuts is not None:
        add=sum(map(Fraction,cuts))
        result["original_residual_to_target"]=str(room-add)
        if guard is not None:
            g=min(Fraction(1),guard+add)
            a=env["scenario"]["workload"]["application"];eps=(g*a["W"]).__floor__()
            guess=min(Fraction(1),Fraction(app["before_packet_numerator"]+a["A"]*a["B"]*eps,app["fair_guess_denominator"]))
            result.update(original_packet_upper=str(g),original_strict_target_certified=g<goal,
                          original_packet_allowance=eps,original_conditional_guess_upper=str(guess))
    result["proved_handshake_leaves"]=[36,37]
    result["empty_handshake_theorem_sha256"]=sha(HERE/"privacy.rs")
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario",type=Path);parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--fees",type=Path);parser.add_argument("--certificate",type=Path);parser.add_argument("--target",default="1")
    a=parser.parse_args();root=a.sources.resolve();p=pricing(root)
    env=p.environment(root,p.load_json(a.scenario))
    result=evaluate(p,env,p.load_json(a.fees) if a.fees else None,p.load_json(a.certificate) if a.certificate else None,a.target)
    print(json.dumps(result,sort_keys=True,indent=2))
if __name__=="__main__":main()
