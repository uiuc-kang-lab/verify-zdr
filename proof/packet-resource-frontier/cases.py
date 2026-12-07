"""Two worked calculations, exact source crossings and fail-closed input experiments."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import json
import re
from risk_calls import modules,template,assumptions,evaluate,require

METER="proof/packet-schedule-resources/evidence.json"
MIDDLE="proof/ideal-attestation/middle_packet_reduction_evidence.json"
def environment(epochs,attempts,horizon,w,goal,source):
    return {"budget":{"epochs":epochs,"attempts":attempts,"commands":horizon},"basis":source,
            "application":{"A":w,"B":w,"W":w,"dL":0,"dR":0,"left_limit":0,"right_limit":0,"target_correct":goal},
            "runtime":None,"lengths":{}}
def load_capture(lines,risk):
    lookup={v[0]:k for k,v in risk.resources.PORTS.items()}|{v:k for k,v in risk.resources.SETUP.items()}
    populations={};votes={}
    for line in lines:
        n,bit,weight,yes,path=line.split("|");k=int(n);arm="dummy" if bit=="1" else "real"
        key=k,arm;w=int(weight);p=int(yes);require(bit in ("0","1") and 0<=p<=w,"malformed ordinary fixture result")
        calls=[]
        for step in (path.split(",") if path else []):
            ch,s,t=step.split("/");calls.append({"port":lookup[ch],"context":int(s),"session":int(t)})
        populations.setdefault(key,[]).append({"weight":w,"calls":calls})
        votes[key]=votes.get(key,0)+p
    for n in (0,4,6):
        for arm in ("real","dummy"):
            require(sum(r["weight"] for r in populations[n,arm])==12*(2**n),"missing original weighted game ticket")
    require((votes[6,"real"],votes[6,"dummy"])==(512,256),"original signed fixture votes differ")
    require(len(populations[4,"real"])>1 and len(populations[4,"dummy"])>1,"lost early branch")
    return populations,votes

def vectors(root,lines):
    risk,rt=modules(root);pops,votes=load_capture(lines,risk)
    issuer_root="proof/issuer-packet-application-bound/evidence.json"
    application=json.loads((root/issuer_root).read_bytes())
    require(application["selected_game_sha256"]==risk.resources.underlying()["game_sha256"],"different joint application game")
    middle=json.loads((root/MIDDLE).read_bytes())
    sample=environment(1,1,6,768,"2/3",{"mode":"population","real":pops[6,"real"],"dummy":pops[6,"dummy"]})
    s=template(sample,root);missing=evaluate(sample,root)
    require(missing["unresolved_coefficient_sum"]==28 and missing["common_unresolved_risk_strict_upper"]=="257/21504",
            "unexpected finite hash budget")
    known=assumptions(s)
    for opt in known["bounds"]:
        opt["upper"]="1/6" if s["leaves"][opt["leaf"]]["call"]=="P_hash(time_13)" else "0"
    valued=evaluate(sample,root,known)
    require(valued["packet_allowance"]==middle["illustrative_fixture_allowance"]["allowance"]==256,"floor differs")
    require(valued["conditional_guess_upper"]=="2/3" and valued["assignment"] is not None,"missing original assignment")
    # Source hypotheses are conditional game sampler values. Uncharged fixed
    # terms still carry their true values in the emitted common-denominator assignment.
    native=json.loads((root/METER).read_bytes())["native_vectors"]
    m=re.fullmatch(r"complete (\[[0-9,]+\]); failed-finish (\[[0-9,]+\]); quota-stop (\[[0-9,]+\]); command-stop (\[[0-9,]+\])",native)
    require(m is not None,"different native meter fixture families")
    completed=json.loads(m[1]);failure=json.loads(m[2]);require(completed==[1,1,1,1,3,2,1] and failure==[0,0,0,0,3,2,1],"changed metered fixture")
    # Horizon 64, W=2^20 and neutral outer terms are conditional sensitivity choices.
    # The fixture measured the counts above; it did not measure these application parameters.
    cap=dict(zip(risk.COUNTS[:7],completed))
    candidate=environment(2,3,64,2**20,"1/2",{"mode":"declared","caps":cap})
    candidate["runtime"]=rt.template(2,3,64,operation_upper="1",adversary_upper="20")
    sheet=template(candidate,root);report=evaluate(candidate,root)
    families=report["primitive_coefficients"]
    require(families=={"Pcoll1rand":338,"Pcoll2rand":16,"1/|hashoutput_t|":6,"Pprf":26,"P_hash":28,
                      "P_encctxt":30,"P_enc":18,"pPRF_ODH":12},"different original output polynomial")
    K=Fraction(354,2**251)+Fraction(6,2**256)
    require(Fraction(report["known_upper_subtotal"])==K and report["unresolved_coefficient_sum"]==114,"known terms differ")
    require(Fraction(report["common_unresolved_risk_strict_upper"])==(Fraction(1,2**20)-K)/114,"different breakpoint")
    # Demonstrate that per-call bounds really refine a uniform family assignment.
    first=next(r for r in sheet["leaves"] if r["call"]=="Pprf(time_15, 1)")
    cert=assumptions(sheet)
    for c in cert["bounds"]:c["upper"]="1/1000" if c["leaf"]==first["leaf"] else "0"
    split=evaluate(candidate,root,cert)
    require(Fraction(split["known_contributions"]["Pprf"])==Fraction(2,1000),"distinct PRF calls conflated")
    times=sheet["runtime_upper"]
    ex={"metered_traffic":{"native_counts":completed,"failed_finish_counts":failure,"source_horizons":[2,3],
            "conditional_application":{"horizon":64,"W":2**20,"goal":"1/2","outer_discrepancies_and_limits":0},
            "unit_cost_sensitivity":{"adversary_upper":20,"operation_upper":1,
                                    "alias_caps":{k:times[k] for k in ("time_1","time_15","time_37")}},
            "leaf_coefficients":[r["coefficient"] for r in sheet["leaves"]],
            "primitive_coefficients":families,"known_contributions":report["known_contributions"],
            "known_upper_subtotal":str(K),"unresolved":114,"each_unknown_strict_upper":report["common_unresolved_risk_strict_upper"],
            "split_prf_example":split["known_contributions"]["Pprf"]},
        "original_packet_driver":{"law_by_horizon":{str(n):{arm:pops[n,arm] for arm in ("real","dummy")} for n in (0,4,6)},
             "votes":[votes[6,"real"],votes[6,"dummy"]],"weight":768,"counts":list(missing["counts"].values()),
             "unknown_hash_coefficient":28,"each_hash_strict_upper":missing["common_unresolved_risk_strict_upper"],
             "illustrative_filled_allowance":valued["packet_allowance"],"illustrative_guess_bound":valued["conditional_guess_upper"]}}
    tests={}
    def rejects(name,f):
        try:f()
        except ValueError as e:tests[name]=str(e)
        else:raise ValueError("accepted prohibited input "+name)
    drop=deepcopy(sample);drop["basis"]["dummy"].pop();rejects("missing_dummy_mass",lambda:evaluate(drop,root))
    drop=deepcopy(sample);drop["basis"]["real"][0]["weight"]=True;rejects("boolean_weight",lambda:evaluate(drop,root))
    drop=deepcopy(sample);drop["basis"]["real"][0]["calls"][0]["port"]="Outcome::Silent";rejects("result_in_place_of_forward",lambda:evaluate(drop,root))
    drop=deepcopy(known);drop["bounds"][0]["leaf"]=False;rejects("coercive_leaf_id",lambda:evaluate(sample,root,drop))
    drop=deepcopy(known);drop["bounds"][0]["scope_sha256"]=known["bounds"][1]["scope_sha256"];rejects("swapped_primitive_certificates",lambda:evaluate(sample,root,drop))
    shrink=deepcopy(candidate);shrink["basis"]["caps"][risk.COUNTS[4]]=2;rejects("different_resource_domain",lambda:evaluate(shrink,root,cert))
    shrink=deepcopy(candidate);shrink["lengths"]["maxlength(game 4000: bogus)"]=10;rejects("unknown_game_length",lambda:evaluate(shrink,root,cert))
    boundary=deepcopy(known)
    for c in boundary["bounds"]:c["upper"]="257/21504" if s["leaves"][c["leaf"]]["primitive"]=="P_hash" else "0"
    at=evaluate(sample,root,boundary);require(at["packet_allowance"]==257 and at["status"]=="known_estimates_exceed_budget","inclusive risk threshold")
    return ex,tests
