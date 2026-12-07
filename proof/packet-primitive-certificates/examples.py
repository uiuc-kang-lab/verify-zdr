"""Synthetic certificates on the actual signed metered leaf profile."""
from copy import deepcopy
from fractions import Fraction as F
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import pricing as p

TARGET=F(1,2**80)
IDEAL=F(354,2**251)+F(6,2**256)+F(24,2**128)+F(156336,2**106)
NINE=p.BLIND+p.EXPOSED

def example(root):
    w=p.load_json(root/"proof/packet-resource-frontier/metered-example.json")
    subject=p.digest({"purpose":"pricing example only","observer":"one common public vote",
                      "arms":["example real initial population","example dummy initial population"]})
    scenario={"subject_sha256":subject,"time_unit":"example work units","workload":w}
    env=p.environment(root,scenario)
    missing=p.evaluate(env,None,None,str(TARGET))
    assert F(missing["conditional_guarded_intercept"])==IDEAL and missing["unresolved_coefficient_sum"]==114
    assert F(missing["guarded_residual_to_target"])==TARGET-IDEAL
    assert missing["guarded_application"] is missing["original_packet_upper"] is None

    _,rt=env["source"].modules(root)
    timed=deepcopy(scenario)
    timed["workload"]["runtime"]=rt.template(2,3,64,operation_upper="1",adversary_upper="20")
    env=p.environment(root,timed)
    costs=p.fees(env)
    costs["blind"]["basis"]="example block-zero pricing"
    costs["exposed"]["basis"]="example joint block pricing"
    costs["blind"]["rate_upper"]=dict.fromkeys(env["bw"].BASIS,0)
    costs["exposed"]["rates"]=dict.fromkeys(env["ew"].FEES,0)
    costs["blind"]["rate_upper"].update(mac_blocks=1,block_zero_calls=2,observer_resumes_and_length_checks="1/2")
    costs["exposed"]["rates"].update(mac=1,zero=2,stream="1/4",replay_return="1/8")
    plan=p.plan(env,costs); cert=p.blank(plan)
    for r, item in zip(plan["leaves"],cert["claims"]):
        through=[{"argument":axis["argument"],"maximum":"all_byte_lengths" if axis["required"] is None
                  else axis["required"]} for axis in r["axes"]]
        claim={"domain_sha256":r["domain_sha256"],"orientations":"both_signed_orientations",
               "through":through,"upper":str(F(r["leaf"]+1,2**96)),
               "evidence_sha256":p.digest(["hypothetical example",r["leaf"],through])}
        item["claim"]=claim
    priced=[next(r for r in plan["leaves"] if r["leaf"]==i) for i in NINE]
    nine=[{"leaf":r["leaf"],"coefficient":r["coefficient"],"oracle":r["primitive"],
           "through_queries":r["axes"][1]["required"],"total_time":r["axes"][0]["required"]} for r in priced]
    partial=deepcopy(cert)
    for r in partial["claims"]:
        if r["leaf"] not in NINE:r["claim"]=None
    nine_only=p.evaluate(env,costs,partial,str(TARGET))
    expected_nine=sum((F(r["coefficient"]*(r["leaf"]+1),2**96) for r in priced),F())
    assert F(nine_only["conditional_guarded_intercept"])==IDEAL+expected_nine
    assert nine_only["unresolved_coefficient_sum"]==84 and nine_only["guarded_packet_upper"] is None

    full=p.evaluate(env,costs,cert,str(TARGET))
    expected_complete=sum((F(r["coefficient"]*(r["leaf"]+1),2**96) for r in plan["leaves"]),IDEAL)
    assert F(full["guarded_packet_upper"])==expected_complete and expected_complete<TARGET
    assert full["guarded_strict_target_certified"] and full["original_packet_upper"] is None
    assert len(full["guarded_application"]["assignment"]["nums"])==38
    assert full["guarded_application"]["packet_allowance"]==0 and full["guarded_application"]["conditional_guess_upper"]=="1/2"
    cut={"real":{"domain_sha256":plan["first_refusal_domains"]["real"],"evidence_sha256":p.digest("example real first cut"),"total_weight":8,"first_refusal_weight_upper":1},
         "dummy":{"domain_sha256":plan["first_refusal_domains"]["dummy"],"evidence_sha256":p.digest("example dummy first cut"),"total_weight":48,"first_refusal_weight_upper":3}}
    cert["original_first_refusal"]=cut
    original=p.evaluate(env,costs,cert,str(TARGET))
    assert F(original["original_packet_upper"])==expected_complete+F(3,16)
    assert original["original_packet_allowance"]==196608 and original["original_conditional_guess_upper"]=="19/32"
    assert not original["original_strict_target_certified"]
    boundary=p.evaluate(env,costs,cert,str(expected_complete))
    assert not boundary["guarded_strict_target_certified"] and boundary["guarded_residual_to_target"]=="0"
    saturated=deepcopy(cert)
    next(x for x in saturated["claims"] if x["leaf"]==19)["claim"]["upper"]="1"
    sat=p.evaluate(env,costs,saturated,"1")
    assert sat["guarded_packet_upper"]=="1" and not sat["guarded_strict_target_certified"]
    assert next(r for r in sat["leaf_charges"] if r["leaf"]==19)["signed_leaf_upper"]=="1"
    def mutate(label,edit,why):
        bad=deepcopy(cert);rc=deepcopy(costs);edit(bad,rc)
        try:p.evaluate(env,rc,bad,str(TARGET))
        except ValueError as ex:
            assert why in str(ex),(label,str(ex))
        else:raise AssertionError("accepted "+label)
        return label
    def at(c,n):
        return next(x for x in c["claims"] if x["leaf"]==n)
    def axis(c,n,k,val):
        at(c,n)["claim"]["through"][k]["maximum"]=val
    controls=[]
    for label,edit,reason in [
        ("underprice_exposed_time",lambda c,_:axis(c,21,0,"203"),"insufficient coverage"),
        ("underprice_blind_time",lambda c,_:axis(c,24,0,200),"insufficient coverage"),
        ("skip_one_stream_block",lambda c,_:axis(c,19,1,258),"insufficient coverage"),
        ("price_blind_as_exposed",lambda c,_:at(c,0).update(primitive=p.BLOCK),"different leaf"),
        ("claim_from_another_leaf",lambda c,_:at(c,19).update(claim=deepcopy(at(c,21)["claim"])),"claim does not cover"),
        ("one_orientation_only",lambda c,_:at(c,0)["claim"].update(orientations="ordinary"),"both orientations"),
        ("cover_unresolved_length_with_64",lambda c,_:next(x for r in c["claims"] for x in r["claim"]["through"]
               if x["maximum"]=="all_byte_lengths").update(maximum=64),"finite claim on unresolved"),
        ("take_credit_for_short_nonpacket_time",lambda c,_:axis(c,1,0,0),"insufficient coverage"),
        ("duplicate_signed_leaf",lambda c,_:c["claims"].append(c["claims"][0]),"duplicate or extra"),
        ("change_time_unit",lambda c,rc:rc["exposed"].update(unit="cycles"),"different time units"),
        ("reuse_subject_scope",lambda c,_:c.update(domain_sha256="0"*64),"different subject"),
        ("boolean_upper",lambda c,_:at(c,0)["claim"].update(upper=True),"rational string"),
        ("boolean_query_cap",lambda c,_:axis(c,0,1,True),"natural number"),
        ("drop_other_arm_refusal",lambda c,_:c["original_first_refusal"].pop("dummy"),"unexpected fields"),
        ("swap_first_refusal_arms",lambda c,_:c["original_first_refusal"].update(real=deepcopy(c["original_first_refusal"]["dummy"])),"different arm"),
        ("empty_original_population",lambda c,_:c["original_first_refusal"]["dummy"].update(total_weight=0),"first-refusal mass"),
    ]:
        controls.append(mutate(label,edit,reason))
    bare=p.plan(env,None)
    unpriced=p.blank(bare)
    row=next(r for r in bare["leaves"] if r["leaf"]==19)
    claim=deepcopy(at(cert,19)["claim"]);claim["domain_sha256"]=row["domain_sha256"]
    at(unpriced,19)["claim"]=claim
    try:p.evaluate(env,None,unpriced,str(TARGET))
    except ValueError as e:assert "finite claim on unresolved time_17 + tester" in str(e)
    else:raise AssertionError("unpriced wrapper became free")
    controls.append("missing_wrapper_price")
    with TemporaryDirectory() as d:
        for name,payload in [("duplicate_json_key",'{"upper":"1","upper":"0"}'),("inexact_json_number",'{"upper":0.25}')]:
            path=Path(d)/"invalid.json";path.write_text(payload)
            try:p.load_json(path)
            except ValueError:controls.append(name)
            else:raise AssertionError("accepted "+name)
    summary={"input_scope_sha256":timed["subject_sha256"],"nine":nine,"empty_estimate":{"guarded_intercept":str(IDEAL),
        "strict_room":str(TARGET-IDEAL),"missing_coefficient":114},"nine_only":{"guarded_intercept":str(IDEAL+expected_nine),
        "missing_coefficient":84},"complete_example":{"guarded":str(expected_complete),"target":"1/"+str(2**80),
        "guarded_allowance":0,"unguarded_before_cut_evidence":full["original_packet_upper"],
        "original_cut_bounds":original["original_first_refusal_upper"],"original":original["original_packet_upper"],
        "original_allowance":original["original_packet_allowance"],"original_guess_upper":original["original_conditional_guess_upper"],
        "assigned_leaf_count":len(full["guarded_application"]["assignment"]["nums"])},
        "controls":sorted(controls)}
    return summary,timed,costs,cert

def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output_directory",type=Path);parser.add_argument("--sources",type=Path,default=p.HERE.parents[1])
    a=parser.parse_args();summary,scenario,rates,cert=example(a.sources.resolve())
    a.output_directory.mkdir(exist_ok=True,parents=True)
    for name,doc in (("scenario",scenario),("rates",rates),("certificate",cert),("summary",summary)):
        (a.output_directory/(name+".json")).write_text(json.dumps(doc,indent=2,sort_keys=True)+"\n")

if __name__=="__main__":main()
