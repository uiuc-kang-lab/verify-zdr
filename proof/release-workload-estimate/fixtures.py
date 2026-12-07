"""Finite integration cases; all weights and primitive prices here are test inputs."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import application_workload as e
from population import TRAFFIC

def fixture(profile):
    h={"epochs":2,"attempts":3,"setup_limit":1,"suffix_rounds":12,"bits_per_round":0}
    def tick(phase,port=None,n=None):
        return {"event":"tick","phase":phase,"wire":None if port is None else
                {"port":port,"context":0,"session":0,"argument_bytes":n}}
    def begin(i):return {"event":"begin","attempt":i}
    def end(i):return {"event":"return","attempt":i,"outcome":"rejected"}
    def check(i,n):return {"event":"certificate","attempt":i,"bytes":n}
    # Fresh acquisition's exact seven setup commands, followed by the role
    # operations from the selected common-guard fixture. Feedback has no wire.
    setup=[tick("setup",p) for p in ("c_start",None,None,"c_new_context",None,"c_public_prologue",None)]
    def row(name,m,actions,native):
        suffix=[tick("suffix")]
        for port,n in actions:
            suffix.append(tick("suffix",port,n))
            if port in (TRAFFIC[0],TRAFFIC[1],TRAFFIC[2],TRAFFIC[4]):
                suffix.append(tick("suffix"))
        return {"id":name,"weight":m,"events":setup+native+suffix}
    good=[(TRAFFIC[i],n) for i,n in ((4,16),(0,None),(1,16),(2,9),(3,26),(5,25),(6,10))]
    bad=deepcopy(good);bad[3]=(TRAFFIC[2],8);bad[-1]=(TRAFFIC[6],61451)
    observed=[begin(3),check(3,900),begin(9),end(3),check(9,100)]
    def pop(m):
        return [row("cut",m,bad,observed),row("kept",16-m,good,[begin(0),end(0)])]
    arm={"setup":{"scale":1,"public_first":0,"residual":0},"rounds":[{"public":0,"private":0} for _ in range(12)]}
    return {"profile":profile,"association":{k:e.digest(["illustrative only",k]) for k in e.ASSOCIATIONS},
            "time_unit":"fixture unit","populations":{"real":pop(2),"dummy":pop(3)},
            "application":{"horizon":h,"prefix":{"total":16,"matched_open":12,"bad":1},
                           "arms":{"left":deepcopy(arm),"right":deepcopy(arm)}},
            "runtime":None,"lengths":{},"registry":{"registry_game_resource_correspondence":e.digest("illustrative registry caps only"),"handle_issue_caps":[1,2],"total_sign_cap":2,"other_verifies":1,
                "other_raw_bytes":100,"other_signature_bytes":96,"sign_raw_bytes":16297}}


def prices(x):
    p=x.p
    fees=p.fees(x.env)
    for k,names,key in (("blind",x.env["bw"].BASIS,"rate_upper"),("exposed",x.env["ew"].FEES,"rates")):
        fees[k]["basis"]="conditional fixture time only"
        fees[k][key]=dict.fromkeys(names,"1")
    plan=e.plan(x,fees)
    claims=plan["primitive_template"]["claims"]
    for r,item in zip(plan["primitive_basis"]["leaves"],claims,strict=True):
        if r["leaf"]!=18:
            item["claim"]={"domain_sha256":r["domain_sha256"],"orientations":"both_signed_orientations",
                "evidence_sha256":p.digest(["synthetic envelope",r["leaf"]]),"upper":"1/"+str(2**100),
                "through":[{"argument":v["argument"],"maximum":v["required"] if v["required"] is not None
                               else "all_byte_lengths"} for v in r["axes"]]}
    rr=plan["game9"]["row"]
    a=x.odh
    def h(req):
        u={"domain_sha256":rr["domain_sha256"],"unit":x.env["scenario"]["time_unit"],"primitive":req["primitive"],
           "slot":req["slot"],"both_orientations":True,"overhead_upper":"13","through_time":str(Fraction(rr["time_upper"])+13),
           "advantage_evidence_sha256":p.digest(["test advantage",req["slot"]]),
           "overhead_evidence_sha256":p.digest(["test overhead",req["slot"]]),"upper":"1/"+str(2**105)}
        if req["slot"] is None:u.update(through_target_queries=rr["quota"][0],through_both_related_queries=rr["quota"][1])
        else:u.update(through_queries=2,through_message_bytes=33)
        return u
    c=plan["odh_template"]
    c["claim"]={"filter":a.FILTER,"dh_distribution_sha256":p.digest("fixture DH law"),
                "public_equivalence_sha256":p.digest("fixture routing"),"typed_conversion_sha256":p.digest("fixture types"),
                "extract":h(rr["extract"]),"expand":[h(req) for req in rr["expand"]]}
    reg=deepcopy(x.registry)
    reg["operation_cost_upper"]=dict.fromkeys(x.reg.OPERATIONS,"1")
    for name,vals in x.reg.requirements(reg).items():
        reg["primitive_certificates"][name]={"upper":"1/1024",**vals}
    return {"fees":fees,"claims":claims,"odh":c,
            "registry":{k:v for k,v in reg.items() if k!="domain"}|{"subject_sha256":x.subject}}


def run(root):
    from collections import Counter
    bad=[]
    def reject(name, fn, word):
        try: fn()
        except ValueError as exc:
            if word not in str(exc):raise
            bad.append(name)
        else:raise AssertionError(name+" was accepted")
    result={}
    for profile in ("original","framed"):
        d=fixture(profile)
        x=e.prepare(root,d)
        absent=e.evaluate(x)
        assert absent["ordinary_application"] is None and 18 in absent["unpriced_active_leaves"]
        assert absent["original_first_refusal_upper"]==["1/8","3/16"]
        _,rt=x.env["source"].modules(root); b=x.env["scenario"]["workload"]["budget"]
        d["runtime"]=rt.template(b["epochs"],b["attempts"],b["commands"],operation_upper="1",adversary_upper="100")
        x=e.prepare(root,d)
        cert=prices(x)
        got=e.evaluate(x,cert)
        assert not got["unpriced_active_leaves"] and got["ordinary_application"]["fair_bit_guess_success_upper"]=="23/32"
        assert got["ordinary_application"]["middle_global_tickets"]==5 and got["ordinary_application"]["prefix_bad_tickets"]==1
        assert got["game9"]["dh_extract_units"]==4 and got["game9"]["hmac_expansion_units"]==20
        assert got["separate_registry_event"]["registry_probability_upper"]=="5/256"
        cut=got["ordinary_run_projection"]["dummy"]["rows"][0]
        assert cut["outcomes"]=={"inflight":1,"rejected":1} and (cut["started"],cut["submitted"],cut["submitted_bytes"])==(2,2,1000)
        assert (got["native_verifier"]["source_dispatch_ceiling"],got["native_verifier"]["source_signed_bytes_ceiling"])==(34,65362)
        assert got["registry_domain"]["counts"]["Nverify"]==35
        # With an ordinary family-level risk schedule deliberately well above
        # every per-leaf envelope, the original unmodified entry clips at 1.
        ordinary=x.app
        rd,_=ordinary.packet.prepare("risk",2,3,1,12)
        rd["primitive_upper"]={k:"1" for k in rd["primitive_upper"]}
        legacy=ordinary.evaluate({"schema":ordinary.SCHEMA,**x.application,"packet":rd})
        assert legacy["middle_on_matched_tickets"]==12 and legacy["fair_bit_guess_success_upper"]=="29/32"
        # Independent test of the ordinary entry at the identical nonsaturated
        # ticket allowance, using illustrative uniform family inputs only.
        rd["primitive_upper"]=dict.fromkeys(rd["primitive_upper"],"0")
        def raw_sum():
            z=ordinary.packet.evaluate(rd,x.weight)
            return Fraction(z["outer_numerator"],z["common_denominator"])
        offset=raw_sum()
        rd["primitive_upper"]["pPRF_ODH"]="1"
        coefficient=raw_sum()-offset
        rd["primitive_upper"]["pPRF_ODH"]=str(Fraction(5,16)/coefficient)
        same=ordinary.evaluate({"schema":ordinary.SCHEMA,**x.application,"packet":rd})
        for key in ("arms","weight_per_arm","middle_global_tickets","middle_on_matched_tickets","prefix_bad_tickets",
                    "suffix_arms_tickets","absolute_gap_tickets_upper","fair_bit_guess_success_upper"):
            assert same[key]==got["ordinary_application"][key]

        result[profile]={"client_sha256":x.profile["client_sha256"],"service_sha256":x.profile["service_sha256"],
                        "weight_per_arm":x.weight,"first_refusal_weight":[x.arms[n]["first_refusal_weight"] for n in e.ARMS],
                        "signed_counts":got["signed_counts"],"signed_multiplicities":{k:got["game9"][k] for k in
                            ("dh_extract_units","hmac_expansion_units","hmac_oracle_calls")},
                        "native":got["native_verifier"], "archived_native":x.profile["archival_native_witness"],
                        "separate_registry_signed_counts":got["registry_domain"]["counts"],
                        "test_packet_allowance":5,"test_application_upper":"23/32","unpriced_application_upper":None}
        if profile=="framed":
            reject("other-profile prices",lambda:e.evaluate(x,prior_prices),"rates belong to another")
            continue
        prior_prices=cert
        def edit(fn):
            v=deepcopy(d);fn(v);return e.prepare(root,v)
        reject("missing original dummy run",lambda:edit(lambda v:v["populations"]["dummy"].pop()),"incomplete original")
        reject("duplicate ordinary row",lambda:edit(lambda v:v["populations"]["real"][1].update(id="cut")),"duplicate")
        reject("altering guard denominator",lambda:edit(lambda v:v["application"]["prefix"].update(total=17)),"incomplete")
        reject("inventing signed enrollment T",lambda:edit(lambda v:v["registry"].update(started_attempts=0)),"external enrollment")
        reject("missing registry all-game correspondence",lambda:edit(lambda v:v["registry"].pop("registry_game_resource_correspondence")),"external enrollment")
        reject("positive return missing COSE dispatch",lambda:edit(lambda v:next(event for event in v["populations"]["real"][0]["events"] if event["event"]=="return").update(outcome="accepted")),"without a submitted COSE")
        reject("after-return signature",lambda:edit(lambda v:v["populations"]["real"][0]["events"].append(
            {"event":"cose","attempt":3,"bytes":400})),"outside active")
        reject("duplicate verifier entry",lambda:edit(lambda v:v["populations"]["real"][0]["events"].append(
            {"event":"begin","attempt":9})),"reused")
        reject("oversized preimage",lambda:edit(lambda v:v["populations"]["real"][0]["events"].append(
            {"event":"cose","attempt":9,"bytes":16298})),"preimage")
        reject("unchecked ineligible command size",lambda:edit(lambda v:v["populations"]["real"][0]["events"][0].update(
            argument_bytes=65535)),"tick fields")
        reject("boolean wire length",lambda:edit(lambda v:next(t["wire"] for t in v["populations"]["real"][0]["events"] if
            (t.get("wire") or {}).get("port")==TRAFFIC[2]).update(argument_bytes=True)),"natural")
        reject("postulated first-refusal masses",lambda:e.evaluate(x,{"original_first_refusal":{}}),"caller-supplied")
        short=deepcopy(cert);short["odh"]["claim"]["expand"].pop()
        reject("missing fifth HMAC tester",lambda:e.evaluate(x,short),"missing HMAC")
        reg=deepcopy(cert);reg["registry"]["subject_sha256"]="0"*64
        reject("unjoined registry price",lambda:e.evaluate(x,reg),"another workload")
        reject("unknown native refinement",lambda:edit(lambda v:v["association"].pop("native_verifier_projection")),"correspondence")
        no=deepcopy(d);no["application"]["prefix"]={"total":16,"matched_open":0,"bad":1};no["application"]["arms"]=None
        assert e.evaluate(e.prepare(root,no))["ordinary_application"]["fair_bit_guess_success_upper"]=="17/32"
        missing=deepcopy(cert);missing.pop("odh")
        assert e.evaluate(x,missing)["ordinary_application"] is None
    return {"profiles":result,"rejected":sorted(bad),"no_matched_open_without_packet":"17/32"}


if __name__=="__main__":
    import argparse
    import json
    c=argparse.ArgumentParser(description=__doc__)
    c.add_argument("mode",choices=("unpriced","timed","prices"))
    c.add_argument("profile",choices=("original","framed"))
    c.add_argument("--sources",type=Path,default=Path(__file__).resolve().parents[2])
    args=c.parse_args();root=args.sources.resolve();d=fixture(args.profile)
    if args.mode!="unpriced":
        x=e.prepare(root,d)
        _,rt=x.env["source"].modules(root); b=x.env["scenario"]["workload"]["budget"]
        d["runtime"]=rt.template(b["epochs"],b["attempts"],b["commands"],operation_upper="1",adversary_upper="100")
    out=prices(e.prepare(root,d)) if args.mode=="prices" else d
    print(json.dumps(out,sort_keys=True,indent=2))
