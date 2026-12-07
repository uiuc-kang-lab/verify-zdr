"""Exercise automatic discharge, preserving the upstream certificate and both guards."""
from copy import deepcopy
from fractions import Fraction
import sys
import price

def verify(root):
    p=price.pricing(root)
    source=root/"proof/packet-resource-frontier/metered-example.json"
    scope={"subject_sha256":p.digest("existing unpriced metered packet vector only"),"time_unit":"unpriced","workload":p.load_json(source)}
    env=p.environment(root,scope); target=Fraction(1,2**80)
    old=p.evaluate(env,None,None,str(target));new=price.evaluate(p,env,target=str(target))
    assert old["unresolved_active_leaves"]==new["unresolved_active_leaves"]+[36,37]
    assert len(new["unresolved_active_leaves"])==33 and (old["unresolved_coefficient_sum"],new["unresolved_coefficient_sum"])==(114,104)
    assert new["guarded_residual_to_target"]==old["guarded_residual_to_target"]
    assert new["conditional_guarded_intercept"]==old["conditional_guarded_intercept"]
    assert new["guarded_packet_upper"] is new["guarded_application"] is new["original_packet_upper"] is None
    assert new["leaf_charges"][:-2]==old["leaf_charges"][:-2]
    assert [x["weight"] for x in new["leaf_charges"][-2:]]==[4,6]
    assert all(x["signed_leaf_upper"]=="0" and x["primitive_upper"]=="0" for x in new["leaf_charges"][-2:])

    # Exercise the legacy *synthetic* certificate interface as a regression test
    # only. The real zero values above already held without supplying any fees.
    prev=root/"proof/packet-primitive-certificates";sys.path.insert(0,str(prev))
    fixtures=price.module("existing_pricing_fixture",prev/"examples.py")
    _,scenario,costs,cert=fixtures.example(root)
    timed=p.environment(root,scenario);before=p.evaluate(timed,costs,cert,str(target));after=price.evaluate(p,timed,costs,cert,str(target))
    delta=sum(Fraction(x["weight"])*Fraction(x["signed_leaf_upper"]) for x in before["leaf_charges"] if x["leaf"] in price.CELLS)
    assert Fraction(after["guarded_packet_upper"])==Fraction(before["guarded_packet_upper"])-delta
    assert Fraction(after["original_packet_upper"])==Fraction(before["original_packet_upper"])-delta
    assert after["guarded_application"]["assignment"]["nums"][-2:]==[0,0]
    assert len(after["guarded_application"]["assignment"]["nums"])==38
    assert after["guarded_application"]["packet_allowance"]==0
    assert after["original_first_refusal_upper"]==["1/8","1/16"]
    assert after["original_conditional_guess_upper"]=="19/32"
    for x in cert["claims"]:
        if x["leaf"] in price.CELLS:x["claim"]=None
    assert price.evaluate(p,timed,costs,cert,str(target))==after

    for bad,change in [("charged_traffic_instead",lambda r:r.update(leaf=35)),
                        ("wrong_local_key_count",lambda r:r["arguments"][1].update(value=2)),
                        ("changed_plaintext_source",lambda r:r.update(original_call="P_enc(time_37, 1, maxlength(game 122: plaintext_4))")),
                        ("dropped_signed_orientation",lambda r:r.update(coefficient=2))]:
        sheet=deepcopy(env["sheet"]);change(sheet["leaves"][36])
        try:price.slots(sheet)
        except ValueError:pass
        else:raise ValueError("accepted "+bad)
    return {"unpriced_original_weight":114,"unpriced_remaining_weight":104,"unpriced_original_active":35,
            "unpriced_remaining_active":33,"unpriced_removed_weights":[4,6],
            "original_guarded_intercept":old["conditional_guarded_intercept"],"refined_guarded_intercept":new["conditional_guarded_intercept"],
            "unpriced_guarded_upper":None,"unpriced_original_upper":None,
            "worked_resource_sha256":price.sha(source),"private_traffic_slots_still_unpriced":[34,35],
            "upstream_synthetic_certificate_regression":{"full_signed_positions":38,"last_positions":[0,0],
                "synthetic_guard_cut_bounds":after["original_first_refusal_upper"],
                "both_assigned_and_unassigned_handshake_slots_agree":True,"legacy_nonzero_leaf_upper_replaced":True},
            "binding_controls":["charged_traffic_instead","wrong_local_key_count","changed_plaintext_source","dropped_signed_orientation"]}
