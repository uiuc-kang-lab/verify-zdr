from copy import deepcopy
from fractions import Fraction
from hashlib import shake_256
import sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
import price_traffic as a
import tester

def rejects(fn,why):
    try: fn()
    except ValueError as e:
        a.need(why in str(e),"wrong rejection "+str(e))
    else:raise ValueError("failed to reject "+why)

def runtime(root):
    auth=a.module("traffic_auth",root/"proof/packet-exposed-tester-work/tester.py")
    key=bytes(range(128,160));nonce=bytes.fromhex("070000004041424344454647")
    ad=bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
    m=b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
    def block(n,c):
        return Cipher(algorithms.ChaCha20(key,c.to_bytes(4,"little")+n),None).encryptor().update(bytes(64))
    out={}
    query=(nonce,ad,m)
    for z in (False,True):
        calls=[]
        def oracle(n,c):
            calls.append((n,c))
            return block(n,c)
        wire,w=tester.run(auth,oracle,lambda:query,lambda q,v:(q,v),z,len(m))
        assert wire[0]==query and wire[1]==ChaCha20Poly1305(key).encrypt(nonce,bytes(len(m)) if z else m,ad)
        assert calls==[(nonce,i) for i in (0,1,2)] and w==a.work(len(m),len(ad))
        out["zero" if z else "raw"]=wire[1][-16:].hex()
    assert out["raw"]=="1ae10b594f09e26a7e902ecbd0600691"
    for size in (0,1,63,64,65,16401,61450):
        plain=bytes((i+21)%256 for i in range(size));query=(nonce,b"",plain)
        def fixed(n,c):return shake_256(n+c.to_bytes(4,"little")).digest(64)
        def matched(n,c):
            v=fixed(n,c)
            if not c:return v
            off=64*(c-1)
            return bytes(x^(plain[off+i] if off+i<size else 0) for i,x in enumerate(v))
        l,lw=tester.run(auth,fixed,lambda:query,lambda q,v:(q,v),False,size)
        r,rw=tester.run(auth,matched,lambda:query,lambda q,v:(q,v),True,size)
        assert l==r and lw==rw==a.work(size,0)
    for z in (False,True):
        assert tester.run(auth,None,lambda:None,lambda q,v:(q,v),z,0)==((None,None),None)
    return {"rfc8439_2_8_2_raw_and_zero_tags":out,"coupled_lengths":[0,1,63,64,65,16401,61450],"stopped_without_fetch":True}

def pricing(root):
    up,p=a.predecessor(root)
    workload=p.load_json(root/"proof/packet-resource-frontier/metered-example.json")
    scenario={"subject_sha256":p.digest("existing metered vector"),"time_unit":"unpriced","workload":workload}
    env=p.environment(root,scenario)
    fresh=a.evaluate(up,p,env)
    rows=fresh["traffic_privacy_testers"]
    assert [x["weight"] for x in rows]==[4,4] and [x["plaintext_upper"] for x in rows]==[16401,61450]
    assert [x["concrete_sender_work"]["full_block_queries"] for x in rows]==[258,962]
    assert [x["concrete_sender_work"]["poly1305_blocks"] for x in rows]==[1027,3842]
    assert fresh["guarded_packet_upper"] is fresh["original_packet_upper"] is None
    assert len(fresh["unresolved_active_leaves"])==33 and fresh["unresolved_coefficient_sum"]==104
    # An upstream synthetic certificate exercises complete substitutions into the signed sum.
    sys.path.insert(0,str(root/"proof/packet-primitive-certificates"))
    ex=a.module("privacy_upstream_examples",root/"proof/packet-primitive-certificates/examples.py")
    _,timed,fees,cert=ex.example(root);e=p.environment(root,timed);r=a.plan(p,e)
    caps=a.blank(r)
    for row,c in zip(r,caps):
        claims={"ad_scope":a.DOMAIN,"interpretation_sha256":p.digest("synthetic interpretation")}
        for side in ("raw","zero"):
            claims[side]={"subject_sha256":row["domain_sha256"],"mode":side,"both_directions":True,"primitive":a.PRF,
                "unit":timed["time_unit"],"work_evidence_sha256":p.digest("synthetic overhead"),
                "overhead_upper":"20","prf_evidence_sha256":p.digest("synthetic PRF"),
                "through_time":str(Fraction(row["signed_time_upper"])+20),"through_queries":row["generic_test_work"]["full_block_queries"],
                "upper":"1/"+str(2**(160 if side=="raw" else 161))}
        c["claims"]=claims
    # Remove the old direct P_enc evidence to ensure the new route really pays these slots.
    for item in cert["claims"]:
        if item["leaf"] in a.ROWS:item["claim"]=None
    base=up.evaluate(p,e,fees,cert)
    fixed=a.evaluate(up,p,e,fees,cert,caps)
    upper=Fraction(3,2**161)
    assert base["unresolved_active_leaves"]==[34,35] and not fixed["unresolved_active_leaves"]
    assert Fraction(fixed["conditional_guarded_intercept"])-Fraction(base["conditional_guarded_intercept"])==8*upper
    assert len(fixed["guarded_application"]["assignment"]["nums"])==38
    assert fixed["guarded_packet_upper"] is not None and fixed["original_first_refusal_upper"]==["1/8","1/16"]
    assert Fraction(fixed["original_packet_upper"])==Fraction(fixed["guarded_packet_upper"])+Fraction(3,16)
    controls={}
    for label,update,why in [
        ("missing_zero",lambda c:c.pop("zero"),"unexpected fields"),
        ("sender_only_ad",lambda c:c.update(ad_scope="empty AD only"),"finite AD"),
        ("half_time",lambda c:c["zero"].update(through_time=c["zero"]["overhead_upper"]),"insufficient signed time"),
        ("missing_counter_zero",lambda c:c["raw"].update(through_queries=r[0]["generic_test_work"]["full_block_queries"]-1),"too few full-block"),
        ("one_way",lambda c:c["zero"].update(both_directions=False),"different tester"),
        ("wrong_oracle",lambda c:c["raw"].update(primitive="block-zero-only"),"different tester"),
    ]:
        v=deepcopy(caps[0]);update(v["claims"]);rejects(lambda:a.transfer(p,e,r[0],v),why);controls[label]=True
    # A direct privacy claim can still dominate either newly priced sum.
    _,_,_,original=ex.example(root)
    for item in original["claims"]:
        if item["leaf"] in a.ROWS:item["claim"]["upper"]="0"
    direct=a.evaluate(up,p,e,fees,original,caps)
    assert all(x["signed_leaf_upper"]=="0" for x in direct["leaf_charges"] if x["leaf"] in a.ROWS)
    return {"rows":rows,"unpriced_active":33,"unpriced_weight":104,
            "unchanged_ideal_subtotal":fresh["conditional_guarded_intercept"],"nine_integrity_tester_weight":sum(
            x["weight"] for x in fresh["leaf_charges"] if x["leaf"] in p.BLIND+p.EXPOSED),
            "four_privacy_tester_weight":2*sum(x["weight"] for x in rows),"other_unpriced_weight":66,
            "actual_primitive_advantages":None,"actual_work_time":None,"priced_substitution_fixture":True,"controls":controls}
