from copy import deepcopy
from fractions import Fraction
import hashlib
import hmac
import sys
import price_odh as a
import tester as t

def reject(f,msg):
    try:f()
    except ValueError as e:a.need(msg in str(e),"unexpected negative: "+str(e));return
    raise ValueError("negative accepted: "+msg)
def vectors():
    from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey,X25519PublicKey
    from cryptography.hazmat.primitives.serialization import Encoding,PublicFormat
    def private(x):return X25519PrivateKey.from_private_bytes(hashlib.sha256(x.encode()).digest())
    def public(k):return k.public_key().public_bytes(Encoding.Raw,PublicFormat.Raw)
    akey,bkey=private("fixture-a"),private("fixture-b");pub=(public(akey),public(bkey))
    other=public(private("fixture-other"));own={"a":akey,"b":bkey}
    def dh(l,y):return own[l].exchange(X25519PublicKey.from_public_bytes(y))
    z=dh("a",pub[1]);assert z==dh("b",pub[0])
    # The fixture only chooses the three distinct enrolled canonical points.
    # Compare normalized public encodings on that exact finite support.
    def eq(y,w):return y==w
    for l,their in zip(("a","b"),reversed(pub)):
        for peer in (*pub,other):assert eq(peer,their)==(dh(l,peer)==z)
    def hkdf(salt,input_):
        from cryptography.hazmat.primitives.kdf.hkdf import HKDF
        from cryptography.hazmat.primitives import hashes
        out=HKDF(algorithm=hashes.SHA256(),length=64,salt=salt,info=b"").derive(input_)
        return out[:32],out[32:]
    def side(l,peer,salt):return hkdf(salt,dh(l,peer))
    words=[hashlib.sha256(f"prk/{i}".encode()).digest() for i in range(5)]
    pairs=[tuple(hashlib.sha256(f"out/{i}/{j}".encode()).digest() for j in range(2)) for i in range(5)]
    # Force a PRK collision between separate fresh slots.
    words[3]=words[0]
    salts=[bytes([i])*32 for i in range(6)]
    def script(pairs):
        def policy(_,hist):return pairs[len(hist)] if len(hist)<len(pairs) else None
        return policy
    target=lambda n:("target",None,salts[n])
    paths=[
        script([target(0),("a",other,salts[0]),target(1),("b",other,salts[1]),target(2),
                ("a",pub[0],salts[2]),target(3),("b",pub[1],salts[3]),target(4)]),
        script([("a",pub[1],salts[0]),target(0),("b",pub[0],salts[1]),target(1),target(1)]),
        script([target(0)]*7),script([("a",other,salts[1])]*6+[target(2)]),script([])]
    def adaptive(_,hist):
        if not hist:return target(0)
        if len(hist)==1:
            return ("b",other,hist[-1][1][0]) if hist[-1][1][0][0]%2 else ("a",pub[1],hist[-1][1][1])
        if len(hist)==2:
            return None if hist[-1][1] is None else ("target",None,hist[-1][1][1])
        if len(hist)==3:return target(0)
        return None
    paths.append(adaptive);tests=0;peak=[]
    for mode in ("filtered","routed"):
        for index,policy in enumerate(paths):
            def run(f):return t.run(policy,pub,eq,mode,5,4,f,side)[0]
            direct=run(lambda _,s:hkdf(s,z))
            e,work=t.extract(policy,pub,eq,mode,5,4,lambda s:hmac.digest(s,z,"sha256"),side)
            assert e==direct and work["local_hmac_calls"]<=10 and work["side_oracle_calls"]<=4
            # Residual challenger's table samples a fresh word on the first new salt.
            def random_prks():
                d={}
                def ask(s):
                    if s not in d:d[s]=words[len(d)]
                    return d[s]
                return ask
            at0,_=t.extract(policy,pub,eq,mode,5,4,random_prks(),side)
            hy=lambda k:run(lambda i,s:pairs[i] if i<k else t.expand_key(words[i]))
            assert at0==hy(0)
            if index==1:
                assert (e[0][1] is None)==(mode=="filtered")
                if mode=="routed":assert e[0][1]==e[1][1] and e[2][1]==e[3][1]
            if index==2:assert len(e)==5 and work["prk_queries"]==1
            if index==3:assert len(e)==4 and work["side_oracle_calls"]==4
            for j in range(5):
                def dice():return iter([b for pair in pairs[:j] for b in pair]+words[j+1:]).__next__
                for real in (True,False):
                    seen=[]
                    def challenge(m):
                        seen.append(m)
                        if real:return hmac.digest(words[j],m,"sha256")
                        return pairs[j][0] if len(seen)==1 else pairs[j][1]
                    view,u=t.expansion(policy,lambda:(pub,dh),eq,mode,5,4,j,challenge,dice())
                    assert view==hy(j if real else j+1)
                    assert len(seen) in (0,2) and (not seen or (seen[0]==b"\x01" and len(seen[1])==33 and seen[1][-1]==2))
                    assert u["local_hmac_calls"]<=12+2*(4-j) and u["side_dh_evaluations"]<=4
                    if mode=="filtered" and index==0 and real:
                        assert u["local_hmac_calls"]==12+2*(4-j) and u["random_bytes"]==32*(4+j)
                        peak.append(u)
                    tests+=1
    # Separate synthetic equivalence classes with unequal public names.
    # An alias must route to the same salt cache without invoking a side oracle.
    synthetic_pub=(("first",0),("second",0))
    alias=script([("a",("second",1),salts[0]),target(0),("b",("first",1),salts[0])])
    def unavailable(*args):raise AssertionError("equivalent peer reached the non-target DH oracle")
    for mode in ("filtered","routed"):
        view,m=t.extract(alias,synthetic_pub,lambda x,y:x[0]==y[0],mode,5,4,lambda s:words[0],unavailable)
        assert m["prk_queries"]==1 and m["side_oracle_calls"]==0 and m["sides"]==2
        assert view[0][1]==view[2][1] and (view[0][1] is None)==(mode=="filtered")
        if mode=="routed":assert view[0][1]==view[1][1] and m["targets"]==3
    return {"synthetic_unequal_equivalent_names":True,"entry":"ordinary X25519 and independent HKDF-SHA256 on three enrolled public points",
            "two_sided_adaptive_hybrid_checks":tests,"maxima":peak,"key_collision_between_fresh_slots":True,
            "source_target_pair":b"".join(hkdf(salts[0],z)).hex()}

def pricing(root):
    pre=a.predecessor(root);prior,pp=pre;p=pp[-1]
    empty={"subject_sha256":p.digest("existing unpriced metered vector"),"time_unit":"unpriced",
           "workload":p.load_json(root/"proof/packet-resource-frontier/metered-example.json")}
    env=p.environment(root,empty);row=a.plan(p,env);none=a.evaluate(pre,env)
    assert row["weight"]==12 and row["quota"]==[5,4] and len(none["unresolved_active_leaves"])==33
    assert none["original_packet_upper"] is None and none["guarded_packet_upper"] is None
    sys.path.insert(0,str(root/"proof/packet-primitive-certificates"))
    ex=a.module("odh_timed_examples",root/"proof/packet-primitive-certificates/examples.py")
    _,timed,fees,original=ex.example(root);te=p.environment(root,timed);rr=a.plan(p,te)
    c=a.template(rr)
    def certificate(req):
        u={"domain_sha256":rr["domain_sha256"],"both_orientations":True,"overhead_upper":"17","through_time":str(Fraction(rr["time_upper"])+17),
           "overhead_evidence_sha256":p.digest(["synthetic overhead",req["slot"]]),"advantage_evidence_sha256":p.digest(["synthetic advantage",req["slot"]]),
           "unit":timed["time_unit"],"upper":str(Fraction(1,1<<160)),"slot":req["slot"],"primitive":req["primitive"]}
        if req["slot"] is None:u.update(through_target_queries=5,through_both_related_queries=4)
        else:u.update(through_queries=2,through_message_bytes=33)
        return u
    c["claim"]={"filter":a.FILTER,"dh_distribution_sha256":p.digest("synthetic independent exponents"),"public_equivalence_sha256":p.digest("synthetic filtering"),
                "typed_conversion_sha256":p.digest("synthetic typed domain"),"extract":certificate(rr["extract"]),"expand":list(map(certificate,rr["expand"]))}
    missing=deepcopy(original);next(s for s in missing["claims"] if s["leaf"]==18)["claim"]=None
    before=a.evaluate(pre,te,fees,missing);after=a.evaluate(pre,te,fees,missing,odh=c)
    assert before["unresolved_active_leaves"]==[18] and not after["unresolved_active_leaves"]
    assert Fraction(after["conditional_guarded_intercept"])-Fraction(before["conditional_guarded_intercept"])==Fraction(72,1<<160)
    assert Fraction(after["original_packet_upper"])-Fraction(after["guarded_packet_upper"])==Fraction(3,16)
    best=deepcopy(original);next(s for s in best["claims"] if s["leaf"]==18)["claim"]["upper"]="0"
    assert next(x for x in a.evaluate(pre,te,fees,best,odh=c)["leaf_charges"] if x["leaf"]==18)["signed_leaf_upper"]=="0"
    controls={}
    for name,edit,reason in [
      ("plain_secret_key_prf",lambda c:c["extract"].update(primitive=a.HMAC),"different primitive"),
      ("drop_other_lane",lambda c:c.update(filter="only one related exponent"),"both related"),
      ("three_related_queries",lambda c:c["extract"].update(through_both_related_queries=3),"DH-Extract oracle"),
      ("missing_slot",lambda c:c["expand"].pop(),"missing HMAC"),
      ("miss_chained_query",lambda c:c["expand"][4].update(through_message_bytes=32),"HMAC oracle"),
      ("reuse_earlier_slot",lambda c:c["expand"][4].update(slot=0),"different primitive"),
      ("omit_reduction_time",lambda c:c["expand"][1].update(through_time=rr["time_upper"]),"tester time"),
      ("unbound_public_filter",lambda c:c.update(public_equivalence_sha256=None),"SHA-256")]:
        x=deepcopy(c);edit(x["claim"]);reject(lambda:a.accepted(p,te,rr,x),reason);controls[name]=True
    return {"row":row,"extract_weight":12,"expansion_weight":60,"weighted_challenge_hmac_queries":120,
            "weighted_local_hmac_calls_across_six_testers":12*(10+sum(x["local_hmac_calls"] for x in row["expand"])),
            "weighted_expansion_side_dh_evaluations":12*sum(x["side_dh_evaluations"] for x in row["expand"]),
            "retained_first_refusals":True,"real_dh_extract_upper":None,"concrete_hmac_rates":None,"production_estimate":None,"rejected":controls}
