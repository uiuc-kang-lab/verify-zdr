from copy import deepcopy
from fractions import Fraction
import hashlib,hmac,itertools,sys
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.kdf.hkdf import HKDF
import price_hkdf as a
import tester

def rejects(f,why):
    try:f()
    except ValueError as e:a.need(why in str(e),"wrong negative "+str(e))
    else:raise ValueError("missing failure "+why)

def vectors():
    ck=bytes(range(32))
    def ordinary(x):
        wire=HKDF(algorithm=hashes.SHA256(),length=64,salt=ck,info=b"").derive(x)
        return (wire[:32],wire[32:])
    def direct(policy,f,q):
        history=[];c={}
        for _ in range(q):
            x=policy(tuple(history))
            if x is None:break
            if x not in c:c[x]=f(len(c),x)
            history.append((x,c[x]))
        return tuple(history)
    def expanded(prk):
        first=hmac.digest(prk,b"\x01","sha256");return first,hmac.digest(prk,first+b"\x02","sha256")
    names=[bytes([i])*32 for i in range(1,10)]
    def adaptive(h):
        if len(h)==0:return names[0]
        if len(h)==1:return names[1+(h[0][1][0][0]%2)]
        if len(h)==2:return h[1][0]
        if len(h)==3:return names[4+(h[-1][1][1][0]%2)]
        return None
    cases=[(lambda _:b"",1),(adaptive,6),(lambda h:names[len(h)],4),(lambda _:None,4)]
    checked=0;maxima=[]
    for policy,q in cases:
        seed=[hashlib.sha256(b"key"+bytes([i])).digest() for i in range(q)]
        pairs=[(hashlib.sha256(b"a"+bytes([i])).digest(),hashlib.sha256(b"b"+bytes([i])).digest()) for i in range(q)]
        def forbidden():raise ValueError("unused RNG invoked")
        left,cost=tester.run(policy,q,"extract",lambda x:tester.mac(ck,x),forbidden)
        assert left==direct(policy,lambda i,x:ordinary(x),q)
        v=iter(seed);right,_=tester.run(policy,q,"extract",lambda x:next(v),forbidden)
        assert right==direct(policy,lambda i,x:expanded(seed[i]),q)
        for j in range(q):
            def hy(k):return direct(policy,lambda i,x:pairs[i] if i<k else expanded(seed[i]),q)
            def dice():
                draws=[v for i in range(j) for v in pairs[i]]+seed[j+1:]
                return iter(draws).__next__
            calls=[]
            def real(m):
                calls.append(m);return tester.mac(seed[j],m)
            r,work=tester.run(policy,q,"expand",real,dice(),j)
            assert r==hy(j) and len(calls) in (0,2)
            assert not calls or (calls[0]==b"\x01" and calls[1]==tester.mac(seed[j],b"\x01")+b"\x02")
            fed=[]
            def rf(m):
                assert len(fed)<2 and m==(b"\x01" if not fed else pairs[j][0]+b"\x02")
                fed.append(m);return pairs[j][len(fed)-1]
            v,other=tester.run(policy,q,"expand",rf,dice(),j)
            assert v==hy(j+1)
            if policy is cases[2][0]:
                required=list(a.testers(q))[j+1]
                assert all(work[x]==other[x]==required[x] for x in work)
                maxima.append({**work,"slot":j})
            checked+=1
    return {"independent_hkdf_empty":b"".join(ordinary(b"")).hex(),"independent_hkdf_32_bytes":b"".join(ordinary(names[0])).hex(),
            "tested_adjacent_hybrids":checked,"adaptive_repeat_stop":True,"all_four_slot_maxima":maxima}

def totals(rows):
    keys=("challenge_queries","local_hmac_calls","local_sha256_blocks","random_bytes")
    return {k:sum(r["weight"]*sum(t[k] for t in r["tests"]) for r in rows) for k in keys}

def pricing(root):
    traffic,old,p=a.predecessor(root)
    env=p.environment(root,{"subject_sha256":p.digest("published unpriced metered vector"),"time_unit":"unpriced",
                            "workload":p.load_json(root/"proof/packet-resource-frontier/metered-example.json")})
    rows=a.plan(p,env)
    assert [x["weight"] for x in rows]==[2,2,4,4,4,6,4] and [x["local_queries"] for x in rows]==[1,1,1,1,1,4,4]
    assert totals(rows)=={"challenge_queries":168,"local_hmac_calls":232,"local_sha256_blocks":928,"random_bytes":5760}
    none=a.evaluate(traffic,old,p,env)
    assert len(none["unresolved_active_leaves"])==33 and none["unresolved_coefficient_sum"]==104
    assert none["original_packet_upper"] is none["guarded_packet_upper"] is None
    sys.path.insert(0,str(root/"proof/packet-primitive-certificates"))
    ex=a.module("hkdf_upstream_examples",root/"proof/packet-primitive-certificates/examples.py")
    _,timed,fees,original=ex.example(root);te=p.environment(root,timed);rr=a.plan(p,te)
    cert=deepcopy(original)
    for item in cert["claims"]:
        if item["leaf"] in a.ROWS:item["claim"]=None
    caps=a.template(rr);tiny=Fraction(1,2**160)
    for row,c in zip(rr,caps,strict=True):
        tests=[]
        for req in row["tests"]:
            tests.append({"domain_sha256":row["domain_sha256"],"phase":req["phase"],"slot":req["slot"],"primitive":a.PRIMITIVE,
                "unit":timed["time_unit"],"both_directions":True,"through_queries":req["challenge_queries"],
                "through_message_bytes":max(req["query_bytes"]),"overhead_upper":"17","through_time":str(Fraction(row["time_upper"])+17),
                "overhead_evidence_sha256":p.digest("synthetic overhead"),"advantage_evidence_sha256":p.digest("synthetic PRF"),"upper":str(tiny)})
        c["claims"]={"scope":a.SCOPE,"uniform_key_and_output_interpretation_sha256":p.digest("synthetic uniform product"),
                     "input_encoding_fidelity_sha256":p.digest("synthetic injective encoding"),"testers":tests}
    before=traffic.evaluate(old,p,te,fees,cert)
    after=a.evaluate(traffic,old,p,te,fees,cert,None,caps)
    assert before["unresolved_active_leaves"]==list(a.ROWS) and not after["unresolved_active_leaves"]
    assert Fraction(after["conditional_guarded_intercept"])-Fraction(before["conditional_guarded_intercept"])==82*tiny
    assert Fraction(after["original_packet_upper"])==Fraction(after["guarded_packet_upper"])+Fraction(3,16)
    assert len(after["guarded_application"]["assignment"]["nums"])==38
    direct=deepcopy(original)
    for item in direct["claims"]:
        if item["leaf"] in a.ROWS:item["claim"]["upper"]="0"
    dominated=a.evaluate(traffic,old,p,te,fees,direct,None,caps)
    assert all(x["signed_leaf_upper"]=="0" for x in dominated["leaf_charges"] if x["leaf"] in a.ROWS)
    negatives={}
    for name,edit,why in [
        ("missing_target_slot",lambda c:c["testers"].pop(),"missing extraction or expansion"),
        ("uncovered_generic_PRF",lambda c:c.update(scope="empty input only"),"generic Pprf scope"),
        ("no_group_encoding",lambda c:c.update(input_encoding_fidelity_sha256=None),"SHA-256"),
        ("short_expand_input",lambda c:c["testers"][1].update(through_message_bytes=32),"insufficient HMAC oracle"),
        ("only_one_expand_query",lambda c:c["testers"][1].update(through_queries=1),"insufficient HMAC oracle"),
        ("signed_time_only",lambda c:c["testers"][0].update(through_time=rr[-1]["time_upper"]),"insufficient time"),
        ("transplanted_slot",lambda c:c["testers"][2].update(slot=0),"different HMAC tester"),
    ]:
        cell=deepcopy(caps[-1]);edit(cell["claims"]);rejects(lambda:a.accepted(p,te,rr[-1],cell),why);negatives[name]=True
    return {"rows":rows,"weighted_resources":totals(rows),"hkdf_weight":26,"extract_tester_weight":26,"expand_tester_weight":56,
            "other_unpriced_non_chacha_weight":40,"real_hmac_advantages":None,"verified_runtime_prices":None,
            "upstream_ideal_subtotal":none["conditional_guarded_intercept"],"retained_first_refusals":True,
            "signed_certificate_checked":True,"rejected":negatives}
