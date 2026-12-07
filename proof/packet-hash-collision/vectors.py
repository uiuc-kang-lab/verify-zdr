from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import product
import sys
import price_hash as a
import tester

def reject(fn,reason):
    try:fn()
    except ValueError as e:
        a.need(reason in str(e),"unexpected negative result: "+str(e));return
    raise ValueError("accepted negative: "+reason)

def source(root):
    k=tester.round_constants(root/"experiments/static-sha256/sha256_spec.ml")
    sizes=list(range(194))+[511,512,513,1192];checked=0
    for n in sizes:
        prefix=bytes(range(32));part=bytes(i%251 for i in range(n));state=tester.IV
        trace=list(tester.blocks(prefix,part))
        assert len(trace)==a.blocks(32+n) and all(len(b)==64 for b in trace)
        assert b"".join(trace).endswith((8*(32+n)).to_bytes(8,"big"))
        for block in trace:state=tester.compression(k,(state,block))
        assert state==sha256(prefix+part).digest();checked+=1
    # Tiny deterministic compression to exercise the extractor, including distinct
    # lengths and a merge preceding identical subsequent compression inputs.
    def toy(point):return (sum(point[0])+sum(point[1]))%3
    def compress(point):return bytes([toy(point)])
    samples=[(bytes(32),bytes([v])*n) for v in (0,1,2,3,4) for n in (0,1,30,32,64,128)]
    classes={"equal_block_counts":0,"different_block_counts":0,"equal_input":0,"no_digest_tie":0}
    for x,y in product(samples,repeat=2):
        def digest(pair):
            state=b"\x01"
            for b in tester.blocks(*pair):state=compress((state,b))
            return state
        witness,calls=tester.extract(compress,b"\x01",x,y)
        assert calls==a.blocks(32+len(x[1]))+a.blocks(32+len(y[1]))
        if witness is None:
            assert x==y or digest(x)!=digest(y)
            classes["equal_input" if x==y else "no_digest_tie"]+=1
        else:
            left,right=witness;assert x!=y and digest(x)==digest(y) and left!=right and compress(left)==compress(right)
            classes["equal_block_counts" if a.blocks(32+len(x[1]))==a.blocks(32+len(y[1])) else "different_block_counts"]+=1
    assert min(classes.values())>0
    ties=0
    for tape in product(range(4),repeat=3):
        # An adaptive query can repeat its old input. Unused tape remains in the original denominator.
        log=[];cache={}
        def ask(p):
            if p not in cache:cache[p]=tape[len(cache)]
            log.append(p);return cache[p]
        if ask(0)%2:ask(0)
        else:ask(1)
        if len(cache)==2:ask(2)
        if len(set(cache.values()))<len(cache):ties+=1
    assert 0<ties<64 and Fraction(ties,64)<=Fraction(3*2,2*4)
    return {"hashlib_messages":checked,"toy_submitted_pairs":classes,"adaptive_ideal_wins":ties,"adaptive_tape_weight":64}

def pricing(root):
    pre=a.predecessor(root);h,traffic,old,p=pre
    empty={"subject_sha256":p.digest("published unpriced metered vector"),"time_unit":"unpriced",
           "workload":p.load_json(root/"proof/packet-resource-frontier/metered-example.json")}
    env=p.environment(root,empty);rows=a.plan(p,env)
    none=a.evaluate(pre,env)
    assert len(none["unresolved_active_leaves"])==33 and none["unresolved_coefficient_sum"]==104
    assert none["guarded_packet_upper"] is none["original_packet_upper"] is None
    assert sum(r["weight"] for r in rows)==28
    odh=env["sheet"]["leaves"][18]
    assert odh["original_call"]=="pPRF_ODH(time_1, n_S + 2, 1 + n_S)" and odh["coefficient"]==12
    assert [x["value"] for x in odh["arguments"][1:]]==[5,4] and odh["arguments"][0]["upper"] is None
    sys.path.insert(0,str(root/"proof/packet-primitive-certificates"))
    ex=a.module("hash_timed_examples",root/"proof/packet-primitive-certificates/examples.py")
    _,timed,fees,original=ex.example(root);te=p.environment(root,timed);rr=a.plan(p,te)
    cert=deepcopy(original)
    for entry in cert["claims"]:
        if entry["leaf"] in a.ROWS:entry["claim"]=None
    claims=a.template(rr);tiny=Fraction(1,1<<160);synthetic=Fraction(0)
    for index,(row,cell) in enumerate(zip(rr,claims,strict=True)):
        mode=a.REAL if index%2==0 else a.TRANSFER
        c={"kind":mode,"scope":a.SCOPE,"unit":timed["time_unit"],"prior_distinct_upper":11,"candidate_bytes_upper":[64,48],
           "through_queries":14,"overhead_upper":"17","through_time":str(Fraction(row["time_upper"])+17),"upper":str(tiny)}
        for label in ("scope","budget","overhead","advantage"):c[label+"_evidence_sha256"]=p.digest(["synthetic fixture",label])
        cell["claim"]=c;synthetic+=2*(tiny+(a.ideal(14) if mode==a.TRANSFER else 0))
    before=a.evaluate(pre,te,fees,cert)
    assert before["unresolved_active_leaves"]==list(a.ROWS)
    after=a.evaluate(pre,te,fees,cert,hashes=claims)
    assert not after["unresolved_active_leaves"] and Fraction(after["conditional_guarded_intercept"])-Fraction(before["conditional_guarded_intercept"])==synthetic
    assert Fraction(after["original_packet_upper"])-Fraction(after["guarded_packet_upper"])==Fraction(3,16)
    for entry in original["claims"]:
        if entry["leaf"] in a.ROWS:entry["claim"]["upper"]="0"
    best=a.evaluate(pre,te,fees,original,hashes=claims)
    assert all(c["signed_leaf_upper"]=="0" for c in best["leaf_charges"] if c["leaf"] in a.ROWS)
    failures={}
    for name,change,expect in [
        ("drop_prior_queries",{"through_queries":3},"previous queries"),
        ("omit_second_candidate",{"candidate_bytes_upper":[64]},"two candidate bounds"),
        ("non_FIPS_length",{"candidate_bytes_upper":[64,1<<61]},"invalid complete FIPS"),
        ("arbitrary_noninjective_tuple",{"scope":"hash any two adjacent strings"},"wrong collision scope"),
        ("ideal_only_as_real_rate",{"kind":"random-function"},"wrong collision scope"),
        ("no_real_transfer_evidence",{"advantage_evidence_sha256":None},"SHA-256"),
        ("no_time_for_validation",{"through_time":rr[0]["time_upper"]},"insufficient total tester time"),
        ("unsupported_prior_budget",{"budget_evidence_sha256":None},"SHA-256")]:
        cell=deepcopy(claims[0]);cell["claim"].update(change)
        reject(lambda:a.accepted(p,te,rr[0],cell),expect);failures[name]=True
    integral=sum(r["weight"]*sum(c["calls"] for c in r["hash_work_already_in_signed_time"]) for r in rows)
    group=sum(r["weight"]*sum(c["blocks_if_group_encoded_32_bytes"] or 0 for c in r["hash_work_already_in_signed_time"]) for r in rows)
    maxq=a.work(a.FIPS_MAX,a.FIPS_MAX)["compression_calls"]
    return {"rows":rows,"weight":28,"unpriced_original_weight":104,"retained_first_refusals":True,
            "full_input_domain_per_pair":a.work(a.FIPS_MAX,a.FIPS_MAX),"ideal_formula":"min(1,Q*(Q-1)/(2*2^256))",
            "complete_validator_only_distinct_query_ceiling":maxq,"conditional_ideal_28_units_no_prior_queries":str(28*a.ideal(maxq)),
            "hash_calls_already_in_fourteen_signed_times_weighted":integral,
            "known_group_blocks_in_signed_times_weighted_if_32_bytes":group,
            "prf_odh":{"leaf":18,"weighted_units":12,"time":"time_1","local_queries":[5,4],
                       "hash_work_already_in_signed_time":a.alias_hashes(env)["time_1"],"real_upper":None},
            "actual_fixed_compression_upper":None,"production_estimate":None,"rejected":failures}
