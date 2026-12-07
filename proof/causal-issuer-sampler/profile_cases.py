"""Cross-check the offline certificate against the compiled public Rust sampler."""
from collections import Counter
from itertools import product
from public_kernel import apportion,bound,calibrate,prepare,sample


def claim(i):
    return {"context":i,"key":bytes([i+1]).hex()*32,"challenge":"03"*32,"deployment":["04"*32]*4,
            "request":257,"response":4098,"binding":bytes([10+i]).hex()*32}


def regressions(native):
    a,b="0","1"
    doc={"claims":{a:claim(0),b:claim(1)},"rows":[
        {"prefix":[],"claim":a,"bands":[[64,"denied"],[32,"malformed"],[64,"denied"]]},
        {"prefix":[[a,"denied"]],"claim":b,"bands":[[192,"malformed"]]},
        {"prefix":[[a,"malformed"]],"claim":a,"bands":[[256,"evidence:2a"]]}]}
    paths=Counter()
    for line in native:
        fields,n=line.split()
        word=tuple(tuple(piece.split("=")) for piece in fields.split(","))
        paths[word]+=int(n)
    expected={((a,"denied"),(b,"malformed")):24576,((a,"denied"),(b,"missing")):8192,
              ((a,"malformed"),(a,"evidence:2a")):8192,((a,"missing"),):24576}
    if paths!=expected:
        raise ValueError("native two-ticket law changed")
    for coins,word in [("003f",((a,"denied"),(b,"malformed"))),
                       ("3fc0",((a,"denied"),(b,"missing"))),
                       ("40ff",((a,"malformed"),(a,"evidence:2a"))),
                       ("5f10",((a,"malformed"),(a,"evidence:2a"))),
                       ("6000",((a,"denied"),(b,"malformed"))),
                       ("a0aabb",((a,"missing"),)),("",())]:
        assert sample(dict(doc,tickets=coins))=={"log":word,"consumed":len(word)}
    tests=[(list(expected),[3,1,1,3],8),(list(expected)[:2],[3,1],8),
           (list(expected),[3,2,1,2],8),([((a,"denied"),),((b,"missing"),)],[2,1],3),([],[],0)]
    results=[]
    for words,weights,total in tests:
        known=[{"log":w,"weight":n} for w,n in zip(words,weights)]
        result=bound(dict(doc,horizon=2,known=known,source_total=total))
        if total:
            minmass=sum(min(n*65536,paths[w]*total) for w,n in zip(words,weights))
            assert result["common_numerator"]==minmass
            if sum(weights)==total:
                support=sorted(set(words)|set(paths))
                actual=dict(zip(words,weights))
                brute=max(abs(sum(int(b)*(actual.get(w,0)*65536-paths[w]*total)
                                  for b,w in zip(bits,support))) for bits in product(range(2),repeat=len(support)))
                assert result["loss_numerator"]==brute
        results.append(result)
    assert [r["loss_bound"] for r in results]==["0","1/2","1/8","1",None]
    plan=[{"prefix":r["prefix"],"claim":r["claim"]} for r in doc["rows"]]
    training=[{"log":word,"weight":n} for word,n in paths.items()]
    trained=calibrate({"claims":doc["claims"],"training":training,"plan":plan})
    assert bound(dict(trained,horizon=2,known=training,source_total=65536))["loss_bound"]=="0"
    assert apportion({"denied":1,"missing":1,"malformed":1})==[[86,"denied"],[85,"malformed"],[85,"missing"]]
    # Check an actually underspecified prefix and a public zero-horizon population.
    trained_empty=calibrate({"claims":doc["claims"],"training":[],"plan":plan})
    assert trained_empty["rows"][0]["bands"]==[]
    assert bound(dict(doc,horizon=0,known=[{"log":[],"weight":1}],source_total=1))["loss_bound"]=="0"
    try:
        prepare({"claims":doc["claims"],"rows":[{"prefix":[],"claim":a,"bands":[[300,"missing"]]}]})
    except ValueError:
        pass
    else:
        raise ValueError("malformed calibration accepted")
    return {"native_uniform_two_byte_tapes":65536,"native_histogram":native,"synthetic_profiles":results,
            "integer_calibration_rounding":"86,85,85","complete_calibrated_replay_bound":"0"}
