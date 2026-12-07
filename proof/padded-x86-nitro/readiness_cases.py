"""Instantiate the adaptive probe theorem at ordered cuts of the two signed archives."""
import hashlib
import itertools
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def stage():
    evidence=HERE/"readiness-evidence.json"
    summary=json.loads(evidence.read_bytes())
    sources=[Path(__file__).resolve(),evidence]
    article=[]
    report={}
    for case, key in (("accepted","accepted"),("invalid-utf8","refused")):
        archive=HERE/("readiness-"+case)
        for name,digest in summary[key]["archive_sha256"].items():
            path=archive/name
            if hashlib.sha256(path.read_bytes()).hexdigest()!=digest:
                raise ValueError("changed signed session archive "+str(path))
            sources.append(path)
        rows=json.loads((archive/"readiness.json").read_bytes())
        if len(rows)!=2 or rows[0]["finished"]>rows[1]["start"]:
            raise ValueError("unordered samples")
        cases=[]
        for i,j,k in itertools.combinations_with_replacement(range(len(rows)),3):
            flag,count,read=rows[i],rows[j],rows[k]
            closed=bool(flag["poll_mask"] & 8192)  # Linux POLLRDHUP
            queued=count["queued"]
            actual={"EAGAIN":"WouldBlock","00":"Byte(0)","EOF":"Eof"}[read["peek"]]
            prediction="Byte(0)" if queued else ("Eof" if closed else "WouldBlock")
            charge=actual!=prediction
            cases.append(dict(cuts=[i,j,k],observed=actual,fallback=prediction,charged=charge))
            article.append(f"""
proof fn {case.replace('-','_')}_{i}{j}{k}(p:Probe)
    requires admitted_probe(p),p.flag.shut=={str(closed).lower()},p.count.sent.len()-p.count.used=={queued},
        result(p.read)==ResultAtCut::{actual},
    ensures predicted(p)==ResultAtCut::{prediction},
        first_charge(example(p),seq![],3)=={str(charge).lower()},
        walk(example(p),seq![],3,true).len()=={1 if actual=="WouldBlock" else 2},
        walk(example(p),seq![],3,false).len()=={1 if prediction=="WouldBlock" else 2},
{{
    exercise(p);first_byte(p);reveal_with_fuel(first_charge,4);
}}
""")
        report[case]=cases
    return "".join(article),report,sources
