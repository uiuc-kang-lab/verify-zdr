"""Calibrate public response tickets and compute a finite issuer overlap certificate."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path
import re


def natural(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a nonnegative integer")
    return value


def hex_digest(text):
    if not isinstance(text,str) or not re.fullmatch(r"[0-9a-f]{64}",text):
        raise ValueError("expected a 32-byte lowercase hex value")
    return text


def claims(document):
    found={}
    seen=set()
    for name,item in document["claims"].items():
        if set(item)!={"context","key","challenge","deployment","request","response","binding"}:
            raise ValueError("claim field mismatch")
        deploy=tuple(map(hex_digest,item["deployment"]))
        key=(natural(item["context"]),hex_digest(item["key"]),hex_digest(item["challenge"]),deploy,
             natural(item["request"]),natural(item["response"]),hex_digest(item["binding"]))
        if (not isinstance(name,str) or not name or key in seen or len(deploy)!=4
                or key[0]>=2**64 or key[4]>=2**32 or key[5]>=2**32):
            raise ValueError("invalid or multiply named claim")
        seen.add(key)
        found[name]=key
    return found


def response(value):
    if value in ("denied","missing","malformed"):
        return value
    if (isinstance(value,str) and value.startswith("evidence:") and
            re.fullmatch(r"(?:[0-9a-f]{2}){1,16384}",value[9:])):
        return value
    raise ValueError("invalid normalized response")


def event(pair,registry):
    claim,result=pair
    if claim not in registry:
        raise ValueError("unknown claim in log")
    return claim,response(result)


def path(items,registry):
    return tuple(event(pair,registry) for pair in items)


def population(items,registry):
    out=Counter()
    for row in items:
        out[path(row["log"],registry)]+=natural(row["weight"])
    return out


def apportion(counts):
    total=sum(counts.values())
    if not total:
        return []
    # Hamilton (largest remainder) on the exact integer frequencies.
    widths={r:256*n//total for r,n in counts.items()}
    order=sorted(counts,key=lambda r:(-(256*counts[r]%total),r))
    for r in order[:256-sum(widths.values())]:
        widths[r]+=1
    return [[widths[r],r] for r in sorted(widths) if widths[r]]


def calibrate(document):
    registry=claims(document)
    training=population(document["training"],registry)
    groups=defaultdict(Counter)
    for trace,n in training.items():
        if n:
            for i,(claim,result) in enumerate(trace):
                groups[(trace[:i],claim)][result]+=n
    rows=[]
    seen=set()
    for entry in document["plan"]:
        past=path(entry["prefix"],registry)
        q=entry["claim"]
        if past in seen or q not in registry:
            raise ValueError("ambiguous plan prefix or unknown claim")
        seen.add(past)
        rows.append({"prefix":list(past),"claim":q,"bands":apportion(groups[(past,q)])})
    return {"claims":document["claims"],"rows":rows}


def prepare(document):
    registry=claims(document)
    policy={}
    bands={}
    for row in document["rows"]:
        prefix=path(row["prefix"],registry)
        c=row["claim"]
        if c not in registry:
            raise ValueError("unknown row claim")
        allotted=0
        counts=Counter()
        for n,r in row["bands"]:
            r=response(r)
            allotted+=natural(n)
            counts[r]+=n
        if allotted>256:
            raise ValueError("more than 256 allocated tickets")
        counts["missing"]+=256-allotted
        # Matches the checked Rust last-matching-row priority.
        policy[prefix]=c
        bands[(prefix,c)]=counts
    return registry,policy,bands


def sample(document):
    """Run the public policy on caller-supplied byte tickets, in order."""
    registry,policy,_=prepare(document)
    tickets=document["tickets"]
    if not isinstance(tickets,str) or not re.fullmatch(r"(?:[0-9a-f]{2})*",tickets):
        raise ValueError("tickets must be a lowercase hexadecimal byte string")
    lookup={(path(row["prefix"],registry),row["claim"]):row["bands"] for row in document["rows"]}
    trace=()
    for ticket in bytes.fromhex(tickets):
        claim=policy.get(trace)
        if claim is None:
            break
        value="missing"
        for width,result in lookup[(trace,claim)]:
            if ticket<width:
                value=result
                break
            ticket-=width
        trace+=((claim,value),)
    return {"log":trace,"consumed":len(trace)}


def likelihood(policy,bands,trace,horizon):
    if len(trace)>horizon:
        return 0
    tickets=1
    for i,(q,r) in enumerate(trace):
        h=trace[:i]
        if policy.get(h)!=q:
            return 0
        tickets*=bands[(h,q)][r]
    if len(trace)<horizon and trace in policy:
        return 0
    return tickets*256**(horizon-len(trace))


def bound(document):
    registry,policy,bands=prepare(document)
    known=population(document["known"],registry)
    total=natural(document["source_total"])
    horizon=natural(document["horizon"])
    if known.total()>total:
        raise ValueError("covered weights exceed supplied source total")
    tape_mass=256**horizon
    covered=sum(min(weight*tape_mass,likelihood(policy,bands,w,horizon)*total)
                for w,weight in known.items() if weight)
    denominator=total*tape_mass
    return {"source_total":total,"known_total":known.total(),"horizon":horizon,
            "tape_mass":tape_mass,"common_numerator":covered,"loss_numerator":denominator-covered,
            "denominator":denominator,"loss_bound":str(Fraction(denominator-covered,denominator)) if denominator else None,
            "complete_if_counts_valid":known.total()==total}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("operation",choices=("calibrate","sample","bound"))
    cli.add_argument("document",type=Path)
    args=cli.parse_args()
    document=json.loads(args.document.read_bytes())
    result={"calibrate":calibrate,"sample":sample,"bound":bound}[args.operation](document)
    print(json.dumps(result,indent=2,sort_keys=True))
