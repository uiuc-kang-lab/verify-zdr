"""Evaluate an original packet receive correspondence on an explicit resource domain."""
import argparse
from fractions import Fraction
import json
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conclusion import HERE, QUERIES, risk, text_hash

CONCLUSIONS = HERE / "conclusions.json"
PIN = "09b03f95da0100046b40a1fecd7134fde57497035371142070f87601110a452f"
SCHEMA = "fv-zdr-packet-authentication-cost-v1"


def scope(query, epochs, attempts, commands):
    if query not in QUERIES:
        raise ValueError("expected a receive correspondence")
    ledger = CONCLUSIONS.read_text()
    if text_hash(ledger) != PIN:
        raise ValueError("different authentication conclusions")
    frozen = json.loads(ledger)
    entry = frozen["queries"][query]
    packet = risk.resources.underlying()
    resources = risk.resources.specialize(epochs, attempts, commands)
    aliases = packet["time_aliases"] | frozen["additional_aliases"]
    names = {"#"+k: "q_"+v[0] for k,v in risk.resources.PORTS.items()}
    names.update({k:str(v) for k,v in resources["replication"].items()})
    def specialize(text):
        return risk.resources.RESOURCE.sub(lambda m: names[m[0]], text)
    calls, terms = risk.flatten(entry["bound"])
    caps = resources["replication"] | {"#"+key:value for key,value in resources["driver_query_caps"].items()}
    domain = {
        "schema": SCHEMA, "query": query, "statement": entry["statement"],
        "game_sha256": frozen["game_sha256"], "conclusions_sha256": PIN,
        "expression_sha256": entry["bound_sha256"], "expression": specialize(entry["bound"]),
        "outer_resource_caps": caps, "budget": resources["budget"],
        "query_domains": resources["finite_maximum_over_integer_query_bounds"],
        "primitive_calls": list(map(specialize, calls)),
        "time_aliases": {key:specialize(aliases[key]) for key in entry["time_aliases"]},
    }
    return domain, calls, terms


def template(query, epochs, attempts, commands=None):
    domain,calls,_ = scope(query, epochs, attempts, commands)
    families = sorted({call.partition("(")[0] for call in calls if call != risk.RECIPROCAL})
    return {"domain":domain, "primitive_upper":{f:{"upper":None,"basis":None} for f in families},
            "hashoutput_cardinality":{"lower":None,"basis":None}}


def supported(record, key):
    if (not isinstance(record,dict) or set(record)!={key,"basis"}
            or not isinstance(record["basis"],str) or not record["basis"].strip()):
        raise ValueError("supply the value and scope/justification for each "+key)
    return record[key]


def calculation(document):
    if not isinstance(document,dict) or set(document)!={"domain","primitive_upper","hashoutput_cardinality"}:
        raise ValueError("expected a complete authentication cost document")
    try:
        given = document["domain"]
        budget = given["budget"]
        domain,calls,terms = scope(given["query"],budget["epochs"],budget["attempts"],budget["public_commands"])
    except (KeyError,TypeError) as exc:
        raise ValueError("invalid query or budget") from exc
    if risk.digest(given)!=risk.digest(domain):
        raise ValueError("different query domain, primitive calls or runtime alias")
    families={call.partition("(")[0] for call in calls if call!=risk.RECIPROCAL}
    records=document["primitive_upper"]
    if not isinstance(records,dict) or set(records)!=families:
        raise ValueError("supply exactly the primitive families used by this query")
    upper={name:risk.ratio(supported(record,"upper")) for name,record in records.items()}
    cardinality=supported(document["hashoutput_cardinality"],"lower")
    if type(cardinality) is not int or cardinality<1:
        raise ValueError("the hash output cardinality needs a positive integer lower bound")
    upper[risk.RECIPROCAL]=Fraction(1,cardinality)
    caps=[domain["outer_resource_caps"][name] for name in risk.COUNTS]
    contributions=dict.fromkeys(upper,Fraction())
    for coefficient,powers,leaf in terms:
        family=calls[leaf].partition("(")[0]
        factor=coefficient*prod(caps[i]**k for i,k in powers)
        contributions[family]+=factor*upper[family]
    return domain,contributions


def risk_upper(document):
    """Return the uncapped rational upper expression for this one failure event."""
    _,terms=calculation(document)
    return sum(terms.values(),Fraction())


def evaluate(document, weight):
    """Return the largest integer bad mass allowed by the stated probability bound."""
    if type(weight) is not int or weight<=0:
        raise ValueError("supply a positive integer experiment weight")
    domain,terms=calculation(document)
    bound=sum(terms.values(),Fraction())
    return {"query":domain["query"],"numerator":bound.numerator,"denominator":bound.denominator,
            "failure_tickets_upper":min(weight,weight*bound.numerator//bound.denominator),
            "experiment_weight":weight,"domain_sha256":risk.digest(domain),
            "assumptions_sha256":risk.digest(document),
            "contributions":{key:str(value) for key,value in terms.items()}}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    modes=cli.add_subparsers(dest="mode",required=True)
    prep=modes.add_parser("template")
    prep.add_argument("--query",choices=QUERIES,required=True)
    prep.add_argument("--epochs",type=int,required=True)
    prep.add_argument("--attempts",type=int,required=True)
    prep.add_argument("--commands",type=int)
    run=modes.add_parser("evaluate")
    run.add_argument("assumptions",type=Path)
    run.add_argument("--weight",type=int,required=True)
    args=cli.parse_args()
    try:
        if args.mode=="template":
            result=template(args.query,args.epochs,args.attempts,args.commands)
        else:
            result=evaluate(json.loads(args.assumptions.read_bytes()),args.weight)
    except (ValueError,OSError) as error:
        cli.exit(1,str(error)+"\n")
    print(json.dumps(result,indent=2,sort_keys=True))
