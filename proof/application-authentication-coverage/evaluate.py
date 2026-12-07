"""Bound selected native attribution failures with a partial association to a separate game law."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
PRIOR=runpy.run_path(str(HERE.parent/"application-authentication-bound/evaluate.py"))
check=PRIOR["check"]
natural=PRIOR["integer"]


def fields(row,keys,message):
    check(isinstance(row,dict) and set(row)==set(keys),message)


def native_row(row):
    fields(row,("weight","selected","censored","calls"),"invalid native row")
    check(natural(row["weight"]) and type(row["selected"]) is bool and type(row["censored"]) is bool
          and isinstance(row["calls"],list),"invalid native observation")
    histories=[]
    incorrect=row["censored"]
    local=False
    for call in row["calls"]:
        # Use the same event parser, ordered markers and ciphertext comparison
        # as the source application proof. These are independently supplied calls.
        history=[PRIOR["event"](record["event"]) for record in call]
        wrong,divergent,other=PRIOR["observe"](call,history)
        if divergent:
            raise ValueError("inconsistent source projection")
        histories.append(history)
        incorrect|=wrong
        local|=wrong and other
    return {"weight":row["weight"],"selected":row["selected"],"censored":row["censored"],
            "histories":histories,"incorrect":incorrect,"other":local}


def game_row(row):
    fields(row,("weight","events"),"invalid game row")
    check(natural(row["weight"]) and isinstance(row["events"],list),"invalid game observation")
    history=list(map(PRIOR["event"],row["events"]))
    return {"weight":row["weight"],"events":history,
            "response":PRIOR["count_failure"](history,"ReceiveI","SendR"),
            "request":PRIOR["count_failure"](history,"ReceiveR","SendI")}


def evaluate(document,response_cost,request_cost):
    fields(document,("schema","game_sha256","budget","native","game","association"),"invalid partial-association document")
    check(type(document["schema"]) is int and document["schema"]==1,"invalid coverage schema")
    check(all(isinstance(document[k],list) for k in ("native","game","association")),"missing marginal or association")
    native=list(map(native_row,document["native"]))
    game=list(map(game_row,document["game"]))
    a=sum(r["weight"] for r in native)
    b=sum(r["weight"] for r in game)
    check(a>0 and b>0,"both probability populations must have positive mass")
    selected=sum(r["weight"] for r in native if r["selected"])
    incorrect=sum(r["weight"] for r in native if r["selected"] and r["incorrect"])
    outgoing=[0]*len(native)
    incoming=[0]*len(game)
    for edge in document["association"]:
        fields(edge,("native","game","mass"),"invalid association edge")
        i,j,m=edge["native"],edge["game"],edge["mass"]
        check(natural(i) and i<len(native) and natural(j) and j<len(game) and natural(m),"invalid association index or mass")
        if m:
            r,g=native[i],game[j]
            check(r["selected"] and not r["censored"],"positive association needs a resolved selected native row")
            check(all(h==g["events"] for h in r["histories"]),"whole ordered event sequence differs")
            outgoing[i]+=m
            incoming[j]+=m
    check(all(x<=r["weight"]*b for x,r in zip(outgoing,native)),"native row capacity exceeded")
    check(all(x<=g["weight"]*a for x,g in zip(incoming,game)),"game column capacity exceeded")
    matched=sum(outgoing)
    unmatched=selected*b-matched
    censored=sum(r["weight"]*b for r in native if r["selected"] and r["censored"])
    other=sum(x for x,r in zip(outgoing,native) if r["other"])
    observed={k:sum(row["weight"] for row in game if row[k]) for k in ("response","request")}
    limits={}
    for name,doc in (("response",response_cost),("request",request_cost)):
        domain=doc["domain"]
        check(domain["query"]==PRIOR["QUERY"][name],"wrong receive correspondence")
        check(domain["game_sha256"]==document["game_sha256"] and domain["budget"]==document["budget"],
              "different game or scheduler budget")
        result=PRIOR["COST"]["evaluate"](doc,b)
        check(observed[name]<=result["failure_tickets_upper"],"cost does not cover full game "+name)
        limits[name]=result
    overlap=sum(row["weight"] for row in game if row["response"] and row["request"])
    whole_game_cap=min(b,sum(result["failure_tickets_upper"] for result in limits.values())-overlap)
    cap=unmatched+other+a*whole_game_cap
    upper=min(selected,cap//b)
    check(incorrect<=upper,"typed application count exceeds partial-association bound")
    return {"native_weight":a,"game_weight":b,"selected_native_weight":selected,"native_incorrect_or_censored":incorrect,
            "matched_grid_mass":matched,"unmatched_selected_grid_mass":unmatched,
            "censored_grid_mass_in_unmatched":censored,"covered_other_send_grid_mass":other,
            "game_failure_masses":observed,"game_both_failure_mass":overlap,"game_union_tickets_upper":whole_game_cap,"query_bounds":limits,"native_failure_tickets_upper":upper,
            "selected_probability_upper":str(Fraction(upper,selected)) if selected else None,
            "document_sha256":hashlib.sha256(json.dumps(document,sort_keys=True,separators=(",",":")).encode()).hexdigest()}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ("law","response_assumptions","request_assumptions"):
        cli.add_argument(key,type=Path)
    args=cli.parse_args()
    try:
        result=evaluate(*(json.loads(f.read_bytes()) for f in (args.law,args.response_assumptions,args.request_assumptions)))
    except (ValueError,KeyError,TypeError,OSError) as error:
        cli.exit(1,str(error)+"\n")
    print(json.dumps(result,sort_keys=True,indent=2))
