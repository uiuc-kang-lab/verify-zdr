"""Exact adaptive non-consuming poll advantage for a supplied finite timing law."""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path


def probability(x):
    if type(x) not in (int,str):
        raise ValueError("probabilities must be integers or exact rational strings")
    value=Fraction(x)
    if value<0:
        raise ValueError("negative probability")
    return value


def optimal_polls(rows, budget):
    if type(budget) is not int or budget<0:
        raise ValueError("poll budget must be a nonnegative integer")
    mass={}
    total=[0,0]
    for row in rows:
        pub,close=row["publication_ns"],row["closure_ns"]
        if any(t is not None and type(t) is not int for t in (pub,close)):
            raise ValueError("event times must be integer ticks or null")
        if pub is not None and close is not None and close<pub:
            raise ValueError("closure precedes publication")
        p,q=probability(row["genuine"]),probability(row["cover"])
        total[0]+=p
        total[1]+=q
        mass[pub,close]=mass.get((pub,close),0)+p-q
    if total!=[1,1]:
        raise ValueError("each timing law must sum to one")
    # Same-time mass that cancels can never affect any test score.
    cuts=[cut for cut,w in mass.items() if w]
    ticks=sorted({t for cut in cuts for t in cut if t is not None})
    masks=[]
    for t in ticks:
        groups=[0]*4
        for i,(pub,close) in enumerate(cuts):
            flag=2*int(pub is not None and pub<=t)+int(close is not None and close<=t)
            groups[flag]|=1<<i
        masks.append(groups)

    @lru_cache(None)
    def rewards(live):
        signed=[mass[cut] for i,cut in enumerate(cuts) if live & (1<<i)]
        return max(0,sum(signed)),sum(w for w in signed if w>0)

    @lru_cache(None)
    def best(live, start, left):
        score,ceiling=rewards(live)
        first=None
        if not left or score==ceiling:
            return score,first
        for j in range(start,len(ticks)):
            children=[live & mask for mask in masks[j] if live & mask]
            if len(children)<2:
                continue
            candidate=sum(best(child,j+1,left-1)[0] for child in children)
            if candidate>score:
                score,first=candidate,ticks[j]
                if score==ceiling:
                    break
        return score,first

    live=(1<<len(cuts))-1
    score,first=best(live,0,min(budget,len(ticks)))
    return dict(advantage=str(score),first_poll_ns=first,full_joint_tv=str(rewards(live)[1]))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("law",type=Path)
    cli.add_argument("--polls",type=int,required=True)
    args=cli.parse_args()
    print(json.dumps(optimal_polls(json.loads(args.law.read_bytes()),args.polls),indent=2))
