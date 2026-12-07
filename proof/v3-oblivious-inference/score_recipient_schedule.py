"""Score a public uniform dispatch-delay law against a signed consuming-read fixture."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from consuming_reads import read_bounds
from replay_session import replay


def score(verifier, archive, widths):
    evidence = replay(verifier,archive,require_public_eof=True)
    report = json.loads((archive/"summary.json").read_bytes())
    stage = report["staged_output"]
    anchor = stage["armed_ns"]
    calls = report["recipient_reads"]["calls"]
    answer = evidence["private_client_output_on_fixture"].encode()
    # Use EOF-relative integer times. The product sampler needs strictly
    # ordered write/close times throughout its entire support.
    write = stage["target_ns"]-anchor
    close = stage["close_target_ns"]-anchor
    if not widths or min(widths)<=0 or write+max(widths)>close:
        raise ValueError("widths must give a nonempty ordered dispatch grid")
    horizon = max(calls[-1][3],anchor+close+max(widths)-1)
    bounds = [read_bounds(answer,calls,anchor,horizon,all_instants=flag) for flag in (True,False)]
    def counts(rect,width):
        if rect is None:
            return 0,0
        def intersection(key,start):
            lo, hi = rect[key]
            return max(0,min(hi,start+width-1)-max(lo,start)+1)
        return intersection("write_ns",write),intersection("close_ns",close)
    laws = []
    for width in widths:
        wl,cl = counts(bounds[0],width)
        wh,ch = counts(bounds[1],width)
        laws.append(dict(width_ns=width, dispatch_pairs=width**2,
            matching_pairs_inclusive=[wl*cl,wh*ch],
            match_probability_independent=[str(Fraction(wl*cl,width**2)),str(Fraction(wh*ch,width**2))],
            match_probability_arbitrary_dependence=[
                str(Fraction(max(0,wl+cl-width),width)),str(Fraction(min(wh,ch),width))]))
    return dict(archive=archive.name, read_calls=len(calls), forced_eof_relative_ns=bounds[0],
                possible_eof_relative_ns=bounds[1], uniform_marginal_laws=laws)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier",type=Path)
    cli.add_argument("archive",type=Path)
    cli.add_argument("--width-ns",type=int,action="append",required=True)
    args=cli.parse_args()
    print(json.dumps(score(args.verifier,args.archive,args.width_ns),indent=2))
