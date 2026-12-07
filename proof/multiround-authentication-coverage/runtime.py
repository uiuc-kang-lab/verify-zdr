"""Public-history dispatcher; pass each feedback only after it is observed."""
from pathlib import Path
from secrets import randbelow
import runpy

ONE=runpy.run_path(str(Path(__file__).resolve().parents[1]/'online-authentication-coverage/policy.py'))


class Reservations:
    def __init__(self, dispatcher):
        if set(dispatcher)!={'nodes','game_readouts'}:
            raise ValueError('unexpected dispatcher format')
        self.readouts=dispatcher['game_readouts']
        self.seen={}
        self.by_history={}
        for row in dispatcher['nodes']:
            if set(row)!= {'native_prefix','game_prefix','rule'}:
                raise ValueError('unexpected dispatcher fields')
            u,v=row['native_prefix'],row['game_prefix']
            if not (isinstance(u,list) and isinstance(v,list) and len(u)==len(v)
                    and all(x is None or type(x) is str for x in u+v)):
                raise ValueError('invalid public prefix sequence')
            key=tuple(u),tuple(v)
            if key in self.by_history:
                raise ValueError('duplicate policy for one public history')
            self.by_history[key]=row['rule']
        self.native=()
        self.game=()

    def reserve(self, wire, draw=randbelow):
        current=self.by_history.get((self.native,self.game))
        if current is None or len(self.game)>=len(self.readouts):
            raise ValueError('public policy has no further reservation')
        readout=self.readouts[len(self.game)];field=readout['field']
        if field=='empty':
            if wire is not None:
                raise ValueError('empty round takes no wire token')
            feedback=None
        else:
            if field not in ('request','response') or type(wire) is not str:
                raise ValueError('expected a completed public wire token')
            if field in self.seen and self.seen[field]!=wire:
                raise ValueError('changed an already observed wire token')
            labels=readout.get('labels')
            if labels is not None and wire not in labels:
                raise ValueError('unknown public wire token')
            feedback=labels[wire] if labels is not None else wire
        chosen=ONE['sample'](current,feedback,draw)
        if field!='empty':
            self.seen[field]=wire
        self.native+=(chosen,)
        self.game+=(feedback,)
        return chosen


if __name__=='__main__':
    import argparse
    import json
    import sys
    cli=argparse.ArgumentParser(description='Reserve one native cohort for each completed public feedback.')
    cli.add_argument('rule',type=Path)
    args=cli.parse_args()
    try:
        live=Reservations(json.loads(args.rule.read_bytes()))
        for line in sys.stdin:
            print(json.dumps(live.reserve(json.loads(line))),flush=True)
    except (ValueError,TypeError,KeyError,OSError) as exc:cli.exit(1,str(exc)+'\n')
