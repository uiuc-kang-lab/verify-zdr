"""Validate whole-tree host PMU sweeps in the traced launcher's event order."""
from host_task_lifecycle import require


def validate(record, tasks):
    samples=record["birth_samples"]
    require(isinstance(samples,list) and len(samples)==len(tasks),"missing birth sweep")
    live=set()
    last={}
    rows=record["events"]
    for i,row in enumerate(rows):
        kind,tid,birth,*rest=row
        if kind=="counter_stop":
            require(all(a<=b for a,b in zip(last[birth],rest)),"terminal counter regressed")
            live.remove(birth)
        if kind!="counter_start":
            continue
        require(i>0 and rows[i-1][:3]==[tasks[birth]["kind"],tid,birth],"enable separated from birth")
        live.add(birth)
        entry=samples[birth-1]
        require(isinstance(entry,dict) and set(entry)=={"birth","event","before","after"} and
                type(entry["birth"]) is int and entry["birth"]==birth and
                type(entry["event"]) is int and entry["event"]==i+1,"incorrect sweep anchor")
        for side in ("before","after"):
            observed=entry[side]
            require(isinstance(observed,list) and len(observed)==len(live),"incomplete live PMU sweep")
            for expected,sample in zip(sorted(live),observed):
                require(isinstance(sample,list) and len(sample)==4 and
                        all(type(n) is int and 0<=n<2**64 for n in sample) and
                        sample[0]==expected and sample[2]==sample[3] and (sample[2]>0 or sample[1]==0),
                        "invalid live PMU sample")
                require(all(a<=b for a,b in zip(last.get(expected,(0,0,0)),sample[1:])),
                        "live PMU regressed")
                last[expected]=sample[1:]
        held={birth,tasks[birth]["parent"]}
        for a,b in zip(entry["before"],entry["after"]):
            if a[0] in held:
                require(a[1]==b[1],"stopped task advanced during sweeps")
            if a[0]==birth:
                require(a[1]==0,"newborn ran before enrollment")


def cut(record, tasks, birth):
    """Per-lifetime cumulative bounds at the single instant between both completed sweeps."""
    entry=record["birth_samples"][birth-1]
    active={a[0]:(a[1],b[1]) for a,b in zip(entry["before"],entry["after"])}
    return {key: active[key] if key in active else (0,0) if key>birth else
            (task["instructions"],task["instructions"]) for key,task in tasks.items()}


def interval(left,right):
    per_task={}
    for birth,(start_lo,start_hi) in left.items():
        end_lo,end_hi=right[birth]
        require(start_hi<=end_lo,"overlapping or out-of-order cumulative sweeps")
        per_task[birth]=[end_lo-start_hi,end_hi-start_lo]
    return dict(bounds=[sum(x[i] for x in per_task.values()) for i in (0,1)],per_task=per_task)


def exchange(record,host):
    from host_exchange_envelope import analyze
    from host_task_lifecycle import SWEPT,replay
    require(record["format"]==SWEPT,"exchange cut requires birth sweeps")
    tasks=replay(record)
    scope=analyze(record,host)
    opening=scope["proxy_birth"]
    closing=record["events"][scope["closing_event"]-1][2]
    require(opening<closing and all(record["birth_samples"][b-1]["event"]==e+1 for b,e in
            ((opening,scope["opening_event"]),(closing,scope["closing_event"]))),"wrong exchange cuts")
    a,b=cut(record,tasks,opening),cut(record,tasks,closing)
    start={k:(0,0) for k in tasks}
    end={k:(t["instructions"],t["instructions"]) for k,t in tasks.items()}
    return dict(opening_birth=opening,closing_birth=closing,before=interval(start,a),
                between=interval(a,b),after=interval(b,end),
                terminal=sum(t["instructions"] for t in tasks.values()))


def comparison(admitted,refused):
    a,b=admitted["between"]["bounds"],refused["between"]["bounds"]
    return [b[0]-a[1],b[1]-a[0]]


if __name__=="__main__":
    import argparse
    import json
    from pathlib import Path
    from host_exchange_envelope import certified
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("archive","identity","recipient_verifier","service_verifier"):
        cli.add_argument(arg,type=Path)
    cli.add_argument("--stack-response-wire",action="store_true",help="require the inline response-buffer enrollment")
    args=cli.parse_args()
    epochs=certified(**vars(args))
    result={}
    for arm in epochs:
        path=args.archive/("counted-"+arm)
        result[arm]=exchange(json.loads((path/"host-lifecycle.json").read_bytes()),
                             json.loads((path/"host.json").read_bytes()))
        result[arm].update({key:epochs[arm][key] for key in ("challenge_sha256","service_epoch","recipient_epoch")})
    result["refused_minus_admitted"]=comparison(**result)
    print(json.dumps(result,indent=2))
