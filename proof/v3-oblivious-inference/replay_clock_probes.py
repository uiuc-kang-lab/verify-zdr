"""Replay the independent recipient against real syscall brackets and the public clock."""
import json
from pathlib import Path

from replay_wake_order import COUNT, READY, stamp

STEP = 250_000
WRITE = 1_000_000_000
CLOSE = 1_400_000_000
LAG = 125_000
TRACE = "clock-reader.trace"


def guard(base, lo, hi):
    if hi < base:
        return None
    latest = base + min(1023, (hi - base) // STEP) * STEP
    return lo - latest


def reply(size, command, phase):
    if command == "count":
        return 0 if phase == 0 else size
    return (0, 1, 17)[phase]


def phase(t, w, c):
    return int(t >= w) + int(t >= c)


def check(s):
    from replay_session import staged_bounds
    stage = s["staged_output"]
    eof = stage["armed_ns"]
    result = staged_bounds(s, eof)
    draw = result["target_randomness"]
    if "release_word_hex" not in result:
        raise ValueError("expected a fixed-width release word")
    size = result["answer_bytes"]
    wt = WRITE + draw["write_ticket"] * STEP
    ct = CLOSE + draw["close_ticket"] * STEP
    ws, we = (t-eof for t in stage["write_ns"])
    cs, ce = (t-eof for t in stage["close_ns"])
    calls = s["clock_probes"]
    if not isinstance(calls, list) or len(calls) != 2:
        raise ValueError("expected two clock probes")
    replayed = []
    target, cmd = 1_127_875_000, "count"
    previous = 0
    for call in calls:
        if not isinstance(call, list) or len(call) != 5:
            raise ValueError("malformed clock probe")
        deadline, command, lo, hi, value = call
        if (any(type(x) is not int for x in (deadline,lo,hi,value)) or deadline != target or command != cmd
                or not deadline <= lo <= hi or lo < previous):
            raise ValueError("invalid public probe schedule")
        first, last = phase(lo,we,ce), phase(hi,ws,cs)
        real = {reply(size,command,k) for k in range(first,last+1)}
        if value not in real:
            raise ValueError("probe contradicts actual publication brackets")
        first, last = phase(lo,wt+LAG,ct+LAG), phase(hi,wt+LAG,ct+LAG)
        simulated = {reply(size,command,k) for k in range(first,last+1)}
        g = [guard(base,lo,hi) for base in (WRITE,CLOSE)]
        uncertain = [[i for i in range(1024) if base+i*STEP <= hi and lo < base+i*STEP+LAG]
                     for base in (WRITE, CLOSE)]
        replayed.append(dict(deadline_ns=target, cmd=command, syscall_ns=[lo,hi], actual=value,
                             possible_actual=sorted(real), possible_simulated=sorted(simulated),
                             forced_equal=real == simulated == {value}, all_slot_margin_ns=g,
                             uncertain_write_slots=uncertain[0], uncertain_close_slots=uncertain[1]))
        previous = hi
        target,cmd = (1_528_125_000,"ready") if value else (1_191_875_000,"count")
    return dict(probes=replayed, allowed_dispatch_lateness_ns=LAG,
                reached_brackets_within_250us=all(p["syscall_ns"][1]-p["deadline_ns"]<=250_000 for p in replayed),
                actual_within_allowance=(wt<=ws<=we<=wt+LAG and ct<=cs<=ce<=ct+LAG),
                brackets_clear_for_every_slot=all(
                    g is None or g>=LAG for probe in replayed for g in probe["all_slot_margin_ns"]))


def kernel_rows(summary, raw, extract=False):
    eof = summary["wake_clock_origin_ns"] + summary["staged_output"]["armed_ns"]
    calls = summary["clock_probes"]
    if extract:
        start = next((i for i,row in enumerate(raw) if stamp(row)==eof+calls[0][0]),None)
        if start is None:
            raise ValueError("first public sleep missing")
        raw = raw[start:]
    if len(raw) != 4:
        raise ValueError("expected exactly two sleep/probe pairs")
    reader = None
    for call, timer, probe in zip(calls, raw[::2], raw[1::2]):
        delay, cmd, _, _, value = call
        if stamp(timer)!=eof+delay:
            raise ValueError("reader clock deadline differs")
        if cmd=="count":
            match=COUNT.fullmatch(probe)
            if not match or int(match[2])!=value:
                raise ValueError("kernel count differs")
        else:
            match=READY.fullmatch(probe)
            if not match or (match[2] is not None and match[2]!=match[1]):
                raise ValueError("different poll result")
            flags={None:0,"POLLIN":1,"POLLHUP":16,"POLLIN|POLLHUP":17}[match[3]]
            if flags!=value:
                raise ValueError("kernel readiness differs")
        if reader is not None and reader!=match[1]:
            raise ValueError("probe moved to another descriptor")
        reader=match[1]
    return raw


def replay(archive, require_kernel=False):
    summary=json.loads((archive/"summary.json").read_bytes())
    result=check(summary)
    if require_kernel or (archive/TRACE).exists():
        kernel_rows(summary,(archive/TRACE).read_text().splitlines())
        result["verified_reader_syscalls"]=4
    return result


if __name__=="__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive",type=Path)
    cli.add_argument("--extract",type=Path)
    args=cli.parse_args()
    if args.extract:
        summary=json.loads((args.archive/"summary.json").read_bytes())
        check(summary)
        rows=kernel_rows(summary,args.extract.read_text().splitlines(),extract=True)
        with (args.archive/TRACE).open("x") as out:
            out.write("\n".join(rows)+"\n")
    print(json.dumps(replay(args.archive),indent=2))
