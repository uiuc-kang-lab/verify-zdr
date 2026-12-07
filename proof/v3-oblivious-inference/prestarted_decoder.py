"""Witness the enrolled private decoder waiting for its first addressed record."""
import argparse
import json
from pathlib import Path
import re
import time

from addressed_reference import REFERENCE_BUILDS,digest

INPUT=re.compile(r"read\(0, (0x[0-9a-f]+), (0x[0-9a-f]+)")
OUTPUT=re.compile(r"write\(0x1, (0x[0-9a-f]+), (0x[0-9a-f]+)")


def witness(run,pid):
    proc=Path("/proc")/str(pid)
    if ((proc/"cmdline").read_bytes()!=b"/reference\x00open\x00"
            or not (proc/"root/result").samefile(run)):
        raise ValueError("decoder command or trace mount differs")
    binary=digest(proc/"exe")
    if binary not in REFERENCE_BUILDS:
        raise ValueError("private decoder executable differs")
    tid=int(next(row for row in (proc/"status").read_text().splitlines()
                 if row.startswith("NSpid:")).split()[-1])
    trace=run/f"checkpoint.timer.{tid}"
    rows=trace.read_text().splitlines()
    if not rows or not INPUT.fullmatch(rows[-1]) or any(
            INPUT.match(row) or OUTPUT.match(row) for row in rows[:-1]):
        raise ValueError("expected first stdin read pending before any stdout write")
    evidence=dict(binary=binary,tid=tid,seen_ns=time.monotonic_ns(),demand=int(INPUT.fullmatch(rows[-1])[2],16))
    (run/"session/private-decoder-entry.json").write_text(json.dumps(evidence,indent=2)+"\n")


def archive(run):
    session=run/"session"
    w=json.loads((session/"private-decoder-entry.json").read_bytes())
    rows=(run/f"checkpoint.timer.{w['tid']}").read_text().splitlines()
    selected=[re.sub(r"^(\w+\((?:0|0x1), )0x[0-9a-f]+",r"\1BUF",row)
              for row in rows if INPUT.match(row) or OUTPUT.match(row)]
    (session/"private-decoder.trace").write_text("\n".join(selected)+"\n")


def check(session,record,report,answer):
    from development_profiles import DISPATCH_COVER
    w=json.loads((session/"private-decoder-entry.json").read_bytes())
    events=record["events"]
    taken = "slot_taken_ns" if record.get("joined_handoff") == "direct-slot-v1" else "private_read_return_ns"
    cut=report["readiness"]["deadline_ns"]
    if (report["client_sha256"]!=DISPATCH_COVER or report["readiness"]["bit"]!=1
            or w["binary"]!=record["binary"] or type(w["tid"]) is not int or w["tid"]<=0
            or w["tid"]==report["checkpoint_client_pid"] or type(w["seen_ns"]) is not int
            or not events["decoder_started_ns"]<=w["seen_ns"]<cut
            or not cut<=events["client_success_seen_ns"]<=events[taken]):
        raise ValueError("invalid pre-cutoff decoder wait")
    rows=(session/"private-decoder.trace").read_text().splitlines()
    first=re.fullmatch(r"read\(0, BUF, (0x[0-9a-f]+)\)\s+= 0x10",rows[0]) if rows else None
    if not first or int(first[1],16)!=w["demand"] or not 16<=w["demand"]:
        raise ValueError("expected one complete addressed stdin record")
    accepted=0
    for row in rows[1:]:
        m=re.fullmatch(r"write\(0x1, BUF, (0x[0-9a-f]+)\)\s+= (0x[0-9a-f]+)",row)
        if not m or not 0<int(m[2],16)<=int(m[1],16):
            raise ValueError("unexpected private decoder input/output trace")
        accepted+=int(m[2],16)
    if accepted!=len(answer):
        raise ValueError("private decoder write count differs")
    return dict(wait_seen_before_cutoff_ns=cut-w["seen_ns"],stdin_record_bytes=16,stdout_bytes=accepted)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run",type=Path)
    cli.add_argument("--witness-pid",type=int)
    args=cli.parse_args()
    if args.witness_pid is None:
        archive(args.run)
    else:
        witness(args.run,args.witness_pid)
