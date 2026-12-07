"""Witness a collector's nonblocking EOF retirement FIFO and its traced write."""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import time


def witness(run,pid):
    proc=Path(f"/proc/{pid}")
    if (not (proc/"root/result").samefile(run)
            or (proc/"cmdline").read_bytes().split(b"\0")[1:4]!=[b"-B",b"proof/v3-oblivious-inference/session.py",b"observe"]):
        raise ValueError("collector command or result mount differs")
    fifo=proc/"root/standby-port/eof-retire"
    if not stat.S_ISFIFO(fifo.stat().st_mode):
        raise ValueError("expected retirement FIFO")
    fds=[]
    for fd in (proc/"fd").iterdir():
        try:
            if fd.samefile(fifo):
                fds.append(int(fd.name))
        except FileNotFoundError:
            continue
    fd,=fds
    flags=int(next(row.split()[1] for row in (proc/f"fdinfo/{fd}").read_text().splitlines()
                   if row.startswith("flags:")),8)
    if flags & os.O_ACCMODE!=os.O_WRONLY or not flags & os.O_NONBLOCK:
        raise ValueError("collector retirement FIFO has different access flags")
    tid=int(next(row.split()[-1] for row in (proc/"status").read_text().splitlines()
                 if row.startswith("NSpid:")))
    # Begin at the next complete trace line; the current syscall may be pending.
    data=(run/f"checkpoint.timer.{tid}").read_bytes()
    start=data.rfind(b"\n")+1
    entry=dict(fd=fd,flags=flags,tid=tid,start=start,seen_ns=time.monotonic_ns())
    (run/"session/eof-retirement-entry.json").write_text(json.dumps(entry,indent=2)+"\n")


def archive(run):
    session=run/"session"
    w=json.loads((session/"eof-retirement-entry.json").read_bytes())
    fd=w["fd"]
    rows=(run/f"checkpoint.timer.{w['tid']}").read_bytes()[w["start"]:].decode().splitlines()
    ops=[]
    for row in rows:
        if row.startswith(f"close({fd})"):
            ops.append(row)
            break
        if row.startswith(f"write({fd:#x},"):
            ops.append(re.sub(r", 0x[0-9a-f]+,",", BUF,",row,count=1))
    (session/"eof-retirement.trace").write_text("\n".join(ops)+"\n")


def check(session,begin):
    w=json.loads((session/"eof-retirement-entry.json").read_bytes())
    fd=w["fd"]
    rows=(session/"eof-retirement.trace").read_text().splitlines()
    if (type(fd) is not int or fd<0 or w["tid"]<=0 or w["start"]<0 or not 0<w["seen_ns"]<begin
            or w["flags"] & os.O_ACCMODE!=os.O_WRONLY or not w["flags"] & os.O_NONBLOCK
            or len(rows)!=2 or not re.fullmatch(rf"write\({fd:#x}, BUF, 0x1\)\s+= 0x1",rows[0])
            or not re.fullmatch(rf"close\({fd}\)\s+= 0",rows[1])):
        raise ValueError("expected one successful nonblocking retirement write before close")
    return dict(accepted_bytes=1)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run",type=Path)
    parser.add_argument("--witness-pid",type=int)
    args=parser.parse_args()
    if args.witness_pid is None:
        archive(args.run)
    else:
        witness(args.run,args.witness_pid)
