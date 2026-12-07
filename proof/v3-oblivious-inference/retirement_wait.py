"""Sample a retained worker's one-byte retirement read on the x86-64 fixture host."""
import argparse
import json
import os
from pathlib import Path
import platform
import stat
import time

from standby_worker import PREARMED_BUILDS,RETAINED_BUILDS,digest,locked_bytes


def sample_wait(worker,expected_fifo,after_record=False):
    proc=Path(f"/proc/{worker}")
    binary=digest(proc/"exe")
    if platform.machine()!="x86_64" or binary not in RETAINED_BUILDS or not expected_fifo.samefile(proc/"root/retire"):
        raise ValueError("wrong worker, architecture or retirement FIFO")
    task=proc
    if binary in PREARMED_BUILDS:
        matches=[t for t in (proc/"task").iterdir() if (t/"comm").read_text().strip()=="v3-retire"]
        if not matches:
            raise BlockingIOError("retirement reader has not started")
        task,=matches
        if int(task.name)==worker:
            raise ValueError("expected separate retirement reader")
    begin=time.monotonic_ns()
    call=(task/"syscall").read_text().split()
    if len(call)!=9 or int(call[0],0)!=0 or int(call[3],0)!=1:
        raise BlockingIOError("worker is outside a one-byte read")
    fd=proc/"fd"/str(int(call[1],0))
    if not stat.S_ISFIFO(fd.stat().st_mode) or not fd.samefile(expected_fifo):
        raise ValueError("worker read is outside its retirement FIFO")
    locked=locked_bytes(worker)
    cpus=sorted(os.sched_getaffinity(int(task.name)))
    if (task/"syscall").read_text().split()!=call:
        raise BlockingIOError("worker syscall changed during observation")
    sample=dict(worker_sha256=binary,read_bytes=1,locked_bytes=locked,begin_ns=begin,end_ns=time.monotonic_ns())
    if binary in PREARMED_BUILDS:
        sample.update(reader_tid=int(task.name),reader_cpus=cpus)
        if after_record:
            nstid=int(next(row.split()[-1] for row in (task/"status").read_text().splitlines()
                           if row.startswith("NSpid:")))
            main=(proc/"syscall").read_text().split()
            # On this x86-64 Linux image pthread_join can wait on the reader's TID.
            if (len(main)==9 and int(main[0],0)==202 and int(main[2],0)&~(128|256) in (0,9)
                    and int(main[3],0)==nstid and (proc/"syscall").read_text().split()==main):
                sample.update(main_futex_op=int(main[2],0),main_expected_tid=int(main[3],0),reader_namespace_tid=nstid)
            if len(main)==9 and int(main[0],0)==0 and int(main[3],0)==1:
                grant_fd=proc/"fd"/str(int(main[1],0))
                if grant_fd.samefile(proc/"root/grant") and (proc/"syscall").read_text().split()==main:
                    sample["main_waiting_for_grant"]=True
            sample["end_ns"]=time.monotonic_ns()
    return sample


def witness(run,worker,collector):
    observer=Path(f"/proc/{collector}/root")
    proc=Path(f"/proc/{worker}")
    if not (observer/"result").samefile(run) or not (observer/"standby-port/grant").samefile(proc/"root/grant"):
        raise ValueError("worker or collector differs from selected capture")
    sample=sample_wait(worker,proc/"root/retire",after_record=True)
    (run/"session/retirement-wait.json").write_text(json.dumps(sample,indent=2)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run",type=Path)
    parser.add_argument("worker",type=int,nargs="?")
    parser.add_argument("collector",type=int,nargs="?")
    parser.add_argument("--admission-pid",type=int)
    args=parser.parse_args()
    if args.admission_pid is not None:
        deadline=time.monotonic()+5
        while True:
            try:
                print(json.dumps(sample_wait(args.admission_pid,args.run)))
                break
            except BlockingIOError:
                if time.monotonic()>=deadline:
                    raise
                time.sleep(.001)
    elif args.worker and args.collector:
        witness(args.run,args.worker,args.collector)
    else:
        parser.error("provide a worker and collector PID or --admission-pid")
