"""Count user instructions from exec through exit for balanced complete-record controls."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import random
import struct
import sys
import time

from addressed_reference import ADDRESSED_EXIT, GATED_EXIT, digest
from measure_paired_encoder import perf_event, read_count


def trial(binary, cpu, label, *, gated=False):
    source, sender = os.pipe()
    reader, output = os.pipe()
    gate, release = os.pipe()
    ready, signal = os.pipe()
    words = {"A": (1,151643,0), "B": (2,0,1), "C": (0,0,0), "D": (1,151643,0)}
    if gated:
        # B and C differ only in the receipt. C and D withhold different records.
        words.update(C=words["B"], D=(0,0,0))
    frame = struct.pack(">4I",0x56334131,*words[label])
    if gated:
        frame = bytes([label in ("A","B")]) + frame
    os.write(sender,frame)
    os.close(sender)
    pid = os.fork()
    if pid == 0:
        try:
            os.sched_setaffinity(0,{cpu})
            os.dup2(source,0)
            os.dup2(output,1)
            os.dup2(os.open(os.devnull,os.O_WRONLY),2)
            os.close(release)
            os.write(signal,b"R")
            if os.read(gate,1) == b"G":
                os.execv(binary,[str(binary)])
        finally:
            os._exit(125)
    for fd in (source,output,gate,signal):
        os.close(fd)
    try:
        assert os.read(ready,1) == b"R"
        with perf_event(pid,binary,None) as event:
            start = time.monotonic_ns()
            os.write(release,b"G")
            _, status, usage = os.wait4(pid,0)
            pid = None
            elapsed = time.monotonic_ns()-start
            count, running = read_count(event)
        data = os.read(reader,4096)
        refused = label == "C" or (gated and label == "D")
        assert os.waitstatus_to_exitcode(status) == (65 if refused else 0)
        assert data == (b'!"' if label == "B" else b"")
        return [label, round(usage.ru_utime*1e9), round(usage.ru_stime*1e9), elapsed,
                count, running, running, usage.ru_minflt, usage.ru_majflt,
                usage.ru_nvcsw, usage.ru_nivcsw, hashlib.sha256(data).hexdigest()]
    finally:
        for fd in (ready,release,reader):
            os.close(fd)
        if pid is not None:
            os.waitpid(pid,0)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary",type=Path)
    cli.add_argument("--parent-cpu",type=int,default=8)
    cli.add_argument("--child-cpu",type=int,default=5)
    args = cli.parse_args()
    pin = digest(args.binary)
    if pin not in (ADDRESSED_EXIT,GATED_EXIT):
        raise ValueError("different addressed output sidecar")
    os.sched_setaffinity(0,{args.parent_cpu})
    trial(args.binary,args.child_cpu,"A",gated=pin==GATED_EXIT)
    rows = csv.writer(sys.stdout,lineterminator="\n")
    rows.writerow("block slot label user_ns sys_ns elapsed_ns instructions enabled_ns running_ns minor_faults major_faults voluntary involuntary output_sha256".split())
    rng = random.Random(62146)
    for group in range(4):
        orders = ["ABDC","BCAD","CDBA","DACB"]
        rng.shuffle(orders)
        for block, order in enumerate(orders):
            for slot, label in enumerate(order):
                rows.writerow([4*group+block,slot,*trial(args.binary,args.child_cpu,label,gated=pin==GATED_EXIT)])
