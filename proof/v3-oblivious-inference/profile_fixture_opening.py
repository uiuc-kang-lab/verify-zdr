"""Bracket post-opening launcher work with a per-thread PMU in local socket trials."""
import argparse
from contextlib import ExitStack
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from unittest.mock import patch

import private_ingress_hardware as collector
import native_serial_bytes as native
import random_opening_fixture as selection
from host_task_lifecycle import read_counter, require, start_counter, stop_counter
from late_input_control import MARKER
from test_detached_caller_pmu import DetachedHardware


ORDER=("input_opening_tid_start","input_opening_tid_end","draw_start","draw_end",
       "file_read_start","file_read_end","digest_start","digest_end","request_read_start",
       "request_read_end","request_archive_start","request_archive_end",
       "before_request_tid_start","before_request_tid_end")

NAMES=("opening_marker","detached_sample_and_setup","draw","select_and_build_path",
       "read_file","validate_and_create_hash_object","hash_and_hexdigest","submit_and_control",
       "native_request_frame","build_archive_path","archive_request","prepare_request_marker",
       "request_marker")


def trial():
    samples={}
    fd=start_counter(os.getpid())
    def stamp(label):
        require(label not in samples,"reused local landmark")
        samples[label]=read_counter(fd)

    real_draw=selection.draw
    def draw(report):
        stamp("draw_start")
        real_draw(report)
        stamp("draw_end")

    real_cut=collector.receipt_cut
    def mark(report,field):
        measured=field in (MARKER,"before_request_tid")
        if measured:
            stamp(field+"_start")
        real_cut(report,field)
        if measured:
            stamp(field+"_end")

    real_read=Path.read_bytes
    def read(path):
        if path.name!="private.record":
            return real_read(path)
        stamp("file_read_start")
        record=real_read(path)
        stamp("file_read_end")
        return record

    class MeasuredDigest:
        def __init__(self,record):
            self.result=sha256(record)

        def hexdigest(self):
            value=self.result.hexdigest()
            stamp("digest_end")
            return value

    def digest(record):
        if "file_read_end" not in samples or "digest_end" in samples:
            return sha256(record)
        require(len(record)==65,"expected selected public record")
        stamp("digest_start")
        return MeasuredDigest(record)

    real_frame=native.read_frame
    def frame(src,lo,hi):
        if lo!=154 or hi!=154:
            return real_frame(src,lo,hi)
        stamp("request_read_start")
        data=real_frame(src,lo,hi)
        stamp("request_read_end")
        return data

    real_write=Path.write_bytes
    def write(path,data):
        if path.name!="request.bin":
            return real_write(path,data)
        stamp("request_archive_start")
        count=real_write(path,data)
        stamp("request_archive_end")
        return count

    try:
        stamp("calibration_start")
        stamp("calibration_end")
        with ExitStack() as stack:
            for obj,name,fn in ((collector,"receipt_cut",mark),(collector,"sha256",digest),
                                (selection,"draw",draw),(native,"read_frame",frame),
                                (Path,"read_bytes",read),(Path,"write_bytes",write)):
                stack.enter_context(patch.object(obj,name,fn))
            host=DetachedHardware().collect_peer(True,random_fixture=True,native_outer=True)
    finally:
        terminal=stop_counter(fd)

    arm=host["public_synthetic_fixture"]
    data=(collector.HERE/"native-gate-fixture"/arm/"private.record").read_bytes()
    require(host["public_input_sha256"]==sha256(data).hexdigest() and host["caller_exit"]==0,
            "local synthetic submission failed")
    return dict(arm=arm,samples=samples,terminal=terminal)


def prices(row):
    samples=row["samples"]
    labels=("calibration_start","calibration_end",*ORDER)
    require(list(samples)==list(labels),"wrong number or order of PMU observations")
    previous=[0,0,0]
    for reading in [samples[k] for k in labels]+[row["terminal"]]:
        require(type(reading) is list and len(reading)==3 and
                all(type(x) is int and 0<=x<2**64 for x in reading) and reading[2]==reading[1]>0 and
                all(x>=y for x,y in zip(reading,previous)),"bad local task PMU reading")
        previous=reading
    result={name:samples[b][0]-samples[a][0] for name,a,b in zip(NAMES,ORDER,ORDER[1:])}
    result["consecutive_observations"]=samples["calibration_end"][0]-samples["calibration_start"][0]
    result["between_markers"]=samples["before_request_tid_start"][0]-samples["input_opening_tid_end"][0]
    return result


def summary(rows):
    groups={"admitted":[],"refused":[]}
    for row in rows:
        require(row["arm"] in groups,"unexpected fixture name")
        groups[row["arm"]].append(prices(row))
    result={}
    for arm,fees in groups.items():
        stages={}
        if fees:
            for stage in fees[0]:
                observations=[row[stage] for row in fees]
                stages[stage]=[min(observations),median(observations),max(observations)]
        result[arm]=dict(accepted=len(fees),min_median_max=stages)
    return result


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--trials",type=int,default=1)
    cli.add_argument("--replay",type=Path)
    args=cli.parse_args()
    if args.replay:
        print(json.dumps(summary(json.loads(args.replay.read_bytes())["trials"]),indent=2))
        return
    require(args.trials>=1,"positive trial count required")
    if args.trials==1:
        print(json.dumps(trial()))
        return
    # Keep the full fixed-size cohort, including repeated draws. A fresh
    # interpreter per trial avoids silently warming Python's caches across arms.
    results=[]
    for _ in range(args.trials):
        raw=subprocess.check_output([sys.executable,"-B",__file__])
        results.append(json.loads(raw))
    print(json.dumps(dict(trials=results,summary=summary(results)),indent=2))


if __name__=="__main__":
    main()
