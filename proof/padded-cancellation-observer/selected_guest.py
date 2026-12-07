"""Replay the original fixed-cap service callback on Linux through QEMU."""
import argparse
import json
from pathlib import Path
import re
import select
import socket
import struct
import subprocess
import sys
import tempfile

import machine

sys.path.insert(0,str(machine.ROOT/"experiments/static-sha256"))
from check_primitive_vectors import build_linked_runner


def check(service, clang, lld, qemu):
    selected=json.loads((machine.BUILD/"evidence.json").read_bytes())["artifacts"]["nitro-service"]
    data=service.read_bytes()
    if {"bytes":len(data),"sha256":machine.sha(data)}!=selected:
        raise ValueError("service differs from original unsigned selection")
    pc, linked=machine.callback(service,data)
    listing=subprocess.check_output(["nm","-nS",service],text=True)
    [name]=[s[3] for line in listing.splitlines() if len(s:=line.split())==4 and
            s[0]==f"{pc:016x}" and int(s[1],16)==80 and s[2]=="t"]
    layout={"poll_cancel":{"pc":hex(pc),"symbol":name,"bytes":80,"sha256":linked["callback_sha256"]}}
    cases=["idle","readable","half_closed","closed","ignored","invalid"]
    results={}
    with tempfile.TemporaryDirectory() as d:
        guest=build_linked_runner(service,Path(d),clang,lld,layout,machine.FIXTURE.read_text(),selected["sha256"])
        for cpu in ("cortex-a53","max"):
            for direct in (False,True):
                left,right=socket.socketpair()
                with left,right,subprocess.Popen([qemu,"-cpu",cpu,"-strace",guest],stdin=subprocess.PIPE,
                        stdout=subprocess.PIPE,stderr=subprocess.PIPE,pass_fds=(right.fileno(),)) as proc:
                    try:
                        proc.stdin.write(bytes([direct]))
                        answers=[]
                        for case in cases:
                            if case=="readable": left.sendall(b"x")
                            if case=="half_closed": left.shutdown(socket.SHUT_WR)
                            if case=="closed": left.close()
                            fd={"ignored":-1,"invalid":0x7fffffff}.get(case,right.fileno())
                            proc.stdin.write(struct.pack("<i",fd))
                            proc.stdin.flush()
                            if not select.select([proc.stdout],[],[],15)[0]:
                                raise ValueError("guest callback timed out")
                            answers.append(proc.stdout.read(1))
                        out,trace=proc.communicate(timeout=15)
                    finally:
                        if proc.poll() is None:
                            proc.kill()
                            proc.wait()
                counts=[int(n) for n in re.findall(rb"\bppoll\([^\n]*?\) = (-?\d+)",trace)]
                if proc.returncode or out or counts!=[0,0,1,1,0,1] or answers!=[bytes([n]) for n in counts]:
                    raise ValueError(f"unexpected {cpu} poll result {answers} {counts}")
                results[cpu+("/direct" if direct else "/checked")]=dict(zip(cases,counts))
    return dict(selected_elf=selected, linked=linked, executions=results,
                inputs_sha256={str(p.relative_to(machine.ROOT)):machine.sha(p.read_bytes()) for p in
                               (Path(__file__),Path(machine.__file__),machine.FIXTURE,machine.LAYOUT,
                                machine.BUILD/"evidence.json",machine.ROOT/"experiments/static-sha256/check_primitive_vectors.py")})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("service",type=Path)
    parser.add_argument("--clang",default="clang-19")
    parser.add_argument("--lld",required=True)
    parser.add_argument("--qemu",default="qemu-aarch64")
    args=parser.parse_args()
    print(json.dumps(check(args.service,args.clang,args.lld,args.qemu),indent=2,sort_keys=True))
