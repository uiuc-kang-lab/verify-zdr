"""Observe descriptor ownership for two concurrent stopped measured clients."""
from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time

from check import RESTORE, ROOT, digest
import runpy
sys.path.insert(0,str(ROOT / "tee/release"))
import observe_client_session as observer

POLICY = ROOT/"proof/padded-successor-nitro/policy.json"


def trace(path):
    calls = []
    for line in path.read_text().splitlines():
        m=re.match(r"^\d+ (socket|connect|sendto|recvfrom|close)\((.*?)\) = (-?\d+)",line)
        if m:
            calls.append(m.groups())
    connects=[i for i,(method,_,result) in enumerate(calls) if method=="connect" and result=="0"]
    if len(connects)!=1:
        raise ValueError("missing unique successful connect")
    idx=connects[0]
    fd=calls[idx][1].split(",")[0]
    if not any(method=="socket" and result==fd for method,_,result in calls[:idx]):
        raise ValueError("unattributed descriptor")
    used=[]
    for method,args,result in calls[idx+1:]:
        if method in ("sendto","recvfrom","close") and args.split(",")[0]==fd:
            used.append((method,int(result)))
    if used!=[("sendto",4),("sendto",32),("recvfrom",0),("close",0)]:
        raise ValueError("unexpected completed calls: "+str(used))
    return int(fd),used


def run(client):
    runpy.run_path(str(RESTORE))["check_client"](client.read_bytes())
    qemu=shutil.which("qemu-aarch64")
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        clients=[]
        identities=[]
        for role in range(2):
            server=stack.enter_context(socket.socket())
            server.bind(("127.0.0.1",0))
            server.listen()
            log=Path(tmp)/str(role)
            err=stack.enter_context(log.open("wb"))
            proc=subprocess.Popen([qemu,"-strace",client,POLICY,f"127.0.0.1:{server.getsockname()[1]}","1"],
                                  stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err)
            def cleanup(p):
                if p.poll() is None: p.kill()
                p.wait()
                p.stdin.close()
                p.stdout.close()
            stack.callback(cleanup,proc)
            peer=stack.enter_context(observer._accept_child(server,proc,time.monotonic()+20))
            observer._require_child_peer(peer,proc)
            peer.settimeout(20)
            stream=stack.enter_context(peer.makefile("rb"))
            if stream.read(4)!=bytes.fromhex("00000020") or len(stream.read(32))!=32:
                raise ValueError("challenge framing differs")
            # Keep the process and both TCP ends live when recording the inode.
            local=observer._tcp_address(peer.getpeername())
            remote=observer._tcp_address(peer.getsockname())
            table=(Path("/proc")/str(proc.pid)/"net/tcp").read_text().splitlines()
            [inode]=[row[9] for line in table if (row:=line.split())[1:4]==[local,remote,"01"]]
            [fd]=[int(p.name) for p in (Path("/proc")/str(proc.pid)/"fd").iterdir()
                  if os.readlink(p)=="socket:["+inode+"]"]
            identities.append((fd,inode))
            clients.append((proc,peer,stream,log))
        if identities[0][1]==identities[1][1]:
            raise ValueError("same socket inode")
        for i in range(2):
            try:
                observer._require_child_peer(clients[i][1],clients[1-i][0])
            except ValueError as exc:
                if str(exc)!="loopback peer is not the selected client process": raise
            else:
                raise ValueError("crossed peer accepted")
        for proc,peer,stream,_ in reversed(clients):
            peer.shutdown(socket.SHUT_WR)
            if stream.read(1) or proc.wait(20)!=1 or proc.stdout.read():
                raise ValueError("unexpected client outcome")
        results=[]
        for (proc,_,_,log),(number,_) in zip(clients,identities):
            fd,calls=trace(log)
            if fd!=number:
                raise ValueError("guest calls differ from owned socket descriptor")
            results.append(calls)
    return {"client_sha256":digest(client),"policy_sha256":digest(POLICY),"trace":results,
            "distinct_simultaneous_socket_inodes":True,"crossed_processes_rejected":2,
            "qemu":subprocess.check_output([qemu,"--version"],text=True).splitlines()[0],
            "sources":{str(p.relative_to(ROOT)):digest(p) for p in (Path(__file__).resolve(),ROOT/"tee/release/observe_client_session.py")}}

if __name__=="__main__":
    print(json.dumps(run(Path(sys.argv[1])),indent=2,sort_keys=True))
