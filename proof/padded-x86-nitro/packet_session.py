"""Bind kernel packet notices and remote credit counters to the signed Nitro stream."""
import argparse
import json
import lzma
from pathlib import Path
import re
import tempfile

import relay_session
import replay_session as session

HERE=Path(__file__).resolve().parent
ARCHIVE=HERE/"packet-session"
PATTERN=re.compile(r"^\s*\S+-(\d+)\s+\[\d+\]\s+\S+\s+(\d+\.\d+): virtio_transport_(recv|alloc)_pkt: "
        r"(\d+):(\d+) -> (\d+):(\d+) len=(\d+) type=STREAM op=(\w+) flags=(0x[\da-f]+) "
        r"(?:buf_alloc=(\d+) fwd_cnt=(\d+)|zcopy=(true|false))$")


def packets(raw,cid,frames,relay_pids):
    lines=[line for line in raw.splitlines() if line.strip() and not line.startswith("#")]
    counts=re.search(r"entries-in-buffer/entries-written: (\d+)/(\d+)",raw)
    if counts is None or list(map(int,counts.groups()))!=[len(lines)]*2:
        raise ValueError("incomplete packet trace")
    flows={}
    for line in lines:
        m=PATTERN.fullmatch(line)
        if m is None:
            raise ValueError("unrecognized kernel trace event")
        pid,_,direction,sc,sp,dc,dp,n,op,flags,allocation,credit,copy=m.groups()
        incoming=direction=="recv"
        local,remote=((int(dc),int(dp)),(int(sc),int(sp))) if incoming else ((int(sc),int(sp)),(int(dc),int(dp)))
        if local[0]!=3 or remote!=(cid,5000) or incoming!=(credit is not None):
            raise ValueError("different kernel route")
        if not incoming and op in ("REQUEST","RW") and int(pid)!=relay_pids[op]:
            raise ValueError("different allocating relay thread")
        flows.setdefault(local,[]).append((incoming,op,int(n),int(flags,16),int(credit) if incoming else None))
    selected=[]
    for local,events in flows.items():
        if events[0][:2]!=(False,"REQUEST"):
            raise ValueError("no opening request for connection")
        if any(incoming and op=="RESPONSE" for incoming,op,*_ in events):
            selected.append((local,events))
        elif [(r,op,n) for r,op,n,_,_ in events]!=[(False,"REQUEST",0),(True,"RST",0)]:
            raise ValueError("unexplained connection attempt")
    if len(selected)!=1:
        raise ValueError("ambiguous accepted connection")
    local,events=selected[0]
    lengths=[len(bytes.fromhex(f["wire_hex"])) for f in frames]
    request_end=sum(lengths[:5:2])
    response_start=lengths[1]+lengths[3]
    received=sent=previous=0
    response=[]
    updates=[]
    shutdown=[]
    for incoming,op,n,flags,credit in events:
        if op!="RW" and n!=0:
            raise ValueError("control packet carried bytes")
        if incoming and op!="RST":
            if not previous<=credit<=sent:
                raise ValueError("remote credit exceeds submitted stream")
            previous=credit
        if incoming and op=="CREDIT_UPDATE":
            updates.append(credit)
        if op=="RW":
            if incoming:
                if received>=response_start:
                    if credit!=request_end:
                        raise ValueError("response packet has a different request frontier")
                    response.append(n)
                elif received+n>response_start:
                    raise ValueError("unattributed response boundary")
                received+=n
            else:
                sent+=n
        if incoming and op=="SHUTDOWN":
            shutdown.append((flags,credit))
    if not (lengths[5]==61474 and sum(response)==lengths[5] and received==response_start+lengths[5]
            and response[0]==4 and all(n>0 for n in response)
            and sent==request_end+35 and updates[-1:]==[sent] and shutdown==[(3,sent)]):
        raise ValueError("incomplete response or receipt credit")
    return {"parent_cid":local[0],"parent_port":local[1],"enclave_cid":cid,"service_port":5000,
            "trace_events":len(lines),"refused_connections":len(flows)-1,"response_packets":response,
            "remote_credit_updates":updates,"before_receipt":request_end,"final_remote_credit":sent,
            "remote_shutdown_flags":shutdown[0][0]}


def replay(verifier):
    pin=json.loads((HERE/"build-evidence.json").read_bytes())["offer_verifier_build"]["verifier_sha256"]
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        launch=session.replay(work,verifier,pin,session.observer(work),ARCHIVE)
    frames=session.returns.frames((ARCHIVE/"public-frames.bin").read_bytes())
    trace=relay_session.transfers(ARCHIVE,launch["cid"],35)
    text=(ARCHIVE/"vsock-events.txt").read_text()
    threads={int(p.name.split(".")[2]):lzma.decompress(p.read_bytes()) for p in ARCHIVE.glob("relay.trace.*.xz")}
    main,=[pid for pid,trace_bytes in threads.items() if b"accept4(" in trace_bytes]
    child,=threads.keys()-{main}
    pids={"REQUEST":main,"RW":child}
    data=packets(text,launch["cid"],frames,pids)
    if sum(n for op,_,n in trace["client-to-service"] if op=="sendto")!=data["final_remote_credit"]:
        raise ValueError("relay syscall and kernel stream extents differ")
    for old,new,error in (("len=1758 type=STREAM op=RW","len=1757 type=STREAM op=RW","incomplete response or receipt credit"),
                          ("fwd_cnt=16548","fwd_cnt=16549","remote credit exceeds submitted stream")):
        if old not in text:
            raise ValueError("missing packet control")
        try:
            packets(text.replace(old,new),launch["cid"],frames,pids)
        except ValueError as exc:
            if str(exc)!=error:
                raise
        else:
            raise ValueError("accepted changed transport evidence")
    files=("packet_session.py","packet_capture.py","replay_session.py","relay_session.py","host_capture.py","build-evidence.json")
    return dict(session=launch,transport=data,controls=["shorter RW packets","overstated remote credit"],
                inputs_sha256={name:session.sha((HERE/name).read_bytes()) for name in files})


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier",type=Path)
    print(json.dumps(replay(parser.parse_args().verifier.resolve()),indent=2))
