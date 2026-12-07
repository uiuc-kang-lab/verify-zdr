"""Causal relay read-to-send selections in the retained development captures."""
from bisect import bisect_left
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
NITRO=HERE.parent/"padded-successor-nitro"
sys.path.insert(0,str(NITRO))
import audit_interruptions as interrupted
import replay_returns as healthy

NAMES=("challenge","offer","first","second","request","response","receipt","eof")
DRIVER=set(NAMES[2:6])


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(test,message):
    if not test:
        raise ValueError(message)


def load_runs():
    fixed=NITRO/"returned-session"
    check=healthy.validate(fixed)
    wire=(fixed/"public-frames.bin").read_bytes()
    packets=[bytes.fromhex(row["wire_hex"]) for row in healthy.frames(wire)]
    summary=healthy.parse((fixed/"summary.json").read_bytes())
    def worker(path,role,origin,cid,packets,rows):
        return dict(path=path,role=role,origin=origin,cid=cid,packets=dict(zip(NAMES,packets)),rows=rows)
    runs={"single":[worker(fixed,0,0,summary["enclave_cid"],packets,check["cuts"])]}
    pinned=healthy.parse((NITRO/"interruption-audit.json").read_bytes())
    for record in pinned["pairs"]:
        cut=record["cut"];victim=record["interrupted_role"];base=NITRO/"interrupted-sessions"/str(cut)
        meta=(base/"pair.json").read_bytes();require(sha(meta)==record["pair_sha256"],"different paired capture")
        marks=interrupted.gates(healthy.parse(meta),cut,victim);pair=[]
        for role,original in enumerate(record["workers"]):
            path=base/f"worker-{role}";data=interrupted.load(path);summ=healthy.parse(data["summary.json"])
            audit=interrupted.check_worker(data,role,victim,cut)
            require(audit["files_sha256"]==original["files_sha256"] and audit["phase_returns"]==original["phase_returns"],"worker archive drift")
            require(interrupted.absolute_cuts(data,audit,marks)==original["socket_events_on_gate_clock"],"different cross-worker clock")
            p=interrupted.parse_stream(data["public-frames.bin"],not audit["interrupted"])
            calls=healthy.parse(data["socket-returns.json"])["calls"];cursor=0;rows=[]
            for phase in audit["phase_returns"]:
                for method,counts in (("recv",phase["recv_header_counts"]+phase["recv_payload_counts"]),("send",phase["send_counts"])):
                    off=0
                    for count in counts:
                        leg,verb,need,n,before,after=calls[cursor]
                        require(verb==method and n==count,"returned-call order differs from audited run")
                        rows.append(dict(ordinal=cursor,phase=phase["phase"],leg=leg,method=verb,frame_offset=off,requested=need,returned=n,before_ns=before,after_ns=after))
                        cursor+=1;off+=n
            leg,verb,need,n,before,after=calls[cursor]
            require(cursor+1==len(calls) and (leg,verb,need,n)==("client_loopback","recv",1,0),"final relay TCP read differs")
            rows.append(dict(ordinal=cursor,phase="eof",leg=leg,method=verb,frame_offset=None,requested=need,returned=n,before_ns=before,after_ns=after))
            pair.append(worker(path,role,summ["socket_clock_origin_ns"],summ["enclave_cid"],p,rows))
        runs[f"pair-{cut}"]=pair
    return runs


def selections(workers,allowed):
    ingress=[];sends=[];all_rows=[]
    for w in workers:
        for row in w["rows"]:
            role=w["role"];phase=row["phase"];n=row["returned"];start=row["frame_offset"]
            all_rows.append((role,phase,row["leg"],row["method"],n))
            if phase not in allowed:
                continue
            require(n>0 and start is not None,"nonpositive protocol fragment")
            packet=w["packets"][phase];begin=w["origin"]+row["before_ns"];end=w["origin"]+row["after_ns"]
            entry=(role,phase,row["ordinal"],start,begin,end,row["leg"])
            if row["method"]=="recv":
                payload=packet[start:start+n];require(len(payload)==n,"missing receiver bytes")
                ingress.append((end,entry,payload))
            else:
                offered=packet[start:start+row["requested"]]
                require(len(offered)==row["requested"] and n<=len(offered),"unreconstructable send argument")
                sends.append((begin,entry,offered,n))
    ingress.sort(key=lambda v:(v[0],v[1][0],v[1][2]));sends.sort(key=lambda v:(v[0],v[1][0],v[1][2]))
    ends=[x[0] for x in ingress];require(len(set(ends))==len(ends),"ambiguous bracket-end archive order")
    archive=bytearray();bounds=[0];ranges=defaultdict(list)
    for _,(role,phase,ordinal,start,_,end,leg),payload in ingress:
        ranges[role,phase].append((start,len(payload),len(archive),ordinal,end,leg))
        archive.extend(payload);bounds.append(len(archive))
    rows=[];offered_wire=bytearray()
    for begin,(role,phase,ordinal,start,_,end,leg),offered,count in sends:
        available=bounds[bisect_left(ends,begin)];limit=start+len(offered);spans=[];next_at=start
        for frm,width,idx,source,observed,source_leg in ranges[role,phase]:
            a=max(frm,start);b=min(frm+width,limit)
            if a>=b:
                continue
            require(a==next_at and observed<begin and source<ordinal and source_leg!=leg,"send uses a future or different relay disclosure")
            require(idx+b-frm<=available,"archive prefix ends before selected bytes")
            spans.append((idx+a-frm,b-a,source));next_at=b
        require(next_at==limit,"offered bytes lack earlier same-worker disclosure")
        offset=len(offered_wire);offered_wire.extend(offered)
        rows.append(dict(role=role,phase=phase,call=ordinal,leg=leg,frame_cut=start,send_begin_ns=begin,send_end_ns=end,
                         archive_available=available,offered_offset=offset,demand=len(offered),accepted=count,spans=spans))
    return bytes(archive),bytes(offered_wire),rows,all_rows


def replay(binary,work):
    runs=load_runs();result=[];controls=[]
    for name,workers in runs.items():
        tallies=Counter()
        for w in workers:
            tallies.update(row["method"] for row in w["rows"])
        result.append(dict(run=name,workers=[dict(capture=w["path"].name,cid=w["cid"],role=w["role"] if len(workers)>1 else None) for w in workers],
                           returned_calls=dict(tallies),projections={}))
        for label,allowed in (("all_protocol_phases",set(NAMES[:-1])),("driver_phases",DRIVER)):
            archive,offered,rows,_=selections(workers,allowed)
            folder=work/f"{name}-{label}";folder.mkdir();(folder/"archive.bin").write_bytes(archive);(folder/"offered.bin").write_bytes(offered)
            def manifest(lines):
                return "".join(" ".join(map(str,[r["archive_available"],r["demand"],r["accepted"],len(r["spans"]),
                            *(v for i,n,_ in r["spans"] for v in (i,n))]))+"\n" for r in lines)
            file=folder/"spans.tsv";file.write_text(manifest(rows))
            proc=subprocess.run([binary,folder],text=True,capture_output=True,check=True)
            n,size=map(int,proc.stdout.split());require(n==len(rows) and size==sum(r["accepted"] for r in rows),"native totals differ")
            result[-1]["projections"][label]=dict(archive_bytes=len(archive),archive_sha256=sha(archive),send_calls=n,
                offered_bytes=len(offered),accepted_bytes=size,offered_sha256=sha(offered),spans_sha256=sha(file.read_bytes()),
                selections=rows if label=="driver_phases" else None)
            if label=="driver_phases" and len(workers)==2:
                comparisons=[]
                for row in rows:
                    if row["phase"]!="response":
                        continue
                    other=workers[1-row["role"]]
                    disclosed_at=max(other["origin"]+call["after_ns"] for call in other["rows"]
                                     if call["phase"]=="response" and call["method"]=="recv")
                    require(disclosed_at<row["send_begin_ns"],"paired full-response barrier unavailable")
                    at=row["frame_cut"];width=row["accepted"];offset=row["offered_offset"]
                    comparison=other["packets"]["response"][at:at+width]
                    actual=offered[offset:offset+width]
                    common=next((j for j,(a,b) in enumerate(zip(actual,comparison,strict=True)) if a!=b),width)
                    comparisons.append(dict(role=row["role"],call=row["call"],other_role=other["role"],length=width,
                                            equal_at_same_cut=common==width,common_leading_bytes=common))
                result[-1]["other_worker_response_comparison"]=comparisons
            if label=="driver_phases":
                # Deliberately truncate the prefix available at the selected send.
                target=next(i for i,r in enumerate(rows) if r["phase"]=="response")
                altered=[dict(r) for r in rows];altered[target]["archive_available"]=altered[target]["spans"][0][0]
                file.write_text(manifest(altered))
                failed=subprocess.run([binary,folder],text=True,capture_output=True)
                require(failed.returncode==1 and failed.stderr.strip()==f"invalid causal send at row {target}","accepted future archive reference")
                file.write_text(manifest(rows))
                flipped=bytearray(offered);flipped[rows[target]["offered_offset"]]^=1;(folder/"offered.bin").write_bytes(flipped)
                failed=subprocess.run([binary,folder],text=True,capture_output=True)
                require(failed.returncode==1 and failed.stderr.strip()==f"invalid causal send at row {target}","accepted different offered byte")
                controls.append(dict(run=name,rejected=["past_cut_before_disclosure","changed_response_argument"]))
    return result,controls
