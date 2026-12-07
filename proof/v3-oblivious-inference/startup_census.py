"""Collect and verify a fresh two-guest startup census for the enrolled framed client."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import time

from canonical_candidate_profile import FIXED_READER_RECIPIENT,supervised_evidence
from check_recipient_pair import distinct_runs,epoch,validate_pair_host,verify_enrolled_service
from recipient_pair_host import cpu_set,frame,public_nonce,run_exchange


HERE=Path(__file__).resolve().parent
PIN=HERE/"startup-census-fixture"/"guest-image.json"
STATUS=("complete","incomplete","incomplete-no-offer")
HELPER_SIZE=4112
REPORT_SIZE=13+HELPER_SIZE
MAX_QUOTE=16384


def require(condition,message):
    if not condition:
        raise ValueError(message)


def status(report):
    require(len(report)==REPORT_SIZE and report[:8]==b"V3CR0001" and report[8]<len(STATUS)
            and int.from_bytes(report[9:13],"big")==HELPER_SIZE and report[13:17]==b"PCS1","invalid diagnostic report")
    return STATUS[report[8]]


def inventory(report):
    classification=status(report)
    inner=report[13:]
    count=int.from_bytes(inner[6:8],"big")
    require(count<=1024 and not any(inner[16+4*count:]),"invalid census extent")
    rows=list(struct.iter_unpack(">HBB",inner[16:16+4*count]))
    if classification=="complete":
        # 322 is x86-64 execveat. An outcome of 2 marks an unresumed entry.
        require(inner[4]==0 and rows[:1]==[(322,8,1)] and rows[-1:]==[(0,1,2)],
                "missing enrolled exec or first input read")
        for number,descriptor,outcome in rows[:-1]:
            require(outcome in (0,1) and (number!=0 or descriptor in (4,5,6,7)),
                    "invalid earlier read or stop")
    return dict(events=count,helper_status=inner[4],stopping_syscall=int.from_bytes(inner[8:12],"big"),
                event_sha256=sha256(inner[16:16+count*4]).hexdigest(),
                syscall_counts=dict(sorted(Counter(row[0] for row in rows).items())))


def packet(data):
    return len(data).to_bytes(4,"big")+data


def collect(service,guest,identity,extra,selector,out,challenge,timeout):
    require(type(selector) is int and selector in (0,1) and len(challenge)==32 and timeout>0,
            "invalid public request")
    require(identity==json.loads(PIN.read_bytes()),"different diagnostic enrollment")
    def exchange(control,out,report):
        control.sendall(challenge+bytes([selector]))
        body=frame(control,REPORT_SIZE,REPORT_SIZE)
        doc=frame(control,1,MAX_QUOTE)
        require(not control.recv(1),"trailing diagnostic reply")
        report["completion_observed_at"]=int(time.time())
        (out/"reply.bin").write_bytes(packet(body)+packet(doc))
        return status(body)!="incomplete-no-offer"
    metadata=dict(selector=selector,public_challenge=challenge.hex())
    run_exchange(service,guest,identity,extra,512,out,timeout,metadata,5122,exchange)


def unpack(reply):
    require(len(reply)>=8,"truncated diagnostic reply")
    n=int.from_bytes(reply[:4],"big")
    require(n==REPORT_SIZE and len(reply)>=8+n,"invalid report length")
    size=int.from_bytes(reply[4+n:8+n],"big")
    require(0<size<=MAX_QUOTE and len(reply)==8+n+size,"invalid quote length")
    return reply[4:4+n]


def verify(run,verifier,service_verifier,expected=None,*,historical=False):
    pin=PIN.parent/"attempts"/"1"/PIN.name if historical else PIN
    identity=json.loads(pin.read_bytes())
    require(json.loads((run/"guest-image.json").read_bytes())==identity,"different guest enrollment")
    require(sha256(verifier.read_bytes()).hexdigest()==identity["components"][identity["entry"]]["sha256"],
            "different census verifier")
    host=json.loads((run/"host.json").read_bytes())
    service=supervised_evidence(FIXED_READER_RECIPIENT)
    pcrs=identity["pcrs"]
    validate_pair_host(host,service["image"]["pcrs"],pcrs)
    nonce=public_nonce(host["public_challenge"])
    sel,at=host["selector"],host["completion_observed_at"]
    require(type(sel) is int and sel in (0,1) and type(at) is int and at>0,"invalid public capture")
    require(expected is None or (nonce,sel)==expected,"different caller challenge or selector")
    reply=(run/"reply.bin").read_bytes()
    body=unpack(reply)
    result_status=status(body)
    base=[verifier,*[pcrs[f"PCR{i}"] for i in range(3)],nonce.hex(),str(sel),str(at)]
    result=dict(public_challenge=nonce.hex(),selector=sel,status=result_status,guest_pcrs=pcrs,
                report_sha256=sha256(body).hexdigest())
    if result_status=="incomplete-no-offer":
        signed=json.loads(subprocess.check_output([*base,"-","-"],input=reply))
    else:
        offered=host["offer_observed_at"]
        require(type(offered) is int and 0<offered<=at,"invalid service observation times")
        challenge=(run/"service-challenge.bin").read_bytes()
        offer=(run/"service-offer.bin").read_bytes()
        require(len(challenge)==32,"invalid service challenge")
        with tempfile.TemporaryDirectory() as tmp:
            frozen=Path(tmp)/"offer.bin"
            frozen.write_bytes(offer)
            signed=json.loads(subprocess.check_output([*base,challenge.hex(),frozen],input=reply))
        approval,peer=verify_enrolled_service(service_verifier,challenge,offered,offer,host["service"],require_limit=True)
        result.update(service_challenge=approval["challenge"],service_epoch=peer,
                      service_offer_sha256=approval["offer_sha256"])
    require(epoch(signed["signed_module"])==epoch(host["recipient"]["EnclaveID"])
            and signed["status"]==result_status and signed["report_sha256"]==result["report_sha256"],
            "signed report or module differs from capture")
    return dict(result,recipient_epoch=signed["signed_module"],verified_report=signed,inventory=inventory(body))


def verify_pair(archive,verifier,service_verifier):
    arms={key:verify(archive/key,verifier,service_verifier) for key in ("admitted","refused")}
    require(all(arm["status"]=="complete" for arm in arms.values()),"incomplete startup census")
    distinct_runs(arms["admitted"],arms["refused"])
    return arms


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_subparsers(dest="action",required=True)
    cap=modes.add_parser("collect")
    for name in ("service","guest","out"):
        cap.add_argument(name,type=Path)
    cap.add_argument("--extra-cpus",type=cpu_set,required=True)
    cap.add_argument("--selector",type=int,choices=(0,1),required=True)
    cap.add_argument("--challenge",type=public_nonce)
    cap.add_argument("--timeout",type=int,default=150)
    for mode in ("check","pair"):
        sub=modes.add_parser(mode)
        for name in ("directory","verifier","service_verifier"):
            sub.add_argument(name,type=Path)
        if mode=="check":
            sub.add_argument("--first-attempt",action="store_true",help="use the pinned initial diagnostic enrollment")
            sub.add_argument("--challenge",type=public_nonce)
            sub.add_argument("--selector",type=int,choices=(0,1))
    args=parser.parse_args()
    if args.action=="collect":
        collect(args.service,args.guest,json.loads(PIN.read_bytes()),args.extra_cpus,args.selector,
                args.out,args.challenge or os.urandom(32),args.timeout)
    elif args.action=="check":
        if (args.challenge is None)!=(args.selector is None):
            parser.error("supply both the original challenge and selector")
        expected=None if args.challenge is None else (args.challenge,args.selector)
        print(json.dumps(verify(args.directory,args.verifier,args.service_verifier,expected,historical=args.first_attempt),indent=2))
    else:
        print(json.dumps(verify_pair(args.directory,args.verifier,args.service_verifier),indent=2))
