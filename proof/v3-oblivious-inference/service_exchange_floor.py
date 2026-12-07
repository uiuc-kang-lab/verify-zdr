"""Native service work necessarily enclosed by a successful genuine authenticated exchange."""
import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import re

import guest_exchange_floor
from canonical_candidate_profile import FIXED_READER_RECIPIENT, supervised_evidence
from check_recipient_completion_order import Routine, require
from check_recipient_client_role import CLIENT, DIRECT_CLIENT, dispatch
from check_aead_game_costs import check as check_aead_rows

HERE=Path(__file__).resolve().parent
CODEC_PIN="489b497a6f1b34986f9b5268400c46df822edd042aec05218ef17db4443602f4"
OPEN,OPEN_RET,SEAL=0x201cc,0x201d1,0x20e93


def caller(body):
    require(body.code[OPEN][0]=="call" and "operations4openNt" in body.code[OPEN][1] and
            body.code[SEAL][0]=="call" and "operations4sendNt" in body.code[SEAL][1],"wrong service operations")
    require(body.edges[OPEN]=={OPEN_RET} and body.code[0x201d5]==("cmp","$0x1,%rax") and
            body.code[0x201d9][0]=="jne" and body.edges[0x201d9]=={0x201df,0x20b2b},"wrong open outcome")
    require(body.reaches(body.entry,SEAL) and not body.reaches(0x20b2b,SEAL) and
            all(not body.reaches(body.entry,SEAL,pc) for pc in
                (OPEN,OPEN_RET,0x201d5,0x201d9,0x201df,0x20dc3,0x20de9)),"send bypassed successful open")
    reverse={pc:[] for pc in body.code}
    for src,targets in body.edges.items():
        for dst in targets:
            reverse[dst].append(src)
    rank={SEAL:1}
    pending=deque([SEAL])
    while pending:
        dst=pending.popleft()
        for src in reverse[dst]:
            if src not in rank:
                rank[src]=rank[dst]+1
                pending.append(src)
    require(all(rank[src]<=rank[dst]+1 for src,targets in body.edges.items()
                for dst in targets if dst in rank),"invalid caller distance")
    return rank[OPEN_RET]


def costs(codec,provider):
    # The successful-send wrapper clears the scratch twice, clears the wire once
    # and calls pack, which itself clears the scratch before its record copy.
    inner=provider["response"]["seal"]["including_musl_by_output_mod_8"]
    sums=[]
    minima=[]
    for n in range(10,27):
        row=codec["send"][str(n)]
        require(row["libc"]==[["memset",30,0],["memcpy",n,4]],"different service packing operands")
        copy=codec["musl_memcpy_mod8"][str(n)]
        minima.append(min(v[0] for v in copy))
        for a in range(16):
            for b in range(16):
                sums.append(inner[(b+4)%8]["instructions"]+156+
                            sum(row["validation"].values())+sum(row["pack"].values())+
                            3*codec["musl_memset_mod16"]["30"][a][0]+
                            codec["musl_memset_mod16"]["50"][b][0]+copy[(a+4)%8][0])
    return minima,min(sums)


def native(service):
    approved=supervised_evidence(FIXED_READER_RECIPIENT)
    require(hashlib.sha256(service.read_bytes()).hexdigest()==approved["manifest"]["executable_sha256"],
            "different service executable")
    distance=caller(Routine(service,0x1fde0,0x1242))
    receipt=HERE/"noise-transport-codec-evidence.json"
    require(hashlib.sha256(receipt.read_bytes()).hexdigest()==CODEC_PIN,"different codec receipt")
    witness=json.loads(receipt.read_bytes())
    for name,pin in witness["inputs_sha256"].items():
        require(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==pin,"different transport evidence input")
    providers=json.loads((HERE/"noise-aead-count-evidence.json").read_bytes())["service"]
    require(providers["sha256"]==approved["manifest"]["executable_sha256"],"different provider executable")
    check_aead_rows()
    codec=witness["service"]
    minima,seal=costs(codec,providers["widths"])
    opening=codec["ordinary_costs"]["request_match"]["instruction_range"][0]
    total=1+distance+opening+seal
    model=(HERE/"service_exchange_floor.rs").read_text()
    require({k:int(v) for k,v in re.findall(r"pub const (\w+):u64=(\d+);",model)}==
            dict(CORE_COPY_MIN=min(minima),CALLER_DISTANCE=distance,FLOOR=total),"different formal floor")
    require("seq!["+str(minima[0])+"nat,"+",".join(map(str,minima[1:]))+"][n-10]" in model,
            "different formal copy minima")
    return dict(request_open=opening,open_call=1,caller=distance,response_seal=seal,service_floor=total)


def checkpoint(client):
    # A declined local publication still requires a successful joined response
    # before the genuine path can write its 17-byte frame.
    g=Routine(client,0xa79270,0x7c4)
    sink=0xa796dd
    require(g.code[sink][0]=="call" and "uniform_decode11write_frame" in g.code[sink][1] and
            g.code[0xa7964b][0]=="call" and "genuine_checkpoint7request" in g.code[0xa7964b][1],
            "different genuine checkpoint or frame writer")
    require(g.code[0xa7965a]==("cmp","$0xffffffffffffffff,%r12") and
            g.code[0xa7965e][0]=="je" and 0xa79798 in g.edges[0xa7965e] and
            g.reaches(g.entry,sink) and all(not g.reaches(g.entry,sink,pc)
                for pc in (0xa7964b,0xa7965a,0xa7965e)) and not g.reaches(0xa79798,sink),
            "genuine output bypassed successful checkpoint")


def certified(archive,identity,recipient_verifier,service_verifier,origin,client,service):
    expected=json.loads(identity.read_bytes())["components"][CLIENT]["sha256"]
    require(expected==DIRECT_CLIENT==hashlib.sha256(client.read_bytes()).hexdigest(),"different genuine client")
    charge=native(service)
    epochs=guest_exchange_floor.certified(archive,identity,recipient_verifier,service_verifier,origin)
    dispatch(origin,client)
    checkpoint(client)
    for row in epochs.values():
        row.update(service_abi_floor=charge["service_floor"])
        row["physical_conditional_floor"]+=charge["service_floor"]
    return epochs


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ("archive","identity","recipient_verifier","service_verifier","origin","client","service"):
        cli.add_argument(arg,type=Path)
    print(json.dumps(certified(**vars(cli.parse_args())),indent=2))
