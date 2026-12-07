#!/usr/bin/env python3
"""Replay partial and complete genuine Noise second flights on queued loopback TCP streams."""
import argparse
import copy
import hashlib
import inspect
import json
from pathlib import Path
import sys
import tempfile

from tcp_reader import exercise,handshake,identity,require,sha

HERE=Path(__file__).resolve().parent
LEAF=Path("proof/committed-tcp-reader")
FRAGMENT="proof/stopped-native-fragment-driver/evidence.json"
CURSOR="proof/native-partial-handshake-stop/evidence.json"
INGRESS="proof/model-decoder/second_flight_ingress_evidence.json"
PINS={
    FRAGMENT:"5d7030cf8bfaa2e69f2d63e7e047c39a89a1f1720064f6e9c7bd7ab88e24df2e",
    CURSOR:"f4cfedd36011593aaa2ed29714e9180066b272bef6e796586e8b61db1a32af10",
    INGRESS:"514166ee0f0e7ea465e8fa4f4f723858f1881d4273a5dac2bb511678dd6c78d6",
}


def file_sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":")).encode()


def row_check(row,mat,initial,final):
    require(row["prequeued"]==initial and row["peek_sha256"]==sha(mat.second[:initial]),"precommitted bytes of this connection")
    require(row["first_sha256"]==sha(mat.first),"emitted packet of this connection")
    require(row["final_bytes"]==final,"different stop offset")
    cut=0
    for i,(ask,n) in enumerate(row["recvfrom"]):
        require(ask==(4 if cut<4 else 52)-cut and 0<=n<=ask,"native receive count or demand")
        require(n!=0 or i==len(row["recvfrom"])-1 and final<52,"unexpected zero return")
        cut+=n
    require(cut==final,"native count coverage")
    if final<52:
        require(row["recvfrom"] and row["recvfrom"][-1][1]==0 and row["kind"]=="eof_io_error" and
                row["returned_keys_sha256"] is None and row["returned_packets_sha256"] is None,"observed EOF and I/O return")
    else:
        require(row["kind"]=="channel" and row["returned_keys_sha256"]==sha(mat.keys) and
                row["returned_packets_sha256"]==sha(mat.first[4:]+mat.second[4:]),"channel belongs to a different handshake")


def pending_check(row):
    require(row["pending"]==[["A",[2,2]],["B",[17,35]],["A",[2,2]]],"outstanding per-socket invocations around sibling completion")


def controls(rows,stagger,pair):
    a,b=pair
    def reject(name,test,needle):
        try:test()
        except ValueError as e:require(str(e)==needle,"different negative control diagnostic: "+str(e))
        else:raise ValueError("surviving control "+name)
        return needle
    out={}
    swap=copy.deepcopy(stagger["A"])
    swap["returned_packets_sha256"]=stagger["B"]["returned_packets_sha256"]
    out["swap_saved_packets"]=reject("packets",lambda:row_check(swap,a,2,52),"channel belongs to a different handshake")
    wrong=copy.deepcopy(rows["52"]["A"]);wrong["peek_sha256"]=sha(b.second)
    out["swap_prequeued_second_flight"]=reject("queue",lambda:row_check(wrong,a,52,52),"precommitted bytes of this connection")
    eof=copy.deepcopy(rows["51"]["A"]);eof["recvfrom"].pop()
    out["drop_real_eof"]=reject("EOF",lambda:row_check(eof,a,51,51),"observed EOF and I/O return")
    demand=copy.deepcopy(stagger["B"]);demand["recvfrom"][-1]=(48,35)
    out["discard_partial_body_cursor"]=reject("cursor",lambda:row_check(demand,b,17,52),"native receive count or demand")
    out["miss_sibling_pending_recheck"]=reject("pending",lambda:pending_check(dict(pending=stagger["pending"][:-1])),
                                               "outstanding per-socket invocations around sibling completion")
    return out


def build(args,work):
    root=args.source.resolve()
    parents={}
    for n,pin in PINS.items():
        require(file_sha(root/n)==pin,"changed parent "+n)
        parents[n]=json.loads((root/n).read_bytes())
        for group in ("inputs_sha256","parents_sha256","source_inputs_sha256"):
            for path,want in parents[n].get(group,{}).items():
                require(file_sha(root/path)==want,"different fixture dependency "+path)
    previous=parents[FRAGMENT]
    pins={k:file_sha(getattr(args,k)) for k in ("clang","lld","qemu")}
    images={k:file_sha(getattr(args,k)) for k in ("client","original","framed")}
    require(images==previous["images"] and pins==previous["native_tools_sha256"],"unselected client, responder or native tool")
    sys.path.insert(0,str(root/"proof/native-wipe"))
    import check as elf_loader
    require(Path(elf_loader.__file__).resolve()==root/"proof/native-wipe/check.py","different native ELF loader")
    sys.path.insert(0,str(root/"proof/model-decoder"))
    from second_flight_ingress_vectors import fixtures
    guest,servers=fixtures(args.client,{k:getattr(args,k) for k in ("original","framed")},work,args.clang,args.lld,images)
    runner=file_sha(guest)
    require(runner==parents[CURSOR]["cuts"]["runner_sha256"],"different native reader entry fixture")
    shared=None
    groups={}
    for cpu in ("max","cortex-a53"):
        for profile,server in servers.items():
            pair=[handshake(label,profile,cpu,server,args.qemu) for label in ("A","B")]
            ids={m.label:identity(m) for m in pair}
            require(all(ids["A"][k]!=ids["B"][k] for k in ids["A"]),"public fixture identities overlap")
            rows={}
            for i in range(53):
                row=exercise(guest,args.qemu,cpu,pair,(i,52-i),"half_close")
                row_check(row["A"],pair[0],i,i)
                row_check(row["B"],pair[1],52-i,52-i)
                require(not row["pending"],"wrong schedule")
                rows[str(i)]=row
            stagger=exercise(guest,args.qemu,cpu,pair,(2,17),"stagger")
            row_check(stagger["A"],pair[0],2,52)
            row_check(stagger["B"],pair[1],17,52)
            pending_check(stagger)
            result=dict(identities=ids,half_closed_pairs=rows,staggered_pair=stagger)
            if shared is None:shared=result
            else:require(shared==result,"cross-profile native syscall/return disagreement")
            groups[f"{profile}/{cpu}"]=dict(scenarios_sha256=sha(canonical(result)),pair_runs=54,
                    native_returns=108,complete_channels=4,partial_io_returns=104)
    neg=controls(shared["half_closed_pairs"],shared["staggered_pair"],pair)
    inputs={}
    for mod in tuple(sys.modules.values()):
        f=getattr(mod,"__file__",None)
        if f and f.endswith(".py"):
            p=Path(f).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=file_sha(p)
    for n in ("proof/model-decoder/second_flight_ingress_runtime.S","proof/model-decoder/client_second_socket.S",
              "proof/model-decoder/responder_owner_service.S","proof/model-decoder/responder-owner-client-layout.json",
              "proof/model-decoder/finished-channel-layout.json","proof/model-decoder/framed-responder-owner-evidence.json",
              "experiments/static-sha256/client_initiate_record_vectors.S","experiments/static-sha256/responder-initial-layout.json"):
        inputs[n]=file_sha(root/n)
    for n in ("check.py","tcp_reader.py","README.md"):inputs[str(LEAF/n)]=file_sha(HERE/n)
    return dict(schema=1,parents_sha256=PINS,images=images,native_tools_sha256=pins,inputs_sha256=inputs,
                native_reader_sha256=runner,service_runners={k:file_sha(p) for k,p in servers.items()},
                native_connect=json.loads((root/"proof/model-decoder/responder-owner-client-layout.json").read_bytes())["client_connect"],
                profiles=groups,observations=shared,semantic_controls=neg,
                scope=dict(transport="IPv4 loopback TCP",separate_connections=2,distinct_valid_handshakes=2,
                           exact_returned_receive_counts=True,kernel_queue_peek_before_clients=True,
                           guest_partial_buffers_observed=False,partial_value_basis="committed sender bytes plus observed counts",
                           pending_basis="open traced syscall, no returned count, empty endpoint queue, guest still live",
                           guest_channel_keys_and_saved_packets_checked=True,
                           exhaustive_proper_half_close_offsets_per_connection=52,
                           synthetic_public_ready_inputs=True,attestation_executed=False,production_socket_association_proved=False,
                           distribution_claim=False))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,default=HERE.parents[1])
    for name in ("work","client","original","framed","clang","lld","qemu"):p.add_argument("--"+name,required=True,type=Path)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:doc=build(args,Path(tmp))
    out=json.dumps(doc,sort_keys=True,indent=2)+"\n"
    if args.check:
        require(out==(HERE/"evidence.json").read_text(),"different TCP observation receipt")
        print("Verified the two committed TCP reader streams, returns and pending observations.")
    else:print(out,end="")


if __name__=="__main__":main()
