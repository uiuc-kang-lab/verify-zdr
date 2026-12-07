#!/usr/bin/env python3
"""Check native client time decisions using pinned ARM64, proof and public historical inputs."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
SLUG="proof/native-attestation-time"
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
PARENTS={
    "proof/client-approval/evidence.json":"b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706",
    "proof/client-approval-clock/evidence.json":"8b7459ec276d0fb48d4fa34cc3de7f3c83a18c5d6980c32d8545e6347facee22",
    "proof/client-certificate-links/evidence.json":"c417ed2135c56a46c00cf7192adf2206b1fe99bdbcbc5467f240b19ab9b6f1bc",
    "proof/attestation-clock-window/evidence.json":"1757cc5406332cac8386b99f131017fc40f87e1134ef7d0a74ee881c4ffe3dd2"}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def controls(raw,s):
    import machine as m
    from request_execution import Counterexample
    cases=(
        ("let_zero_pass",0x38302C,0xFA491322,0xD503201F,lambda b:m.parser_gate(b,"zero"),"zero timestamp or overflow decision"),
        ("admit_one_more_second",0x382FC0,0xD294FDE9,0xD294FE09,lambda b:m.parser_gate(b,"overflow"),"zero timestamp or overflow decision"),
        ("shorten_future_bound",0x38304C,0x528EA62B,0x528EA60B,lambda b:m.parser_gate(b,"admitted"),"actual future comparison threshold"),
        ("shorten_past_bound",0x38305C,0x52927C2B,0x52927C0B,m.distance,"exact inclusive asymmetric freshness"),
        ("wrong_distance_direction",0x383078,0x1A8A8188,0x1A8A9188,m.distance,"exact inclusive asymmetric freshness"),
        ("reject_first_CA_at_start",0x3899D8,0x54001B43,0x54001B49,lambda b:m.certificate(b,"first_ca","in_range"),"slice instruction address"),
        ("reject_leaf_at_end",0x389B30,0x54001088,0x54001082,lambda b:m.certificate(b,"leaf","in_range"),"inclusive certificate date decision"),
        ("reject_intermediate_at_end",0x389CC8,0x540003C8,0x540003C2,lambda b:m.certificate(b,"intermediate","in_range"),"inclusive certificate date decision"),
        ("different_Time_reason",0x389D40,0x52800088,0x52800068,lambda b:m.time_error(b,True),"Time rejection discriminant"),
    )
    outcomes={}
    for name,pc,old,new,test,claim in cases:
        [at]=[off+pc-base for base,_,off,n,flags in s.segments if flags==5 and base<=pc<=base+n-4]
        changed=bytearray(raw)
        require(struct.unpack_from("<I",changed,at)[0]==old,"different native control origin")
        struct.pack_into("<I",changed,at,new)
        try:
            test(bytes(changed))
        except Counterexample as exc:
            require(claim in str(exc),f"control {name} failed at the wrong assertion: {exc}")
        else:
            raise ValueError("native semantic control passed: "+name)
        outcomes[name]={"pc":hex(pc),"failed_assertion":claim}
    return outcomes


def check(args):
    root=args.root.resolve()
    sys.path[:0]=[str(root/"proof/nsm-issuer"),str(root/"experiments/static-sha256")]
    from response_loops import Slice
    import triton
    import historical
    import interval
    import machine as m
    require(all(sha(root/path)==pin for path,pin in PARENTS.items()),"different proof parent")
    require(sha(args.elf)==CLIENT,"different selected client")
    previous=json.loads((root/"proof/client-approval-clock/evidence.json").read_bytes())
    historical_parent=json.loads((root/"proof/attestation-clock-window/evidence.json").read_bytes())
    expected=json.loads((root/"proof/client-approval/evidence.json").read_bytes())["tools_sha256"]
    module=Path(inspect.getfile(triton))
    solver_libs={"triton":sha(module),**{p.name:sha(p) for p in module.with_name("triton_library.libs").glob("*.so*")}}
    tools={name:sha(getattr(args,name)) for name in ("clang","lld","qemu","z3")}
    require(solver_libs==previous["tools_sha256"] and
            all(tools[k]==expected[k] for k in ("clang","lld","qemu")) and
            tools["z3"]==historical_parent["tools_sha256"]["z3"],"different proof or emulation tools")
    historical_info=historical_parent["immutable_aws_replay"]
    raw=args.elf.read_bytes()
    static=Slice(raw,m.PARSER_RETURN)
    gate={c:m.parser_gate(raw,c) for c in ("no_claims","zero","overflow","admitted")}
    gates={role:{c:m.certificate(raw,role,c) for c in ("before","in_range","after")} for role in m.ROLES}
    reasons={k:m.time_error(raw,b) for k,b in (("direct",False),("allocated",True))}
    with TemporaryDirectory() as temp:
        replay=historical.replay(root,HERE,args.elf,args.clang,args.lld,args.qemu,Path(temp),sha,historical_info)
    bounds=interval.bounds(historical_info["timestamp_ms"],replay["parsed_ca_and_leaf_intervals"])
    require(bounds==historical_info["intersection_seconds"],"different archived mathematical time intersection")
    source_names=("proof/nsm-issuer/request_execution.py","proof/nsm-issuer/response_loops.py",
        "proof/nsm-issuer/wire_vectors.py","proof/client-approval/approval.py","proof/client-approval/layout.json",
        "proof/client-certificate-links/observe.py","proof/client-p384/fixture.S","tee/boundary/src/attestation_acceptance.rs",
        "tee/boundary/src/attestation_path.rs","tee/boundary/src/attestation_document.rs","tee/nitro/aws-root.der",
        "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin","experiments/static-sha256/check_integration.py",
        "experiments/static-sha256/check_primitive_vectors.py")
    inputs={p:sha(root/p) for p in source_names}
    inputs.update({SLUG+"/"+p:sha(HERE/p) for p in ("README.md","check.py","machine.py","historical.py","interval.py","sample.S")})
    linked={k:{"pc":hex(pc),"bytes":n,"sha256":hashlib.sha256(static.static(pc,n,5)).hexdigest()}
            for k,(pc,n) in m.CODE.items()}
    return {"schema":"native-attestation-time-v1","parents_sha256":PARENTS,"inputs_sha256":inputs,
            "client_sha256":CLIENT,"tools_sha256":{**solver_libs,**tools},"linked":linked,
            "timestamp_gate":gate,"unsigned_distance":m.distance(raw),"clock_argument":m.saved_clock(raw),
            "date_gates":gates,"actual_Time_representation":reasons,
            "semantic_controls":controls(raw,static),"integer_intersection":interval.proofs(args.z3),
            "historical":{**replay,"timestamp_ms":historical_info["timestamp_ms"],
                          "combined_temporal_window":bounds},
            "result":{"seconds_limit":m.SECONDS_LIMIT,"future_ms_inclusive":30000,"past_ms_inclusive":300000,
                      "rejected_zero":True,"Time_reason":4,"supported_ca_counts":[1,16],"separate_leaf":True},
            "scope":{"parsed_claim_and_profile_outputs":True,"stable_saved_verification_time_required":True,
                     "exact_reached_time_predicates":True,"signature_or_policy_implied_by_time":False,
                     "production_release":False,"live_attestation_checked":False,"truth_of_UTC":None}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root",type=Path,default=HERE.parents[1])
    for name in ("elf","qemu","clang","lld","z3"):
        parser.add_argument("--"+name,required=True,type=Path)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    out=check(args)
    encoded=json.dumps(out,sort_keys=True,indent=2)+"\n"
    evidence=HERE/"evidence.json"
    if args.write:
        evidence.write_text(encoded)
    else:
        require(evidence.read_text()==encoded,"different attestation time receipt")
    print("Verified original timestamp and certificate gates, all 16 CA counts, and",
          out["historical"]["evaluated_seconds_per_cpu"],"historical path decisions on each CPU")
