#!/usr/bin/env python3
"""Check the original client clock handoff and its relationship to the observed integer window."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import struct
import sys

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF="proof/client-approval-clock"
PARENTS={"proof/client-approval/evidence.json":"b1da23377b8a32395910fe41a0a59e75458107eebd4e329b76a74d7146b2b706",
         "proof/attestation-clock-window/evidence.json":"1757cc5406332cac8386b99f131017fc40f87e1134ef7d0a74ee881c4ffe3dd2",
         "proof/native-reference-approval/evidence.json":"e11fe4de4cfbe815922ba02160d169d42b5ba24a532f0e607c211bbb1cc2faea"}
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def sha(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def require(test,reason):
    if not test:raise ValueError(reason)


def controls(raw,static):
    import clock
    from request_execution import Counterexample
    cases=(
        ("sample_monotonic_instead_of_realtime",0x536C80,0x2A1F03E0,0x52800020,"syscall","nonnegative","musl takes CLOCK_REALTIME"),
        ("change_clock_syscall",0x56FF70,0xD2800E28,0xD2800E48,"syscall","nonnegative","clock_gettime number"),
        ("change_timeval_syscall",0x56FF8C,0xD2801528,0xD2801508,"gettimeofday","nonnegative","gettimeofday number"),
        ("wrong_microseconds_scale",0x56FF9C,0x52807D02,0x52807D22,"gettimeofday","nonnegative","normalized nanoseconds"),
        ("reverse_before_epoch_verdict",0x38FADC,0xD2400100,0xAA0803E0,"vdso","negative","Option presence"),
        ("save_presence_instead_of_seconds",0x382F64,0xAA0103F9,0xAA0003F9,"syscall","nonnegative","retained by original approval"),
        ("exclude_the_exact_epoch",0x534A9C,0x1A9F37ED,0x1A9F97ED,"vdso","nonnegative","unproved slice instruction address"),
    )
    outcomes={}
    for name,pc,old,new,source,when,claim in cases:
        [at]=[off+pc-base for base,_,off,n,flags in static.segments if flags==5 and base<=pc<=base+n-4]
        altered=bytearray(raw)
        require(struct.unpack_from("<I",altered,at)[0]==old,"different control origin")
        struct.pack_into("<I",altered,at,new)
        try:clock.run(bytes(altered),source,when)
        except Counterexample as exc:
            require(claim in str(exc),f"{name} changed unintended obligation: {exc}")
        else:raise ValueError("semantic mutation passed: "+name)
        outcomes[name]={"pc":hex(pc),"failed_assertion":claim}
    return outcomes


def check(root,elf):
    sys.path.insert(0,str(root/"proof/nsm-issuer"))
    from response_loops import Slice
    import clock
    import triton
    import window
    require({p:sha(root/p) for p in PARENTS}==PARENTS,"different predecessor")
    require(sha(elf)==CLIENT,"different selected client")
    raw=elf.read_bytes()
    s=Slice(raw,clock.CALLER)
    guard=json.loads((root/"proof/native-reference-approval/evidence.json").read_text())["root_guard"]
    module=Path(inspect.getfile(triton))
    tools={"triton":sha(module),**{p.name:sha(p) for p in module.with_name("triton_library.libs").glob("*.so*")}}
    require(tools==guard["tools_sha256"],"different Triton or solver libraries")
    linked={k:{"pc":hex(pc),"bytes":n,"sha256":hashlib.sha256(s.static(pc,n,5)).hexdigest()}
            for k,(pc,n) in clock.CODE.items()}
    cuts={source:{date:clock.run(raw,source,date) for date in ("negative","nonnegative")}
          for source in ("vdso","syscall","vdso_then_syscall","gettimeofday","vdso_then_gettimeofday")}
    errors={k:clock.error_cuts(raw,invalid) for k,invalid in (("libc_minus_one",False),("invalid_nanoseconds",True))}
    source_names=("proof/nsm-issuer/request_execution.py","proof/nsm-issuer/response_loops.py",
                  "proof/nsm-issuer/wire_vectors.py","proof/client-approval/approval.py",
                  "tee/nitro/src/verify.rs","tee/release/qualify_client_session.py","tee/release/observe_client_session.py")
    inputs={p:sha(root/p) for p in source_names}
    inputs.update({LEAF+"/"+p:sha(HERE/p) for p in ("README.md","clock.py","window.py","check.py")})
    return {"schema":"native-approval-clock-v1","client_sha256":CLIENT,"parents_sha256":PARENTS,
            "inputs_sha256":inputs,"tools_sha256":tools,"linked":linked,"routes":cuts,"error_edges":errors,
            "semantic_controls":controls(raw,s),"archived_time_queries":window.check_windows(root),
            "result":{"clock_id":0,"raw_clock_gettime_syscall":113,"fallback_gettimeofday_syscall":169,
                      "nonnegative_approval_register":"X25","clock_failure_cut":"0x383458",
                      "nonnegative_approval_cut":"0x382f68","fallback_status_checked_by_musl":False,
                      "solvers":["Z3","Bitwuzla"]},
            "scope":{"normalized_successful_provider":True,"kernel_or_vdso_time_truth":None,
                     "shared_nondecreasing_utc_required_for_capture_bracket":True,
                     "successful_signed_approval_established":False,"live_attestation_checked":False}}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root",type=Path,default=HERE.parents[1]);ap.add_argument("--elf",type=Path,required=True)
    ap.add_argument("--write",action="store_true",help="write the local receipt after every check passes")
    args=ap.parse_args()
    out=check(args.root.resolve(),args.elf)
    data=json.dumps(out,indent=2,sort_keys=True)+"\n"
    path=HERE/"evidence.json"
    if args.write:path.write_text(data)
    else:require(path.read_text()==data,"different proof receipt")
    print("Verified",len(out["routes"]),"clock routes, 2 error edges,",
          len(out["semantic_controls"]),"semantic controls and",out["archived_time_queries"]["admitted_forwarding_positions"],"archive windows")
