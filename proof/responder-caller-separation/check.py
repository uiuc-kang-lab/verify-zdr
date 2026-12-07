#!/usr/bin/env python3
"""Replay the ARM64 caller and its composition with the selected constructor theorem."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import resource
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
P395=Path("proof/service-handshake-profile-transfer")
DEC=Path("proof/model-decoder")
PARENTS={
    P395/"evidence.json":"762e58e3722ba32184865311ac8e994f3c7a640bd5d4b70716a6a4f2ae5ce123",
    DEC/"accepted-socket-evidence.json":"8dffe5dace484e51e6ac2c0aded0ffa9f51b515aa1f848f78d361978faca116b",
    DEC/"responder-owner-evidence.json":"84c63443adbed364015d359bc54af3e5614e7175addfb1c05ea55eaabdc0db5b",
    DEC/"framed-responder-owner-evidence.json":"6a9032c748c8a1fc096a988efc270ab3bdbb26b8e930dd4d334604ce1caba0bd",
}
EXPORTS=("CALLER_STACK_IMAGE_SEPARATION","CALLER_NATIVE_CONSTRUCTOR_ARGUMENTS","CALLER_REACHED_OVERLAY_RETURN")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(ok,msg):
    if not ok:
        raise ValueError(msg)


def replay(args,work):
    source=args.source.resolve()
    for path,digest in PARENTS.items():
        check(sha((source/path).read_bytes())==digest,"upstream "+str(path))
    transferred=json.loads((source/P395/"evidence.json").read_bytes())
    for collection in ("parents_sha256","inputs_sha256"):
        for path,digest in transferred[collection].items():
            check(sha((source/path).read_bytes())==digest,"upstream source "+path)
    sys.path[:0]=[str(source/P395),str(source/DEC)]
    spec=importlib.util.spec_from_file_location("overlay_checker",source/P395/"check.py")
    prior=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
    import capstone
    import native
    import mappings
    from images import Image
    profiles,_,_,_,constructor=prior.inspect(args.elf,source,work)
    check(profiles==transferred["profiles"],"parent's four image bindings differ")
    native_results=[]
    observed=[]
    for path in args.elf:
        native_results.append(native.check_image(Image(path.read_bytes()),work))
        observed.append(mappings.run(args.qemu.resolve(),path,work))
    check(all(row==native_results[0] for row in native_results),"native callers differ")
    check(all(row==observed[0] for row in observed),"loader observations differ")
    cfg,controls,tail_digest=native_results[0]
    prior.stage(source,work,constructor)
    staged=work/"focused.ml"
    check(sha(staged.read_bytes())==transferred["focused_input_sha256"],"changed parent kernel article")
    with staged.open("a") as f:
        f.write("\n"+(HERE/"caller.ml").read_text())
    log=prior.run(work,args.hol.resolve(),args.s2n.resolve())
    old,tail=log.split("ZDR_TRANSFER_COMPLETE\n",1)
    verified,_,_=prior.inventory(old+"ZDR_TRANSFER_COMPLETE\n",transferred["parent"]["statement_sha256"])
    check(verified==transferred["statement_sha256"],"original transfer theorems differ")
    check(tail.rstrip().endswith("ZDR_CALLER_COMPLETE"),"missing closed caller exports")
    statements={}
    for name in EXPORTS:
        found=re.findall(rf"^ZDR_THEOREM {name}\n(.*?)\nZDR_END_THEOREM {name}$",tail,re.M|re.S)
        check(len(found)==1 and found[0].startswith("|- "),"missing kernel export "+name)
        statements[name]=sha(" ".join(found[0].split()).encode())
    files=("README.md","check.py","native.py","mappings.py","caller.ml")
    direct={f"proof/responder-caller-separation/{f}":sha((HERE/f).read_bytes()) for f in files}
    for f in ("accepted_socket_machine.py","kv_lifetime_machine.py","transition.py"):
        direct[str(DEC/f)]=sha((source/DEC/f).read_bytes())
    return {"schema":1,"scope":"reachable-ARM64-responder-constructor-entry-and-return",
            "parents_sha256":{str(p):h for p,h in PARENTS.items()},"inputs_sha256":direct,
            "profiles":{name:{kind:row["sha256"] for kind,row in kinds.items()} for name,kinds in profiles.items()},
            "checked_parent_statements":verified,"statement_sha256":statements,"model_sha256":prior.MODEL,
            "focused_input_sha256":sha(staged.read_bytes()),"call_tail_sha256":tail_digest,"caller_cfg":cfg,
            "caller_symbols_sha256":native.DIGESTS,"semantic_controls":controls,
            "stack_relative_reads":[[104,32],[960,32],[1208,8],[1224,8],[1232,8],[1240,8]],
            "active_stack_frame_bytes":3312,
            "placement":"onstack holds throughout the two active frames and excludes the first and third PT_LOAD regions",
            "loader_observations":observed[0],"loader_control":"substituted entry SP in the image's RW VMA rejected",
            "qemu_sha256":mappings.QEMU,"capstone_version":capstone.__version__}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("elf",nargs=4,type=Path,help="original full/stripped, framed full/stripped")
    for setting in ("hol","s2n","qemu"):
        ap.add_argument("--"+setting,type=Path,required=True)
    ap.add_argument("--source",type=Path,default=HERE.parents[1])
    ap.add_argument("--work",type=Path,help="fresh directory for retaining logs and the expanded proof")
    ap.add_argument("--output",type=Path)
    ap.add_argument("--check",type=Path)
    args=ap.parse_args();args.elf=[p.resolve() for p in args.elf]
    _,limit=resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK,(limit,limit))
    if args.work:
        work=args.work.resolve();work.mkdir(parents=True,exist_ok=False)
        result=replay(args,work)
    else:
        with tempfile.TemporaryDirectory() as d:
            result=replay(args,Path(d))
    text=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.check:
        check(text==args.check.read_text(),"complete receipt differs")
    if args.output:
        args.output.write_text(text)
    elif not args.check:
        print(text,end="")


if __name__=="__main__":
    main()
