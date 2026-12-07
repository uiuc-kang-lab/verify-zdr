#!/usr/bin/env python3
"""Bind the selected executable, analyze record-call control flow and exercise native paths."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode=True
import capstone
import cryptography
import observe
from sites import CLIENT, SITES, graph, require, sha

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
DECODER="proof/model-decoder/"
PARENTS={
    "client_request_seal_evidence.json":"b8db9284f91820c903d97b022c660e430a4e799827dfafb68ce150ae5302055f",
    "client_response_open_evidence.json":"ca67ce14c0ef058c086db2e25ad57742c716a0da8a1bb2131abb8d52c4a87828",
    "client_transport_handoff_evidence.json":"1f55bf4ac42b560198ce3973db94894b55b53d363f3caa9394830194d4d8c6dd",
    "client_application_verdict_evidence.json":"bb1dd507a57e50a743987d2200de329e055b74a5e1feae7bd358898537d14216",
}
CASES=("small_destination","request_write_stop","partial_header","partial_body","short_complete",
       "rejected_open","rejected_record","receipt_stop","success")


def parents(root,tools):
    records={}
    for name,digest in PARENTS.items():
        path=root/DECODER/name
        require(sha(path.read_bytes())==digest,"changed parent "+name)
        row=json.loads(path.read_bytes())
        require(row["client_elf_sha256"]==CLIENT,"different parent client")
        for field in ["source_inputs_sha256","input_sha256","source_sha256","parents_sha256","predecessor_sha256"]:
            for file,h in row.get(field,{}).items():
                p=path.parent/file if field=="predecessor_sha256" else root/file
                require(sha(p.read_bytes())==h,"changed inherited input "+str(p))
        records[name]=row
    seal=records["client_request_seal_evidence.json"]["interface"]
    opening=records["client_response_open_evidence.json"]["call"]
    require((int(seal["call_instruction"],16),int(seal["entry"],16),int(seal["return_to"],16),
             int(opening["from_complete_frame"],16),int(opening["open"],16),int(opening["return"],16))
            ==(0x3840B0,0x5138C8,0x3840B4,0x3842D8,0x5137D0,0x3857A0),"different numerical parent boundary")
    require((seal["nonce"],seal["ad_bytes"],opening["nonce"],opening["ad_bytes"])==(0,0,0,0),"different record domain")
    expected=records["client_application_verdict_evidence.json"]["tools_sha256"]
    for name,h in tools.items():require(h==expected[name],"different fixture tool "+name)


def negative(observed):
    tests={
        "charge a seal after the precondition returned":("small_destination","preseal_tail_return","seal_call"),
        "drop the returned seal on a failed write":("request_write_stop","seal_return",None),
        "charge an opening for an interrupted frame":("partial_body","body_io_stop","open_call"),
        "credit an accepted numerical opening as a rejected primitive":("rejected_record","some_arm","crypto_error_block"),
    }
    out={}
    for name,(case,site,replacement) in tests.items():
        changed=list(observed[case]["ordered_sites"])
        index=changed.index(site)
        if replacement is None:changed.pop(index)
        else:changed[index]=replacement
        try:observe.check_trace(case,changed)
        except ValueError as exc:
            require("unexpected ordered sites" in str(exc),"unexpected control failure");out[name]="rejected"
        else:raise ValueError("accepted different record accounting: "+name)
    return out


def check(args,work):
    tools={name:sha(getattr(args,name).read_bytes()) for name in ("clang","lld","qemu")}
    root=args.sources.resolve()
    parents(root,tools)
    cfg=graph(args.client.read_bytes())
    native=observe.run(args.client.resolve(),work,args.clang.resolve(),args.lld.resolve(),args.qemu.resolve(),root,CASES)
    require(native["max"]==native["cortex-a53"],"CPU profiles disagree at application boundary")
    files=[p for p in HERE.iterdir() if p.suffix in {".py",".md"}]
    # Every local change to the runtime builder's Python import closure is visible.
    loaded=set()
    for m in list(sys.modules.values()):
        file=getattr(m,"__file__",None)
        if not file:continue
        p=Path(file).resolve()
        if (p.is_relative_to(root) and p.suffix==".py" and p.relative_to(root).parts[0] in {"experiments","proof","scripts","tee"}
                and not p.is_relative_to(root/"proof/native-client-record-sites")):
            loaded.add(p)
    require(root/"experiments/static-sha256/check_primitive_vectors.py" in loaded and
            root/"proof/model-decoder/second_flight_ingress_vectors.py" in loaded,"missing linked fixture builder")
    return {"schema":1,"selected_client_sha256":CLIENT,"parents_sha256":{DECODER+k:v for k,v in PARENTS.items()},
            "inputs_sha256":{"proof/native-client-record-sites/"+p.name:sha(p.read_bytes()) for p in files},
            "runtime_imports_sha256":{str(p.relative_to(root)):sha(p.read_bytes()) for p in loaded},
            "tools_sha256":tools,"capstone":capstone.__version__,"cryptography":cryptography.__version__,
            "sites":{label:hex(pc) for pc,label in SITES.items()},"control_flow":cfg,"executions":native,
            "observer_controls":negative(native["max"]),
            "trace_format":"one guest instruction per TB, exec/nochain filtered by selected PCs",
            "applicable_after":"selected native Ready fixture enters the inherited NK/Established path",
            "requires_live_admission_and_history_completeness":True,"fresh_nitro_attestation_tested":False}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    for tool in ("clang","lld","qemu"):cli.add_argument("--"+tool,type=Path,required=True)
    cli.add_argument("--sources",type=Path,default=ROOT,help="complete checkout containing pinned predecessor fixtures")
    cli.add_argument("--check",action="store_true")
    args=cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="native-client-record-sites-") as tmp:
        data=json.dumps(check(args,Path(tmp)),indent=2,sort_keys=True)+"\n"
    if args.check:
        require(data==(HERE/"evidence.json").read_text(),"different native client record-site evidence")
        print("matched native client record-site evidence")
    else:print(data,end="")
