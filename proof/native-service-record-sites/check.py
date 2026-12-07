#!/usr/bin/env python3
"""Check causal occurrences at the two selected service ELF record-operation sites."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode=True
import capstone
import cryptography
import graph
import observe

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
DECODER=Path("proof/model-decoder")
PARENTS={
    "accepted-request-evidence.json":"096453ae6bbce6ec342ece31d189edbb659c1d11e7c627ea10a56cadab896ab9",
    "service_transport_handoff_evidence.json":"1294ac78ee54c970d1b2076e3835106ddbd68d521a3d8b45b0ef58e6f9ada933",
    "service_receipt_evidence.json":"29ac74ba5b2b616deb1e8693868eb4866f9eba6dee4ec11ca8d217d4fa4e5da5",
    "interleaved_model_answers_evidence.json":"8681cd7165d7f676b5b0b23dc91c13410ae1fc7589c1d33ef8c89ade32b8c5bf",
}


def sha(path):
    with path.open("rb") as stream:return hashlib.file_digest(stream,"sha256").hexdigest()


def parents(root,tools):
    rows={}
    for name,pin in PARENTS.items():
        path=root/DECODER/name
        observe.require(sha(path)==pin,"changed predecessor "+name)
        row=json.loads(path.read_bytes())
        for field in ("source_inputs_sha256","source_sha256","input_sha256","predecessor_sha256"):
            for file,h in row.get(field,{}).items():
                target=root/file if "/" in file else root/DECODER/file
                observe.require(sha(target)==h,"changed predecessor input "+file)
        rows[name]=row
    accepted=rows["accepted-request-evidence.json"]
    observe.require(all(accepted["tools_sha256"][n]==h for n,h in tools.items()),"different native harness tool")
    observe.require(set(graph.IMAGES.values())=={p["elf_sha256"] for p in accepted["images"]},"different acquisition image")
    handoff=rows["service_transport_handoff_evidence.json"]["profiles"]
    observe.require(graph.IMAGES=={n:row["elf_sha256"] for n,row in handoff.items()},"different transport proof")
    return rows["interleaved_model_answers_evidence.json"]["model_sha256"]


def controls(observations):
    changes={
        "charge a pending open as a returned opening":("stop_open_entry","open_entry","open_return"),
        "charge a partial request frame as an opening":("partial_request","worker_error","open_call"),
        "classify an authenticated outer-type rejection as tag failure":("wrong_outer_type","open_accepted","open_rejected"),
        "attribute the status-only response to model execution":("matching_receipt","bad_producer_header","model_entry"),
        "credit a submitted seal before it returned":("stop_seal_entry","seal_entry","seal_return"),
        "count an EOF during receipt input as a successful gate":("partial_receipt","worker_error","receipt_accepted"),
    }
    out={}
    for label,(case,old,new) in changes.items():
        words=observations[case]["ordered_sites"].copy();words[words.index(old)]=new
        try:observe.check_events(case,words)
        except ValueError as problem:
            observe.require("unexpected native sites" in str(problem),"different regression failure")
            out[label]="rejected"
        else:raise ValueError("undetected observer change "+label)
    return out


def run(args,work):
    root=args.sources.resolve()
    tools={name:sha(getattr(args,name)) for name in ("clang","lld","qemu")}
    model=parents(root,tools)
    graphs={};runs={};observations=None
    for name,elf in [("original",args.original.resolve()),("framed",args.framed.resolve())]:
        graphs[name]=graph.graph(elf.read_bytes(),graph.IMAGES[name],root)
        directory=work/name;directory.mkdir()
        guest,api=observe.build(root,directory,elf,graph.IMAGES[name],args.clang.resolve(),args.lld.resolve())
        runs[name]={}
        for cpu in ("max","cortex-a53"):
            rows={case:observe.run_case(guest,api,case,cpu,args.qemu.resolve(),directory) for case in observe.CASES}
            if observations is None:observations=rows
            observe.require(observations==rows,"profile mismatch at same observed operation")
            runs[name][cpu]=observe.digest(json.dumps(rows,sort_keys=True,separators=(",",":")).encode())
    observe.require(graphs["original"]==graphs["framed"],"different selected worker graph")
    imported={}
    for mod in list(sys.modules.values()):
        file=getattr(mod,"__file__",None)
        if file:
            p=Path(file).resolve()
            if p.is_relative_to(root) and p.suffix==".py" and p.relative_to(root).parts[0] in {"proof","experiments","scripts"}:
                key=str(p.relative_to(root))
                if not key.startswith("proof/native-service-record-sites/"):imported[key]=sha(p)
    observe.require("experiments/static-sha256/check_primitive_vectors.py" in imported,"missing ELF builder")
    files={str(DECODER/"accepted_request_fixture.S"):sha(root/DECODER/"accepted_request_fixture.S"),
           "proof/native-client-record-sites/sites.py":sha(root/"proof/native-client-record-sites/sites.py")}
    files.update({"proof/native-service-record-sites/"+p.name:sha(p) for p in HERE.iterdir() if p.suffix in {".py",".md"}})
    return {"schema":1,"service_images_sha256":graph.IMAGES,"tools_sha256":tools,"capstone":capstone.__version__,
            "cryptography":cryptography.__version__,"parents_sha256":{str(DECODER/k):v for k,v in PARENTS.items()},
            "inputs_sha256":files,"runtime_imports_sha256":imported,"graph":graphs["original"],"runs_sha256":runs,
            "observations":observations,"observer_controls":controls(observations),
            "sites":{word:hex(addr) for addr,word in observe.CALLS.items()},"reached_model_entry_in_this_replay":True,
            "completed_model_inference_in_this_replay":False,"earlier_model_answer_model_sha256":model,
            "actual_vsock_or_operator_release":False,"direct_runtime_cases":len(observe.CASES)*4}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("original",type=Path);cli.add_argument("framed",type=Path)
    cli.add_argument("--sources",type=Path,default=ROOT,help="complete checkout containing the pinned source fixtures")
    for tool in ("clang","lld","qemu"):cli.add_argument("--"+tool,type=Path,required=True)
    cli.add_argument("--check",action="store_true");args=cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="native-service-record-sites-") as work:
        report=json.dumps(run(args,Path(work)),indent=2,sort_keys=True)+"\n"
    if args.check:
        observe.require(report==(HERE/"evidence.json").read_text(),"different service record-site receipt")
        print("matched native service record-site evidence")
    else:print(report,end="")
