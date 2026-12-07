#!/usr/bin/env python3
"""Check the selected client's partial second-flight EOF against the original packet scheduler."""
import argparse
from importlib.metadata import version
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from cursor_stage import HERE,INGRESS,PARTIAL,PINS,pin,require,sha,stage


def command(args,work,check=True):
    p=subprocess.run(args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=420)
    if check: require(p.returncode==0,p.stdout)
    return p.returncode,p.stdout


def rust_checks(root,work,verus,scheduler):
    entry=stage(root,work/"crate")
    flags=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--rlimit","60"]
    _,out=command([*flags,"--no-cheating",entry],work)
    match=re.search(r"^verification results:: (\d+) verified, 0 errors$",out,re.M)
    require(match and "partial verification" not in out,out)
    names={n:sha(entry.with_name(n)) for n in scheduler["staged_sha256"]}
    deps=["--edition=2021","-L",f"dependency={verus.parent}"]
    command(["rustc",*deps,"--crate-name","application_scheduler","--crate-type","rlib","--extern",
             f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry],work)
    runner=work/"source-peer"
    command(["rustc",*deps,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib",
             "--extern",f"vstd={verus.parent}/libvstd.rlib","-o",runner,HERE/"runtime.rs"],work)
    mutations={
        "request_whole_body_during_header":("cursor_cut","if offset<4 { ReadStatus::Need((4-offset)",
                                          "if offset<4 { ReadStatus::Need((52-offset)"),
        "credit_an_extra_stream_byte":("advance_second","final(self).native_second_cursor(id,wire,k+part.len())",
                                     "final(self).native_second_cursor(id,wire,k+part.len()+1)"),
        "treat_full_frame_as_pending_EOF":("zero_second",
            "old(self).native_second_cursor(id,wire,k),k<52,\n        ensures final(self).valid(),final(self).terminal",
            "old(self).native_second_cursor(id,wire,k),k<=52,\n        ensures final(self).valid(),final(self).terminal"),
    }
    controls={}
    baseline=entry.read_text()
    for label,(fn,before,after) in mutations.items():
        require(baseline.count(before)==1,"changed control anchor "+label)
        entry.write_text(baseline.replace(before,after))
        try:
            code,log=command([*flags,"--verify-root","--verify-function","*"+fn,entry],work,False)
        finally:
            entry.write_text(baseline)
        failed=sorted(set(re.findall(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)\n"
                                     r"\s*--> [^\n]*application_scheduler.rs:\d+:\d+",log,re.M)))
        require(code and failed and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log) and
                not re.search(r"timed out|timeout|resource limit|internal error|error\[E",log,re.I),label+"\n"+log)
        controls[label]={"function":fn,"semantic_failure":failed}
    return int(match[1]),names,controls,runner


def native_checks(root,image,ingress):
    sys.path.insert(0,str(root/"proof/model-decoder"))
    from second_flight_ingress import setup,header,receive
    from second_flight_ingress_handoff import continuation
    from caller import caller_path,cleanup_graph
    from request_execution import Counterexample

    # Re-run the predecessor's numerical contracts at the precise assembly boundaries used here.
    checked={}
    for name,observed in ingress["native_cases"].items():
        part,mode,event,callbacks=name.split("/")
        if event in ("zero","progress","eintr"):
            sample=receive(image,part,event,mode,callbacks)
            require(sample==observed,"different ordinary receive case "+name)
            checked[name]=sample
    edges={"initialize":setup(image),"admitted":header(image,True)}
    for first in (False,True):
        for second in (False,True):
            edges[f"io_error/{int(first)}{int(second)}"]=continuation(image,"io_error",(first,second))
    require(all(ingress["transitions"][k]==r for k,r in edges.items()),"different prior native cursor/error interface")
    paths={(d,s) for d in (0,1) for s in (0,1)}
    routes={"/".join(map(str,x)):caller_path(image,x) for x in sorted(paths)}
    try:
        caller_path(image,(True,True),expected_io=4)
    except Counterexample as exc:
        require("original Io argument" in str(exc),str(exc))
    else:
        raise ValueError("accepted a framing error instead of original Io at the production error adapter")
    return {"socket_cases":checked,"ingress_returns":edges,"protocol_to_main_error":routes,
            "main_cleanup":cleanup_graph(image)},{"mislabel_original_Io_at_caller":"counterexample at original Io argument"}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("client",type=Path)
    for name in ("clang","lld","qemu"): ap.add_argument("--"+name,type=Path,required=True)
    ap.add_argument("--sources",type=Path,default=HERE.parents[1])
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    ap.add_argument("--check",action="store_true")
    args=ap.parse_args()
    if not args.verus: ap.error("source scripts/env.sh or pass --verus")
    root=args.sources.resolve()
    client=args.client.resolve()
    for path,digest in PINS.items(): pin(root/path,digest)
    scheduler=json.loads((root/PARTIAL).read_bytes())
    ingress=json.loads((root/INGRESS).read_bytes())
    for path,digest in ingress["source_inputs_sha256"].items(): pin(root/path,digest)
    pin(client,ingress["client_elf_sha256"])
    verus=args.verus.resolve()
    for name,digest in scheduler["tools_sha256"].items(): pin(verus.parent/name,digest)
    tools={name:getattr(args,name).resolve() for name in ("clang","lld","qemu")}
    require({name:sha(p) for name,p in tools.items()}==ingress["tools_sha256"],"wrong native toolchain")
    require(version("triton-library")==ingress["triton"] and version("capstone")=="5.0.6","native solver dependencies")
    with tempfile.TemporaryDirectory() as td:
        work=Path(td)
        _,rustc=command(["rustc","-vV"],work)
        require(rustc.strip()==scheduler["rustc"],"wrong Rust toolchain")
        count,staged,rust_controls,runner=rust_checks(root,work,verus,scheduler)
        symbolic,native_controls=native_checks(root,client.read_bytes(),ingress)
        from guest import compare
        cuts=compare(root,client,work,tools,runner,ingress)
    doc={"schema":"native-partial-handshake-stop-v1","client_sha256":sha(client),"parents_sha256":PINS,
         "native_tools_sha256":ingress["tools_sha256"],"tools_sha256":scheduler["tools_sha256"],"rustc":rustc.strip(),
         "triton":version("triton-library"),"capstone":version("capstone"),"strict_verus":count,
         "game_sha256":scheduler["game_sha256"],"staged_sha256":staged,"symbolic":symbolic,"cuts":cuts,
         "semantic_controls":{**rust_controls,**native_controls},
         "inputs_sha256":{"proof/native-partial-handshake-stop/"+p.name:sha(p) for p in sorted(HERE.iterdir())
                          if p.suffix in (".py",".rs",".md")},
         "theorems":["Scheduler::begin_second","Scheduler::advance_second","Scheduler::retry_second",
                     "Scheduler::zero_second","Scheduler::stop_at_offset"],
         "scope":{"role":"initiator","phase":"second Noise flight","start":"successful first-flight write/flush on this attempt",
                  "client_entry":"0x382a44","second_read_entry":"0x3835b4","selected_noise_reader":"0x384398",
                  "post_approval_fixture":True,"arbitrary_proper_offsets":52,"terminal_owner_future_calls":0,
                  "prior_first_call_preserved":True,"other_contexts_may_advance":True,
                  "faithful_addressed_socket_outcomes_required":True,"ordinary_nonreentrant_cleanup_required":True,
                  "physical_service_stop":None,"production_schedule_law":None,"production_probability":None}}
    result=(json.dumps(doc,sort_keys=True,indent=2)+"\n").encode()
    if args.check:
        require(result==(HERE/"evidence.json").read_bytes(),"different frozen evidence")
        print("Verified native second-flight EOF "+sha(HERE/"evidence.json"))
    else:
        sys.stdout.buffer.write(result)


if __name__=="__main__":
    main()
