#!/usr/bin/env python3
"""Compare measured native cipher prefixes with pair-consistent backend projections."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PENDING = "proof/pending-packet-activations/evidence.json"
MONITOR = "proof/client-access-monitor/evidence.json"
NATIVE = "proof/two-client-access-observation/evidence.json"
PINS = {PENDING:"604c43b98131a1d5275b842e43261c8599438d88539681deeb8d6fd85963a879",
        MONITOR:"8fc599cab1fc8b5120f77cb21cfe16b547df7b37fc4c50305caff5acbc65e5b1",
        NATIVE:"5f0262f9761784f5ad9ec22f9f9db1a4420315b6f0c183e148e1d9aec67a4680"}
CASES = (("both encrypt calls outstanding",1), ("first decrypt and second encrypt outstanding",0),
         ("both decrypt calls outstanding",2))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(args,**kwargs):
    return subprocess.run(args,text=True,capture_output=True,timeout=300,**kwargs)


def build(root,work,verus,pending):
    sys.path.insert(0,str(root/"proof/pending-packet-activations"))
    from assemble import stage
    entry=stage(work/"src",root)
    for filename,digest in pending["staged_sha256"].items():
        require(sha(entry.with_name(filename))==digest,"different governed scheduler module "+filename)
    imports={"graph.rs":root/"proof/client-provider-prefixes/prefix.rs",
             "monitor.rs":root/"proof/client-access-monitor/monitor.rs",
             "projection.rs":HERE/"projection.rs"}
    for name,source in imports.items():
        destination=entry.with_name(name)
        require(not destination.exists(),"module clash")
        shutil.copyfile(source,destination)
    with entry.open("a") as main:
        main.write("\npub mod graph;\npub mod monitor;\npub mod projection;\n")
        main.write((HERE/"driver.rs").read_text())
    flags=[verus,"--crate-name","native_projection","--num-threads","1","--triggers-mode","silent","--edition","2021"]
    exe=work/"assess"
    proc=run([*flags,"--no-cheating","--compile","-o",exe,entry],cwd=work)
    log=proc.stdout+proc.stderr
    verified=re.search(r"^verification results:: (\d+) verified, 0 errors$",log,re.M)
    require(proc.returncode==0 and verified and "partial verification" not in log,log)
    return entry,exe,flags,int(verified[1])


def observations(exe,word):
    numbers=[len(word),*(n for event in word for n in event)]
    proc=run([exe],input=" ".join(map(str,numbers)))
    require(proc.returncode==0,proc.stderr)
    marks=[]
    certified=set()
    for line in proc.stdout.splitlines():
        label,*fields=line.split()
        if label=="mark" and len(fields)==1: marks.append(int(fields[0]))
        elif label=="two" and len(fields)==2: certified.add(tuple(map(int,fields)))
        else: raise ValueError("unexpected verified checker output")
    require(len(marks)==len(word),"different public input length")
    return marks,certified


def measured(exe,run_data):
    word=run_data["public_word"]
    marks,certified=observations(exe,word)
    require(marks==run_data["emissions"],"different native monitor")
    checkpoints={row["cut"]:row for row in run_data["checkpoints"]}
    rows={}
    for name,mode in CASES:
        k=checkpoints[name]["public_word_length"]
        require((k,mode) in certified and (k,0) in certified,"missing verified two-slot cut")
        prefix=marks[:k]
        rows[name]={"word_length":k,"held_pcs":checkpoints[name]["checked_held_pcs"],
                    "encrypt_issues":prefix.count(2),"encrypt_returns":prefix.count(3),
                    "decrypt_issues":prefix.count(7),"decrypt_returns":prefix.count(8)}
    require(not any(k==len(word) for k,_ in certified),"unfinished call at terminal boundary")
    require(all(marks.count(m)==2 for m in (2,3,7,8)),"different terminal totals")
    # Real shorter prefix: the second encrypt's watched instruction hasn't
    # been delivered. The same verifier must refuse that cut as a two-call witness.
    k=rows[CASES[0][0]]["word_length"]
    before,observed=observations(exe,word[:k-1])
    require((k-1,1) not in observed and before.count(2)==1 and before.count(3)==0,"missing last-issue control")
    return {"cuts":rows,"total_issues":4,"total_returns":4,"terminal_word_length":len(word),
            "pre_second_encrypt_delivered_issues":1}


def mutants(entry,flags,work):
    path=entry.with_name("projection.rs")
    source=path.read_text()
    cases={
        "discard genuine returned calls when filtering":("synchronous",
            "included(pending::calls(pending::prefix_returned(x,k)),b.select)",
            "included(pending::calls(pending::prefix_returned(x,k)),|_:Call|false)"),
        "accept one outstanding call as a two-call certificate":("check_cut","started-done==2","started-done>=1"),
        "remove the missing-native-issue allowance":("two_required","2<=backends.len()+missing+extra","2<=backends.len()+extra"),
    }
    results={}
    for label,(method,old,new) in cases.items():
        require(source.count(old)==1,"nonunique control anchor "+label)
        path.write_text(source.replace(old,new))
        try:
            proc=run([*flags,"--verify-only-module","projection","--verify-function","*"+method,entry],cwd=work)
        finally:
            path.write_text(source)
        log=proc.stdout+proc.stderr
        require(proc.returncode!=0 and "projection.rs" in log and "postcondition not satisfied" in log and
                re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?(?: \(partial verification[^\n]*\))?$",log,re.M) and
                not re.search(r"resource limit|timed out|timeout|error\[E|internal error",log,re.I),log)
        results[label]=method
    return results


def check(root,verus,work):
    records={}
    for name,pin in PINS.items():
        require(sha(root/name)==pin,"wrong parent "+name)
        record=json.loads((root/name).read_bytes())
        for group in ("inputs_sha256","parents_sha256"):
            for path,digest in record.get(group,{}).items():
                require(sha(root/path)==digest,"changed parent input "+path)
        records[name]=record
    pending,monitor,native=(records[k] for k in (PENDING,MONITOR,NATIVE))
    require(native["certificate_sha256"]==monitor["certificate_sha256"] and
            monitor["tools_sha256"]==pending["tools_sha256"],"different native observer or verifier")
    for name,digest in pending["tools_sha256"].items():
        require(sha(verus.parent/name)==digest,"different verifier "+name)
    entry,exe,flags,count=build(root,work,verus,pending)
    profiles={cpu:measured(exe,data) for cpu,data in native["profiles"].items()}
    errors=mutants(entry,flags,work)
    files=[f for f in HERE.iterdir() if f.suffix in (".py",".rs",".md")]
    inputs={"proof/native-overlap-projection/"+f.name:sha(f) for f in files}
    for name in ("proof/client-provider-prefixes/prefix.rs","proof/client-access-monitor/monitor.rs",
                 "proof/pending-packet-activations/pending.rs","proof/pending-packet-activations/assemble.py"):
        inputs[name]=sha(root/name)
    return {"parents_sha256":PINS,"inputs_sha256":inputs,"tools_sha256":pending["tools_sha256"],
            "native_client_sha256":native["client_sha256"],"native_certificate_sha256":monitor["certificate_sha256"],
            "game_sha256":pending["game_sha256"],"staged_main_sha256":sha(entry),
            "strict_including_dependencies":count,"theorems":["synchronous","capacity","check_cut","two_required"],
            "profiles":profiles,"semantic_controls":errors,
            "scope":{"synchronous_backend_lower_bound_at_exact_cuts":2,"pair_consistent_filter":True,
                     "single_backend_cut_discrepancy_lower_bound":1,"public_queues_permitted":True,
                     "security_advantage_derived":False}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root",type=Path,default=ROOT)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="native-overlap-projection-") as tmp:
        receipt=check(args.source_root.resolve(),args.verus.resolve(),Path(tmp))
    data=json.dumps(receipt,sort_keys=True,indent=2)+"\n"
    if args.check:
        require(data==(HERE/"evidence.json").read_text(),"different overlap projection receipt")
        print("Matched native overlap projection evidence")
    else:
        print(data,end="")
