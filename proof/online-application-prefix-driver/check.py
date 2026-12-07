"""Rebuild the strict Rust driver, its exact stopped law and both archived socket profiles."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from fixtures import vectors

HERE = Path(__file__).resolve().parent
BRANCH = "proof/branching-prefix-reservation/evidence.json"
PEER = "proof/paired-receipt-policy-law/evidence.json"
PINS = {BRANCH:"d93d59828280f2e9a5ed8c4502824a1ab9efabd95a078cd9375fa192b4d97961",
        PEER:"edf259951cbd1f6cce9c32e442091d2cc43f56f645d7ddd0044fdf3f850c09bf"}
FILES = ("README.md","check.py","driver.rs","law.rs","entropy.rs","fixtures.py","vectors.rs")
CONTROLS = (
    ("discard_new_flip","driver.rs","online_prefix","advance","self.width-1-self.rank","self.rank"),
    ("charge_one_fewer_inspection","driver.rs","online_prefix","select","return (Some((b,rest)),i+1);","return (Some((b,rest)),i);"),
    ("invent_terminal_for_exhaustion","driver.rs","online_prefix","advance","Turn::End(End::Exhausted),n","Turn::End(End::Stopped),n"),
    ("read_after_public_stop","driver.rs","online_prefix","run","if stop || terminal {return Counts","if stop && terminal {return Counts"),
    ("accept_horizon_as_complete","law.rs","online_law","execution_credit",
     "p.end==End::Stopped || p.end==End::Exhausted","p.end!=End::Invalid"),
    ("permit_incorrect_local_masses","law.rs","online_law","execution_credit",
     "e==ks[i] && b.width==ap::cell(l,h,e,ap::any())","e==ks[i]"),
    ("bias_incomplete_root_block","driver.rs","online_prefix","initial","if (sample as u64)<q*n","if (sample as u64)<=q*n"),
    ("omit_entropy_rejection","entropy.rs","online_entropy","finite_source",
     "(n/w)*count(w,f)+(n%w)*missing","(n/w)*count(w,f)"),
)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def command(args, cwd, success=True):
    p=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=280)
    if success:
        require(p.returncode==0,p.stdout)
    return p


def strict(root,work,verus):
    data={}
    for path,digest in PINS.items():
        require(sha(root/path)==digest,"changed parent "+path)
        data[path]=json.loads((root/path).read_bytes())
        for key in ("inputs_sha256","parents_sha256"):
            for name,pin in data[path][key].items():
                require(sha(root/name)==pin,"different parent input "+name)
    branch,peer=data[BRANCH],data[PEER]
    require(peer["parents_sha256"][BRANCH]==PINS[BRANCH] and peer["tools_sha256"]==branch["tools_sha256"],
            "parent arithmetic or compiler differs")
    for name,digest in branch["tools_sha256"].items():
        require(sha(verus.parent/name)==digest,"different verifier "+name)
    path=(root/BRANCH).with_name("check.py")
    sys.path.insert(0,str(path.parent))
    spec=importlib.util.spec_from_file_location("exact_branching",path)
    previous=importlib.util.module_from_spec(spec);spec.loader.exec_module(previous)
    entry=previous.light_stage(root,work,previous.parents(root,verus))
    require(sha(entry.with_name("application_prefix.rs"))==branch["staged_certificate_sha256"],"different #429 stage")
    for name in ("driver.rs","law.rs","entropy.rs"):
        shutil.copyfile(HERE/name,entry.with_name(name))
        with entry.open("a") as f:
            f.write(f'include!("{name}");\n')
    flags=[verus,"--crate-type","lib","--crate-name","online_driver","--edition","2021","--num-threads","1",
           "--triggers-mode","silent","--rlimit","60","--out-dir",work]
    log=command([*flags,"--compile","--no-cheating",entry],entry.parent).stdout
    checked=re.search(r"^verification results:: (\d+) verified, 0 errors$",log,re.M)
    require(checked and "partial verification" not in log,log)
    exe=work/"online-vectors"
    command(["rustc","--edition=2021","--extern",f"online_driver={work}/libonline_driver.rlib",
             "-L",f"dependency={verus.parent}","-o",exe,HERE/"vectors.rs"],work)
    profiles,other=vectors(root,exe,peer)
    negatives={}
    for label,name,module,fn,before,after in CONTROLS:
        path=entry.with_name(name);orig=path.read_text()
        require(orig.count(before)==1,"ambiguous mutation "+label)
        path.write_text(orig.replace(before,after))
        try:
            p=command([*flags,"--verify-only-module",module,"--verify-function","*"+fn,entry],entry.parent,False)
        finally:
            path.write_text(orig)
        diag=re.search(r"^error: (assertion failed|(?:postcondition|precondition|requires) not satisfied|invariant not satisfied[^\n]*)",p.stdout,re.M)
        require(p.returncode!=0 and diag and (name+":") in p.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",p.stdout)
                and not re.search(r"error\[E|timed out|resource limit|internal error",p.stdout,re.I),label+"\n"+p.stdout)
        negatives[label]={"function":module+"::"+fn,"diagnostic":diag[1]}
    return {"schema":"online-application-prefix-driver-v1","source_revision":"70045815b365b551f59905010a43f97c0982c8e2",
            "parents_sha256":PINS,"native_client_sha256":peer["native_client_sha256"],"runner_sha256":peer["runner_sha256"],
            "measured_streams_sha256":peer["measured_streams_sha256"],"tools_sha256":branch["tools_sha256"],
            "rustc":command(["rustc","-V"],work).stdout.strip(),
            "inputs_sha256":{"proof/online-application-prefix-driver/"+name:sha(HERE/name) for name in FILES},
            "staged_files_sha256":{str(p.relative_to(work)):sha(p) for p in sorted(work.rglob("*.rs"))},
            "strict_including_dependencies":int(checked[1]),"semantic_controls":negatives,"profiles":profiles,"edge_cases":other,
            "scope":{"exec":"online_prefix::run","one_step":"online_prefix::Cursor::advance","law":"online_law::stopped_law",
                     "complete_counts":"stopped_public_law::yes","u32_entropy":"online_entropy::fixed_word","u32_entry":"online_entropy::sample_and_run",
                     "uniform_rank_independent_of_tapes":True,"local_integer_cells_required":True,
                     "initial_draws":1,"bits_per_activation":1,"band_comparisons_per_activation":"maximum public row width in bands",
                     "rounding_per_internal_edge":0,"u32_rejection_numerator":"2^32 mod W",
                     "horizon_is_terminal":False,"external_rule_cost_included":False,
                     "native_elapsed_time_bound":None,"deployed_kernel_law":None,"production_probability":None}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.verus is None:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="online-prefix-") as tmp:
        result=strict(args.sources.resolve(),Path(tmp),args.verus.resolve())
    encoded=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    if args.check:
        require(encoded==(HERE/"evidence.json").read_bytes(),"changed online-prefix receipt")
        print("Verified",hashlib.sha256(encoded).hexdigest())
    else:
        sys.stdout.buffer.write(encoded)


if __name__=="__main__":
    main()
