"""Cold replay of conditional handoff from both service endpoints of the pinned native relay."""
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
from archive import replay

HERE=Path(__file__).resolve().parent
DRIVER="proof/online-application-prefix-driver/evidence.json"
RELAY="proof/noise-packets/native_relay_evidence.json"
STOP="proof/ideal-attestation/stopped_public_observer_evidence.json"
PINS={DRIVER:"7f334154fe001caa869a22f7bf81519f5555733627813fca66082733cf1c7893",
      RELAY:"be4e9d2a698f3084796270c470656878c90af20efe621507c6754c73caf74eee",
      STOP:"e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929"}
ARTICLES=("receipt.rs","posterior.rs","conditional.rs","journal.rs")
LOCAL=("README.md","check.py","archive.py","vectors.rs",*ARTICLES)
CONTROLS=(
    ("omit_source_address","receipt.rs","native_receipt","encode","((t.source as u32)<<19)","0u32"),
    ("advance_after_host_stop","receipt.rs","native_receipt","admit","if rule||end{return Seen::Stopped;}","if rule&&end{return Seen::Stopped;}"),
    ("ignore_item_on_earlier_band","posterior.rs","native_posterior","interval","bs[i].edge().is_some(),distinct(bs,i),","bs[i].edge().is_some(),"),
    ("discard_sibling_mass_offset","posterior.rs","native_posterior","inverse_step",
     'perm(a.before.mass as nat,start(t,a)+k,a.flip)','perm(a.before.mass as nat,k,a.flip)'),
    ("charge_every_root_after_fork","conditional.rs","native_conditional","conditional",
     'if target.is_prefix_of(full.cut.seen){score(full,f)}else{0nat}};\n        &&& dst.mass',
     'score(full,f)};\n        &&& dst.mass'),
    ("lose_original_history","conditional.rs","native_conditional","resume",
     'old(watch).policy(),old(watch).view());','old(watch).policy(),cut(old(watch).key(),old(watch).policy(),Seq::empty()));'),
    ("route_to_wrong_child","receipt.rs","native_receipt","admit","*pos=Node{id:b.child,mass:b.width};","*pos=Node{id:0,mass:b.width};"),
    ("forget_prior_public_legs","journal.rs","relay_acquisition","record","self.legs=Ghost(self.legs@.push(hop));","self.legs=Ghost(self.legs@.take(0).push(hop));"),
)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(ok,message):
    if not ok:
        raise ValueError(message)


def call(args,cwd,positive=True):
    p=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=250)
    if positive:check(p.returncode==0,p.stdout)
    return p


def read(root):
    out={}
    for name,pin in PINS.items():
        path=root/name
        check(sha(path)==pin,"changed direct parent "+name)
        record=json.loads(path.read_bytes());out[name]=record
        for field in ("input_sha256","inputs_sha256","parents_sha256"):
            for key,digest in record.get(field,{}).items():
                check(sha(root/key)==digest,"changed frozen source "+key)
    check(out[STOP]["parents_sha256"][RELAY]==PINS[RELAY],"different peer relay sources")
    return out


def module(name,path):
    sys.path.insert(0,str(path.parent))
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m


def stage(root,work,verus,records):
    p=root/"proof/branching-prefix-reservation/check.py"
    parent=module("selected_reservations",p)
    entry=parent.light_stage(root,work,parent.parents(root,verus))
    d=(root/DRIVER).parent
    for name in ("driver.rs","law.rs","entropy.rs"):
        shutil.copyfile(d/name,entry.with_name(name))
        with entry.open("a") as f:f.write(f'include!("{name}");\n')
    sources={str(p.relative_to(work)):sha(p) for p in sorted(work.rglob("*.rs"))}
    check(sources==records[DRIVER]["staged_files_sha256"],"different original executable driver")
    for name in ARTICLES:
        shutil.copyfile(HERE/name,entry.with_name(name))
        with entry.open("a") as f:f.write(f'include!("{name}");\n')
    return entry


def evidence(root,work,verus):
    records=read(root)
    for name,pin in records[DRIVER]["tools_sha256"].items():
        check(sha(verus.parent/name)==pin,"different verifier "+name)
    entry=stage(root,work,verus,records)
    flags=[verus,"--crate-name","native_condition","--crate-type","lib","--edition","2021","--num-threads","1",
           "--triggers-mode","silent","--rlimit","60","--out-dir",work]
    log=call([*flags,"--compile","--no-cheating",entry],entry.parent).stdout
    count=re.search(r"^verification results:: (\d+) verified, 0 errors$",log,re.M)
    check(count and "partial verification" not in log,log)
    exe=work/"native-records"
    call(["rustc","--edition=2021","--extern",f"native_condition={work}/libnative_condition.rlib","--extern",f"vstd={verus.parent}/libvstd.rlib","-L",f"dependency={verus.parent}",
          "-o",exe,HERE/"vectors.rs"],work)
    measured=replay(root,exe)
    mutants={}
    for label,name,mod,fun,before,after in CONTROLS:
        path=entry.with_name(name);original=path.read_text()
        check(original.count(before)==1,"ambiguous mutation "+label)
        path.write_text(original.replace(before,after))
        try:
            p=call([*flags,"--verify-only-module",mod,"--verify-function","*"+fun,entry],entry.parent,False)
        finally:
            path.write_text(original)
        diag=re.search(r"^error: (assertion failed|(?:precondition|postcondition|requires) not satisfied)",p.stdout,re.M)
        check(p.returncode and diag and name+":" in p.stdout and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",p.stdout)
              and not re.search(r"error\[E|timed out|resource limit|internal error",p.stdout,re.I),label+"\n"+p.stdout)
        mutants[label]={"function":mod+"::"+fun,"diagnostic":diag[1]}
    images=records[RELAY]["native_image_sha256"]
    return {"schema":"native-conditioned-prefix-v1","source_revision":"0d634b4463c679da9f5fca9846f1905afc00607e",
            "parents_sha256":PINS,"inputs_sha256":{"proof/native-conditioned-prefix/"+f:sha(HERE/f) for f in LOCAL},
            "tools_sha256":records[DRIVER]["tools_sha256"],"rustc":call(["rustc","-V"],work).stdout.strip(),
            "original_stage_sha256":records[DRIVER]["staged_files_sha256"],"staged_entry_sha256":sha(entry),
            "native_images":images,"roles":{name:{"context":i,"service":name+"/service","client":name+"/client",
            "service_sha256":images["service_sha256"][name],"client_sha256":images["client_sha256"]} for i,name in enumerate(measured["context_role_order"])},
            "strict_including_dependencies":int(count[1]),"semantic_controls":mutants,"measured":measured,
            "scope":{"theorem":"relay_acquisition::Record::handoff","origin":"native_posterior::invert","pathwise":"native_conditional::pathwise",
                     "resume":"native_conditional::resume","projection":["kind","phase","source","destination","byte_count"],
                     "payload_bytes_in_projected_word":False,"retains_prior_watch":True,"conditional_on_same_run_prefix":True,
                     "requires_independent_uniform_rank":True,"assigned_cross_fixture_weights":True,"profiles_are_security_game_arms":False,
                     "terminal_from_archive_exhaustion":False,"new_native_acquisitions":0,"deployment_execution_law":None,"production_probability":None}}


def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("--sources",type=Path,default=HERE.parents[1])
    cli.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"));cli.add_argument("--check",action="store_true")
    a=cli.parse_args()
    if a.verus is None:cli.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="native-conditioned-") as tmp:
        result=evidence(a.sources.resolve(),Path(tmp),a.verus.resolve())
    raw=(json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
    if a.check:
        check(raw==(HERE/"evidence.json").read_bytes(),"changed native conditioned receipt")
        print("Verified",hashlib.sha256(raw).hexdigest())
    else:sys.stdout.buffer.write(raw)


if __name__=="__main__":main()
