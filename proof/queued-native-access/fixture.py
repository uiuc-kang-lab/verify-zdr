"""Rebuild only the published honest fixture fields and replay the retained native words."""
import importlib.util
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from build import HERE, NATIVE, digest, must

def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def encode(values):
    return "["+",".join(map(str,values))+"]"

def fixture(root,records,work,cpu):
    source=load(root/"proof/two-client-access-observation/check.py","two_clients")
    vector=load(root/source.VECTORS,"paired_fixture")
    prior=load(root/"proof/paused-native-client/check.py","held_fixture")
    arch=json.loads((root/source.ARCHIVE).read_bytes())
    run=records[NATIVE]["profiles"][cpu]
    packets=[]
    for slot in range(2):
        _,frames=source.synthetic_session(slot,cpu,arch,vector,prior)
        hashes=[sha256(frame).hexdigest() for frame in frames]
        must(hashes==run["clients"][slot]["public_frame_sha256"],"different five public fixtures")
        packets.append("["+",".join("&"+encode(frame) for frame in frames)+"]")
    text="const FRAMES:[[&[u8];5];2]=["+ ",".join(packets)+"];\n"
    text+="const REQUEST:&[u8]=&"+encode(b"\x01"+bytes(8)+b"A")+";\n"
    text+="const WORD:&[(u8,u64)]=&["+ ",".join(f"({kind},{value})" for kind,value in run["public_word"])+"];\n"
    (work/"inputs.rs").write_text(text)
    return run

def host(root,records,work,entry,verus,rustc):
    opts=[rustc,"--edition=2021","-L",f"dependency={verus.parent}"]
    def execute(args):
        p=subprocess.run(args,text=True,capture_output=True,cwd=work,timeout=240)
        if p.returncode: raise ValueError(p.stdout+p.stderr)
        return p.stdout
    execute([*opts,"--crate-name","application_scheduler","--crate-type","rlib","--extern",
             f"vstd={verus.parent}/libvstd.rlib","--out-dir",work,entry])
    profiles={}
    for cpu in ("max","cortex-a53"):
        run=fixture(root,records,work,cpu)
        (work/"vectors.rs").write_bytes((HERE/"vectors.rs").read_bytes())
        exe=work/"vectors"
        execute([*opts,"--extern",f"application_scheduler={work}/libapplication_scheduler.rlib","-o",exe,work/"vectors.rs"])
        output=execute([exe])
        cuts={}
        controls={}
        for line in output.splitlines():
            kind,name,rest=line.split(maxsplit=2)
            if kind=="cut":
                left,right,calls=rest.split()
                cuts[int(name)]={"pending":[left,right],"charged_application_returns":int(calls)}
            elif kind=="control":
                k,counts=rest.split(maxsplit=1)
                controls[name]={"matched_prefix_length":int(k),"seven_port_ledger":json.loads(counts)}
            else:
                raise ValueError("unexpected output "+line)
        independent=[]
        state=["-","-"]
        slot=None
        for e,m in zip(run["public_word"],run["emissions"]):
            if e[0]==0: slot=e[1]
            if m in (2,7):
                must(state[slot]=="-","duplicate observed cipher issue")
                state[slot]="encrypt" if m==2 else "decrypt"
            elif m in (3,8):
                must(state[slot]==("encrypt" if m==3 else "decrypt"),"mismatched observed cipher return")
                state[slot]="-"
            independent.append(state.copy())
        must([cuts[i]["pending"] for i in range(len(cuts))]==[["-","-"],*independent],"different per-owner prefix")
        index=run["emissions"].index(3)
        must(set(controls)=={"silent","quota","early","missing","other"},"unexpected controls")
        for case,row in controls.items():
            expected=run["emissions"].index(2) if case=="missing" else index
            must(row["matched_prefix_length"]==expected,"unearned prefix in "+case)
        must(controls["silent"]["seven_port_ledger"][1]==1 and controls["quota"]["seven_port_ledger"][1]==0,"lost silent vs refused distinction")
        public_cuts={str(i):cuts[i] for i in [11,12,23,24,30,35,36,45]}
        profiles[cpu]={"prefixes_checked_including_empty":len(cuts),"checkpoints":public_cuts,
                       "ordered_pending_by_prefix_sha256":sha256(json.dumps(independent,separators=(",",":")).encode()).hexdigest(),
                       "runtime_controls":controls,"five_frame_sha256_per_slot":[q["public_frame_sha256"] for q in run["clients"]],
                       "completed_seven_port_ledger":[2,2,0,0,2,2,2]}
    return profiles
