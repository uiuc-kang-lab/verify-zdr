"""Build the complete #442 application composition and compile the literal relay driver independently."""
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
from archive import stats

HERE=Path(__file__).resolve().parent
SHARED="proof/shared-online-application-driver/evidence.json"
CAPTURE="proof/native-conditioned-prefix/evidence.json"
PINS={SHARED:"479912c5b62f10f3bbc77196e24ecfbd4df3ba0fbac0b683b5d0469bd465c4c7",
      CAPTURE:"623b47631a4231bfc181cd958e4222a4725c9a8afcc09249f9697d109b33b2a4"}
COMMON=("observation.rs","decoder.rs","arithmetic.rs")
LOCAL=("README.md","check.py","archive.py","vectors.rs",*COMMON,"application.rs")
CONTROLS=(
    ("ignore_wrong_literal","observation.rs","literal_observation","honest",
     "fill(old.seen,code(a))==Some(a)","fill(old.seen,code(a)).is_some()"),
    ("ignore_first_active_index","observation.rs","literal_observation","witness","Some(before.len())","Some(0nat)"),
    ("borrow_every_prior_payload","observation.rs","literal_observation","counted",
     "coded(l[i].0)==project(word(l[i].0))","true"),
    ("publish_an_empty_missing_prefix","decoder.rs","literal_decoder","rebuild",
     "None=>data.missing=true,","None=>{data.seen.clear();data.missing=true;},"),
    ("accept_same_size_different_octets","decoder.rs","literal_decoder","same",
     "if a.bytes[i]!=b.bytes[i]{return false;}","if false{return false;}"),
    ("return_no_prior_on_rejected_draw","decoder.rs","literal_decoder","observe","None=>Outcome::Rejected(prefix),","None=>Outcome::Rejected(Vec::new()),"),
    ("omit_adaptive_public_stop","decoder.rs","literal_decoder","decide","data.missing || data.by_rule || data.terminal","data.missing || data.terminal"),
    ("remove_finite_residual_cost","arithmetic.rs","literal_cost","side","+2*(w*n)*e;","+0;"),
)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def require(ok,why):
    if not ok:raise ValueError(why)


def load(label,path):
    sys.path.insert(0,str(path.parent))
    spec=importlib.util.spec_from_file_location(label,path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod


def read(root,v):
    records={}
    for rel,pin in PINS.items():
        require(sha(root/rel)==pin,"changed direct parent "+rel)
        rec=json.loads((root/rel).read_bytes());records[rel]=rec
        for field in ("inputs_sha256","parents_sha256"):
            for name,h in rec[field].items():require(sha(root/name)==h,"changed upstream source "+name)
        for name,h in rec["tools_sha256"].items():require(sha(v.parent/name)==h,"different verifier "+name)
    return records


def add(entry,root,application):
    names=[(root/"proof/native-conditioned-prefix/receipt.rs","literal_receipt.rs")]
    for name in (*COMMON,*(("application.rs",) if application else ())):names.append((HERE/name,"literal_"+name))
    for src,dest in names:
        shutil.copyfile(src,entry.with_name(dest))
        with entry.open("a") as out:out.write('\ninclude!("'+dest+'");\n')


def parents(root,v):
    shared=load("selected_full_midpoint",(root/SHARED).with_name("check.py"))
    packet=root/"proof/issuer-packet-application-bound"
    online=root/"proof/online-application-prefix-driver"
    covered=shared.parents(root,packet,online)
    q=shared.load("selected_literal_packet",packet/"check.py")
    return shared,q,online,covered,q.components(root)


def stage_full(root,w,v,rec,loaded):
    shared,q,online,covered,(issuer,sampler,branch)=loaded
    entry=q.stage(root,w/"literal-stage",v,q.pins(root,v),issuer,sampler,branch)
    require(sha(entry)==covered[shared.PACKET]["staged_entry_sha256"],"different packet application entry")
    shared.add_modules(entry,online)
    require(sha(entry)==rec[SHARED]["staged_entry_sha256"],"different common driver")
    add(entry,root,True)
    return entry,sampler.ir.flags(w,v)


def stage_light(root,w,v,loaded):
    shared,_,online,_,(_,_,branch)=loaded
    base=w/"light";base.mkdir()
    entry=branch.light_stage(root,base,branch.parents(root,v))
    for parent,sources in [(online,shared.ONLINE_FILES),((root/SHARED).parent,("common.rs","distance.rs"))]:
        for name in sources:
            dest="parent_"+name;shutil.copyfile(parent/name,entry.with_name(dest))
            with entry.open("a") as out:out.write('\ninclude!("'+dest+'");\n')
    add(entry,root,False)
    return entry,[v,"--crate-name","full_socket","--crate-type","lib","--edition","2021","--num-threads","1",
                  "--rlimit","60","--triggers-mode","silent","--out-dir",w]


def cmd(args,cwd,good=True):
    p=subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=520)
    if good:require(p.returncode==0,p.stdout)
    return p


def positive(entry,flags,compile_it):
    options=["--compile"] if compile_it else []
    p=cmd([*flags,"--no-cheating",*options,entry],entry.parent)
    result=re.search(r"^verification results:: (\d+) verified, 0 errors$",p.stdout,re.M)
    require(result and "partial verification" not in p.stdout,p.stdout)
    return int(result[1])


def controls(entry,flags):
    found={}
    for name,file,mod,method,old,new in CONTROLS:
        path=entry.with_name("literal_"+file);text=path.read_text();require(text.count(old)==1,"ambiguous control "+name)
        path.write_text(text.replace(old,new))
        try:
            args=[*flags,"--verify-only-module",mod,"--verify-function","*"+method,entry]
            p=cmd(args,entry.parent,False)
        finally:path.write_text(text)
        diag=re.search(r"^error: (assertion failed|(?:postcondition|precondition|requires) not satisfied|invariant not satisfied[^\n]*)",p.stdout,re.M)
        require(p.returncode and diag and path.name+":" in p.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",p.stdout) and
                not re.search(r"error\[E|timeout|timed out|resource limit|internal error|no function",p.stdout,re.I),name+"\n"+p.stdout)
        found[name]={"function":mod+"::"+method,"diagnostic":diag[1]}
    return found


def finish(root,w,v,records,loaded,counts,full,light):
    require(counts==[records[SHARED]["strict_prerequisites"],records[SHARED]["strict_query_driver"]],"different verified imports")
    entry,join=full;small,flags=light
    result=positive(entry,join,False);leaf=positive(small,flags,True)
    exe=w/"byte-vectors"
    cmd(["rustc","--edition=2021","--extern",f"full_socket={w}/libfull_socket.rlib","-L",f"dependency={v.parent}","-o",exe,HERE/"vectors.rs"],w)
    sample=stats(root,exe);rejected=controls(small,flags)
    return assemble(records,counts,entry,small,result,leaf,sample,rejected,w)


def assemble(records,counts,entry,small,result,leaf,sample,rejected,w):
    return {"schema":"observed-full-byte-driver-v1","source_revision":"dae3a14d4127450168540d3ba01689b4b132a961",
            "parents_sha256":PINS,"inputs_sha256":{"proof/observed-full-byte-driver/"+n:sha(HERE/n) for n in LOCAL},
            "tools_sha256":records[SHARED]["tools_sha256"],"rustc":cmd(["rustc","-V"],w).stdout.strip(),
            "native_image_roles":records[CAPTURE]["roles"],"native_images":records[CAPTURE]["native_images"],
            "strict_application":result,"strict_executable":leaf,"strict_prerequisites":counts[0],"strict_query_driver":counts[1],
            "staged_application_sha256":sha(entry),"staged_executable_sha256":sha(small),
            "semantic_controls":rejected,"native_vectors":sample,
            "scope":{"theorem":"literal_application::complete","executable":"literal_decoder::observe",
                     "first_error":"literal_observation::first","literal_fields":["kind","phase","source","destination","all payload bytes","terminal flag"],
                     "required_correspondence":"same positive source row produces the projected native word",
                     "additional_per_arm_numerator":"2*W*N*E","per_arm_denominator":"2*A*W*N",
                     "direct_additional_numerator":"W*(B*EL+A*ER)","middle_terms":1,
                     "native_wire_confidentiality_assumed":False,"common_public_decoder":True,"cause_of_decoder_missing_published":False,
                     "external_adaptive_feedback_requires_realization":True,"profiles_are_security_arms":False,
                     "native_universal_row_law":None,"production_probability":None}}


def main():
    c=argparse.ArgumentParser(description=__doc__);c.add_argument("--sources",type=Path,default=HERE.parents[1])
    c.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"));c.add_argument("--check",action="store_true");a=c.parse_args()
    if a.verus is None:c.error("source scripts/env.sh or pass --verus")
    root=a.sources.resolve();v=a.verus.resolve();rec=read(root,v);p=parents(root,v)
    with tempfile.TemporaryDirectory(prefix="literal-driver-") as tmp:
        w=Path(tmp);sampler=p[-1][1]
        counts=[sampler.ir.parent.prior.joint.dependencies(w,v),sampler.ir.parent.driver(w,v)]
        result=finish(root,w,v,rec,p,counts,stage_full(root,w,v,rec,p),stage_light(root,w,v,p))
    out=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    if a.check:
        require(out==(HERE/"evidence.json").read_bytes(),"different full-byte driver receipt");print("Verified",hashlib.sha256(out).hexdigest())
    else:sys.stdout.buffer.write(out)


if __name__=="__main__":main()
