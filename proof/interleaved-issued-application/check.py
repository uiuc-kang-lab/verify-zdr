#!/usr/bin/env python3
"""Check the addressed endpoint bank, both-column observer, and ordinary interleaved vector."""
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

HERE = Path(__file__).resolve().parent
SLUG = "proof/interleaved-issued-application/"
REVISION = "933e73703aeeaf98eb89aea757964583dce63365"
MODEL = "proof/issued-model-handler/evidence.json"
CAUSAL = "proof/causal-issued-application/evidence.json"
RELAY = "proof/multiplexed-session-relay/evidence.json"
JOINT = "proof/ideal-attestation/joint_environment_evidence.json"
PINS = {
    MODEL:"725e896f3b168fc3f8d8228a7c18106a3e13bbe6e48313072d4f910b6d8ddd18",
    CAUSAL:"b2c37a4a170fe15cf1b5a3e447f6532cc3d3c42b81d22cc797e7391622f43234",
    RELAY:"b677f4f08631c15d7fa0cd24e66ae7c34cdba47a75394eb25df2f498f8358fae",
    JOINT:"e3d2f927009d18b7c79a14045dc516ec3ce16e904fab1a254cbb46deee237729",
}
# Previously verified exports from the first canonical cold build of the
# selected model parent. The default mode instead rebuilds all four libraries.
IMPORTS = {
    "confined_boundary.vir":"5b870c37105cb496926f99a02c3cfeca2ee73268edee3b48c24aba90e30f806f",
    "confined_inference.vir":"847283de395308cd929137bb75d78ffd261494d715b9e3ab00d0dff4489298fb",
    "confined_producer.vir":"90b954a318a6813696952110e2a0cdcdf837b8b172f5d271c8c11d2b2fa64e44",
    "std.vir":"db0ddd47a359ae78f23c45e77d2fc30b29bc33d61b06eb96a437430262ddd5a3",
    "libconfined_boundary.rlib":"d3f3b41cb72dfa392c2ae29d711d958a5bbc97247c0aeee4dc3da3de8674f000",
    "libconfined_inference.rlib":"40116f91d2b79fd85989bf3839a79eccb4caa650f48315a7e97ac860e0263b96",
    "libconfined_producer.rlib":"a3d9fcaff2f5c5b1d79506b5ffbcbb78af232e5030c9199042903983c147b0b6",
    "libtokenizer_std_specs.rlib":"b6c24d7ff79e7d00926360c14ef172ebdc06ca3ee0b82cec3c47bfb3a29b40d1",
}
ORIGINAL = {
    "joint.rs":"proof/ideal-attestation/joint_environment.rs",
    "joint_routing.rs":"proof/ideal-attestation/joint_routing.rs",
    "finite_oracle.rs":"tee/boundary/src/finite_oracle.rs",
    "relay.rs":"proof/multiplexed-session-relay/relay.rs",
}
MODULES = ["dispatch","endpoint","history","physical"]
COUNT = re.compile(r"^verification results:: (\d+) verified, 0 errors$",re.M)
NEGATIVE = {
    "reuse_a_stale_incarnation": ("endpoint","endpoint","generation!=self.generation || self.inner.is_none()","self.inner.is_none()"),
    "deliver_to_another_incarnation": ("dispatch","physical","address:a,reply:Reply::Record(record)","address:(a.0,0usize),reply:Reply::Record(record)"),
    "consume_another_session": ("dispatch","dispatch","(s.remove(key),v.public,v.private)\n            },","(s.remove((0usize,0usize)),v.public,v.private)\n            },"),
    "erase_the_first_uncovered_step": ("history","history","rc[0],compare){true}","rc[0],compare){false}"),
    "zero_the_residual_ticket": ("history","history","rtrial(p).tape,compare){1}else{0}","rtrial(p).tape,compare){0}else{0}"),
    "resume_despite_stop": ("endpoint","endpoint","(c,stop,w.service,w.peer,w.packet,&mut w.out)","(c,false,w.service,w.peer,w.packet,&mut w.out)"),
    "discard_real_fifo_prefix": ("physical","physical","relay::writes(start,id,d)+concat(rows,id,d),","concat(rows,id,d),"),
}


def load(name, path):
    spec = importlib.util.spec_from_file_location(name,path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"source changed at {old}")
    return text.replace(old,new)


def verify_inputs(root, v):
    evidence = {}
    for path, pin in PINS.items():
        if sha(root/path) != pin:
            raise ValueError(f"changed parent {path}")
        evidence[path] = json.loads((root/path).read_bytes())
    for staged, path in ORIGINAL.items():
        parent = RELAY if staged == "relay.rs" else JOINT
        if sha(root/path) != evidence[parent]["inputs_sha256"][path]:
            raise ValueError(f"changed original {path}")
    for tool, pin in evidence[MODEL]["tools_sha256"].items():
        if sha(v.parent/tool) != pin:
            raise ValueError(f"unexpected tool {tool}")
    rustc=Path(subprocess.check_output(["rustup","which","rustc"],text=True).strip())
    if sha(rustc)!=evidence[MODEL]["rustc_sha256"] or evidence[MODEL]["rustc_sha256"]!=evidence[CAUSAL]["rustc_sha256"]:
        raise ValueError("different Rust compiler")
    for path,want in evidence[MODEL]["inputs_sha256"].items():
        if path.startswith("tee/vendor/snow/") and sha(root/path)!=want:
            raise ValueError(f"different Snow source {path}")
    if evidence[MODEL]["parents_sha256"][CAUSAL] != PINS[CAUSAL] or evidence[MODEL]["images"] != evidence[CAUSAL]["images"]:
        raise ValueError("different model or application endpoints")
    return evidence


def stage(root, work):
    for name, path in ORIGINAL.items():
        text=(root/path).read_text()
        if name=="joint.rs":
            text=replace(text,'#[path = "../../tee/boundary/src/finite_oracle.rs"]\nmod finite_oracle;',
                         '#[path = "finite_oracle.rs"]\npub mod finite_oracle;')
            text=replace(text,"pub mod joint_routing;",'#[path = "joint_routing.rs"] pub mod joint_routing;')
        (work/name).write_text(text)
    for name in MODULES:
        shutil.copyfile(HERE/(name+".rs"),work/(name+".rs"))
    lib=work/"lib.rs"
    lib.write_text("extern crate alloc;\npub use confined_boundary::effects;\n"+
                   "".join(f"pub mod {m};\n" for m in ["relay","joint",*MODULES]))
    return lib


def imports(root, v, work, retained, cert):
    if retained is not None:
        for name, want in IMPORTS.items():
            if sha(retained/name)!=want:
                raise ValueError(f"unexpected retained verifier export {name}")
        return retained
    old=load("issued_model_check",root/"proof/issued-model-handler/check.py")
    old.ROOT=root
    work.mkdir()
    b,i,p=old.setup(work,v)
    shutil.copyfile(root/"proof/issued-model-handler/model.rs",p.with_name("issued_model.rs"))
    for key,entry,name,deps in [
        ("boundary",b,"confined_boundary",[]),
        ("inference",i,"confined_inference",["tokenizer_std_specs"]),
        ("producer",p,"confined_producer",["confined_boundary","confined_inference"]),
    ]:
        hashes={f.name:sha(f) for f in entry.parent.glob("*.rs")}
        if hashes!=cert["checked_stage_sha256"][key]:
            raise ValueError(f"different {key} sources")
        count=old.compile_crate(v,work,name,deps,entry)
        if count!=cert["strict_no_cheating"][name]:
            raise ValueError(f"incomplete {key} verifier run")
    return work


def command(v, libdir, work):
    args=[v,"--crate-type","lib","--crate-name","interleaved","--num-threads","1",
          "--rlimit","50","--triggers-mode","silent","-L",f"dependency={libdir}","--out-dir",work]
    for name in ["tokenizer_std_specs","confined_boundary","confined_inference","confined_producer"]:
        inp="std" if name=="tokenizer_std_specs" else name
        args.extend(["--import",f"{name}={libdir}/{inp}.vir","--extern",f"{name}={libdir}/lib{name}.rlib"])
    return args


def run(args,work):
    return subprocess.run(args,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          env=os.environ|{"RUST_MIN_STACK":"67108864"})


def marginal_example():
    # Two owners get individually uniform authorized outcomes in both arms.
    # A joint observer stores the first bit and compares it to the second.
    left=[(0,0),(1,1)]
    right=[(0,1),(1,0)]
    for k in (0,1):
        if sorted(row[k] for row in left)!=sorted(row[k] for row in right):
            raise ValueError("bad one-owner marginal")
    votes=[sum(a==b for a,b in rows) for rows in (left,right)]
    if votes!=[2,0]:
        raise ValueError("missing correlation witness")
    return {"tickets_per_arm":2,"each_owner_one_votes":1,"joint_equal_votes":votes}


def check(root,v,work,retained=None):
    parents=verify_inputs(root,v)
    deps=imports(root,v,work/"deps",retained,parents[MODEL])
    verified=work/"stage"
    verified.mkdir()
    lib=stage(root,verified)
    cmd=command(v,deps,verified)
    full=run([*cmd,"--no-cheating","--compile",lib],verified)
    count=COUNT.search(full.stdout)
    if full.returncode or not count or "partial verification" in full.stdout:
        raise ValueError(full.stdout[-10000:])
    print(f"whole crate {count[1]} strict obligations",file=sys.stderr,flush=True)
    vectors=load("interleaved_runtime",HERE/"runtime.py").fixture(root,HERE,work/"host",deps,v,
                     verified/"libinterleaved.rlib",load)
    negative={}
    for name,(file,module,old,new) in NEGATIVE.items():
        path=verified/(file+".rs")
        baseline=path.read_text()
        try:
            path.write_text(replace(baseline,old,new))
            failed=run([*cmd,"--verify-only-module",module,lib],verified)
        finally:
            path.write_text(baseline)
        diagnostic=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$",failed.stdout,re.M)
        if (not failed.returncode or not diagnostic or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",failed.stdout)
                or re.search(r"error\[E|timed? ?out|resource limit|internal error",failed.stdout,re.I)):
            raise ValueError(name+" did not reject the theorem semantically\n"+failed.stdout[-4000:])
        negative[name]={"checked_module":module,"diagnostic":diagnostic[1]}
        print("rejected "+name,file=sys.stderr,flush=True)
    paths={**{SLUG+p.name:sha(p) for p in HERE.iterdir() if p.is_file() and p.name!="evidence.json"},
           **{path:sha(root/path) for path in ORIGINAL.values()}}
    for path in ["proof/issued-model-handler/check.py","proof/issued-model-handler/model.rs",
                 "proof/causal-issued-application/vectors.rs","proof/generated-responder-commit/samples.py",
                 "proof/transparent-issued-service/vectors.rs","proof/fresh-issuer-responder/vectors.rs",
                 "tee/src/noise.rs","tee/src/memory.rs","tee/Cargo.lock"]:
        paths[path]=sha(root/path)
    return {"schema":"interleaved-issued-application/v1","source_revision":REVISION,"parents_sha256":PINS,
            "images":parents[MODEL]["images"],"model":parents[MODEL]["model"],
            "tools_sha256":parents[MODEL]["tools_sha256"],"rustc_sha256":parents[MODEL]["rustc_sha256"],"inputs_sha256":paths,
            "staged_sha256":{p.name:sha(p) for p in verified.glob("*.rs")},
            "strict_no_cheating":int(count[1]),"imported_strict_no_cheating":parents[MODEL]["strict_no_cheating"],
            "semantic_controls":negative,"ordinary":vectors,"marginal_counterexample":marginal_example(),
            "scope":{"shared_host_history_and_explicit_signal":True,"private_environment_feedback":True,
                     "actual_endpoint_calls":["issued_experiment::checkpoint","issued_experiment::resume"],
                     "retains_affine_owner_and_generation":True,"one_checkpoint_and_resume_or_stop_per_established_entry":True,
                     "public_observation":"selected address and directional byte increments per activation",
                     "private_observation":"original authorized record at the registered address",
                     "joint_theorem":"history::interleaved_model","first_uncovered_ticket_charged_once":True,
                     "requires_correct_unique_registration":True,"requires_genuine_partial_effects_and_population_marginals":True,
                     "grouping_or_timing_equality":None,"native_scheduler_or_socket_law":None,
                     "v1_protected_sender_and_issuer_access":None,"deployment_probability":None}}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root",type=Path,default=HERE.parents[1])
    ap.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"),required="ZDR_VERUS" not in os.environ)
    ap.add_argument("--verified-imports",type=Path)
    ap.add_argument("--work",type=Path,help="new or empty directory for a retained replay")
    args=ap.parse_args()
    def run_at(directory):
        data=check(args.root.resolve(),args.verus.resolve(),directory,args.verified_imports)
        print(json.dumps(data,sort_keys=True,indent=2))
    if args.work:
        args.work.mkdir(parents=True,exist_ok=True)
        if any(args.work.iterdir()):
            raise ValueError("work directory must be empty")
        run_at(args.work.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="interleaved-issued-") as tmp:
            run_at(Path(tmp))
