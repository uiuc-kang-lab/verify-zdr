#!/usr/bin/env python3
"""Verify the same-run custody of V2 offers, released keys and external application continuations."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import tempfile

import check_issued_model as model
import stage_run_custody as custody
from check_retained_wire import ROOT, base, command, source_tree

reg = model.registered
HERE = reg.HERE
REGISTERED = HERE/"issued-external-evidence.json"
MODEL = HERE/"issued-model-evidence.json"
ROOT_FILE = HERE/"run_custody.rs"
ROUTE = HERE/"run_route.rs.in"
VECTORS = HERE/"run_custody_vectors.rs"
ENROLLED = HERE/"run_enrolled_vectors.rs.in"
EXPECTED = "mixed registered and model replies, two concurrent runs, seven refusal, fault and flush cases"
ROUTE_CONTROLS = {
    "first_occupied_slot": ("seats[i].0==id && seats[i].1.is_some()", "seats[i].1.is_some()"),
    "drop_matched_epoch": ("let e=self.seats[i].1.take();", "let e:Option<R::Epoch>=None;"),
    "ignore_flush_failure": ("self.pending.flush(ok)?", "self.pending.flush(true)?"),
}
PROFILE_CONTROLS = {
    "discard_registered_peer": ("Some(p)=>Some(Peer::Registered(p))", "Some(_)=>None"),
}
FEATURES = ["--cfg",'feature="decoder"',"--cfg",'feature="tokenizer"']


def stage(work):
    registered = reg.receipt(REGISTERED,"5c310157a420a1155746c92d6902ca6c87ec227fd5f7fb4ace4ce8fbcebf28c8")
    public = reg.receipt(MODEL,"1a4bc69258a5d6210e1c825eb922732748c447b5d5ecfe50e5781ead053fa0a1")
    r, p = work/"registered", work/"model"
    r.mkdir()
    p.mkdir()
    _, prior = reg.stage(r)
    _, pub, prod, lib, shared = model.stage(p)
    app = prior["external_continuation"][0]
    boundary = prior["confined_boundary"][0]
    driver = prior["query_driver"][0]
    if base.sha(driver)!=base.sha(shared["query_driver"][0]):
        raise ValueError("different query drivers")
    if source_tree(app.parent)!=registered["staged_continuation_sha256"] or source_tree(boundary.parent)!=registered["staged_grant_sha256"]:
        raise ValueError("changed registered grant or continuation")
    for name,path in [("scheduler",pub),("inference",lib),("producer",prod)]:
        if source_tree(path.parent)!=public["staged_sha256"][name]:
            raise ValueError("changed public-model "+name)
    stack = work/"stack"
    custody.stage(stack)
    app.write_text(custody.registered_application(app))
    pub.write_text(custody.public_application(pub))
    shutil.copyfile(ROOT_FILE,stack/ROOT_FILE.name)
    shutil.copyfile(ROUTE,stack/ROUTE.name)
    entries = {
        "tokenizer_std_specs": (ROOT/"proof/stdlib/src/lib.rs", []),
        "confined_inference": (lib, ["tokenizer_std_specs"]),
        "confined_boundary": (boundary, []),
        "confined_producer": (prod, ["tokenizer_std_specs","confined_inference","confined_boundary"]),
    }
    for n,(path,deps) in prior.items():
        if n=="confined_boundary":
            continue
        entries[n] = (stack/path.name if n in ("wire_origin","issued_inputs","issued_outputs") else path,deps)
    entries["public_external"] = (pub,list(entries))
    entries["run_custody"] = (stack/ROOT_FILE.name,list(entries))
    return public, entries, {name:source_tree(path) for name,path in [
        ("registered",app.parent),("model",pub.parent),("stack",stack),("boundary",boundary.parent),
        ("inference",lib.parent),("producer",prod.parent)]}


def libraries(out,names,*,verify=False):
    flags = []
    for n in names:
        flags.extend(["--extern",f"{n}={out}/lib{n}.rlib"])
        if verify:
            flags.extend(["--import",f"{n}={out}/{n}.vir"])
    return flags


def verify(work,entries,verus):
    ex = work/"exports"
    ex.mkdir()
    flags = [verus,"--crate-type","lib","--triggers-mode","silent","--rlimit","60","--num-threads","3",
             "-L",f"dependency={ex}","--out-dir",ex]
    counts = {}
    for name,(path,deps) in entries.items():
        strict = [] if name=="tokenizer_std_specs" else ["--no-cheating"]
        features = FEATURES if name=="confined_inference" else []
        check = [*flags,"--crate-name",name,*strict,*features,*libraries(ex,deps,verify=True)]
        counts[name] = base.strict([*check,"--compile","--export",ex/(name+".vir"),path],work)
    root = entries["run_custody"][0]
    route = root.with_name(ROUTE.name)
    reg.enrolled.reject(work,route,ROUTE_CONTROLS,[*check,root],full_count=counts["run_custody"])
    # The postcondition is on the trait, while the failing implementation is
    # in the crate root. Require both diagnostic locations and the exact count.
    old = root.read_text()
    for label,(before,after) in PROFILE_CONTROLS.items():
        root.write_text(reg.wire.once(old,before,after))
        try:
            status,log = base.checked([*check,root],work)
        finally:
            root.write_text(old)
        signature = old[:old.index("    fn connect(")].count("\n")+1
        contract = route.read_text().split("ensures p.is_some()==(Self::issued(e).context()")[0].count("\n")+1
        if (not status or f"verification results:: {counts['run_custody']-1} verified, 1 errors" not in log
                or not re.search(r"error: postcondition not satisfied\n\s*--> [^\n]*run_route\.rs\.in:"+str(contract)+":",log)
                or not re.search(r"::: [^\n]*run_custody\.rs:"+str(signature)+":",log)
                or re.search(r"timed? ?out|rlimit|resource limit|error\[E",log,re.I)):
            raise ValueError(f"missing semantic rejection for {label}\n{log}")
    return counts


def fixtures():
    # Reuse the pinned primitives and measured I/O from the predecessor tests.
    src = (model.scheduled.HERE/"public_external_vectors.rs").read_text()
    common = src[:src.index("struct Game;")]
    common = reg.wire.once(common,"struct TestAead;", "struct TestAead {rx:u8,tx:u8}")
    common = reg.wire.once(common,"k.0,[0x62;32]", "k.0,[self.tx;32]")
    common = reg.wire.once(common,"k.0,[0x51;32]", "k.0,[self.rx;32]")
    grant = reg.ROSTER_FIXTURE.read_text().split("fn grant()")[0]
    binding = reg.FIXTURE.read_text().split("struct BindingProvider;")[1].split("fn registered(")[0]
    binding = reg.wire.once(binding,"Hash::digest(bytes)", "super::Sha256::digest(bytes)")
    provider = model.FIXTURE.read_text().split("struct HashProvider;")[1].split("struct PublicGame")[0]
    return (common+"struct HashProvider;"+provider+"\nmod enrolled {\nuse super::Digest as PublicDigest;\n"
            +grant+"struct BindingProvider;"+binding+ENROLLED.read_text()+"\n}\n"+VECTORS.read_text())


def native(work,entries,verus,rustc,weights):
    out = work/"native"
    out.mkdir()
    flags = [rustc,"--edition=2021","-A","warnings","-C","opt-level=2","-L",f"dependency={out}","-L",f"dependency={verus.parent}",
             "--extern",f"vstd={verus.parent}/libvstd.rlib"]
    for name,(path,deps) in entries.items():
        if name=="tokenizer_std_specs":
            continue
        deps = [n for n in deps if n!="tokenizer_std_specs"]
        command([*flags,"--crate-type","rlib","--crate-name",name,"--out-dir",out,
                 *(FEATURES if name=="confined_inference" else []),*libraries(out,deps),path],work)
    fixture = out/"vectors.rs"
    fixture.write_text(fixtures())
    compile_flags = [*flags,*libraries(out,[n for n in entries if n!="tokenizer_std_specs"])]
    command([*compile_flags,fixture,"-o",out/"vectors"],work)
    actual = command([out/"vectors",weights,model.scheduled.fixed.EXPECTED_MODEL],work).strip()
    if actual!=EXPECTED:
        raise ValueError("incomplete run-custody fixture")
    controls = {
        "implement_foreign_route": ("struct Foreign; impl run_custody::sealed::Route for Foreign {}", "E0603"),
        "extract_relay": ("fn extract<G:issued_outputs::RawPort,R:ApplicationRoute>(r:Run<G,R>) { let _ = r.relay; }", "E0616"),
        "extract_pending": ("fn extract<R:ApplicationRoute>(w:Writing<R>) { let _ = w.pending; }", "E0616"),
        "reuse_flushed_writer": ("fn reuse<R:ApplicationRoute>(w:Writing<R>,a:R::Selection,b:R::Selection) { w.flush(true,a); w.flush(true,b); }","E0382"),
    }
    for name,(body,code) in controls.items():
        source = out/(name+".rs")
        source.write_text("use run_custody::*;\n"+body)
        status, log = base.checked([*compile_flags,"--crate-type","lib",source,"--out-dir",out],work)
        if status==0 or f"error[{code}]" not in log or log.count("error[E")!=1:
            raise ValueError(f"unexpected ownership check {name}\n{log[-1600:]}")
    return actual, sorted(controls)


def replay(work,weights):
    parent, entries, staged = stage(work)
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip())
    if base.sha(rustc)!=parent["rustc_sha256"] or any(base.sha(verus.parent/n)!=h for n,h in parent["tools_sha256"].items()):
        raise ValueError("different selected proof tools")
    if base.sha(weights)!=parent["public_checkpoint_sha256"]:
        raise ValueError("different public checkpoint")
    counts = verify(work,entries,verus)
    result, ownership = native(work,entries,verus,rustc,weights)
    sources = [Path(__file__), Path(custody.__file__), ROOT_FILE,ROUTE,HERE/"run_port.rs.in",HERE/"run_inbox.rs.in",
               VECTORS,ENROLLED,REGISTERED,MODEL]
    return {"verified":counts,"staged_sha256":staged,"public_checkpoint_sha256":parent["public_checkpoint_sha256"],
            "native_execution":result,"rejected_changes":sorted(PROFILE_CONTROLS|ROUTE_CONTROLS),"ownership_checks":ownership,
            "tools_sha256":parent["tools_sha256"],"rustc_sha256":parent["rustc_sha256"],
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in sources}}


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weights",type=Path,required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp),args.weights.resolve()),indent=2,sort_keys=True))
