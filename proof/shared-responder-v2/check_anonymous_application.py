#!/usr/bin/env python3
"""Check the selected public-model route and its anonymous application response on the complete source closure."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import check_external_responder as parent
import stage_anonymous_profile as route
import stage_opaque_selected as model
import opaque_selected_vectors as vectors
import stage_selected_poll_origin as polls

HERE=Path(__file__).resolve().parent
PRIOR=parent.HERE/"external-responder-evidence.json"
PIN="bb0971c8a6fc376b1df4de62624e39f71d0b46de9cafe7adbd1b2c0c5e55941d"
previous=parent.previous


def stage(work):
    archive=parent.parent.parent.parent.cut.receipt(PRIOR,PIN)
    _,entries=parent.stage(work)
    if parent.digests(entries)!=archive["verified_trees_sha256"]:
        raise ValueError("different opaque responder predecessor")
    model.attach(entries)
    route.attach(entries)
    polls.attach(entries)
    return archive,entries


def closure(entries):
    names=set()
    def visit(name):
        if name in names:
            return
        for dependency in entries[name][1]:
            visit(dependency)
        names.add(name)
    visit("owned_application")
    return {n:item for n,item in entries.items() if n in names}


def source_hashes(work,entries):
    trees={}
    for name,(root,_) in closure(entries).items():
        if root.parent==work or name=="application_frame":
            trees[name]=previous.base.sha(root)
        else:
            trees[name]=previous.sources.source_tree(root.parent)
    return trees


def expected(archive,entries):
    historical=parent.parent.parent.parent.cut.receipt(parent.parent.PREDECESSOR,parent.parent.PIN)
    baseline=historical["verified"] | archive["verified"]
    delta={"issued_outputs":1,"public_external":2,"run_custody":3,"owned_application":5}
    return {n:baseline[n]+delta.get(n,0) for n in closure(entries)}


def controls(work,entries,verus):
    rejected=[]
    for name,crate,file,module,method,before,after in (*model.CONTROLS,*route.CONTROLS,*polls.CONTROLS):
        root,deps=entries[crate]
        target=root.with_name(file)
        positive=target.read_text()
        if name in rejected or positive.count(before)!=1:
            raise ValueError("ambiguous semantic control "+name)
        flags=previous.returned.parent.tools.verify_flags(verus,work/"exports",crate,deps)
        scope=["--verify-only-module",module] if module else ["--verify-root"]
        target.write_text(positive.replace(before,after))
        try:
            rc,log=previous.base.checked([*flags,*scope,"--verify-function",method,root],work)
        finally:
            target.write_text(positive)
        if (rc==0 or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)",log,re.M)
            or not re.search(r"--> [^\n]*"+re.escape(file)+r":\d+:\d+",log)
            or not re.search(r"^verification results:: 0 verified, 1 errors? \(partial verification with `--verify-\*`\)$",log,re.M)
            or re.search("timed? ?out|rlimit|resource limit|internal error|panicked|error\\[E",log,re.I)):
            raise ValueError("different semantic control for "+name+"\n"+log)
        rejected.append(name)
    return sorted(rejected)


def verify(work,entries,archive,verus):
    return previous.returned.verify(work,closure(entries),verus,expected(archive,entries))


def finish_verification(work,entries,archive,verus,rustc,counts):
    if counts!=expected(archive,entries):
        raise ValueError("incomplete anonymous model proof closure")
    trees=source_hashes(work,entries)
    rejected=controls(work,entries,verus)
    if trees!=source_hashes(work,entries):
        raise ValueError("a proof control changed the source")
    root=entries["confined_boundary"][0]
    application=parent.parent.application_primitives(work,root,rustc,verus)
    if application!=archive["erased_application_primitives_sha256"]:
        raise ValueError("different production application operations")
    return {"verified":counts,"verified_trees_sha256":trees,"rejected_changes":rejected,
            "erased_application_primitives_sha256":application,
            "dependency_closure":{n:list(ds) for n,(_,ds) in closure(entries).items()}}


def fixture():
    return vectors.fixture(parent.vectors.fixture(parent.parent.fixture()))


def native(work,entries,archive,weights):
    parent.parent.parent.attach_native(entries)
    trees=source_hashes(work,entries)
    _,packages=previous.sources.previous.native(work,entries,weights)
    cargo=work/"cargo"
    registry=previous.sources.previous.epoch.registry
    lock=registry(cargo/"Cargo.lock")
    if len(lock)!=packages or packages!=archive["registry_packages"]:
        raise ValueError("different pinned package set")
    parent.parent.parent.parent.parent.callback.native_manifest(cargo)
    # The ordinary binary has the same direct native crypto dependencies as H.
    source=cargo/"vectors.rs"
    source.write_text(fixture())
    exe=cargo/"target/release/measured-handshake-vectors"
    command=previous.joined.issuer.command
    build=["cargo","build","--release","--offline","--target-dir",cargo/"target","--bin",exe.name]
    command(build,cargo)
    if registry(cargo/"Cargo.lock")!=lock:
        raise ValueError("additional registry package in the selected-model vector")
    command([*build,"--locked"],cargo)
    lines=command([exe,weights],cargo).strip().splitlines()
    if lines.count(vectors.EXPECTED)!=1 or [s for s in lines if s!=vectors.EXPECTED]!=archive["native_execution"]:
        raise ValueError("different anonymous model execution "+repr(lines))
    if trees!=source_hashes(work,entries):
        raise ValueError("native build changed source")
    return {"native_execution":lines,"registry_packages":packages,"exercised_trees_sha256":trees,
        "native_fixture_sha256":previous.base.sha(source)}


def evidence(archive,checks,executed):
    files={Path(__file__),PRIOR,*model.INPUTS,*route.INPUTS,*vectors.INPUTS,*polls.INPUTS}
    return {**checks,**executed,"source_sha256":{str(f.relative_to(previous.joined.ROOT)):previous.base.sha(f) for f in files},
        **{k:archive[k] for k in ("rustc_sha256","tools_sha256","public_checkpoint_sha256","native_trees_sha256","issued_game_sha256")}}


def replay(work,weights):
    archive,entries=stage(work)
    verus,rustc=previous.tools_and_checkpoint(work,weights,archive)
    counts=verify(work,entries,archive,verus)
    checks=finish_verification(work,entries,archive,verus,rustc,counts)
    return evidence(archive,checks,native(work,entries,archive,weights))


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--weights",type=Path,required=True)
    cli.add_argument("--work",type=Path,help="retain a fresh staging directory")
    args=cli.parse_args()
    if args.work:
        args.work.mkdir()
        out=replay(args.work.resolve(),args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            out=replay(Path(tmp),args.weights.resolve())
    print(json.dumps(out,sort_keys=True,indent=2))
