#!/usr/bin/env python3
"""Strictly check both type universes and replay the two-address observer."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

from stage import BASE, HEADER, HERE, LAW, MODEL, PINS, RETURNED, SLOTS, load, parents, participant, sha, table, workload
from runtime import exercise

ARCHIVE = "1e93d16b680972d587d9dd725f5fd72c4b8b7e1d0e1d2f277bc701b844190bb2"
HEADER_EXPORTS = {
    "confined_boundary.vir":"5bb361b750de1551d8e2ebbea2deb8d81c41ad43c58966f99c91e3d20365b4cc",
    "libconfined_boundary.rlib":"c200e2809334e71763bd09a8a1c0f253bd10cf75c933e49503d96d0426e9a649",
}

CONTROLS = {
    "ignore_recipient_incarnation":("participant","capture"," && at.1==book.target.1",""),
    "lose_private_record_result":("participant","capture","{book.hit=true;}","{book.hit=false;}"),
    "use_full_wire_after_short_return":("participant","capture","owner:b.owner(),offered:h.wire().skip(h.done() as int)","owner:b.owner(),offered:h.wire()"),
    "invent_full_header_checkpoint":("participant","capture","phase:Phase::Checkpoint(cut.k())","phase:Phase::Checkpoint(4)"),
    "erase_pending_sibling_return":("participant","driver","return None;\n            }","return vote;\n            }"),
    "erase_private_reply_variant":("participant","portable","j::Reply::Closed=>None,","j::Reply::Closed=>Some(None),"),
    "ignore_host_choice":("participant","tape"," && host(j::host_history(h),m.signal)==m.action",""),
    "forgive_unmatched_observation":("workload","population","{0}else{1}","{0}else{0}"),
}


def run(argv, cwd):
    return subprocess.run(argv, cwd=cwd, env=os.environ|{"RUST_MIN_STACK":"67108864"},
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1500)


def checked(command, entry, compile_code=False):
    args = [*command, "--no-cheating"]
    if compile_code:
        args.append("--compile")
    result = run([*args, entry], entry.parent)
    count = re.search(r"verification results:: (\d+) verified, 0 errors", result.stdout)
    if result.returncode or not count or "partial verification" in result.stdout:
        raise ValueError(result.stdout[-6000:])
    return int(count[1])


def header_library(root, verifier, work, evidence, archive):
    dest = work/"header-library"
    dest.mkdir()
    if archive:
        if sha(archive) != ARCHIVE:
            raise ValueError("unknown original header library archive")
        with tarfile.open(archive) as bundle:
            for name,digest in HEADER_EXPORTS.items():
                item = bundle.getmember(name)
                if not item.isfile():
                    raise ValueError("unexpected header library type")
                with bundle.extractfile(item) as src, (dest/name).open("wb") as f:
                    shutil.copyfileobj(src, f)
                if sha(dest/name) != digest:
                    raise ValueError("changed header export " + name)
    else:
        temp = work/"header-source"
        temp.mkdir()
        source = load("source_boundary",(root/HEADER).with_name("stage.py"))
        entry = source.stage(root,temp,verifier)
        if table(entry.parent) != evidence[HEADER]["staged_sha256"]:
            raise ValueError("unexpected cold header source")
        command = [verifier,"--crate-name","confined_boundary","--crate-type","lib","--num-threads","1",
                   "--rlimit","55","--triggers-mode","silent","--out-dir",dest,
                   "--export",dest/"confined_boundary.vir"]
        if checked(command,entry,True) != evidence[HEADER]["strict_no_cheating"]:
            raise ValueError("different cold header verification count")
    return dest


def participant_command(v,deps,folder):
    return [v,"--crate-type","lib","--crate-name","interleaved","--num-threads","1","--rlimit","80",
            "--triggers-mode","silent","-L",f"dependency={deps}","--import",f"confined_boundary={deps}/confined_boundary.vir",
            "--extern",f"confined_boundary={deps}/libconfined_boundary.rlib","--out-dir",folder]


def mutate(module, old, new, entry, cmd):
    path = entry.with_name(module+".rs")
    original = path.read_text()
    if original.count(old) != 1:
        raise ValueError("ambiguous mutation " + old)
    try:
        path.write_text(original.replace(old,new))
        result = run([*cmd,"--verify-only-module",module,entry],entry.parent)
    finally:
        path.write_text(original)
    message = re.search(r"^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$",result.stdout,re.M)
    if (result.returncode == 0 or not message or
        not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",result.stdout) or
        re.search(r"error\[E|timed? ?out|resource limit|internal error",result.stdout,re.I)):
        raise ValueError(module+" failed to reject the intended change\n"+result.stdout[-4500:])
    return message[1]


def check(root, law_root, workspace, verifier, retained_header, retained_model):
    evidence = parents(root,law_root)
    bank = load("verify_actual_imports",(root/SLOTS).with_name("check.py"))
    bank.verify_inputs(root,verifier)
    header = header_library(root,verifier,workspace,evidence,retained_header)
    source = participant(root,law_root,workspace,verifier,evidence)
    a = participant_command(verifier,header,source.parent)
    count = checked(a,source,True)
    print("participant",count,"strict",file=sys.stderr,flush=True)
    law, app = workload(root,law_root,workspace,evidence)
    deps = law.imports(root,verifier,workspace/"model-libraries",retained_model,evidence[MODEL])
    b = law.command(verifier,deps,app.parent)
    outer = checked(b,app)
    print("workload",outer,"strict",file=sys.stderr,flush=True)
    result = {}
    for label,(domain,module,old,new) in CONTROLS.items():
        entry,cmd = (source,a) if domain=="participant" else (app,b)
        result[label] = mutate(module,old,new,entry,cmd)
        print("rejected",label,file=sys.stderr,flush=True)
    # refine imports its own stage by name.
    law_dir = (law_root/LAW).parent
    saved = sys.modules.get("stage")
    sys.modules["stage"] = load("calculator_stage",law_dir/"stage.py")
    try:
        ordinary = exercise(root,HERE,workspace/"ordinary",verifier,header,source.with_name("libinterleaved.rlib"),load,law_root)
    finally:
        sys.modules["stage"] = saved
    local = {"proof/issued-execution-history/"+p.name:sha(p) for p in HERE.iterdir()
             if p.is_file() and p.name!="evidence.json"}
    ext = [RETURNED,SLOTS,HEADER,MODEL,LAW]
    for sub,files in [(RETURNED,["check.py","runtime.py","vectors.rs"]),(HEADER,["stage.py"]),
                      (SLOTS,["check.py","runtime.py","vectors.rs"]),(LAW,["stage.py","bridge.rs","refine.py"])]:
        for name in files:
            key=str(Path(sub).with_name(name))
            if ((law_root if sub==LAW else root)/key).exists():
                ext.append(key)
    inputs = {k:sha((law_root if k.startswith("proof/joint-workload-refinement/") else root)/k) for k in ext}
    return {"schema":"issued-execution-history/v1", "source_revision":BASE, "parents_sha256":PINS,
            "images":evidence[RETURNED]["images"], "tools_sha256":evidence[RETURNED]["tools_sha256"],
            "rustc_sha256":evidence[RETURNED]["rustc_sha256"],"strict_no_cheating":{"participant":count,"workload":outer},
            "strict_dependencies":{"header":evidence[HEADER]["strict_no_cheating"],"model":evidence[MODEL]["strict_no_cheating"]},
            "inputs_sha256":inputs|local, "staged_sha256":{"participant":table(source.parent),"workload":table(app.parent)},
            "semantic_controls":result,"ordinary":ordinary,
            "scope":{"edge":"issued workload endpoint to returned-header execution",
                     "known":"matching prefix and entire chronological joint word at an installed cut",
                     "unknown":"uninstalled header return or incomplete operation",
                     "observer":"same public prefix, private-aware environment, public-only host and common test",
                     "physical_return_word":"retained separately; projected choices must follow the coarse observer",
                     "timestamps":None,"deadline_availability":"required independently",
                     "outer_weights":"both marginal refinements and a joint packet association required",
                     "unknown_vote_interval":[0,1],"deployment_population":None,"production_probability":None}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",type=Path,default=HERE.parents[1])
    parser.add_argument("--law-sources",type=Path)
    parser.add_argument("--verus",type=Path,required=True)
    parser.add_argument("--verified-header",type=Path)
    parser.add_argument("--verified-imports",type=Path)
    parser.add_argument("--work",type=Path)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    root=args.sources.resolve();law=(args.law_sources or root).resolve()
    with tempfile.TemporaryDirectory() as temp:
        work=args.work.resolve() if args.work else Path(temp)
        work.mkdir(exist_ok=True)
        result=check(root,law,work,args.verus.resolve(),args.verified_header,args.verified_imports)
    target=HERE/"evidence.json"
    content=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.write:
        target.write_text(content)
    elif target.read_text()!=content:
        raise ValueError("verified evidence differs from frozen receipt")
    print(json.dumps(result["strict_no_cheating"],sort_keys=True))


if __name__=="__main__":
    main()
