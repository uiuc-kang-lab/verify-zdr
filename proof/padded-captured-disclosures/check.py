"""Verify and run the disclosure-selection bridge over every retained development return trace."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
PARENT=PROOF/"padded-public-fragment-driver"
NITRO=PROOF/"padded-successor-nitro"


def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT/"check.py"))["stage"](work,native)
    files={"capture":HERE/"capture.rs","captured_bridge":HERE/"bridge.rs"}
    with lib.open("a") as out:
        for name,path in files.items():
            shutil.copyfile(path,lib.with_name(name+".rs"));out.write(f"pub mod {name};\n")
    return lib,[*paths,PARENT/"check.py",*files.values()]


def check(work, prepared=None):
    if prepared is None:
        rank=runpy.run_path(str(PROOF/"padded-rank-joint-law/check.py"))
        native=rank["load"]("native",rank["ROSTER_BUILD"])
        driver=rank["load"]("driver",rank["BOUNDARY_CHECK"])
        verus=Path(os.environ["ZDR_VERUS"]).resolve()
        identity=rank["tools_identity"](verus)
        boundary,n=driver.boundary(work,verus)
        roster,closure=native.exports(work,boundary,verus)
    else:
        rank,driver,native,verus,boundary,roster,identity,n,closure=prepared
    sha=rank["sha"]
    with native.checkout_reads() as reads:
        lib,paths=stage(work,vars(native))
    pins=dict(closure["inputs_sha256"])
    def pin(key,value):
        if pins.setdefault(key,value)!=value:raise ValueError("conflicting input "+key)
    for receipt,key in [(PARENT/"evidence.json","inputs_sha256"),(NITRO/"returned-prefix-evidence.json","inputs_sha256"),
        (NITRO/"interrupted-prefix-evidence.json","pins_sha256"),(NITRO/"interruption-audit.json","inputs_sha256"),
        (PROOF/"padded-socket-enrollment/native-evidence.json","inputs_sha256")]:
        for name,digest in json.loads(receipt.read_bytes())[key].items():pin(name,digest)
        paths.append(receipt)
    for pair in json.loads((NITRO/"interruption-audit.json").read_bytes())["pairs"]:
        directory=NITRO/"interrupted-sessions"/str(pair["cut"]);pin(str((directory/"pair.json").relative_to(ROOT)),pair["pair_sha256"])
        for worker in pair["workers"]:
            for filename,digest in worker["files_sha256"].items():pin(str((directory/f"worker-{worker['role']}"/filename).relative_to(ROOT)),digest)
    for path in [*paths,*reads,HERE/"check.py",HERE/"run.rs",HERE/"replay.py"]:
        if path.is_file():pin(str(path.relative_to(ROOT)),sha(path))
    def validate():
        for key,value in pins.items():
            if sha(ROOT/key)!=value:raise ValueError("changed source "+key)
    validate()
    args=rank["flags"](verus,boundary,roster);count=driver.strict([*args,"--no-cheating","--compile",lib],work)
    toolkit=Path(os.environ.get("ZDR_VERUS_TOOLS",verus.parent))
    rustc=subprocess.check_output(["rustup","which","rustc"],text=True).strip()
    exe=work/"capture-check";search=[opt for directory in (roster,boundary,toolkit,work) for opt in ("-L",f"dependency={directory}")]
    subprocess.run([rustc,"--edition=2021",*search,"--extern",f"evidence={work}/liblib.rlib",HERE/"run.rs","-o",exe],cwd=work,check=True)
    runs,controls=runpy.run_path(str(HERE/"replay.py"))["replay"](exe,work)
    target=lib.with_name("capture.rs");text=target.read_text()
    old="p>=past.len() || past[p]!=offered[i]";new="p>=past.len()"
    if text.count(old)!=1:raise ValueError("changed comparison")
    target.write_text(text.replace(old,new))
    try:code,out=driver.run([*args,"--verify-only-module","capture","--verify-function","check",lib],work)
    finally:target.write_text(text)
    error=re.search(r"^error: (postcondition not satisfied|assertion failed|invariant not satisfied[^\n]*)",out,re.M)
    if code!=1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.M|re.I):raise ValueError(out[-4000:])
    validate()
    return dict(verified=dict(boundary=n,**closure["verified"],captured_disclosure_and_driver=count),strict_flags=["--no-cheating","--compile"],
                runs=runs,physical_controls=controls,semantic_control=dict(omitted="compare the actual send argument",rejection=error[1]),
                inputs_sha256=pins,toolchain=identity)

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)),indent=2,sort_keys=True))
