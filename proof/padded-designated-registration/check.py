"""Rebuild the reached native enrollment, addressed channel and rich callback proof."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
CONTROLS=[
    ("invert_selected_role","entry.rs","entry","commit","if k{Some(Choice::Corrupt(Grant{i,seed}))}","if !k{Some(Choice::Corrupt(Grant{i,seed}))}"),
    ("reuse_callback_initial_state","entry.rs","entry","start","host.initial(h,g.i,&g.seed.coins)","Vec::new()"),
    ("map_the_wrong_private_recipient","entry.rs","entry","submit","c.recipients.insert(recipient(addr),i)","c.recipients.insert(recipient(addr),i+1)"),
    ("lose_unrelated_actor_state","entry.rs","entry","install","actor:(state@.actor.0,local@)","actor:(state@.actor.0,a::initial(cfg@))"),
    ("ignore_session_attempt","entry.rs","entry","dispatch"," || member.addr.attempt!=addr.attempt",""),
]

def check(work, focus=None):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native = rank["load"]("native_roster",rank["ROSTER_BUILD"])
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if focus:
        boundary, roster = map(Path,focus)
    else:
        identity = rank["tools_identity"](verus)
        boundary,count = driver.boundary(work,verus)
        roster,closure = native.exports(work,boundary,verus)
    with native.checkout_reads() as reads:
        lib,paths = runpy.run_path(str(HERE/"stage.py"))["stage"](work,vars(native))
    flags = [verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",
             *native.import_flags(roster,boundary)]
    pins = {}
    if not focus:
        for receipt in [PROOF/name/"evidence.json" for name in ("padded-interleaved-application","padded-corrupt-run-registration","padded-causal-designation")]:
            pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
            pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        pins.update(closure["inputs_sha256"])
    for path in [*reads,*paths,HERE/"check.py",HERE/"stage.py"]:
        if path.is_file():
            key=str(path.relative_to(ROOT))
            if key in pins and pins[key]!=sha(path):
                raise ValueError(f"predecessor input changed: {key}")
            pins[key]=sha(path)
    if focus:
        code,out=driver.run([*flags,"--verify-only-module",os.environ.get("ZDR_FOCUS_MODULE","entry"),lib],work)
        if code:raise ValueError(out[-12000:])
        return out.strip()
    total = driver.strict([*flags,"--no-cheating","--compile",lib],work)
    rejected = []
    for label,file,module,fn,old,new in CONTROLS:
        path = lib.with_name(file)
        original=path.read_text()
        if original.count(old)!=1:
            raise ValueError(f"changed mutation anchor: {label}")
        path.write_text(original.replace(old,new))
        try:
            code,output=driver.run([*flags,"--verify-only-module",module,"--verify-function",fn,lib],work)
        finally:
            path.write_text(original)
        error=re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|requires not satisfied)",output,re.M)
        if code!=1 or not error or re.search(r"^error\[E|resource limit|timed out|internal error",output,re.M|re.I):
            raise ValueError(f"{label}: {output[-3300:]}")
        rejected.append({"mutation":label,"target":module+"::"+fn,"error":error[1]})
    if focus:
        return {"focused_imports":True,"joined":total,"semantic_controls":rejected}
    changed=[key for key,value in pins.items() if sha(ROOT/key)!=value]
    if changed:
        raise ValueError(f"source changed during verification: {changed}")
    return {"verified":{"boundary":count,**closure["verified"],"designated_registration":total},
            "toolchain":identity,"inputs_sha256":pins,"staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "fresh_exports_sha256":{**closure["exports_sha256"],**{n:sha(boundary/n) for n in ("confined_boundary.vir","libconfined_boundary.rlib")}},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":rejected}


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("--focus",nargs=2,metavar=("BOUNDARY","ROSTER"))
    with tempfile.TemporaryDirectory(prefix="designated-registration-") as tmp:
        print(json.dumps(check(Path(tmp),args.parse_args().focus),indent=2,sort_keys=True))
