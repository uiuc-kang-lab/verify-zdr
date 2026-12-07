"""Verify both raw-observation exterior arms against the original packet fee."""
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
CONTROLS = [
    ("give_host_the_prior_cut","feedback.rs","feedback","next","(z.host)(h,past(s,h),val((s.before)(h)),val((s.between)(h,t)),t)","(z.host)(h,past(s,h),val((s.before)(h)),seq![],t)"),
    ("reverse_completed_observations","feedback.rs","feedback","ordered","during:val((s.during)(q,t,v)),after:val((s.after)(h))","during:val((s.after)(h)),after:val((s.during)(q,t,v))"),
    ("hide_unsupported_observation","feedback.rs","feedback","unresolved","if good{actual}else{out.unresolved_vote}","actual"),
    ("omit_source_discrepancy","feedback.rs","feedback","application","cl*ar+cr*al","cl*ar"),
]

def imports(work, focus=None):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("boundary_driver",rank["BOUNDARY_CHECK"])
    native = rank["load"]("native_roster",rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    if focus:
        boundary, roster = map(Path,focus)
        identity, count, closure = None, None, None
    else:
        identity = rank["tools_identity"](verus)
        boundary,count = driver.boundary(work,verus)
        roster,closure = native.exports(work,boundary,verus)
    return rank, driver, native, verus, boundary, roster, identity, count, closure


def verify(work, prepared, focus=False):
    rank, driver, native, verus, boundary, roster, identity, count, closure = prepared
    sha = rank["sha"]
    with native.checkout_reads() as reads:
        lib,paths = runpy.run_path(str(HERE/"stage.py"))["stage"](work,vars(native))
    flags = [verus,"--edition=2021","--crate-type","lib","--num-threads","4","--rlimit","45","--triggers-mode","silent",
             *native.import_flags(roster,boundary)]
    pins = {}
    if not focus:
        for receipt in [PROOF/name/"evidence.json" for name in ("padded-raw-history",)]:
            for path,digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
                if pins.setdefault(path,digest)!=digest:
                    raise ValueError(f"conflicting predecessor input: {path}")
            pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        for path,digest in closure["inputs_sha256"].items():
            if pins.setdefault(path,digest)!=digest:
                raise ValueError(f"conflicting fresh import: {path}")
    for path in [*reads,*paths,HERE/"check.py",HERE/"stage.py"]:
        if path.is_file():
            key=str(path.relative_to(ROOT))
            if key in pins and pins[key]!=sha(path):
                raise ValueError(f"predecessor input changed: {key}")
            pins[key]=sha(path)
    if focus:
        code,out=driver.run([*flags,"--verify-only-module",os.environ.get("ZDR_FOCUS_MODULE","feedback"),lib],work)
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
    for name in ("padded-raw-byte-cuts",):
        receipt = PROOF/name/"evidence.json"
        previous = json.loads(receipt.read_bytes())
        for key,digest in previous["inputs_sha256"].items():
            if pins.setdefault(key,digest)!=digest:
                raise ValueError(f"frozen predecessor conflicts with staged input: {key}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    changed=[key for key,value in pins.items() if sha(ROOT/key)!=value]
    if changed:
        raise ValueError(f"source changed during verification: {changed}")
    return {"verified":{"boundary":count,**closure["verified"],"feedback":total},
            "toolchain":identity,"inputs_sha256":pins,"staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "fresh_exports_sha256":{**closure["exports_sha256"],**{n:sha(boundary/n) for n in ("confined_boundary.vir","libconfined_boundary.rlib")}},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":rejected}


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("--focus",nargs=2,metavar=("BOUNDARY","ROSTER"))
    with tempfile.TemporaryDirectory(prefix="feedback-") as tmp:
        focus = args.parse_args().focus
        work = Path(tmp)
        print(json.dumps(verify(work, imports(work, focus), bool(focus)), indent=2, sort_keys=True))
