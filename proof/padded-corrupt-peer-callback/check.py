"""Verify response-ready peer enrollment against the original mixed invocation."""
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
    ("use_sending_key_for_callback","peer.rs","peer","activation",
     "previous.saved.insert(s.owner(),s.channel().receive_key()+previous.saved[s.owner()])","previous.saved.insert(s.owner(),s.channel().send_key()+previous.saved[s.owner()])"),
    ("replace_authenticated_bytes_with_empty","peer.rs","peer","activation",
     "if i==who=>decode::<P>(profile,own.take(32),expected,cap,ct)","if i==who=>Some(seq![])"),
    ("open_wrong_ciphertext_suffix","peer.rs","peer","returned",
     "legacy(s,&frame[4..],id,cap,dest)","legacy(s,&frame[3..],id,cap,dest)"),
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
        for receipt in [PROOF/name/"evidence.json" for name in ("padded-mixed-wait-application",)]:
            pins.update(json.loads(receipt.read_bytes())["inputs_sha256"])
            pins[str(receipt.relative_to(ROOT))] = sha(receipt)
        pins.update(closure["inputs_sha256"])
    for path in [*reads,*paths,HERE/"check.py",HERE/"stage.py",PROOF/"shared-responder-v2/opaque_selected_vectors.rs.in",PROOF/"shared-responder-v2/opaque_peer_vectors.rs.in",PROOF/"shared-responder-v2/anonymous-application-evidence.json"]:
        if path.is_file():
            key=str(path.relative_to(ROOT))
            if key in pins and pins[key]!=sha(path):
                raise ValueError(f"predecessor input changed: {key}")
            pins[key]=sha(path)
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
    return {"verified":{"boundary":count,**closure["verified"],"peer_callback":total},
            "toolchain":identity,"inputs_sha256":pins,"staged_endpoint_sha256":{str(p.relative_to(lib.parent)):sha(p) for p in lib.parent.rglob("*.rs")},
            "fresh_exports_sha256":{**closure["exports_sha256"],**{n:sha(boundary/n) for n in ("confined_boundary.vir","libconfined_boundary.rlib")}},
            "strict_flags":["--no-cheating","--compile"],"semantic_controls":rejected}


if __name__=="__main__":
    args=argparse.ArgumentParser()
    args.add_argument("--focus",nargs=2,metavar=("BOUNDARY","ROSTER"))
    with tempfile.TemporaryDirectory(prefix="peer-callback-") as tmp:
        print(json.dumps(check(Path(tmp),args.parse_args().focus),indent=2,sort_keys=True))
