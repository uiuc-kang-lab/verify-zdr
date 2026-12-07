"""Verify a single installed raw-history simulator across private environments."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-raw-ordinary"
CONTROLS = [
    ("publish_a_hidden_response_instead_of_the_fixed_frame","common","matched",
     "bank:bank.insert((call.socket,ph),wire(es,mv))","bank:bank.insert((call.socket,ph),None)"),
    ("discard_the_attempt_history","common","logged","own:s.own.push(mv),attempts:journal","own:s.own,attempts:journal"),
    ("misinterpret_the_public_enable_bit","common","decode","let on=signal[2]==1","let on=signal[2]==0"),
    ("silence_a_positive_fixed_send","common","attempt","fixed::packet(es,send::arm(mv))","None"),
    ("reuse_the_private_environment_as_a_signal","common","shared","ask(a,seed,history,signal,act,own)","ask(a,seed,history,input,act,own)"),
    ("discard_a_stopped_byte_vote","common","coupled","ordinary::vote(p,s.app)","false"),
]
def stage(work,native):
    prev=PROOF/"padded-dynamic-emission/stage.py"
    lib,paths=runpy.run_path(str(prev))["stage"](work,native)
    files={"projection":PROOF/"padded-prefix-projection/projection.rs","returned_prefix":PROOF/"padded-successor-nitro/returned_prefix.rs",
           "demand":PROOF/"padded-original-demand/demand.rs","raw_history":PROOF/"padded-raw-history/history.rs",
           "raw_experiment":PROOF/"padded-raw-history/experiment.rs","raw_source":PROOF/"padded-raw-history/source.rs",
           "raw_driver":PROOF/"padded-raw-return-driver/driver.rs","ordinary":PARENT/"ordinary.rs","common":HERE/"common.rs"}
    with lib.open("a") as out:
        for name,path in files.items():
            shutil.copyfile(path,lib.with_name(name+".rs"))
            out.write(f"pub mod {name};\n")
    return lib,[*paths,prev,*files.values()]

def check(work, prepared=None):
    if prepared is None:
        rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
        native = rank["load"]("native",rank["ROSTER_BUILD"])
        driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
        verus = Path(os.environ["ZDR_VERUS"]).resolve()
        toolchain = rank["tools_identity"](verus)
        boundary, n = driver.boundary(work,verus)
        roster, closure = native.exports(work,boundary,verus)
    else:
        rank, driver, native, verus, boundary, roster, toolchain, n, closure = prepared
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    dynamic_receipt=PROOF/"padded-dynamic-emission/evidence.json"
    for name,digest in json.loads(dynamic_receipt.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name,digest)!=digest:raise ValueError(name)
    for file in [receipt,dynamic_receipt,HERE/"check.py",HERE/"common.rs"]:
        pins[str(file.relative_to(ROOT))] = sha(file)
    def validate():
        for name,digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input {name}")
    validate()
    with native.checkout_reads() as reads:
        lib,paths = stage(work,native.__dict__)
    for file in set(paths) | reads:
        if file.is_file() and pins.get(str(file.relative_to(ROOT))) != sha(file):
            raise ValueError(f"unqualified stage dependency {file}")
    flags = rank["flags"](verus,boundary,roster)
    count = driver.strict([*flags,"--no-cheating","--compile",lib],work)
    rejected = []
    for label,module,fn,old,new in CONTROLS:
        target=lib.with_name(module+".rs")
        original=target.read_text()
        if original.count(old)!=1:
            raise ValueError(f"changed anchor {label}")
        target.write_text(original.replace(old,new))
        try:
            code,out = driver.run([*flags,"--verify-only-module",module,"--verify-function",fn,lib],work)
        finally:
            target.write_text(original)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)",out,re.M)
        if code!=1 or not failure or re.search(r"^error\[E|resource limit|timed out|internal error",out,re.I|re.M):
            raise ValueError(f"{label}: {out[-4000:]}")
        rejected.append({"mutation":label,"target":module+"::"+fn,"error":failure[1]})
    validate()
    for name,digest in closure["inputs_sha256"].items():
        if pins.get(name)!=digest:
            raise ValueError(f"changed native dependency {name}")
    return {"verified":{"boundary":n,**closure["verified"],"common_simulator_and_imports":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
