"""Verify reached ordinary-source events, retained choices and raw observation clocks."""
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
PARENT = PROOF / "padded-raw-return-driver"
CONTROLS = [
    ("rebuild_a_private_response_from_the_wrong_worker","ordinary","reached","app:i::sent_response(z,u,j,f,rec)","app:i::sent_response(z,u,0,f,rec)"),
    ("drop_the_ordinary_private_replies","ordinary","original","h::ordinary(q.signal,row.public,row.private)","h::ordinary(q.signal,row.public,seq![])"),
    ("spend_a_tick_on_a_private_send","ordinary","stutter","held:Some(q),..s","held:Some(q),tape:s.tape.skip(1),..s"),
    ("replace_the_selected_input","ordinary","stutter","held:Some(q),..s","held:Some(Turn{input:seq![],..q}),..s"),
    ("install_an_unrelated_handshake","ordinary","launch","i::opened(u,h,open)","i::opened(u,roster::stopped::History{first:None,..h},open)"),
]
def stage(work,native):
    dynamic=PROOF/"padded-dynamic-registration/stage.py"
    lib,paths=runpy.run_path(str(dynamic))["stage"](work,native)
    files={"projection":PROOF/"padded-prefix-projection/projection.rs","returned_prefix":PROOF/"padded-successor-nitro/returned_prefix.rs",
           "demand":PROOF/"padded-original-demand/demand.rs","raw_history":PROOF/"padded-raw-history/history.rs",
           "raw_experiment":PROOF/"padded-raw-history/experiment.rs","raw_source":PROOF/"padded-raw-history/source.rs",
           "raw_driver":PARENT/"driver.rs","ordinary":HERE/"ordinary.rs"}
    with lib.open("a") as out:
        for name,path in files.items():
            shutil.copyfile(path,lib.with_name(name+".rs"))
            out.write(f"pub mod {name};\n")
    return lib,[*paths,dynamic,*files.values()]

def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    native = rank["load"]("native",rank["ROSTER_BUILD"])
    driver = rank["load"]("driver",rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    receipt = PARENT / "evidence.json"
    if os.environ.get("RAW_FOCUS"):
        lib,_ = stage(work,native.__dict__)
        flags = rank["flags"](verus,Path("/tmp/vm2-boundary"),Path("/tmp/cutoff-native/roster"))
        code,log=driver.run([*flags,"--verify-only-module","ordinary",lib],work)
        if code: raise ValueError(log[-12000:])
        return log
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    dynamic_receipt=PROOF/"padded-dynamic-registration/evidence.json"
    for name,digest in json.loads(dynamic_receipt.read_bytes())["inputs_sha256"].items():
        if pins.setdefault(name,digest)!=digest:raise ValueError(name)
    for file in [receipt,dynamic_receipt,HERE/"check.py",HERE/"ordinary.rs"]:
        pins[str(file.relative_to(ROOT))] = sha(file)
    def validate():
        for name,digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input {name}")
    validate()
    boundary,n = driver.boundary(work,verus)
    roster,closure = native.exports(work,boundary,verus)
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
    return {"verified":{"boundary":n,**closure["verified"],"ordinary_driver_and_imports":count},"rejected":rejected,
            "strict_flags":["--no-cheating","--compile"],"inputs_sha256":pins,"toolchain":toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)),indent=2,sort_keys=True))
