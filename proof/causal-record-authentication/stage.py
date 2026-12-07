"""Attach the authentication-accounting proof to a crate with the checked first-record provider."""
from pathlib import Path
import json
import hashlib
import runpy
import shutil

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT=HERE.parent/"duplex-traffic-keys"

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def extend(lib):
    if sha(lib.with_name("traffic.rs"))!=sha(PARENT/"traffic.rs"):
        raise ValueError("incompatible numerical first-record module")
    for file,name in [("auth.rs","causal_record_authentication"),("source.rs","causal_record_source")]:
        target=lib.with_name(name+".rs")
        if target.exists():raise ValueError("already staged "+name)
        shutil.copyfile(HERE/file,target)
        with lib.open("a") as out:
            out.write("\n#[cfg(verus_keep_ghost)] pub mod "+name+";\n")
    return lib

def stage(work):
    lib=runpy.run_path(str(PARENT/"stage.py"))["stage"](work)
    digest=json.loads((PARENT/"evidence.json").read_bytes())["staged_modules_sha256"]
    for name,h in digest.items():
        if sha(lib.with_name(name))!=h:raise ValueError("changed parent stage "+name)
    return extend(lib)
