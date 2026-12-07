"""Verify the admitted response scheduler against the existing online sender."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent

def check(boundary, roster):
    parent = runpy.run_path(str(PROOF/"padded-online-ideal-publication/check.py"))
    rank = runpy.run_path(str(parent["RANK"]))
    native = runpy.run_path(str(rank["ROSTER_BUILD"]))
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        lib, _ = parent["stage"](work, native)
        sender = lib.with_name("ideal_sender.rs")
        with sender.open("a") as out:
            out.write("verus! { impl<P:Primitives> Enrolled<P> { pub fn socket_number(&self)->(n:usize) ensures n==self.address() { self.socket } } }")
        shutil.copyfile(HERE/"response.rs", lib.with_name("admitted.rs"))
        with lib.open("a") as out:
            out.write("pub mod admitted;\n")
        args = rank["flags"](Path(os.environ["ZDR_VERUS"]),boundary,roster)
        subprocess.run([*args,"--no-cheating","--compile",lib],cwd=work,check=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("boundary",type=Path)
    p.add_argument("roster",type=Path)
    a=p.parse_args()
    check(a.boundary.resolve(),a.roster.resolve())
