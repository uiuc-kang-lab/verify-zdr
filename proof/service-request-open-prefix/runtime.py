"""Replay the original transport/handler dispatch and compare its executable body."""
import difflib
import hashlib
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def mir(path, name):
    text = path.read_text()
    start = re.search(r"^fn " + re.escape(name) + r"\(", text, re.M)
    if not start:
        raise ValueError("missing MIR for " + name)
    end = text.index("\n}\n", start.start())+2
    return text[start.start():end]


def run(verus, work, lib):
    work.mkdir()
    vstd = verus.parent / "libvstd.rlib"
    flags = ["rustc", "--edition=2021", "--cfg", 'feature="client-io"', "-A", "warnings",
             "-C", "opt-level=2", "--extern", "vstd="+str(vstd), "-L", "dependency="+str(verus.parent)]
    expected = "denied short invalid_record seal_failure response_sealed"
    cases = {}
    for label, root in (("ordinary", ROOT/"tee/boundary/src/lib.rs"), ("retaining", lib)):
        ir, rlib = work/(label+".mir"), work/("lib"+label+".rlib")
        subprocess.run([*flags, "--crate-name", "confined_boundary", "--crate-type", "lib", "--emit",
                        "mir="+str(ir)+",link="+str(rlib), root], cwd=work, check=True)
        binary = work/(label+"-cases")
        subprocess.run([*flags, HERE/"vectors.rs", "--extern", "confined_boundary="+str(rlib),
                        "-o", binary], cwd=work, check=True)
        line = subprocess.check_output([binary], text=True).strip()
        if line != expected:
            raise ValueError("different service open/handler returns")
        cases[label] = line.split()
    original = mir(work/"ordinary.mir", "composition::serve")
    final = mir(work/"retaining.mir", "composition::serve")
    # The larger crate qualifies core::result::Result in its MIR printer.
    # No numeric local, method, branch, operand, or other path is rewritten.
    qualified = {"ordinary":original.count("core::result::Result"), "retaining":final.count("core::result::Result")}
    original = original.replace("core::result::Result", "Result")
    final = final.replace("core::result::Result", "Result")
    if original != final:
        delta = "\n".join(difflib.unified_diff(original.splitlines(), final.splitlines(), n=0))
        raise ValueError("different optimized request open/handler/seal MIR\n" + delta[:4000])
    return {"local_composition_cases": cases, "composition_serve_mir_sha256": hashlib.sha256(final.encode()).hexdigest(),
            "qualified_core_result_names": qualified,
            "rustc": subprocess.check_output(["rustc", "--version"], text=True).strip()}
