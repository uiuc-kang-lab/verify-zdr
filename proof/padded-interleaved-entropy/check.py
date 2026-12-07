"""Check causal reindexing against the original finite tape counting theorem."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
COUNT = HERE.parent / "padded-service-tapes/count.rs"
TOOLS = HERE.parent / "padded-rank-joint-law/check.py"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(work):
    tools = runpy.run_path(str(TOOLS))
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    driver = tools["load"]("driver", tools["BOUNDARY_CHECK"])
    identity = tools["tools_identity"](verus)
    counted = COUNT.with_name("evidence.json")
    if sha(COUNT) != json.loads(counted.read_bytes())["inputs_sha256"][str(COUNT.relative_to(ROOT))]:
        raise ValueError("finite tape counting source changed")
    source = HERE / "interleaved.rs"
    inputs = [source, HERE / "check.py", COUNT, counted, TOOLS, tools["BOUNDARY_CHECK"]]
    pins = {str(p.relative_to(ROOT)): sha(p) for p in inputs}
    lib = work / "lib.rs"
    lib.write_text("pub mod count;\npub mod interleaved;\n")
    shutil.copyfile(COUNT, work / "count.rs")
    staged = work / source.name
    shutil.copyfile(source, staged)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--triggers-mode", "silent", "--rlimit", "30"]
    total = driver.strict([*flags, "--no-cheating", "--compile", lib], work)
    original = staged.read_text()
    rejected = []
    for change, function, old, new in (
        ("return_wrong_reserved_symbol", "inverse", "=>seq![cells[i]]+", "=>seq![cells[0]]+"),
        ("lose_unused_cells_at_stop", "inverse", "_=>raw,", "_=>Seq::empty(),"),
        ("reuse_stream_symbol", "replay", "if online {t.skip(1)}else{drop(t,i)}",
         "if online {t.take(t.len() as int-1)}else{drop(t,i)}"),
    ):
        if original.count(old) != 1:
            raise ValueError(change)
        staged.write_text(original.replace(old, new))
        code, output = driver.run([*flags, "--verify-only-module", "interleaved", "--verify-function", function, lib], work)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", output, re.M)
        if code != 1 or not error or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M):
            raise ValueError(change + "\n" + output[-4000:])
        rejected.append({"change": change, "target": function, "error": error[1]})
    if any(sha(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("input changed during verification")
    return {"verified": total, "inputs_sha256": pins, "rejected": rejected,
            "strict_flags": ["--no-cheating", "--compile"], "toolchain": identity}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
