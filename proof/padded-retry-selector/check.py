"""Verify the executable byte-tape retry selector against the qualified rank law."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PARENT = HERE.parent / "padded-rank-joint-law"


def check(work):
    parent = runpy.run_path(str(PARENT / "check.py"))
    driver = parent["load"]("boundary_driver", parent["BOUNDARY_CHECK"])
    native = parent["load"]("native_roster", parent["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    receipt = PARENT / "evidence.json"
    inputs = json.loads(receipt.read_bytes())["inputs_sha256"]
    for path in (receipt, HERE / "selector.rs", HERE / "check.py"):
        inputs[str(path.relative_to(ROOT))] = parent["sha"](path)

    def validate():
        for name, pin in inputs.items():
            if parent["sha"](ROOT / name) != pin:
                raise ValueError(f"changed proof input: {name}")

    validate()
    identity = parent["tools_identity"](verus)
    boundary, total = driver.boundary(work, verus)
    roster, closure = native.exports(work, boundary, verus)
    article = work / "article"
    article.mkdir()
    lib = parent["stage"](article)
    with lib.open("a") as declarations:
        declarations.write("pub mod selector;\n")
    target = article / "selector.rs"
    shutil.copyfile(HERE / target.name, target)
    flags = parent["flags"](verus, boundary, roster)
    count = driver.strict([*flags, "--no-cheating", "--compile", lib], article)
    original = target.read_text()
    controls = []
    for name, function, before, after in [
        ("stop_at_first_rejection", "draw", "k+=1;", "return None;"),
        ("return_first_word_as_coordinate", "worker", "coordinate:keys[k].as_slice()", "coordinate:keys[0].as_slice()"),
    ]:
        if original.count(before) != 1:
            raise ValueError(name)
        target.write_text(original.replace(before, after))
        code, output = driver.run([*flags, "--verify-only-module", "selector", "--verify-function", function, lib], article)
        if (code != 1 or not re.search(r"^error: postcondition not satisfied", output, re.M)
                or re.search(r"resource limit|timed out|internal error|^error\[E", output, re.I | re.M)):
            raise ValueError(name + "\n" + output[-4000:])
        controls.append(name)
    validate()
    return {"inputs_sha256": inputs, "verified": {"boundary": total, **closure["verified"], "selector_crate": count},
            "strict_flags": ["--no-cheating", "--compile"], "rejected_changes": controls, "toolchain": identity}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
