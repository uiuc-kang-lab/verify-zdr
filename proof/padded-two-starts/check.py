"""Replay the stopped single-start law with its two-start adaptive continuation."""
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def load(name):
    spec = importlib.util.spec_from_file_location(name, PROOF / name / "check.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def stage(exports, work):
    verify, deps, base, inputs, digest = load("padded-stopped-handshake-game").stage(exports, work)
    receipt = PROOF / "padded-stopped-handshake-game/evidence.json"
    for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    src = work / "src"
    additions = [HERE / "rows.rs", HERE / "two.rs", HERE / "transpose.in"]
    for module in additions[:2]:
        shutil.copyfile(module, src / module.name)
    with (src / "product.rs").open("a") as out:
        out.write('\n#[path="rows.rs"] pub mod rows;\n')
    with (src / "continuation.rs").open("a") as out:
        out.write("\nvstd::prelude::verus! {\n" + additions[2].read_text() + "\n}\n")
    with (src / "lib.rs").open("a") as out:
        out.write("\npub mod two;\n")
    return verify, deps, base, [*inputs, receipt, *additions, HERE / "check.py"], digest


def check(exports, work):
    verify, deps, base, inputs, digest = stage(exports, work)
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    count = verify([*deps, "--compile", "src/lib.rs"])
    controls = {
        "omit_first_start_charge": ("two.rs", "<=left+right", "<=right"),
        "supply_first_packet_as_second_observation": ("two.rs", "traffic:Some((one,two))", "traffic:Some((one,one))"),
        "discard_caller_weight": ("rows.rs", "{(p.weight)(context(p,r))}", "{1nat}"),
    }
    for label, (file, before, after) in controls.items():
        article = work / "src" / file
        source = article.read_text()
        if source.count(before) != 1:
            raise ValueError(label)
        article.write_text(source.replace(before, after))
        verify([*deps, "src/lib.rs"], reject=True)
        article.write_text(source)
    for name, pin in pins.items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    return {"verified": {"primitive_base": base, "joined": count}, "rejected_changes": list(controls),
            "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), indent=2, sort_keys=True))
