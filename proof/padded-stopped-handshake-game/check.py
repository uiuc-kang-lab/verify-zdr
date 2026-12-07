"""Check the honest handshake experiment including public stopping prefixes."""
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
    parent = load("padded-odh-traffic")
    verify, deps, base, inputs, digest = parent.stage(exports, work)
    for name in ("padded-odh-traffic", "padded-adaptive-read"):
        receipt = PROOF / name / "evidence.json"
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if digest(ROOT / path) != pin:
                raise ValueError(path)
        inputs.append(receipt)
    modules = [PROOF / "padded-adaptive-read/read.rs", HERE / "stopped.rs"]
    src = work / "src"
    with (src / "lib.rs").open("a") as lib:
        for module in modules:
            shutil.copyfile(module, src / module.name)
            lib.write(f"pub mod {module.stem};\n")
    return verify, deps, base, [*inputs, *modules, HERE / "check.py"], digest


def check(exports, work):
    verify, deps, base, inputs, digest = stage(exports, work)
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    count = verify([*deps, "--compile", "src/lib.rs"])
    article = work / "src/stopped.rs"
    source = article.read_text()
    controls = {
        "ignore_rejected_offer": ("if !accept(p,n.1,h) {\n        (p.stop_vote)", "if false {\n        (p.stop_vote)"),
        "deliver_after_short_second_flight": ("if h.second!=Some(effects::frame(two)) {\n                (p.stop_vote)",
                                              "if false {\n                (p.stop_vote)"),
    }
    for name, (before, after) in controls.items():
        if source.count(before) != 1:
            raise ValueError(name)
        article.write_text(source.replace(before, after))
        verify([*deps, "src/lib.rs"], reject=True)
    for name, pin in pins.items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    return {"verified": {"primitive_base": base, "joined": count}, "rejected_changes": list(controls),
            "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), indent=2, sort_keys=True))
