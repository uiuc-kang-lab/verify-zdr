"""Join the qualified two-key experiment to the original addressed private poll."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name):
    spec = importlib.util.spec_from_file_location(name, PROOF / name / "check.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def check(exports, work):
    receipts = [PROOF / name / "evidence.json" for name in (
        "padded-traffic-privacy", "padded-duplex-privacy", "padded-adaptive-read", "padded-private-return", "padded-receipt-read")]
    for receipt in receipts:
        for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if sha(ROOT / name) != pin:
                raise ValueError(name)
    parent = load("padded-traffic-privacy")
    verify, deps, base = parent.stage(exports, work)
    src = work / "src"
    lib = src / "lib.rs"
    load("padded-private-return").add_game(lib)
    modules = [PROOF / "padded-selected-send/selected.rs", PROOF / "padded-duplex-privacy/duplex.rs",
               PROOF / "padded-adaptive-read/read.rs", HERE / "joint_view.rs", HERE / "service.rs"]
    with lib.open("a") as f:
        for module in modules:
            shutil.copyfile(module, src / module.name)
            f.write(f"pub mod {module.stem};\n")
    observation = PROOF / "padded-receipt-read/observation.rs"
    (src / "returned_receipt.rs").write_text("use vstd::prelude::*;use confined_boundary::effects;\nverus!{\n" +
                                           observation.read_text() + "\n}\n")
    with lib.open("a") as f:
        f.write("pub mod returned_receipt;\n")
    count = verify([*deps, "--compile", "src/lib.rs"])
    target = src / "joint_view.rs"
    original = target.read_text()
    mutations = {"receipt_ignores_flush": ("full && written==receipt && (p.writer_ok)(prior,frame,written)",
                                           "full && written==receipt"),
                 "receipt_hashes_header": ("D::digest(body)@", "D::digest(frame)@")}
    for name, (before, after) in mutations.items():
        if original.count(before) < 1:
            raise ValueError(name)
        target.write_text(original.replace(before, after))
        verify([*deps, "src/lib.rs"], reject=True)
    inputs = [*receipts, *modules, observation, HERE/"check.py"]
    return {"verified": {"primitive_base": base, "joined": count}, "rejected_changes": list(mutations),
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), sort_keys=True, indent=2))
