"""Check the uniform chaining-key reduction through both actual numerical sends."""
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


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(exports, work):
    parents = ["padded-traffic-privacy", "padded-selected-send", "padded-duplex-privacy", "padded-split-law"]
    receipts = [PROOF / name / "evidence.json" for name in parents]
    for receipt in receipts:
        for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if digest(ROOT / name) != pin:
                raise ValueError(name)
    spec = importlib.util.spec_from_file_location("traffic", PROOF / parents[0] / "check.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    verify, deps, base = parent.stage(exports, work)
    src = work / "src"
    modules = [PROOF / "padded-selected-send/selected.rs", PROOF / "padded-duplex-privacy/duplex.rs",
               PROOF / "packet-hkdf-prf/reduction.rs", PROOF / "padded-split-law/split_law.rs",
               HERE / "traffic_keys.rs", HERE / "comparison.rs"]
    with (src / "lib.rs").open("a") as f:
        f.write("pub use confined_boundary::{challenge_sampling as finite, noise_nk as noise};\n")
        for module in modules:
            shutil.copyfile(module, src / module.name)
            f.write(f"pub mod {module.stem};\n")
    return verify, deps, base, [*receipts, *modules, HERE/"check.py"]


def check(exports, work):
    verify, deps, base, inputs = stage(exports, work)
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    count = verify([*deps, "--compile", "src/lib.rs"])
    mutations = {
        "reuse_request_word": ("traffic_keys.rs", "wire((x.1)(first),bit,p.1)", "wire((x.1)(first),bit,p.0)"),
        "drop_highest_block_byte": ("traffic_keys.rs", "b[62], b[63]", "b[62], b[62]"),
        "omit_original_split_charge": ("comparison.rs", "h*(split_cost(mac,x,false)+split_cost(mac,x,true))+(w*w)",
                                       "h*split_cost(mac,x,false)+(w*w)"),
    }
    for name, (file, before, after) in mutations.items():
        target = work / "src" / file
        original = target.read_text()
        if original.count(before) != 1:
            raise ValueError(name)
        target.write_text(original.replace(before, after))
        verify([*deps, "src/lib.rs"], reject=True)
        target.write_text(original)
    for name, pin in pins.items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    return {"verified": {"primitive_base": base, "joined": count},
            "rejected_changes": list(mutations), "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), sort_keys=True, indent=2))
