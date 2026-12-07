"""Replay the two-send fresh-key hybrid with a shared adaptive continuation."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-traffic-privacy"
ROOT = HERE.parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, work):
    selected = HERE.parent / "padded-selected-send"
    receipt = selected / "evidence.json"
    article = HERE / "duplex.rs"
    inputs = (receipt, article, HERE / "check.py")
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    for parent_receipt in (receipt, PARENT / "evidence.json"):
        record = json.loads(parent_receipt.read_bytes())
        for name, pin in record["inputs_sha256"].items():
            if digest(ROOT / name) != pin:
                raise ValueError(name)
    spec = importlib.util.spec_from_file_location("traffic_stage", PARENT / "check.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    verify, deps, base = parent.stage(exports, work)
    (work / "src/selected.rs").write_text((selected / "selected.rs").read_text())
    target = work / "src/duplex.rs"
    original = article.read_text()
    target.write_text(original)
    with (work / "src/lib.rs").open("a") as f:
        f.write("\npub mod selected; pub mod duplex;\n")
    count = verify([*deps, "--compile", "src/lib.rs"])
    mutations = {
        "reuse_first_key": ("let f=frame(m,a,k);t::vote(v(f,frame(next(f),b,j)))",
                            "let f=frame(m,a,k);t::vote(v(f,frame(next(f),b,k)))"),
        "omit_second_real_term": ("t::dist(real2(m,next,v,ks,js,true,true),ref2(m,next,v,ks,js,true,true))", "0nat"),
    }
    for name, (before, after) in mutations.items():
        if original.count(before) != 1:
            raise ValueError(name)
        target.write_text(original.replace(before, after))
        verify([*deps, "src/lib.rs"], reject=True)
    for name, pin in pins.items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    return {"verified": {"primitive_base": base, "joined": count},
            "rejected_changes": list(mutations),
            "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), indent=2, sort_keys=True))
