"""Replay the selected one-use send with both challenge bits and public caller flags."""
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
    receipt = PARENT / "evidence.json"
    record = json.loads(receipt.read_bytes())
    for name, pin in record["inputs_sha256"].items():
        if digest(ROOT / name) != pin:
            raise ValueError(name)
    spec = importlib.util.spec_from_file_location("traffic_stage", PARENT / "check.py")
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    verify, deps, base = parent.stage(exports, work)
    article = HERE / "selected.rs"
    target = work / "src/selected.rs"
    original = article.read_text()
    target.write_text(original)
    with (work / "src/lib.rs").open("a") as f:
        f.write("\npub mod selected;\n")
    count = verify([*deps, "--compile", "src/lib.rs"])
    before = "if bit || s.use_original{ch.seal_once"
    if original.count(before) != 1:
        raise ValueError(before)
    target.write_text(original.replace(before, "if bit{ch.seal_once"))
    verify([*deps, "src/lib.rs"], reject=True)
    return {"verified": {"primitive_base": base, "joined": count},
            "rejected_changes": ["ignore_use_original_in_checked_channel"],
            "inputs_sha256": {str(p.relative_to(ROOT)): digest(p)
                              for p in (receipt, article, HERE / "check.py")}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), indent=2, sort_keys=True))
