"""Identify a single source start with its three raw exponent tickets and traffic vote."""
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent


def stage(exports, work):
    parent = PROOF / "padded-odh-traffic/check.py"
    spec = importlib.util.spec_from_file_location("odh_for_sampled", parent)
    loader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader)
    verify, deps, base, pins, digest = loader.stage(exports, work)
    for name in ("padded-odh-traffic", "padded-exponent-sampling"):
        receipt = PROOF / name / "evidence.json"
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if digest(ROOT / path) != pin:
                raise ValueError(path)
        pins.append(receipt)
    src = work / "src"
    for path in (PROOF / "padded-exponent-sampling/tickets.rs", HERE / "sampled.rs"):
        shutil.copyfile(path, src / path.name)
        with (src / "lib.rs").open("a") as stream:
            stream.write(f"pub mod {path.stem};\n")
        pins.append(path)
    return verify, deps, base, [*pins, HERE / "check.py"], digest


def check(exports, work):
    verify, deps, base, inputs, digest = stage(exports, work)
    pins = {str(path.relative_to(ROOT)): digest(path) for path in inputs}
    count = verify([*deps, "--compile", "src/lib.rs"])
    target = work / "src/sampled.rs"
    source = target.read_text()
    changes = {"use_static_seed_for_ephemeral_ticket": ("let j=i*t::width()+finite::rank(e)", "let j=i*t::width()+finite::rank(b)"),
               "derive_application_keys_from_first_chaining_key": ("m::mac::<P>(),w.ck2))", "m::mac::<P>(),w.ck1))")}
    for label, (old, new) in changes.items():
        if source.count(old) != 1:
            raise ValueError(label)
        target.write_text(source.replace(old, new))
        verify([*deps, "src/lib.rs"], reject=True)
    if any(digest(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("changed source")
    return {"verified": {"primitive_base": base, "joined": count}, "rejected_changes": list(changes), "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), indent=2, sort_keys=True))
