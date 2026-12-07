"""Check the continuation from the second DH extraction through both traffic sends."""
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
    traffic = load("padded-split-traffic")
    mix = load("padded-second-mix")
    verify, deps, base, inputs = traffic.stage(exports, work)
    receipts = [PROOF / name / "evidence.json" for name in ("padded-second-mix", "padded-split-traffic")]
    for receipt in receipts:
        for name, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if traffic.digest(ROOT / name) != pin:
                raise ValueError(name)
    src = work / "src"
    lib = src / "lib.rs"
    mix.install(lib)
    article = HERE / "continuation.rs"
    shutil.copyfile(article, src / article.name)
    with lib.open("a") as stream:
        stream.write("pub mod continuation;\n")
    return verify, deps, base, [*inputs, *receipts, article, HERE / "check.py"], traffic.digest


def check(exports, work):
    verify, deps, base, inputs, digest = stage(exports, work)
    pins = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    count = verify([*deps, "--compile", "src/lib.rs"])
    article = work / "src/continuation.rs"
    source = article.read_text()
    controls = {"reuse_public_flight_key_for_split": ("s::derive(m::mac::<P>(),keys.0)", "s::derive(m::mac::<P>(),keys.1)"),
                "omit_second_mix_replacement": ("+m::cost(mac,z.input,observe::<P>(z,true))", "+0nat")}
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
