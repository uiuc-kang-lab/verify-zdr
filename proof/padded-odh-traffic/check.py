"""Replay both first-target games in the crate that verifies the traffic continuation."""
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
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def install(src, signed):
    odh = PROOF / "packet-odh-extract"
    first = PROOF / "padded-first-odh"
    files = [odh / "experiment.rs", odh / "probability.rs", first / "first.rs",
             first / "product.rs", PROOF / "padded-direct-odh/direct.rs", PROOF / "packet-hkdf-prf/accounting.rs"]
    for path in files:
        shutil.copyfile(path, src / path.name)
    shutil.copyfile(signed, src / "signed_expression.rs")
    with (src / "lib.rs").open("a") as stream:
        stream.write("\npub use noise as protocol; pub mod signed_expression;\n")
        for path in files:
            stream.write(f"pub mod {path.stem};\n")
        stream.write("pub use continuation::odh_traffic;\n")
    article = HERE / "odh_traffic.rs"
    shutil.copyfile(article, src / article.name)
    with (src / "continuation.rs").open("a") as stream:
        stream.write('\n#[path="odh_traffic.rs"] pub mod odh_traffic;\n')
    return [*files, article]


def stage(exports, work):
    verify, deps, base, inputs, digest = load("padded-handshake-traffic").stage(exports, work)
    for name in ("padded-handshake-traffic", "padded-first-odh", "padded-direct-odh"):
        receipt = PROOF / name / "evidence.json"
        for path, pin in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if digest(ROOT / path) != pin:
                raise ValueError(path)
        inputs.append(receipt)
    sys.path.insert(0, str(PROOF / "packet-hkdf-prf"))
    kdf = load("packet-hkdf-prf")
    sub = work / "kdf"
    sub.mkdir()
    kdf.stage(ROOT, sub, kdf.a.verify_inputs(ROOT))
    inputs += install(work / "src", sub / "signed_expression.rs") + [HERE / "check.py"]
    return verify, deps, base, inputs, digest


def check(exports, work):
    verify, deps, base, inputs, digest = stage(exports, work)
    pins = {str(path.relative_to(ROOT)): digest(path) for path in inputs}
    count = verify([*deps, "--compile", "src/lib.rs"])
    target = work / "src/odh_traffic.rs"
    source = target.read_text()
    changes = {"bind_nonce_in_place_of_offered_static_key": ("binding_input(&nonce,&key,", "binding_input(&nonce,&nonce,"),
               "reuse_first_seal_key_for_second_extract": ("(),pair.0,z.input", "(),pair.1,z.input"),
               "omit_right_first_target_charge": ("+charge::<P>(base,x,true)", "+0nat")}
    for label, (old, new) in changes.items():
        if source.count(old) != 1:
            raise ValueError(label)
        target.write_text(source.replace(old, new))
        verify([*deps, "src/lib.rs"], reject=True)
    if any(digest(ROOT / path) != pin for path, pin in pins.items()):
        raise ValueError("input changed")
    return {"verified": {"primitive_base": base, "joined": count}, "inputs_sha256": pins,
            "rejected_changes": list(changes)}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), sort_keys=True, indent=2))
