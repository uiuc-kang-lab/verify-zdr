"""Check exact clamped X25519 signed-class variation against authenticated boundary exports."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
PARENT = PROOF / "padded-v2-source-bracket-credit/evidence.json"
QUOTIENT = PROOF / "public-key-sampling/quotient-evidence.json"
MAJOR = "tee/boundary/src/public_key_sampling.rs"
ARTICLE = HERE / "variation.rs"
CONTROLS = (
    ("ignore_negative_representative", "exact_sign_quotient",
     "else { (width() + offset() - index) as nat }", "else { width() + index }"),
    ("charge_only_one_missing_pair_lane", "sharp_pair",
     "(classes() * classes() - present() * present()) as nat", "classes() * offset()"),
)


def check(work, boundary, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("signed_class_variation", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    parent = json.loads(PARENT.read_bytes())
    if parent["toolchain"] != identity:
        raise ValueError("boundary was qualified with a different toolchain")
    quotient = json.loads(QUOTIENT.read_bytes())
    major = parent["inputs_sha256"][MAJOR]
    if quotient["input_files_sha256"][MAJOR] != major:
        raise ValueError("clamped source differs from the native sign-quotient interface")
    pins = {MAJOR: major}
    for path in (HERE / "check.py", ARTICLE, RANK, REJECT, PARENT, QUOTIENT):
        pins[str(path.relative_to(ROOT))] = sha(path)
    for name in ("rfc7748_quotient.ml", "rfc7748_quotient_bytes.ml"):
        path = QUOTIENT.parent / name
        key = str(path.relative_to(ROOT))
        pins[key] = quotient["input_files_sha256"][key]
    exports = {name: parent["exports_sha256"][name]
               for name in ("confined_boundary.vir", "libconfined_boundary.rlib")}

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for name, digest in exports.items():
            if sha(boundary / name) != digest:
                raise ValueError(f"changed verified boundary export: {name}")

    validate()
    lib = work / "lib.rs"
    lib.write_text("pub mod variation;\n")
    source = work / ARTICLE.name
    shutil.copyfile(ARTICLE, source)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40",
             "--triggers-mode", "silent", "-L", f"dependency={boundary}", "--extern",
             f"confined_boundary={boundary / 'libconfined_boundary.rlib'}", "--import",
             f"confined_boundary={boundary / 'confined_boundary.vir'}"]
    module = [*flags, "--verify-only-module", "variation"]
    if focus:
        code, output = verifier.run([*module, lib], work)
        if code:
            raise ValueError(output[-20000:])
        validate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*module, "--verify-function", target, lib], work, source, name, target, old, new)
        for name, target, old, new in CONTROLS
    ]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    validate()
    return {"verified": count, "rejected": rejected, "article_threads": 1, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("--focus", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="x25519-signed-class-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.focus), sort_keys=True, indent=2))
