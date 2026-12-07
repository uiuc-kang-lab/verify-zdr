"""Verify the weighted first-DDH transfer against authenticated original sources."""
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
WARM = PROOF / "padded-v2-source-bracket-credit/evidence.json"
VARIATION = PROOF / "x25519-signed-class-variation"
EXTRACT = PROOF / "padded-public-salt-extract"
CONTROLS = (
    ("replace_original_weights_with_equal_context_weights", "weighted", "weighted_transfer",
     "|i: nat| scale(one(related(i), independent(i)), weights(i))",
     "|i: nat| scale(one(related(i), independent(i)), 1)"),
    ("charge_one_DDH_endpoint", "weighted", "weighted_transfer",
     "{ (clamped_pairs() as int) * 2 * law::pair_missed() }", "{ (clamped_pairs() as int) * law::pair_missed() }"),
    ("substitute_the_next_original_reference_ticket", "original", "reached_leaf",
     "else { (p.group.encode)((r.point)(reference)) }",
     "else { (p.group.encode)((r.point)(reference + 1)) }"),
)


def check(work, boundary, roster, focus):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("weighted_first_ddh", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    warm = json.loads(WARM.read_bytes())
    signing = json.loads((VARIATION / "evidence.json").read_bytes())
    previous = json.loads((EXTRACT / "evidence.json").read_bytes())
    if any(data["toolchain"] != identity for data in (warm, signing, previous)):
        raise ValueError("wrong verifier for qualified predecessor sources")
    exports = warm["exports_sha256"]
    if any(exports[name] != digest for name, digest in signing["exports_sha256"].items()):
        raise ValueError("clamped proof used different boundary exports")
    modules = {"variation": VARIATION / "variation.rs", "weighted": HERE / "weighted.rs",
               "sum_tools": HERE / "sum_tools.rs", "extract": EXTRACT / "extract.rs",
               "original": HERE / "original.rs"}
    pins = {name: digest for name, digest in signing["inputs_sha256"].items()}
    for path in (HERE / "check.py", RANK, REJECT, WARM, VARIATION / "evidence.json", EXTRACT / "evidence.json",
                 *modules.values()):
        key = str(path.relative_to(ROOT))
        expected = previous["inputs_sha256"].get(key, sha(path))
        if pins.setdefault(key, expected) != expected:
            raise ValueError(f"conflicting source qualification: {key}")

    def validate():
        for path, expected in pins.items():
            if sha(ROOT / path) != expected:
                raise ValueError(f"changed proof input: {path}")
        for name, expected in exports.items():
            directory = boundary if "confined_boundary" in name else roster
            if sha(directory / name) != expected:
                raise ValueError(f"changed verified export: {name}")

    validate()
    lib = work / "lib.rs"
    with lib.open("w") as stream:
        for module, source in modules.items():
            shutil.copyfile(source, work / source.name)
            stream.write(f"pub mod {module};\n")
    flags = rank["flags"](verus, boundary, roster)
    if focus:
        code, output = verifier.run([*flags, "--verify-only-module", focus, lib], work)
        if code:
            raise ValueError(output[-20000:])
        validate()
        return output.strip()
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [reject(verifier, [*flags, "--verify-only-module", module, "--verify-function", target, lib],
                       work, work / modules[module].name, label, target, old, new)
                for label, module, target, old, new in CONTROLS]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, lib], work)
    validate()
    return {"verified": count, "rejected": rejected, "article_threads": 1, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-first-ddh-weighted-") as temp:
        print(json.dumps(check(Path(temp), args.boundary.resolve(), args.roster.resolve(), args.focus),
                         sort_keys=True, indent=2))
