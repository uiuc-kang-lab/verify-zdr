"""Strictly replay the indexed routine reply and successor certificate."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-supported-reply-envelope/evidence.json"
SOURCE = HERE / "routine.rs"

CONTROLS = (
    ("accept_one_index_permutation_for_both_arms", "normalized_at",
     "&&& permutation(indices(plan).map_values(|r: (int, int)| r.1), n)",
     "&&& permutation(indices(plan).map_values(|r: (int, int)| r.0), n)"),
    ("assume_public_agreement_implies_private_agreement", "covered_at",
     "&&& l.1.environment == r.1.environment", "&&& true"),
    ("count_an_equal_reply_with_unsupported_successor", "covered_at",
     "&&& supported(l.0, r.0, h.push(env::Round { action, reply: l.1 }))", "&&& true"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("routine_reply_driver", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = json.loads(PARENT.read_bytes())["inputs_sha256"]
    for path in (PARENT, SOURCE, Path(__file__).resolve()):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    modules = [ROOT / name for name in sorted(pins) if name.endswith(".rs")]
    for path in modules:
        shutil.copyfile(path, work / path.name)
    root = work / "lib.rs"
    root.write_text("".join(f"pub mod {path.stem};\n" for path in modules))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *strict, root], work)
    rejected = []
    for label, target, old, new in CONTROLS:
        focus = [*flags, "--verify-only-module", "routine", "--verify-function", target, root]
        rejected.append(reject(driver, focus, work, work / SOURCE.name, label, target, old, new))
    validate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "toolchain": toolchain, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="routine-reply-certificate-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
