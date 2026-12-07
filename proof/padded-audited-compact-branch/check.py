"""Replay the compact branch certificate with the verified marginal audit."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENTS = ("padded-checked-marginal-audit", "padded-compact-branch-certificate")
COMPOSITION = PROOF / "padded-host-envelope-composition/composition.rs"


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    verifier = rank["load"]("audited_branch_verifier", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    for name in PARENTS:
        path = PROOF / name / "evidence.json"
        receipt = json.loads(path.read_bytes())
        if receipt["toolchain"] != toolchain:
            raise ValueError(f"wrong qualified toolchain for {name}")
        for source, digest in receipt["inputs_sha256"].items():
            if pins.setdefault(source, digest) != digest:
                raise ValueError(f"conflicting proof input {source}")
        pins[str(path.relative_to(ROOT))] = sha(path)
    for path in (HERE / "qualified.rs", HERE / "check.py"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input {name}")

    validate()
    lib = work / "lib.rs"
    with lib.open("w") as out:
        for name in sorted(pins):
            source = ROOT / name
            if source.suffix == ".rs":
                dest = work / source.name
                if dest.exists():
                    raise ValueError(f"duplicate proof module {source.name}")
                shutil.copyfile(source, dest)
                module = "host_composition" if source == COMPOSITION else source.stem
                out.write(f'#[path="{source.name}"] pub mod {module};\n')
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
            "--rlimit", "40", "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*args, *strict, lib], work)
    target = "original_columns"
    controls = [reject(verifier, [*args, "--verify-only-module", "qualified", "--verify-function",
                                  target, lib], work, work / "qualified.rs",
                       "discard_the_original_right_reply_table", target,
                       "&&& (source.right)(r, h, a) == histogram::project(rk, dr)",
                       "&&& true")]
    validate()
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": toolchain, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-audited-compact-branch-") as path:
        print(json.dumps(check(Path(path)), indent=2, sort_keys=True))
