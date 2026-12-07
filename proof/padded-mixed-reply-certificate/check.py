"""Strictly replay the shared routine and timing reply certificate."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PREDECESSORS = [PROOF / name / "evidence.json" for name in
                ("padded-routine-reply-certificate", "padded-reply-bracket-agreement")]
SOURCE = HERE / "mixed.rs"
CONTROLS = (
    ("reuse_the_routine_rows_for_timing",
     "let suffix = exceptional_rows(left, right, plan);",
     "let suffix = routine::project(left, right, routine::indices(plan));"),
    ("count_timing_credits_twice",
     ">= plan.routine.len() + agreement::credits(timing)\n    }),",
     ">= plan.routine.len() + 2 * agreement::credits(timing)\n    }),"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("mixed_reply_driver", rank["BOUNDARY_CHECK"])
    guard = PROOF / "padded-prompt-acceptance/check.py"
    reject = runpy.run_path(str(guard))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    pins = {}
    for receipt in PREDECESSORS:
        for name, digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            if pins.setdefault(name, digest) != digest:
                raise ValueError(f"predecessor receipts disagree: {name}")
    for path in [*PREDECESSORS, SOURCE, Path(__file__).resolve()]:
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
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *mode, root], work)
    target = "covered_at"
    focus = [*flags, "--verify-only-module", "mixed", "--verify-function", target, root]
    rejected = [reject(driver, focus, work, work / SOURCE.name, label, target, old, new)
                for label, old, new in CONTROLS]
    validate()
    return {"verified": count, "rejected": rejected, "strict_flags": mode,
            "toolchain": toolchain, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="mixed-reply-certificate-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
