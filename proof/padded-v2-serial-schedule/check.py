"""Verify the advisory V2 serial schedule with one Verus worker."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
CONTROLS = (
    ("admit_a_second_while_a_token_is_pending", "single_admission",
     "if licensed && s.pending.is_none() && address == s.address =>",
     "if licensed && address == s.address =>"),
    ("erase_the_unresolved_token_at_stop", "stop_keeps_reached_prefix",
     "Input::Stop => State { mode: Mode::Stopped, ..s },",
     "Input::Stop => State { mode: Mode::Stopped, pending: None, ..s },"),
    ("let_a_failed_epoch_reopen", "failure_retires",
     "mode: if outcome is Success { Mode::Open } else { Mode::Retired },",
     "mode: Mode::Open,"),
    ("assume_admission_matches_with_different_busy_states", "admission_agrees",
     "left.pending.is_some() == right.pending.is_some(), left_licensed == right_licensed,",
     "left_licensed == right_licensed,"),
)


def check(work):
    rank = runpy.run_path(str(RANK))
    verifier = rank["load"]("v2_serial_schedule", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    root = HERE.parent.parent
    inputs = {
        str(path.relative_to(root)): sha(path)
        for path in (HERE / "check.py", HERE / "serial.rs", RANK, REJECT, rank["BOUNDARY_CHECK"])
    }
    article = work / "serial.rs"
    shutil.copyfile(HERE / article.name, article)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = verifier.strict([*flags, *strict, article], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    rejected = [
        reject(verifier, [*flags, "--verify-root", "--verify-function", target, article],
               work, article, label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    if any(sha(root / path) != digest for path, digest in inputs.items()):
        raise ValueError("serial schedule proof inputs changed during replay")
    return {"verified": count, "article_threads": 1, "strict_flags": strict,
            "rejected": rejected, "toolchain": toolchain, "inputs_sha256": inputs}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-serial-schedule-") as temp:
        print(json.dumps(check(Path(temp)), sort_keys=True, indent=2))
