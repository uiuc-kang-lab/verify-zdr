"""Replay deterministic full-history equality and its weighted packet bound."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "full_history.rs"
CONTROLS = (
    ("replace_full_journal_equality_with_public_projection", "terminal_history",
     "        &&& l.journal == r.journal\n",
     "        &&& view(l.journal) == view(r.journal)\n"),
    ("credit_an_omitted_transition", "terminal_history",
     "        _ => false,\n    }\n}\n\npub open spec fn closed",
     "        _ => true,\n    }\n}\n\npub open spec fn closed"),
    ("credit_one_silent_stop_against_a_return", "terminal_history",
     "                (Result::Silent,Result::Silent) => true,\n",
     "                (Result::Silent,Result::Silent) | (Result::Silent,Result::Returned(_)) => true,\n"),
    ("omit_the_original_uncovered_mass", "weighted_disagreement",
     "<= weight(rows,|x| !credited(x)),", "<= 0,"),
)


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("full_history_packet_bound", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {str(path.relative_to(ROOT)): rank["sha"](path)
            for path in (SOURCE, Path(__file__).resolve(), RANK, REJECT)}
    with tempfile.TemporaryDirectory(prefix="v2-full-history-packet-bound-") as temp:
        work = Path(temp)
        article = work / SOURCE.name
        shutil.copyfile(SOURCE, article)
        flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1"]
        reject = runpy.run_path(str(REJECT))["require_rejection"]
        rejected = [reject(driver, [*flags, "--verify-root", "--verify-function", method, article],
                           work, article, name, method, old, new)
                    for name, method, old, new in CONTROLS]
        strict = ["--no-cheating", "--compile"]
        count = driver.strict([*flags, *strict, article], work)
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"proof input changed: {name}")
    return {"verified": count, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "inputs_sha256": pins, "toolchain": identity}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
