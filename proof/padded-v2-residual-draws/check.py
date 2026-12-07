"""Verify the original residual draw and exact conditional counts."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-v2-zero-miss-budget"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "draws.rs"
REVIEWED_RUNTIME = {
    "select_units.py": "a3642cb5a7021d1b7ad9b439ff428bb05157b1df29c2332d1ece0e55b4be734d",
    "words.py": "f9f45139652e4e24ea2e6dc2d8d623f7eaf4aa61af730cd83b0b31dcf509eecc",
}


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("residual_draws", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    parent_receipt = PARENT / "evidence.json"
    parent = json.loads(parent_receipt.read_bytes())
    strict = ["--no-cheating", "--compile"]
    if parent["strict_flags"] != strict or parent["verified"] <= 0 or parent["toolchain"] != identity:
        raise ValueError("unqualified finite population theorem")
    budget = PARENT / "budget.rs"
    budget_name = str(budget.relative_to(ROOT))
    pins = {budget_name: parent["inputs_sha256"][budget_name]}
    pins.update({str((HERE / name).relative_to(ROOT)): digest for name, digest in REVIEWED_RUNTIME.items()})
    for path in (SOURCE, Path(__file__).resolve(), parent_receipt,
                 RANK, REJECT, rank["BOUNDARY_CHECK"]):
        pins[str(path.relative_to(ROOT))] = rank["sha"](path)

    def authenticate():
        for name, digest in pins.items():
            if rank["sha"](ROOT / name) != digest:
                raise ValueError(f"changed proof source: {name}")

    authenticate()
    for path in (budget, SOURCE):
        shutil.copyfile(path, work / path.name)
    lib = work / "lib.rs"
    lib.write_text("pub mod budget;\npub mod draws;\n")
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = (
        reject(driver, [*flags, "--verify-only-module", "draws", "--verify-function", "swap_truncate", lib],
               work, work / SOURCE.name, "truncate_without_preserving_last", "swap_truncate",
               "pool.update(at, pool.last()).drop_last()", "pool.drop_last()"),
        reject(driver, [*flags, "--verify-only-module", "draws", "--verify-function", "word_partition", lib],
               work, work / SOURCE.name, "map_rejected_words_into_ranks", "word_partition",
               "if 0 <= word < cutoff(space, modulus) { Some", "if 0 <= word < space { Some"),
    )
    authenticate()
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-residual-draws-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
