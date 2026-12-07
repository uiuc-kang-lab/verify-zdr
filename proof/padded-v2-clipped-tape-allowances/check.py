"""Replay clipping and the original V2 tape-law averaging theorem."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PARENT = PROOF / "padded-scored-host-tape-mixture/evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("clipped_tapes", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    parent = json.loads(PARENT.read_bytes())
    strict = ["--no-cheating", "--compile"]
    if parent["strict_flags"] != strict or parent["verified"] <= 0 or parent["toolchain"] != identity:
        raise ValueError("unqualified tape-law theorem")
    article = HERE / "clipped.rs"
    sources = [PROOF / "response-token-budget/adaptive_law.rs",
               PROOF / "padded-scored-host-tape-mixture/mixture.rs", article]
    pins = {str(p.relative_to(ROOT)): parent["inputs_sha256"][str(p.relative_to(ROOT))] for p in sources[:-1]}
    for p in (article, Path(__file__).resolve(), PARENT, RANK, REJECT, rank["BOUNDARY_CHECK"]):
        pins[str(p.relative_to(ROOT))] = rank["sha"](p)

    def authenticate():
        for name, digest in pins.items():
            if rank["sha"](ROOT / name) != digest:
                raise ValueError(f"changed proof source: {name}")

    authenticate()
    for p in sources:
        shutil.copyfile(p, work / p.name)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {p.stem};\n" for p in sources))
    flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    control = reject(driver, [*flags, "--verify-only-module", "clipped", "--verify-function", "clip_row", lib],
                     work, work / article.name, "discard_an_over_one_allowance", "clip_row",
                     "else { d }, ..r", "else { 0 }, ..r")
    authenticate()
    return {"verified": count, "rejected": [control], "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="clipped-tape-allowances-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
