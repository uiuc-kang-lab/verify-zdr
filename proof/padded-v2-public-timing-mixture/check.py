"""Verify the exact public timing mixture and its endpoint lower bound."""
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
SOURCE = HERE / "mixture.rs"
CONTROLS = (
    ("replace_midpoint_with_lower_endpoint", "midpoint_controls_every_test",
     "2 * votes(mass,actual,fast,slow,test) as int - votes(2*mass,low+high,fast,slow,test) as int",
     "2 * votes(mass,actual,fast,slow,test) as int - votes(2*mass,2*low,fast,slow,test) as int"),
    ("always_charge_the_same_endpoint", "endpoint_lower_bound",
     "        &&& -2 * left >= span || 2 * right >= span",
     "        &&& -2 * left >= span"),
    ("include_the_rank_at_the_fast_threshold", "public_rank_realizes_midpoint",
     "    if rank < low + high { fast } else { slow }",
     "    if rank <= low + high { fast } else { slow }"),
)


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("public_timing_mixture", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {str(path.relative_to(ROOT)): rank["sha"](path)
            for path in (SOURCE, Path(__file__).resolve(), RANK, REJECT, rank["BOUNDARY_CHECK"])}
    with tempfile.TemporaryDirectory(prefix="v2-public-timing-mixture-") as temp:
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
