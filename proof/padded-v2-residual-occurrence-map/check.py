"""Check the prefix-range bijection and the residual selector's lookup convention."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RANK = HERE.parent / "padded-rank-joint-law/check.py"
REJECT = HERE.parent / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "occurrences.rs"
SELECTOR = HERE.parent / "padded-v2-residual-draws/select_units.py"
SELECTOR_TEST = SELECTOR.with_name("test_select_units.py")
PLANNER = HERE.parent / "padded-v2-residual-sampling/plan.py"
CONTROLS = (
    ("include_classified_occurrence_weight", "rank_locates_unit",
     "    if occurrence.class is Residual { occurrence.weight } else { 0 }",
     "    occurrence.weight"),
    ("retain_zero_weight_starts", "retained_origin",
     "        if residual(rows[i as int]) > 0 { old.push(entry(rows,i)) } else { old }",
     "        if rows[i as int].class is Residual { old.push(entry(rows,i)) } else { old }"),
    ("exclude_the_first_rank_of_each_occurrence", "rank_locates_unit",
     "        if rank >= start { (i,(rank-start) as nat) } else { locate(rows,i,rank) }",
     "        if rank > start { (i,(rank-start) as nat) } else { locate(rows,i,rank) }"),
)


def selector_control(work):
    for source in (SELECTOR, SELECTOR_TEST, PLANNER):
        destination = work / source.relative_to(HERE.parent)
        destination.parent.mkdir(exist_ok=True)
        shutil.copyfile(source, destination)
    test = work / SELECTOR_TEST.relative_to(HERE.parent)
    base = subprocess.run([sys.executable, "-B", test], capture_output=True, text=True, check=True)
    selector = work / SELECTOR.relative_to(HERE.parent)
    original = selector.read_text()
    old = "from bisect import bisect_right"
    if original.count(old) != 1:
        raise ValueError("residual selector mutation anchor changed")
    selector.write_text(original.replace(old, "from bisect import bisect_left as bisect_right"))
    target = "SelectUnitsTest.test_distinguishes_duplicate_occurrences_and_skips_zero_weight"
    rejected = subprocess.run([sys.executable, "-B", test, target], capture_output=True, text=True)
    if (rejected.returncode != 1 or "AssertionError" not in rejected.stderr
            or "FAIL: test_distinguishes_duplicate_occurrences_and_skips_zero_weight" not in rejected.stderr):
        raise ValueError(f"Python left-bisect control did not fail its lookup assertion: {rejected.stderr}")
    test_count = int(next(line for line in base.stderr.splitlines() if line.startswith("Ran ")).split()[1])
    return {"tests": test_count,
            "rejected": {"mutation": "use_left_bisect", "target": target}}


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("residual_occurrence_map", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    pins = {str(path.relative_to(ROOT)): rank["sha"](path)
            for path in (SOURCE, Path(__file__).resolve(), RANK, REJECT, SELECTOR, SELECTOR_TEST, PLANNER)}
    with tempfile.TemporaryDirectory(prefix="v2-residual-occurrence-map-") as temp:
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
        tested_selector = selector_control(work)
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"proof input changed: {name}")
    return {"verified": count, "strict_flags": strict, "rejected": rejected, "article_threads": 1,
            "inputs_sha256": pins, "toolchain": identity, "selector_control": tested_selector}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
