"""Check the joint zero-miss rule and its exact illustrative sample count."""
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


def check():
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("zero_miss_budget", rank["BOUNDARY_CHECK"])
    verifier = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verifier)
    source = HERE / "budget.rs"
    pins = {str(path.relative_to(ROOT)): rank["sha"](path) for path in (source, Path(__file__).resolve(), RANK, REJECT)}
    with tempfile.TemporaryDirectory(prefix="v2-zero-miss-") as stage:
        work = Path(stage)
        article = work / source.name
        shutil.copyfile(source, article)
        flags = [verifier, "--edition=2021", "--crate-type", "lib", "--num-threads", "1"]
        reject = runpy.run_path(str(REJECT))["require_rejection"]
        controls = (reject(driver, [*flags, "--verify-root", "--verify-function", "false_approval", article],
                           work, article, "claim_strict_improvement_at_equality", "false_approval",
                           "ensures accepted*power(b,n) <=", "ensures accepted*power(b,n) <"),
                    reject(driver, [*flags, "--verify-root", "--verify-function",
                                    "finite_population_false_approval", article], work, article,
                           "ignore_the_without_replacement_sampling_premise", "finite_population_false_approval",
                           "    requires k <= m, draws <= m, pass(0) > 0, accepted <= pass(draws),\n"
                           "        forall|i:nat| i < draws ==> #[trigger] pass(i+1)*remaining(m,i) <= pass(i)*remaining(k,i),\n",
                           "    requires k <= m, draws <= m, pass(0) > 0, accepted <= pass(draws),\n"))
        strict = ["--no-cheating", "--compile"]
        count = driver.strict([*flags, *strict, article], work)
    n = 301803
    # Compare (65535/65536)^n to 1/100 by exact integer arithmetic.
    last_failure = 100 * 65535 ** (n - 1)
    last_total = 1 << (16 * (n - 1))
    if not (last_failure > last_total and last_failure * 65535 <= last_total * 65536):
        raise ValueError("sample count is not the first to meet the one-percent bound")
    population = 65536
    previous, draws = 58981, 58982
    denominator = population * (population - 1)
    # Worst over-budget finite population contains exactly two flagged units.
    previous_numerator = (population - previous) * (population - previous - 1)
    numerator = (population - draws) * (population - draws - 1)
    if not (100 * numerator <= denominator < 100 * previous_numerator):
        raise ValueError("finite sample count is not the first to meet the one-percent bound")
    for name, digest in pins.items():
        if rank["sha"](ROOT / name) != digest:
            raise ValueError(f"proof input changed: {name}")
    return {"verified": count, "strict_flags": strict, "rejected": controls,
            "inputs_sha256": pins, "toolchain": identity, "draws_per_stratum": n,
            "charge_budget": "1/65536", "false_joint_approval_upper": "1/100",
            "without_replacement": {"population": population, "least_over_budget_bad_units": 2,
                                    "draws_per_stratum": draws, "adjacent_numerators": [previous_numerator, numerator],
                                    "denominator": denominator}}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
