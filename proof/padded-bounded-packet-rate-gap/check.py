"""Strictly check the packet-rate discrepancy bound and its weighted charge."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
COMPOSITION = PROOF / "padded-host-envelope-composition/evidence.json"
SUPPORTED = PROOF / "padded-supported-reply-envelope/evidence.json"
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("bounded_packet_rate_driver", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    identity = rank["tools_identity"](verus)
    composition = json.loads(COMPOSITION.read_bytes())
    pins = dict(composition["inputs_sha256"])
    supported = json.loads(SUPPORTED.read_bytes())
    for name, digest in supported["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting predecessor pin: {name}")
    for path in (COMPOSITION, SUPPORTED, RANK, REJECT, HERE / "check.py", HERE / "gap.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")

    authenticate()
    modules = [ROOT / name for name in sorted(supported["inputs_sha256"]) if name.endswith(".rs")]
    modules += [COMPOSITION.with_name("composition.rs"), HERE / "gap.rs"]
    for source in modules:
        shutil.copyfile(source, work / source.name)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {source.stem};\n" for source in modules))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *strict, lib], work)
    rejected = [
        reject(driver, [*flags, "--verify-only-module", "gap", "--verify-function", target, lib],
               work, work / "gap.rs", label, target, old, new)
        for label, target, old, new in (
            ("drop_real_rate_slack", "different_masses", "(slack_real * b.total + slack_ideal * a.total)",
             "(slack_ideal * a.total)"),
            ("drop_ideal_rate_slack", "different_masses", "(slack_real * b.total + slack_ideal * a.total)",
             "(slack_real * b.total)"),
            ("discard_unresolved_mass", "weighted_gap", "if b.resolved { 0 } else { b.mass }", "0"),
        )
    ]
    authenticate()
    return dict(verified=count, strict_flags=strict, toolchain=identity, rejected=rejected, inputs_sha256=pins)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-bounded-packet-rate-gap-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
