"""Replay the original optional-ticket adaptive timing mixture bound."""
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
RANK = PROOF / "padded-rank-joint-law/check.py"
REJECT = PROOF / "padded-prompt-acceptance/check.py"
SUPPORT = PROOF / "padded-supported-reply-envelope"
MIDPOINT = PROOF / "padded-v2-public-timing-mixture"
SILENT = PROOF / "padded-v2-silent-stop-law"
SOURCE = HERE / "adaptive_mixture.rs"
CONTROLS = (
    ("include_the_boundary_rank_in_ideal_fast", "action_overlap",
     "    rank < threshold\n", "    rank <= threshold\n"),
    ("ignore_marked_exceptions_at_an_optional_cut", "action_overlap",
     "    &&& exceptions(marked) <= extra\n", ""),
)


def check(work):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("adaptive_mixture", rank["BOUNDARY_CHECK"])
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    strict = ["--no-cheating", "--compile"]
    modules = (
        *(PROOF / "response-token-budget" / f"{stem}.rs" for stem in
          ("adaptive_law", "horizon", "tape_law", "ticket_pairing", "paired_law")),
        PROOF / "padded-common-host-envelope/envelope.rs",
        SUPPORT / "supported.rs", MIDPOINT / "mixture.rs", SOURCE,
    )
    original_world = SILENT / "silent_stop.rs"
    upstream = {str(p.relative_to(ROOT)) for p in (*modules[:-1], original_world)}
    pins = {}
    for parent in (SUPPORT, MIDPOINT, SILENT):
        receipt = parent / "evidence.json"
        data = json.loads(receipt.read_bytes())
        if data["toolchain"] != identity or data["strict_flags"] != strict:
            raise ValueError(f"unqualified dependency {parent.name}")
        for name, digest in data["inputs_sha256"].items():
            if name in upstream and pins.setdefault(name, digest) != digest:
                raise ValueError(f"conflicting input pin for {name}")
        pins[str(receipt.relative_to(ROOT))] = sha(receipt)
    if not upstream.issubset(pins):
        raise ValueError("missing dependency pin")
    for path in (SOURCE, HERE / "check.py", RANK, REJECT, rank["BOUNDARY_CHECK"]):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def authenticate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input {name}")

    authenticate()
    start, end = "pub type Table<", "#[verifier::reject_recursive_types(S)]"
    original = original_world.read_text()
    if original.count(start) != 1 or original.count(end) != 1:
        raise ValueError("changed anchors for the original optional world")
    (work / "silent_stop.rs").write_text(
        "use crate::{adaptive_law as law, envelope as host};\nuse vstd::prelude::*;\nverus! {\n"
        + original[original.index(start):original.index(end)] + "}\n"
    )
    lib = work / "lib.rs"
    lib.write_text("pub mod silent_stop;\n" + "".join(f"pub mod {p.stem};\n" for p in modules))
    for path in modules:
        shutil.copyfile(path, work / path.name)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
    count = driver.strict([*flags, *strict, lib], work)
    reject = runpy.run_path(str(REJECT))["require_rejection"]
    controls = [reject(driver, [*flags, "--verify-only-module", SOURCE.stem, "--verify-function", target, lib],
                       work, work / SOURCE.name, label, target, old, new)
                for label, target, old, new in CONTROLS]
    authenticate()
    return {"verified": count, "rejected": controls, "strict_flags": strict,
            "toolchain": identity, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-adaptive-mixture-") as tmp:
        print(json.dumps(check(Path(tmp)), indent=2, sort_keys=True))
