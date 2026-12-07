"""Replay the typed prompt journal and stock request refinement together."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
PROMPT = PROOF / "padded-prompt-acceptance"
HISTORY = PROOF / "padded-causal-prompt-history"
SOURCE = HERE / "request.rs"
CONTROLS = (
    ("replace_the_reached_journal_with_an_empty_one", "at_predecessor",
     "history::lookup(seats, prior) }", "history::lookup::<Original>(seats, seq![]) }"),
    ("consult_the_journal_on_an_unmatched_raw_prefix", "mismatched_prefix_has_no_slots",
     "if h == projected(prior)", "if true"),
)


def stage(work, native):
    stage_prompt = runpy.run_path(str(PROMPT / "check.py"))["stage"]
    lib, inputs = stage_prompt(work, native)
    with lib.open("a") as root:
        root.write("pub use self::prompt_gate as gate;\npub mod prompt_history;\npub mod causal_request;\n")
    shutil.copyfile(HISTORY / "history.rs", lib.with_name("prompt_history.rs"))
    shutil.copyfile(SOURCE, lib.with_name("causal_request.rs"))
    return lib, [*inputs, HISTORY / "history.rs", SOURCE]


def check(work, focus=None, prepared=None):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("causal_prompt_driver", rank["BOUNDARY_CHECK"])
    native = rank["load"]("causal_prompt_roster", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    article = work / "article"
    article.mkdir()
    if focus is not None:
        boundary, roster = map(Path, focus)
        lib, _ = stage(article, native)
        flags = rank["flags"](verus, boundary, roster)
        code, output = driver.run([*flags, "--verify-only-module", "causal_request", lib], article)
        if code:
            raise ValueError(output[-14000:])
        return output.strip()

    guard = PROMPT / "check.py"
    reject = runpy.run_path(str(guard))["require_rejection"]
    identity = rank["tools_identity"](verus)
    if prepared is None:
        boundary, count = driver.boundary(work, verus)
        roster, closure = native.exports(work, boundary, verus)
    else:
        boundary, roster, count, closure = prepared
    exports = {path: sha(path) for root in (boundary, roster) for path in root.iterdir()
               if path.is_file() and path.suffix in (".vir", ".rlib")}
    with native.checkout_reads() as reads:
        lib, sources = stage(article, native)

    pins = dict(closure["inputs_sha256"])

    def pin(name, digest):
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")

    for directory in (PROMPT, HISTORY):
        receipt = directory / "evidence.json"
        for name, digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            pin(name, digest)
        pin(str(receipt.relative_to(ROOT)), sha(receipt))
    for path in [*sources, *reads, Path(__file__).resolve(), guard]:
        if path.is_file():
            pin(str(path.relative_to(ROOT)), sha(path))

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")
        for path, digest in exports.items():
            if sha(path) != digest:
                raise ValueError(f"changed proof export: {path.name}")

    validate()
    flags = rank["flags"](verus, boundary, roster)
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *mode, lib], article)
    controls = [
        reject(driver, [*flags, "--verify-only-module", "causal_request", "--verify-function", target, lib],
               article, lib.with_name("causal_request.rs"), label, target, old, new)
        for label, target, old, new in CONTROLS
    ]
    validate()
    return dict(verified=dict(boundary=count, **closure["verified"], causal_request=verified),
                strict_flags=mode, toolchain=identity, inputs_sha256=pins, rejected=controls,
                exports_sha256={path.name: digest for path, digest in exports.items()})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--focus", nargs=2, metavar=("BOUNDARY", "ROSTER"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-causal-prompt-request-") as directory:
        print(json.dumps(check(Path(directory), args.focus), indent=2, sort_keys=True))
