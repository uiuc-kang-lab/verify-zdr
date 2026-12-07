"""Verify a fixed streaming controller against the original V2 request cut."""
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
REQUEST = PROOF / "padded-causal-prompt-request"
RANK = PROOF / "padded-rank-joint-law/check.py"
PROMPT = PROOF / "padded-prompt-acceptance/check.py"
SOURCE = HERE / "controller.rs"
INGRESS = HERE / "ingress.rs"
CONTROLS = (
    ("controller", "start", "allocate_two_public_seats",
     "cells.push(gate::Gate::Processing);",
     "cells.push(gate::Gate::Processing);\n        cells.push(gate::Gate::Processing);"),
    ("controller", "feed", "ignore_the_next_typed_row",
     "history::apply(&mut self.cells,row)", "gate::Decision::Wait"),
    ("controller", "completed_refusal_is_only_the_false_move", "turn_a_refusal_into_a_request_packet",
     "slot_move(slots,session)", "slot_move(seq![gate::Gate::Ready(true)],session)"),
    ("streaming_ingress", "consume", "accept_an_unenrolled_notice_address",
     "if self.active && notice_address == self.address {", "if self.active {"),
)


def check(work, boundary, roster, focus, compiled_library=None):
    rank = runpy.run_path(str(RANK))
    driver = rank["load"]("streaming_prompt_boundary", rank["BOUNDARY_CHECK"])
    native = rank["load"]("streaming_prompt_roster", rank["ROSTER_BUILD"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    identity = rank["tools_identity"](verus)
    receipt = REQUEST / "evidence.json"
    prior = json.loads(receipt.read_bytes())
    if prior["toolchain"] != identity:
        raise ValueError("wrong verifier identity for the original request theorem")
    pins = dict(prior["inputs_sha256"])

    def pin(path):
        name = str(path.relative_to(ROOT))
        digest = sha(path)
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting proof input: {name}")

    for path in (receipt, HERE / "check.py", SOURCE, INGRESS, REQUEST / "check.py", RANK, PROMPT):
        pin(path)
    exports = {p.name: sha(p) for root in (boundary, roster) for p in root.iterdir()
               if p.is_file() and p.suffix in (".vir", ".rlib")}
    if exports != prior["exports_sha256"]:
        raise ValueError("warm exports differ from the qualified original request inputs")

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed proof input: {name}")
        for root in (boundary, roster):
            for p in root.iterdir():
                if p.is_file() and p.suffix in (".vir", ".rlib") and sha(p) != exports[p.name]:
                    raise ValueError(f"changed export: {p.name}")

    validate()
    article = work / "article"
    article.mkdir()
    with native.checkout_reads() as reads:
        lib, sources = runpy.run_path(str(REQUEST / "check.py"))["stage"](article, native)
    for path in [*sources, *reads]:
        if path.is_file():
            pin(path)
    staged = {"controller": lib.with_name(SOURCE.name), "streaming_ingress": lib.with_name(INGRESS.name)}
    shutil.copyfile(SOURCE, staged["controller"])
    shutil.copyfile(INGRESS, staged["streaming_ingress"])
    with lib.open("a") as root:
        root.write("pub mod controller;\n")
        root.write('#[path = "ingress.rs"] pub mod streaming_ingress;\n')
    flags = rank["flags"](verus, boundary, roster)
    if focus:
        logs = []
        for module in staged:
            code, output = driver.run([*flags, "--verify-only-module", module, lib], article)
            if code:
                raise ValueError(output[-20000:])
            logs.append(output.strip())
        validate()
        return "\n".join(logs)

    reject = runpy.run_path(str(PROMPT))["require_rejection"]
    rejected = [
        reject(driver, [*flags, "--verify-only-module", module, "--verify-function", function, lib],
               article, staged[module], label, function, old, new)
        for module, function, label, old, new in CONTROLS
    ]
    strict = ["--no-cheating", "--compile"]
    output = [] if compiled_library is None else ["-o", str(compiled_library)]
    count = driver.strict([*flags, *strict, *output, lib], article)
    validate()
    return {"verified": count, "rejected": rejected, "strict_flags": strict,
            "article_threads": 1, "toolchain": identity, "inputs_sha256": pins, "exports_sha256": exports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boundary", type=Path)
    parser.add_argument("roster", type=Path)
    parser.add_argument("--focus", action="store_true")
    parser.add_argument("--compiled-library", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="padded-v2-streaming-prompt-controller-") as work:
        library = args.compiled_library
        result = check(Path(work), args.boundary.resolve(), args.roster.resolve(), args.focus,
                       None if library is None else library.resolve())
        print(result if args.focus else json.dumps(result, sort_keys=True, indent=2))
