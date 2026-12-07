"""Strictly replay the joined V2 prompt and private completion history."""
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
RECEIPT = PROOF / "padded-client-completion-event"
CONTROLS = (
    ("accept_unselected_callbacks", "apply",
     "if event.session < state.requests.len() && state.requests[event.session] {",
     "if event.session < state.requests.len() {"),
    ("let_rejected_prompt_enable_response", "apply",
     "if let gate::Decision::Request(session, true) = request {",
     "if let gate::Decision::Request(session, _) = request {"),
    ("project_private_callback_as_public_cut", "public_replay",
     "Action::Prompt(input) => prior.push(input),\n            _ => prior,",
     "Action::Prompt(input) => prior.push(input),\n"
     "            _ => prior.push(gate::Stimulus::Select(0)),"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("history_driver", rank["BOUNDARY_CHECK"])
    require_rejection = runpy.run_path(str(PROMPT / "check.py"))["require_rejection"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    files = {PROMPT / "gate.rs": "gate", RECEIPT / "event.rs": "receipt", HERE / "history.rs": "history"}
    pins = {}

    def pin(path, digest):
        name = str(path.relative_to(ROOT))
        if pins.setdefault(name, digest) != digest or sha(path) != digest:
            raise ValueError(f"changed proof input: {name}")

    for directory in (PROMPT, RECEIPT, PROOF / "padded-x86-nitro"):
        receipt = directory / ("prompt-acceptance-cut-evidence.json" if directory.name == "padded-x86-nitro"
                               else "evidence.json")
        pin(receipt, sha(receipt))
        for name, digest in json.loads(receipt.read_bytes())["inputs_sha256"].items():
            pin(ROOT / name, digest)
    for source, module in files.items():
        pin(source, sha(source))
        shutil.copyfile(source, work / f"{module}.rs")
    pin(Path(__file__).resolve(), sha(Path(__file__).resolve()))

    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {module};\n" for module in files.values()))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "30", "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *mode, lib], work)
    rejected = [
        require_rejection(driver, [*flags, "--verify-only-module", "history", "--verify-function", function, lib],
                          work, work / "history.rs", label, f"history::{function}", old, new)
        for label, function, old, new in CONTROLS
    ]
    for name, digest in pins.items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"proof input changed during replay: {name}")
    return dict(verified=verified, rejected=rejected, strict_flags=mode, toolchain=identity, inputs_sha256=pins)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-client-event-history-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
