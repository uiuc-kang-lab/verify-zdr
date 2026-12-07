"""Verify that replicated model tickets preserve the deterministic stopped ballot."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tempfile


HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
HOST = PROOF / "padded-common-host-envelope"
ADAPTIVE = PROOF / "response-token-budget"
CONTROLS = (
    ("reuse_the_old_packet_state", "each_tape",
     "end(next, policy, tape, row.0,", "end(next, policy, tape, state,"),
    ("discard_the_stopped_history", "each_tape",
     "test(tape, end(next, policy, tape, state, history, depth).1)", "test(tape, history)"),
    ("omit_one_copy_of_the_packet_row", "repeat_agrees",
     "Seq::new(width, |_: int| next(s, h, action))", "Seq::new((width - 1) as nat, |_: int| next(s, h, action))"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law" / "check.py"))
    driver = rank["load"]("deterministic_packet_boundary", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    sha = rank["sha"]
    toolchain = rank["tools_identity"](verus)
    receipt = HOST / "evidence.json"
    pins = json.loads(receipt.read_bytes())["inputs_sha256"]
    for path in (receipt, HERE / "check.py", HERE / "deterministic.rs"):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for path, digest in pins.items():
            if sha(ROOT / path) != digest:
                raise ValueError(f"changed dependency: {path}")

    validate()
    modules = runpy.run_path(str(HOST / "check.py"))["MODULES"]
    sources = [*(ADAPTIVE / (module + ".rs") for module in modules),
               HOST / "envelope.rs", HERE / "deterministic.rs"]
    for source in sources:
        if str(source.relative_to(ROOT)) not in pins:
            raise ValueError(f"unqualified staged input: {source}")
        shutil.copyfile(source, work / source.name)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {module};\n" for module in (*modules, "envelope", "deterministic")))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40",
             "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *mode, lib], work)
    article = work / "deterministic.rs"
    original = article.read_text()
    rejected = []
    for label, function, old, new in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
        article.write_text(original.replace(old, new))
        try:
            args = [*flags, "--verify-only-module", "deterministic", "--verify-function", function, lib]
            code, log = driver.run(args, work)
        finally:
            article.write_text(original)
        failure = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", log, re.M)
        if code != 1 or not failure or re.search(r"resource limit|timed out|internal error|^error\[E", log, re.M | re.I):
            raise ValueError(f"{label}: {log[-6000:]}")
        rejected.append({"mutation": label, "target": function, "error": failure[1]})
    validate()
    return {"verified": verified, "rejected": rejected, "inputs_sha256": pins,
            "toolchain": toolchain, "strict_flags": mode}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-deterministic-packet-tickets-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
