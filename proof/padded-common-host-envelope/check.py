"""Verify the policy-independent conditional system envelope and stopped tape bound."""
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
PARENT = PROOF / "response-token-budget"
MODULES = ("adaptive_law", "horizon", "paired_law", "tape_law", "ticket_pairing")
CONTROLS = (
    ("discard_the_hosts_own_reached_observations", "pending_is_a_reached_observation",
     "policy(tape, host_view(history))", "policy(tape, Seq::empty())"),
    ("keep_acting_after_a_stop", "stop_is_absorbing",
     "|h: History<A, H, E>| host_action(policy, tape, h).is_none()",
     "|_: History<A, H, E>| false"),
    ("treat_a_pending_operation_as_an_unresolved_comparison_row", "pending_is_a_reached_observation",
     "(row.0, Some(Round { action, reply: row.1 }))", "(row.0, None)"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law" / "check.py"))
    driver = rank["load"]("common_host_boundary", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolchain = rank["tools_identity"](verus)
    sha = rank["sha"]
    pred = PARENT / "adaptive-evidence.json"
    previous = json.loads(pred.read_bytes())["source_sha256"]
    pins = {
        str(path.relative_to(ROOT)): sha(path)
        for path in (HERE / "check.py", HERE / "envelope.rs", pred)
    }
    for module in MODULES:
        path = PARENT / (module + ".rs")
        if sha(path) != previous[path.name]:
            raise ValueError(f"changed predecessor: {path}")
        pins[str(path.relative_to(ROOT))] = previous[path.name]
        shutil.copyfile(path, work / path.name)
    envelope = work / "envelope.rs"
    shutil.copyfile(HERE / envelope.name, envelope)
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {module};\n" for module in (*MODULES, "envelope")))
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "40",
             "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *mode, lib], work)
    original = envelope.read_text()
    rejected = []
    for label, function, old, new in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
        envelope.write_text(original.replace(old, new))
        try:
            args = [*flags, "--verify-only-module", "envelope", "--verify-function", function, lib]
            code, log = driver.run(args, work)
        finally:
            envelope.write_text(original)
        failure = re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)", log, re.M)
        if code != 1 or not failure or re.search(r"resource limit|timed out|internal error|^error\[E", log, re.I | re.M):
            raise ValueError(f"{label}: {log[-6000:]}")
        rejected.append({"mutation": label, "target": function, "error": failure[1]})
    for path, digest in pins.items():
        if sha(ROOT / path) != digest:
            raise ValueError(f"changed dependency: {path}")
    return {"verified": verified, "strict_flags": mode, "rejected": rejected,
            "inputs_sha256": pins, "toolchain": toolchain}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-common-host-envelope-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
