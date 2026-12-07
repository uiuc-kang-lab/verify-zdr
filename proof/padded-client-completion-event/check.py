"""Strictly verify the private client completion event and its separation from receipt and output."""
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
NATIVE = PROOF / "padded-x86-nitro"
DELIVERY = PROOF / "padded-delivery-receipt"
CONTROLS = (
    ("complete_when_the_local_write_fails", "apply", "if wrote {", "if true {"),
    ("turn_a_local_completion_into_service_confirmation", "apply",
     "out.completion = Some(ClientCompletion { session });",
     "out.completion = Some(ClientCompletion { session }); state.service = Service::Confirmed;"),
    ("count_incomplete_output_as_private_delivery", "apply",
     "if recipient_authorized && output_completed && !state.delivered {",
     "if recipient_authorized && !state.delivered {"),
    ("ignore_the_last_receipt_digest_byte", "service_read", "while i < 32", "while i < 31"),
)


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law" / "check.py"))
    driver = rank["load"]("completion_event_boundary", rank["BOUNDARY_CHECK"])
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    identity = rank["tools_identity"](verus)
    sha = rank["sha"]
    delivery = DELIVERY / "evidence.json"
    confirmation = NATIVE / "receipt-confirm-evidence.json"
    output = NATIVE / "native-client-output.json"
    completion_cut = PROOF / "padded-client-completion-native" / "evidence.json"
    pins = {
        str(path.relative_to(ROOT)): sha(path)
        for path in (HERE / "check.py", HERE / "event.rs", delivery, confirmation, output, completion_cut)
    }

    def pin(path, expected):
        if sha(path) != expected:
            raise ValueError(f"changed predecessor: {path}")
        pins[str(path.relative_to(ROOT))] = expected

    source = DELIVERY / "receipt.rs"
    pin(source, json.loads(delivery.read_bytes())["inputs_sha256"][str(source.relative_to(ROOT))])
    published = json.loads(confirmation.read_bytes())
    pin(NATIVE / "receipt_confirm.py", published["inputs_sha256"]["receipt_confirm.py"])
    stdout = json.loads(output.read_bytes())
    pin(NATIVE / "native_client_output.py", stdout["checker_sha256"])
    cut = json.loads(completion_cut.read_bytes())
    if cut["client_sha256"] != stdout["client_sha256"] or cut["receipt_bytes"] != 36:
        raise ValueError("native completion cut uses a different client or receipt width")
    for name, digest in cut["inputs_sha256"].items():
        pin(ROOT / name, digest)

    event = work / "event.rs"
    shutil.copyfile(HERE / event.name, event)
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1", "--rlimit", "30",
             "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    verified = driver.strict([*flags, *mode, event], work)
    controls = []
    original = event.read_text()
    for label, function, old, new in CONTROLS:
        if original.count(old) != 1:
            raise ValueError(f"changed mutation anchor: {label}")
        event.write_text(original.replace(old, new))
        try:
            args = [*flags, "--verify-root", "--verify-function", function, event]
            code, log = driver.run(args, work)
        finally:
            event.write_text(original)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)", log, re.M)
        if code != 1 or not failure or re.search(r"resource limit|timed out|internal error|^error\[E", log, re.M | re.I):
            raise ValueError(f"{label}: {log[-6000:]}")
        controls.append({"mutation": label, "target": function, "error": failure[1]})
    for name, expected in pins.items():
        if sha(ROOT / name) != expected:
            raise ValueError(f"changed dependency during replay: {name}")
    return {
        "verified": verified,
        "rejected": controls,
        "strict_flags": mode,
        "inputs_sha256": pins,
        "toolchain": identity,
        "native_completion_edge": cut["completion_edge"],
        "profile": {"client_sha256": stdout["client_sha256"], "service_sha256": published["service_sha256"]},
    }


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="client-completion-event-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
