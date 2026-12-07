"""Qualify the first upstream response-header observations in the native archives."""
import json
import os
from pathlib import Path
import runpy
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
NATIVE = PROOF / "padded-x86-nitro"
TIMING = PROOF / "padded-reply-bracket-agreement/evidence.json"
CAPTURE = PROOF / "padded-native-v2-event-brackets/evidence.json"
sys.path[:0] = [str(PROOF / "padded-successor-nitro"), str(ROOT / "tee/release")]
import observer_tcp_returns
import replay_returns

CASES = ("native-client-session", "native-client-repeat", "native-completion-session")
CONTROLS = (
    ("drop_the_observed_clock", "sample: h.after,", "sample: 0,"),
    ("credit_unforwarded_bytes_as_already_forwarded", "forwarded: 0,", "forwarded: 4,"),
)


def read_header(name, expected_launch):
    directory = NATIVE / name
    trace = json.loads((directory / "socket-returns.json").read_bytes())
    frames = replay_returns.frames((directory / "public-frames.bin").read_bytes())
    checked = observer_tcp_returns.replay(trace, frames)
    if json.loads((directory / "launch.json").read_bytes())["EnclaveID"] != expected_launch:
        raise ValueError("different qualified native launch")
    ordinal = 0
    for phase in checked["phases"]:
        if phase["phase"] == "response":
            break
        ordinal += sum(len(phase[key]) for key in
                       ("header_recv_returns", "payload_recv_returns", "frame_send_returns"))
    leg, method, demand, size, before, after = trace["calls"][ordinal]
    header = bytes.fromhex(frames[5]["wire_hex"])[:4]
    payload = int.from_bytes(header, "big")
    if ((leg, method, demand, size) != ("upstream_relay", "recv", 4, 4)
            or phase["header_recv_returns"] != [4] or payload != 61470):
        raise ValueError("different first upstream padded response receive")
    return dict(archive=name, ordinal=ordinal, observed_clock_bracket_ns=[before, after],
                header=header.hex(), next_demand=payload, forwarded=0)


def generate(rows):
    calls = []
    for index, row in enumerate(rows):
        before, after = row["observed_clock_bracket_ns"]
        bytes_term = ", ".join(f"{b}u8" for b in bytes.fromhex(row["header"]))
        calls.append(
            f"let h{index} = Head {{ address: 0, ordinal: {row['ordinal']}, before: {before}, "
            f"after: {after}, bytes: seq![{bytes_term}], payload: {row['next_demand']} }};"
        )
        calls.append(f"assert(valid(h{index}));")
        calls.append(f"observed_row(h{index}, h{index}.before);")
        calls.append(f"observed_pair(h{index}, h{index}, h{index}.before, h{index}.after);")
        calls.append(f"qualified_poll(h{index}, h{index}, h{index}.before, h{index}.after);")
        calls.append(f"assert(timing::credit(Some(fact(h{index}, h{index}, h{index}.before, h{index}.after, true))));")
    for left in range(len(rows)):
        for right in range(left + 1, len(rows)):
            calls.append(f"observed_pair(h{left}, h{right}, h{left}.before, h{right}.after);")
            calls.append(
                f"assert(!timing::credit(Some(fact(h{left}, h{right}, h{left}.before, h{right}.after, true))));"
            )
    return ("use vstd::prelude::*;\nuse crate::{observer::*, agreement as timing};\n"
            + "verus! { proof fn native_vectors() {\n" + "\n".join(calls) + "\n} }\n")


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("native_response_driver", rank["BOUNDARY_CHECK"])
    guard = PROOF / "padded-prompt-acceptance/check.py"
    reject = runpy.run_path(str(guard))["require_rejection"]
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    proofs = json.loads(TIMING.read_bytes())["inputs_sha256"]
    capture = json.loads(CAPTURE.read_bytes())
    pins = dict(proofs)
    for name, digest in capture["inputs_sha256"].items():
        if pins.setdefault(name, digest) != digest:
            raise ValueError(f"conflicting input pin: {name}")
    for path in (TIMING, CAPTURE, HERE / "observer.rs", Path(__file__).resolve()):
        pins[str(path.relative_to(ROOT))] = sha(path)

    def validate():
        for name, digest in pins.items():
            if sha(ROOT / name) != digest:
                raise ValueError(f"changed input: {name}")

    validate()
    rows = [read_header(name, row["launch"]) for name, row in zip(CASES, capture["runs"], strict=True)]
    modules = [ROOT / name for name in sorted(proofs) if name.endswith(".rs")] + [HERE / "observer.rs"]
    for path in modules:
        shutil.copyfile(path, work / path.name)
    (work / "native_vectors.rs").write_text(generate(rows))
    lib = work / "lib.rs"
    lib.write_text("".join(f"pub mod {path.stem};\n" for path in modules) + "mod native_vectors;\n")
    flags = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
             "--rlimit", "40", "--triggers-mode", "silent"]
    mode = ["--no-cheating", "--compile"]
    count = driver.strict([*flags, *mode, lib], work)
    target = "observed_row"
    focus = [*flags, "--verify-only-module", "observer", "--verify-function", target, lib]
    rejected = [reject(driver, focus, work, work / "observer.rs", label, target, old, new)
                for label, old, new in CONTROLS]
    validate()
    return dict(verified=count, rejected=rejected, strict_flags=mode, toolchain=toolkit, rows=rows,
                inputs_sha256=pins, qualified_cut="sample after first upstream response-header receive",
                live_coverage=False)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-native-response-certificate-") as directory:
        print(json.dumps(check(Path(directory)), indent=2, sort_keys=True))
