"""Derive causal client event windows from the qualified native capture."""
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
sys.path[:0] = [str(PROOF / "padded-successor-nitro"), str(ROOT / "tee/release")]
import observer_tcp_returns
import replay_returns


def windows(archive, run, pin, qualified_exit):
    for name, digest in run["archive_sha256"].items():
        pin(archive / name, digest)
    raw = json.loads((archive / "socket-returns.json").read_bytes())
    frames = replay_returns.frames((archive / "public-frames.bin").read_bytes())
    checked = observer_tcp_returns.replay(raw, frames)
    if (checked["total_calls"] != run["tcp_returns"]
            or checked["calls_and_public_bytes_sha256"] != raw["calls_and_public_bytes_sha256"]):
        raise ValueError("different qualified returned-call history")
    positions = {}
    offset = 0
    for phase in checked["phases"]:
        start = offset
        sends = len(phase["header_recv_returns"]) + len(phase["payload_recv_returns"])
        offset += sends + len(phase["frame_send_returns"])
        positions[phase["phase"]] = (start, offset - 1)
    calls = raw["calls"]
    if offset + 1 != len(calls):
        raise ValueError("expected the final post-exit EOF probe")
    _, last_second_write = positions["second"]
    first_request_read, _ = positions["request"]
    _, last_response_write = positions["response"]
    eof = len(calls) - 1
    prompt = [calls[last_second_write][4], calls[first_request_read][5]]
    result = {"launch": run["launch_id"], "prompt_ns": prompt,
              "prompt_observer_rows": [last_second_write, first_request_read]}
    if qualified_exit:
        completion = [calls[last_response_write][4], calls[eof][4]]
        if not prompt[0] <= prompt[1] <= completion[0] <= completion[1]:
            raise ValueError("inconsistent event windows for this capture")
        result["local_receipt_completion_ns"] = completion
        result["local_receipt_observer_rows"] = [last_response_write, eof]
    return result


def check(work):
    rank = runpy.run_path(str(PROOF / "padded-rank-joint-law/check.py"))
    driver = rank["load"]("bracket_driver", rank["BOUNDARY_CHECK"])
    reject = runpy.run_path(str(PROOF / "padded-prompt-acceptance/check.py"))["require_rejection"]
    sha = rank["sha"]
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    toolkit = rank["tools_identity"](verus)
    pins = {}

    def pin(path, expected=None):
        observed = sha(path)
        key = str(path.relative_to(ROOT))
        if (expected is not None and expected != observed) or pins.setdefault(key, observed) != observed:
            raise ValueError(f"changed input: {key}")

    paths = (Path(__file__).resolve(), HERE / "brackets.rs",
             Path(observer_tcp_returns.__file__), Path(observer_tcp_returns.observer.__file__),
             Path(replay_returns.__file__), Path(replay_returns.padded.__file__),
             Path(replay_returns.padded.legacy_offer.__file__))
    for path in paths:
        pin(path)
    session = NATIVE / "native-client-session-evidence.json"
    local = NATIVE / "native-completion-evidence.json"
    prompt_cut = NATIVE / "prompt-acceptance-cut-evidence.json"
    receipt_cut = PROOF / "padded-client-completion-native/evidence.json"
    for path in (session, local, prompt_cut, receipt_cut):
        pin(path)
    paired, complete = (json.loads(path.read_bytes()) for path in (session, local))
    prompt, receipt = (json.loads(path.read_bytes()) for path in (prompt_cut, receipt_cut))
    if not (paired["native_client_sha256"] == complete["native_client_sha256"] ==
            prompt["client_sha256"] == receipt["client_sha256"]):
        raise ValueError("the native proofs select different clients")
    for cut in (prompt, receipt):
        for path, digest in cut["inputs_sha256"].items():
            pin(ROOT / path, digest)
    if complete["completed_stream_close_return"] != "0x1cba1b":
        raise ValueError("expected the qualified completed response close")
    pin(NATIVE / "native-client-output.json", complete["native_output_receipt_sha256"])
    for selected in (paired, complete):
        for file, digest in selected["checker_sha256"].items():
            pin(NATIVE / file, digest)
    runs = [windows(NATIVE / name, row, pin, False) for name, row in
            zip(("native-client-session", "native-client-repeat"), paired["runs"], strict=True)]
    (qualified,) = complete["runs"]
    runs.append(windows(NATIVE / "native-completion-session", qualified, pin, True))

    src = work / "brackets.rs"
    shutil.copyfile(HERE / src.name, src)
    args = [verus, "--edition=2021", "--crate-type", "lib", "--num-threads", "1",
            "--triggers-mode", "silent"]
    strict = ["--no-cheating", "--compile"]
    count = driver.strict([*args, *strict, src], work)
    alarm = "pub open spec fn possible(w: Windows, t: u64, k: Prefix) -> bool {\n    match k {\n"
    rejection = reject(driver, [*args, "--verify-root", "--verify-function", "witness", src],
                       work, src, "allow_prompt_after_receipt", "witness",
                       alarm + "        Prefix::BeforePrompt => t < w.prompt_max && t < w.receipt_max,",
                       alarm + "        Prefix::BeforePrompt => t < w.prompt_max,")
    if any(sha(ROOT / name) != digest for name, digest in pins.items()):
        raise ValueError("proof inputs changed during replay")
    return {"verified": count, "strict_flags": strict, "rejected": rejection, "runs": runs,
            "clock": "collector monotonic bracket, relative to each archive origin",
            "breakpoint_delivery_timing_qualified": False,
            "toolchain": toolkit, "inputs_sha256": pins}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="padded-v2-event-brackets-") as work:
        print(json.dumps(check(Path(work)), indent=2, sort_keys=True))
