"""Verify the stream/oracle cuts and run the same article with Rust ghost erasure."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / "flight_stream.rs"
VECTORS = HERE / "flight_stream_vectors.rs"
CONTROLS = {
    "noncanonical_prefix": ("frame[3] = 48", "frame[3] = 47"),
    "start_after_header": ("frame, sent: 0", "frame, sent: 4"),
    "offer_body_with_header": ("if self.sent < 4 { 4 } else { 52 }", "52"),
    "lose_write_progress": ("self.sent += count;", "self.sent += count - 1;"),
    "retry_terminal_write": ("Transfer::Stopped => None,\n            Transfer::Interrupted => Some(self),\n            Transfer::Progress(count)", "Transfer::Stopped | Transfer::Interrupted => Some(self),\n            Transfer::Progress(count)"),
    "lose_retrying_reader": ("Transfer::Interrupted => Some(self),\n            Transfer::Progress(chunk)", "Transfer::Interrupted => None,\n            Transfer::Progress(chunk)"),
    "ignore_second_header_octet": ("|| self.bytes[1] != 0 ", ""),
    "reject_short_at_header": ("|| size == 0 || size > 48", "|| size != 48"),
    "skip_partial_bytes": ("self.bytes.push(chunk[i]);", "self.bytes.push(chunk[0]);"),
    "dispatch_wrong_context": ("history.responder(self.context, peer)", "history.responder(0, peer)"),
    "replace_tag_with_key_prefix": ("self.field::<16>(36)", "self.field::<16>(4)"),
    "suppress_exact_frame": ("if self.bytes.len() != 52", "if self.bytes.len() <= 52"),
}
EXPECTED = "53 interleavings, 53 write prefixes, 52 incomplete reads, 47 short bodies, 7 invalid headers"


def mutations(work, flags):
    source = ARTICLE.read_text()
    changed = work / ARTICLE.name
    for name in ("flight_history.rs", "query_driver.rs"):
        shutil.copyfile(HERE / name, work / name)
    for name, (old, new) in CONTROLS.items():
        if source.count(old) != 1:
            raise ValueError(f"missing unique control site for {name}")
        changed.write_text(source.replace(old, new))
        status, log = capture([*flags, changed], work, ok=False)
        if (not status or not re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied)", log, re.M)
                or not re.search(r"flight_stream\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(f"{name} failed to produce a semantic rejection\n{log}")
    return sorted(CONTROLS)


def run(work, verus, rustc):
    flags = [verus, "--crate-type", "lib", "--crate-name", "flight_stream", "--num-threads", "2",
             "--triggers-mode", "silent", "--no-cheating", "--out-dir", work]
    count = strict([*flags, ARTICLE], work)
    if count != 63:
        raise ValueError(f"expected 63 checked items, got {count}")

    deps = ["-L", f"dependency={verus.parent}"]
    capture([rustc, "--edition=2021", "--crate-type", "rlib", "--crate-name", "flight_stream", *deps,
             "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", work, ARTICLE], work)
    capture([rustc, "--edition=2021", *deps, "--extern", f"flight_stream={work}/libflight_stream.rlib",
             "-o", work / "vectors", VECTORS], work)
    _, runtime = capture([work / "vectors"], work)
    if runtime.strip() != EXPECTED:
        raise ValueError(f"incomplete stream test: {runtime}")
    sources = [Path(__file__), ARTICLE, VECTORS, HERE / "flight_history.rs",
               HERE / "query_driver.rs", HERE / "check_executable_observer.py"]
    return {"verified_including_history_and_driver": count, "runtime": runtime.strip(),
            "rejected_controls": mutations(work, flags),
            "input_sha256": {p.name: sha(p) for p in sources},
            "tools_sha256": {n: sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as directory:
        result = run(Path(directory), args.verus.resolve(), args.rustc)
    print(json.dumps(result, indent=2, sort_keys=True))
