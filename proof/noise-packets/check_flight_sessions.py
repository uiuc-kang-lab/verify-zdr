"""Check the one-history scheduler, compare compiled streams, and test the export boundary."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ARTICLE = HERE / "flight_sessions.rs"
VECTORS = HERE / "flight_sessions_vectors.rs"
MODULES = ("first_read_pool.rs", "flight_stream.rs", "flight_history.rs", "query_driver.rs")
EXPECTED = "53 transfer boundaries, 192 two-writer schedules"
CHANGES = {
    "reuse_publication_handle": ("Publication::Started(call, row)", "Publication::Started(call, 0)"),
    "drop_published_cursor": ("self.writes.push(Some(writer))", "self.writes.push(None)"),
    "discard_terminal_state": ("self.writes.set(row, None); SendResult::Stopped", "SendResult::Stopped"),
    "return_repeated_first_byte": ("fragment.push(pending[i])", "fragment.push(pending[0])"),
    "publish_past_write_cut": ("while i < k", "while i < pending.len()"),
    "advance_by_short_count": ("writer.written(Transfer::Progress(k))", "writer.written(Transfer::Progress(1))"),
    "reuse_completed_cursor": ("if next.pending().len() > 0", "if true"),
    "undercharge_accepted_bytes": ("self.accepted@[row as int] + k as nat);",
                                  "self.accepted@[row as int]);"),
    "misaddress_receive": ("self.readers.receive(context, event)", "self.readers.receive(0, event)"),
    "misaddress_dispatch": ("self.readers.dispatch(context)", "self.readers.dispatch(0)"),
}


def verify_controls(work, flags):
    template = ARTICLE.read_text()
    for name in MODULES:
        shutil.copyfile(HERE / name, work / name)
    bad = work / ARTICLE.name
    for label, (old, new) in CHANGES.items():
        if template.count(old) != 1:
            raise ValueError(f"could not locate {label} control")
        bad.write_text(template.replace(old, new))
        status, log = capture([*flags, bad], work, ok=False)
        if (not status or not re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied|precondition not satisfied)", log, re.M)
                or not re.search(r"flight_sessions\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"timeout|timed out|rlimit|resource limit|error\[E", log, re.I)):
            raise ValueError(f"expected a semantic failure for {label}\n{log}")


def check(work, verus, rustc):
    flags = [verus, "--crate-name", "flight_sessions", "--crate-type", "lib", "--no-cheating",
             "--triggers-mode", "silent", "--num-threads", "2", "--out-dir", work]
    verified = strict([*flags, ARTICLE], work)
    if verified != 87:
        raise ValueError(f"expected 87 verified items, got {verified}")
    dep = ["-L", f"dependency={verus.parent}"]
    capture([rustc, "--edition=2021", "--crate-name", "flight_sessions", "--crate-type", "rlib", *dep,
             "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", work, ARTICLE], work)
    external = [rustc, "--edition=2021", *dep, "--extern", f"flight_sessions={work}/libflight_sessions.rlib"]
    capture([*external, VECTORS, "-o", work / "vectors"], work)
    _, runtime = capture([work / "vectors"], work)
    if runtime.strip() != EXPECTED:
        raise ValueError("missing cross-session runtime coverage")
    # External code cannot access either collection even if it supplies the game.
    for field in ("readers", "writes"):
        attempt = work / f"access_{field}.rs"
        attempt.write_text(f"""
use flight_sessions::Sessions;
use flight_sessions::first_read_pool::flight_stream::flight_history::{{HandshakeOracle, PublicProjection}};
fn take<G: HandshakeOracle, P: PublicProjection>(s: Sessions<G,P>) {{ drop(s.{field}); }}
""")
        status, log = capture([*external, "--crate-type", "lib", attempt], work, ok=False)
        if not status or "error[E0616]" not in log or f"field `{field}`" not in log:
            raise ValueError(f"unexpected privacy result for {field}\n{log}")
    pool = HERE / "first_read_pool_evidence.json"
    prior = json.loads(pool.read_bytes())
    if (prior["verified_including_stream"] != 73
            or prior["input_sha256"]["flight-stream-evidence.json"] != sha(HERE / "flight-stream-evidence.json")
            or any(prior["input_sha256"][name] != sha(HERE / name) for name in MODULES)):
        raise ValueError("different upstream pool, stream or game-driver sources")
    verify_controls(work, flags)
    files = [Path(__file__), ARTICLE, VECTORS, pool, HERE / "check_executable_observer.py", *(HERE / n for n in MODULES)]
    return {"verified_including_dependencies": verified, "rejected_semantic_controls": sorted(CHANGES),
            "private_fields_checked": ["readers", "writes"], "runtime": runtime.strip(),
            "input_sha256": {p.name: sha(p) for p in files},
            "tool_sha256": {n: sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    p.add_argument("--rustc", default="rustc")
    args = p.parse_args()
    if not args.verus:
        p.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp), args.verus.resolve(), args.rustc), indent=2, sort_keys=True))
