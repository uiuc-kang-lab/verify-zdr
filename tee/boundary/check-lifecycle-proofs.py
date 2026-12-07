#!/usr/bin/env python3
"""Require semantic rejection of unsafe changes to the actual lifecycle driver.

The module has no crate-local dependencies. Check its exact immutable source as
its own crate with --no-cheating, then change executable control flow only. The
full boundary/release gate separately checks its export and all compositions.
Syntax/type failures, missing tools and timeouts never earn rejection credit.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "src/lifecycle.rs"
MUTATIONS = {
    "skip-hardening": ("if !platform.harden() { return 1; }", "// Skip hardening."),
    "ignore-hardening-failure": ("if !platform.harden() { return 1; }", "let _ = platform.harden();"),
    "skip-nsm-probe": ("if !platform.probe_nsm() { return 1; }", "// Skip the NSM probe."),
    "ignore-nsm-probe-failure": ("if !platform.probe_nsm() { return 1; }", "let _ = platform.probe_nsm();"),
    "repeat-pre-secret-fork": ("match platform.fork_once() {", "let _ = platform.fork_once();\n    match platform.fork_once() {"),
    "ignore-child-protection-failure": ("if !platform.protect_child() { return 1; }", "let _ = platform.protect_child();"),
    "session-before-child-protection": ("if !platform.protect_child() { return 1; }", "let _ = platform.session();\n            if !platform.protect_child() { return 1; }"),
    "repeat-worker-session": ("if platform.session() { 0 } else { 1 }", "let _ = platform.session();\n            if platform.session() { 0 } else { 1 }"),
    "supervisor-enters-session": ("Fork::Supervisor(pid) => {\n            loop", "Fork::Supervisor(pid) => {\n            let _ = platform.session();\n            loop"),
    "wait-for-wrong-worker": ("platform.wait_worker(pid)", "platform.wait_worker(0)"),
    "wait-failure-skips-stop": ("Wait::Failed => { platform.request_worker_stop(pid); break; },", "Wait::Failed => break,"),
    "stop-wrong-worker": ("platform.request_worker_stop(pid)", "platform.request_worker_stop(0)"),
    "wait-failure-retries-fork": ("Wait::Failed => { platform.request_worker_stop(pid); break; },", "Wait::Failed => { let _ = platform.fork_once(); platform.request_worker_stop(pid); break; },"),
    "denied-poweroff-returns-to-bootstrap": ("park_forever(platform)\n}", "1\n}"),
    "park-restarts-session": ("        platform.park();", "        let _ = platform.session();\n        platform.park();"),
    "park-retries-fork": ("        platform.park();", "        let _ = platform.fork_once();\n        platform.park();"),
}
SEMANTIC = ("postcondition not satisfied", "precondition not satisfied", "assertion failed", "invariant not satisfied")


def main():
    verifier = os.environ["ZDR_VERUS"]
    logs = ROOT / "target/lifecycle-proof-regressions"
    logs.mkdir(parents=True, exist_ok=True)
    original = SOURCE.read_text()
    for name, (before, _) in MUTATIONS.items():
        if original.count(before) != 1:
            raise SystemExit(f"{name}: source anchor changed")
    with tempfile.TemporaryDirectory(prefix="zdr-lifecycle-proof-") as temp:
        source = Path(temp) / "lifecycle.rs"
        def run(name, text):
            source.write_text(text)
            try:
                result = subprocess.run([verifier, "--crate-name", "confined_lifecycle",
                    "--crate-type", "lib", "--no-cheating", "--triggers-mode", "silent", str(source)],
                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
            except subprocess.TimeoutExpired as error:
                raise SystemExit(f"{name}: timeout is not semantic rejection") from error
            (logs / (name + ".log")).write_text(result.stdout)
            return result
        baseline = run("baseline", original)
        if baseline.returncode or "0 errors" not in baseline.stdout:
            raise SystemExit("Unchanged lifecycle proof failed:\n" + baseline.stdout)
        print(baseline.stdout.strip(), flush=True)
        for name, (before, after) in MUTATIONS.items():
            result = run(name, original.replace(before, after, 1))
            failed = re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", result.stdout)
            resource_failure = any(item in result.stdout.lower() for item in (
                "resource limit", "rlimit", "timed out", "timeout", "out of memory"))
            if result.returncode == 0 or not failed or resource_failure or not any(item in result.stdout for item in SEMANTIC):
                raise SystemExit(f"{name}: expected semantic proof failure:\n{result.stdout}")
            print("rejected: " + name, flush=True)
    print(f"All {len(MUTATIONS)} production lifecycle mutations rejected. Logs: {logs}")


if __name__ == "__main__":
    main()
