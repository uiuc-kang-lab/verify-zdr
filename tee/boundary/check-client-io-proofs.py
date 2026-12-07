#!/usr/bin/env python3
"""Replay the trusted-client stdin/stdout Verus proofs and semantic mutations."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent / "src"
POSITIVE = re.compile(r"verification results:: [1-9]\d* verified, 0 errors")
NEGATIVE = re.compile(r"verification results:: \d+ verified, [1-9]\d* errors?")
SEMANTIC = re.compile(
    r"error: (?:postcondition not satisfied|invariant not satisfied|assertion failed"
    r"|possible arithmetic underflow/overflow)"
)
INFRASTRUCTURE = re.compile(r"error\[E\d+\]|resource limit|rlimit|timed out")

CASES = {
    "prompt": [
        ("interruption-as-eof", "ReadStep::Interrupted => {},",
         "ReadStep::Interrupted => { return Ok(Some(used)); },"),
        ("accept-filled-sentinel", "    Ok(None)\n}", "    Ok(Some(used))\n}"),
        ("discard-short-read", "used += n;", "used += n - 1;"),
    ],
    "stdout": [
        ("reverse-authorization", "if complete {", "if !complete {"),
        ("repeat-prefix", "sink.write(&bytes[offset..])", "sink.write(&bytes[..])"),
        ("interruption-as-zero", "WriteStep::Interrupted => {},",
         "WriteStep::Interrupted => { return Err(ReleaseError::WriteZero); },"),
        ("write-error-as-zero", "return Err(ReleaseError::Write(e));",
         "return Err(ReleaseError::WriteZero);"),
        ("ignore-flush-error", "Err(e) => Err(ReleaseError::Flush(e)),", "Err(_) => Ok(()),"),
    ],
}


def verify(path):
    return subprocess.run(
        [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--no-cheating",
         "--triggers-mode", "silent", str(path)],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180,
    )


def main():
    with tempfile.TemporaryDirectory() as tmp:
        for module, cases in CASES.items():
            path = SOURCE / f"{module}.rs"
            original = path.read_text()
            baseline = verify(path)
            if baseline.returncode or not POSITIVE.search(baseline.stdout):
                raise SystemExit(f"{module} baseline failed\n{baseline.stdout}")
            print(module, baseline.stdout.strip(), flush=True)
            for name, old, new in cases:
                if original.count(old) != 1:
                    raise SystemExit(f"{name} needs one matching mutation site")
                mutant = Path(tmp) / f"{module}.rs"
                mutant.write_text(original.replace(old, new))
                failed = verify(mutant)
                if (
                    failed.returncode == 0
                    or not NEGATIVE.search(failed.stdout)
                    or not SEMANTIC.search(failed.stdout)
                    or INFRASTRUCTURE.search(failed.stdout)
                ):
                    raise SystemExit(f"{name} expected a semantic rejection\n{failed.stdout}")
                print(name, "rejected", flush=True)


if __name__ == "__main__":
    main()
