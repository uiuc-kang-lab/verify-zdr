#!/usr/bin/env python3
"""Semantic mutation checks for the production COSE byte-span parser.

The checked source is self-contained, so each snapshot is verified directly
with --no-cheating. Parser/type errors, timeout, and solver exhaustion do not
count as rejected security regressions. This also checks completeness: a
decoder that rejects every valid envelope must fail its proof.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "target" / "attestation-parser-regressions"
LOGS.mkdir(parents=True, exist_ok=True)
MUTATIONS = [
    ("type-normalization", "bytes[start] / 32 != major", "bytes[start] / 32 != major && major != 2"),
    ("wrong-length-decoding", "value = value * 256 +", "value = value * 255 +"),
    ("wrong-tag", "if tag.value != 18", "if tag.value != 17"),
    ("wrong-arity", "if a.value != 4", "if a.value != 5"),
    ("wrong-protected-algorithm", "bytes[p.next + 2] != 0x38", "bytes[p.next + 2] != 0x18"),
    ("unprotected-extension", "if u.value != 0", "if u.value != 1"),
    ("payload-array-normalization", "if bytes[q.next] / 32 != 5", "if bytes[q.next] / 32 != 4"),
    ("short-signature", "s.value != 96 || bytes.len() - s.next != 96", "s.value != 95 || bytes.len() - s.next != 95"),
    ("trailing-data", "bytes.len() - s.next != 96", "bytes.len() - s.next < 96"),
    ("wrong-original-payload", "payload: &bytes[q.next..q.next + q.value]", "payload: &bytes[s.next..]"),
    ("reject-every-envelope", "if bytes.len() == 0 || bytes.len() > MAX_DOCUMENT", "if true || bytes.len() == 0 || bytes.len() > MAX_DOCUMENT"),
    ("future-window", "timestamp - now <= 30000", "timestamp - now <= 30001"),
    ("stale-window", "now - timestamp <= 300000", "now - timestamp <= 300001"),
    ("zero-timestamp", "if timestamp == 0 || now_seconds >", "if false || now_seconds >"),
]


def verify(source):
    return subprocess.run(
        [os.environ["ZDR_VERUS"], "--crate-type", "lib", "--no-cheating",
         "--triggers-mode", "silent", str(source)],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120,
    )


def semantic_failure(result):
    output = result.stdout
    return (result.returncode != 0
            and re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", output)
            and re.search(r"error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)", output)
            and "attestation_parser.rs:" in output
            and not re.search(r"rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E", output, re.I))


code = (ROOT / "src" / "attestation_parser.rs").read_text()
with tempfile.TemporaryDirectory(prefix="zdr-attestation-parser-") as temporary:
    source = Path(temporary) / "attestation_parser.rs"
    source.write_text(code)
    baseline = verify(source)
    (LOGS / "baseline.log").write_text(baseline.stdout)
    if baseline.returncode:
        raise SystemExit("Baseline proof failed: " + str(LOGS / "baseline.log"))
    for name, old, new in MUTATIONS:
        if code.count(old) != 1:
            raise SystemExit("Expected one mutation site: " + name)
        source.write_text(code.replace(old, new, 1))
        result = verify(source)
        (LOGS / (name + ".log")).write_text(result.stdout)
        if not semantic_failure(result):
            raise SystemExit("Mutation did not fail a proof obligation: " + name)
        print("Rejected by proof: " + name, flush=True)
print("All " + str(len(MUTATIONS)) + " attestation parser regressions rejected.")
