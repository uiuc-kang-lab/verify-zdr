#!/usr/bin/env python3
"""Reject semantic mutations of the actual signed-document parser and encoder.

Every run verifies an exact source snapshot with --no-cheating. Compilation
errors, resource limits and timeouts are failures of this regression check,
never evidence that a semantic mutation was rejected by its contract.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "target" / "attestation-document-regressions"
LOGS.mkdir(parents=True, exist_ok=True)
MUTATIONS = [
    ("type-normalization", "bytes[start]/32 != major", "bytes[start]/32 != major && major != 2"),
    ("wrong-length-decoding", "value=value*256+", "value=value*255+"),
    ("utf8-surrogate", "bytes[at+1]>159", "bytes[at+1]>160"),
    ("unknown-name-alias", "[110u8,111u8,110u8,99u8,101u8]) {7u8}", "[110u8,111u8,110u8,99u8,102u8]) {7u8}"),
    ("pcr-range", "if h.value>=32", "if h.value>=33"),
    ("short-pcr", "if span.end-span.start!=48", "if span.end-span.start!=47"),
    ("debug-pcr", "if h.value<3 && !nonzero", "if h.value<2 && !nonzero"),
    ("duplicate-pcr", "if contains_pcr(&entries,p.index)", "if false && contains_pcr(&entries,p.index)"),
    ("missing-pcr-two", "|| !contains_pcr(&m.entries,2)", "|| (false && !contains_pcr(&m.entries,2))"),
    ("certificate-bound", "s.end-s.start>1024", "s.end-s.start>1025"),
    ("bundle-bound", "h.value>16", "h.value>17"),
    ("module-bound", "s.end-s.start>256", "s.end-s.start>257"),
    ("wrong-digest", "&[83u8,72u8,65u8,51u8,56u8,52u8])", "&[83u8,72u8,65u8,50u8,53u8,54u8])"),
    ("zero-timestamp", "if h.value==0 {return None;}", "if false {return None;}"),
    ("short-user-data", "if s.end-s.start!=32", "if s.end-s.start!=31"),
    ("nonnull-optionals", "bytes[at]!=246", "bytes[at]!=247"),
    ("duplicate-field", "if contains(&entries,e.key.id)", "if false && contains(&entries,e.key.id)"),
    ("trailing-payload", "if m.end!=end", "if m.end>end"),
    ("reject-every-document", "if bytes.len()==0 || bytes.len()>MAX_DOCUMENT", "if true || bytes.len()==0 || bytes.len()>MAX_DOCUMENT"),
    ("wrong-timestamp-claim", "ParsedClaims {timestamp:c.timestamp,", "ParsedClaims {timestamp:1,"),
    ("wrong-pcr-index-mapping", "pcrs:[p0,p1,p2]", "pcrs:[p0,p2,p1]"),
    ("wrong-copy", "out[i]=bytes[i]", "out[i]=0"),
    ("wrong-context", "[132u8,106u8,83u8,105u8,103u8,110u8,97u8,116u8,117u8,114u8,101u8,49u8]);", "[132u8,106u8,83u8,105u8,103u8,110u8,97u8,116u8,117u8,114u8,101u8,50u8]);"),
    ("wrong-header-major", "out.push(89);", "out.push(121);"),
    ("wrong-payload-binding", "append(&mut out,payload);", "append(&mut out,protected);"),
    ("reject-every-signature-structure", "if protected.len()!=4 || payload.len()>MAX_DOCUMENT", "if true || protected.len()!=4 || payload.len()>MAX_DOCUMENT"),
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
            and "attestation_document.rs:" in output
            and not re.search(r"rlimit|timed? ?out|timeout|resource limit|unexpected token|expected (?:one of|expression)|mismatched types|cannot find|unresolved import|error\[E", output, re.I))


code = (ROOT / "src" / "attestation_document.rs").read_text()
outer = (ROOT / "src" / "attestation_parser.rs").read_text()
with tempfile.TemporaryDirectory(prefix="zdr-attestation-document-") as temporary:
    directory = Path(temporary)
    source = directory / "attestation_document.rs"
    (directory / "attestation_parser.rs").write_text(outer)
    entry = directory / "root.rs"
    entry.write_text("extern crate alloc;\npub mod attestation_parser;\npub mod attestation_document;\n")
    source.write_text(code)
    baseline = verify(entry)
    (LOGS / "baseline.log").write_text(baseline.stdout)
    if baseline.returncode:
        raise SystemExit("Baseline proof failed: " + str(LOGS / "baseline.log"))
    for name, old, new in MUTATIONS:
        if code.count(old) != 1:
            raise SystemExit("Expected one mutation site: " + name)
        source.write_text(code.replace(old, new, 1))
        result = verify(entry)
        (LOGS / (name + ".log")).write_text(result.stdout)
        if not semantic_failure(result):
            raise SystemExit("Mutation did not fail a proof obligation: " + name)
        print("Rejected by proof: " + name, flush=True)
print("All " + str(len(MUTATIONS)) + " attestation document regressions rejected.")
