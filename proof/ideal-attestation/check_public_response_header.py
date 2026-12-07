#!/usr/bin/env python3
"""Verify the prefix forced by the public response limit at ordinary frame writes."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PACKETS = ROOT / "proof/noise-packets"
sys.path.insert(0, str(PACKETS))
from check_executable_observer import capture, sha, strict

FRAME = PACKETS / "application_frame.rs"
PARENT = PACKETS / "application_frame_evidence.json"
EXTENSION = HERE / "public_response_header.rs"
VECTORS = HERE / "public_response_header_vectors.rs"
CODEC = ROOT / "tee/boundary/src/offer.rs"
LAW = ROOT / "tee/boundary/src/finite_oracle.rs"
CONTROLS = (
    ("fixed_response_prefix", "publish_an_extra_byte_at_limit_230",
     "if cut>=3 && cap<=229", "if cut>=3 && cap<=230"),
    ("fixed_response_prefix", "encode_the_wrong_empty_length", "bytes.push(26);", "bytes.push(25);"),
    ("next_byte_ambiguity", "credit_a_wait_as_an_emission",
     "if predict(x,r.take(cut))==Some(r[cut]) {0nat}", "if predict(x,r.take(cut))!=Some(r[cut]) {0nat}"),
    ("maximal_prefix", "give_the_upper_bucket_the_wrong_witness",
     "else {230u32}", "else {229u32}"),
    ("FrameWrite::fixed_response_header", "omit_the_actual_negotiated_size",
     "self.wire().skip(4).len()<=26+cap,self.cursor()", "self.cursor()"),
)


def run(work, verus, rustc):
    if sha(PARENT) != "65e35e7266f80e4049deeaa5400a1375aca9259d635f90f3358ccbdddce94cba":
        raise ValueError("different frame proof receipt")
    parent = json.loads(PARENT.read_bytes())
    for name, pin in parent["tools_sha256"].items():
        if sha(verus.parent / name) != pin:
            raise ValueError("different toolchain " + name)
    for name, pin in parent["source_sha256"].items():
        if sha(ROOT / name) != pin:
            raise ValueError("different frame prerequisite " + name)
    for path in (CODEC, LAW):
        dst = work / path.relative_to(ROOT)
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dst)
    article = work / FRAME.relative_to(ROOT)
    article.parent.mkdir(parents=True, exist_ok=True)
    text = FRAME.read_text() + "\n" + EXTENSION.read_text()
    article.write_text(text)
    flags = [verus, "--crate-type", "lib", "--crate-name", "public_response_header",
             "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]
    n = strict([*flags, "--no-cheating", "--compile", article], work)
    binary = work / "vectors"
    capture([rustc, "--edition=2021", "-L", f"dependency={verus.parent}", "--extern",
             f"public_response_header={work}/libpublic_response_header.rlib", VECTORS, "-o", binary], work)
    vector = capture([binary], work)[1].strip()
    if not re.fullmatch(r"[1-9]\d* acknowledged header cuts, including interruptions and negotiated limits 0, 229 and 230", vector):
        raise ValueError("missing runtime coverage")
    rejected = {}
    for function, name, old, new in CONTROLS:
        if old not in text:
            raise ValueError("mutation site changed " + name)
        article.write_text(text.replace(old, new))
        try:
            code, output = capture([*flags, "--verify-root", "--verify-function", "*" + function, article], work, ok=False)
        finally:
            article.write_text(text)
        failure = re.search(r"^error: (postcondition not satisfied|assertion failed|precondition not satisfied)$", output, re.M)
        if (not code or not failure or article.name + ":" not in output
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?", output, re.M)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", output, re.I)):
            raise ValueError(name + " did not fail semantically\n" + output)
        rejected[name] = failure[1]
    files = (Path(__file__).resolve(), FRAME, CODEC, LAW, EXTENSION, VECTORS,
             PACKETS / "check_executable_observer.py")
    return {"strict_frame_codec_and_prefix": n, "runtime": vector, "semantic_controls": rejected,
            "rustc": capture([rustc, "--version"], work)[1].strip(), "tools_sha256": parent["tools_sha256"],
            "inputs_sha256": {str(f.relative_to(ROOT)): sha(f) for f in files},
            "parents_sha256": {str(PARENT.relative_to(ROOT)): sha(PARENT)}}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = cli.parse_args()
    rustc = shutil.which("rustc")
    if not rustc or not args.verus:
        cli.error("source scripts/env.sh")
    with tempfile.TemporaryDirectory(prefix="public-response-header-") as tmp:
        evidence = run(Path(tmp), args.verus.resolve(), rustc)
    print(json.dumps(evidence, sort_keys=True, indent=2))
