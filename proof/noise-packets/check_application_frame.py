#!/usr/bin/env python3
"""Check the measured application frame limits, verified adapter and fragmented transfers."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ARTICLE = HERE / "application_frame.rs"
VECTORS = HERE / "application_frame_vectors.rs"
OFFER = ROOT / "tee/boundary/src/offer.rs"
EFFECTS = ROOT / "tee/boundary/src/effects.rs"
HANDSHAKE = ROOT / "tee/boundary/src/handshake.rs"
CONFIG = ROOT / "tee/nitro/src/config.rs"
EXPECTED = "42 partitioned round trips, 147 interrupted prefixes, 142 rejected lengths, 4 invalid transfer counts"
MUTATIONS = {
    "shrink_wire_cap_to_request_policy": ("_ => offer::MAX_APPLICATION as usize + 26", "_ => REQUEST_BODY + 25"),
    "accept_wrong_request_minimum": ("Phase::Request => n >= 25", "Phase::Request => n >= 24"),
    "exclude_maximum_response": ("Phase::Response => n >= 26 && n <= RESPONSE_BODY + 26,",
                                 "Phase::Response => n >= 26 && n < RESPONSE_BODY + 26,"),
    "short_receipt": ("Phase::Receipt => n == 32,\n    }\n}\n\npub open spec fn frame(",
                      "Phase::Receipt => n == 31,\n    }\n}\n\npub open spec fn frame("),
    "reject_short_body_before_reading_it": ("if n < 4 + declared { return ReadStatus::Need(4 + declared - n); }",
            "if !eligible(self.phase, declared) { return ReadStatus::RecordLength; } if n < 4 + declared { return ReadStatus::Need(4 + declared - n); }"),
    "forget_read_interruption": ("Transfer::Interrupted => {},\n            Transfer::Stopped => self.stopped = true,",
                                 "Transfer::Interrupted => self.stopped = true,\n            Transfer::Stopped => self.stopped = true,"),
    "take_payload_twice": ("self.taken = true;", "self.taken = false;"),
    "wrong_canonical_header": ("offer::write_word(&mut header, 0, payload.len() as u32);",
                               "offer::write_word(&mut header, 0, 48);"),
    "expose_header_and_body_together": ("let limit = if self.sent < 4 { 4 } else { self.bytes.len() };",
                                        "let limit = self.bytes.len();"),
    "lose_accepted_bytes": ("self.sent += k;", "self.sent += k - 1;"),
    "report_rejected_bytes_as_accepted": ("&self.bytes[start..self.sent]", "&self.bytes[..self.sent]"),
}


def body(source, name):
    function = re.search(r'^pub fn ' + name + r'\b.*?^\}', source, re.M | re.S)
    if not function:
        raise ValueError("missing production function " + name)
    return function[0]


def ordered(source, *anchors):
    compact = "".join(source.split())
    for anchor in anchors:
        _, sep, compact = compact.partition("".join(anchor.split()))
        if not sep:
            raise ValueError("changed production frame operation: " + anchor)


def measured(effects):
    ordered(CONFIG.read_text(), "pub const MAX_INPUT: usize = 16 * 1024;", "pub const MAX_OUTPUT: usize = 60 * 1024;",
            "max_request_bytes: (MAX_INPUT + 8) as u32,", "max_response_bytes: MAX_OUTPUT as u32,")
    ordered(body(effects, "read_frame"), "if !io.read_exact(&mut header)", "let n=offer::read_word(&header,0) as usize;",
            "if n==0 || n>maximum || n>bytes.len()", "let ok=io.read_exact(&mut bytes[..n]);")
    ordered(body(effects, "write_frame"), "if bytes.len()==0 || bytes.len()>maximum || bytes.len()>u32::MAX as usize",
            "offer::write_word(&mut header,0,bytes.len() as u32);", "io.write_all(&header)", "io.write_all(bytes)")
    ordered(body(effects, "serve"), "emit::<I,ServerTransport<P>>(io,&second,48", "read_frame(io,incoming,61440+26)",
            "if count<25 || count>maximum_request as usize+25", "emit::<I,ServerTransport<P>>(io,&encrypted[..n],61440+26",
            "read_frame(io,&mut receipt,32)", "if received!=32 || !crate::same_digest(&receipt,&digest)")
    ordered(body(effects, "connect"), "read_frame(io,&mut second,48)", "accepted.finish(&second[..length])")
    ordered(body(HANDSHAKE.read_text(), "finish_client"), "if second.len() != 48 { return None; }")
    ordered(body(effects, "request"), "encrypted.len()!=body.len()+25", "session.request(id,body,record,encrypted)",
            "emit::<I,T>(io,&encrypted[..n],61440+26", "read_frame(io,incoming,61440+26)",
            "if n<26 || n>maximum_response as usize+26", "awaiting.finish(&incoming[..n]",
            "let digest=D::sha256(&incoming[..n]);", "emit::<I,T>(io,&digest,32")


def run(work, verus, rustc):
    production = EFFECTS.read_text()
    measured(production)
    # An actual deployment read-limit change must invalidate the correspondence.
    changed = production.replace("if count<25 || count>maximum_request as usize+25", "if count<24 || count>maximum_request as usize+24")
    try:
        measured(changed)
    except ValueError as err:
        if "count<25" not in str(err):
            raise
    else:
        raise ValueError("changed deployed record check was accepted")

    flags = [verus, "--crate-name", "application_frame", "--crate-type", "lib", "--num-threads", "2",
             "--triggers-mode", "silent", "--no-cheating", "--out-dir", work]
    count = strict([*flags, ARTICLE], work)
    if count != 32:
        raise ValueError(f"unexpected strict coverage: {count}")
    rust = [rustc, "--edition=2021", "-L", f"dependency={verus.parent}", "-L", f"dependency={work}"]
    capture([*rust, "--crate-name", "application_frame", "--crate-type", "lib", "--extern",
             f"vstd={verus.parent}/libvstd.rlib", "--out-dir", work, ARTICLE], work)
    rust += ["--extern", f"application_frame={work}/libapplication_frame.rlib"]
    capture([*rust, "-o", work / "vectors", VECTORS], work)
    _, runtime = capture([work / "vectors"], work)
    if runtime.strip() != EXPECTED:
        raise ValueError("unexpected partition coverage: " + runtime)

    for name in ("FrameRead", "FrameWrite"):
        probe = work / "clone.rs"
        probe.write_text(f"use application_frame::{name}; fn duplicate(x: {name}) -> {name} {{ x.clone() }}")
        status, log = capture([*rust, "--crate-type", "lib", "--emit=metadata", probe], work, ok=False)
        if not status or "error[E0599]" not in log or "clone" not in log or name not in log:
            raise ValueError("ownership control did not reject duplicate " + name)

    check_dir = work / "proof/noise-packets"
    check_dir.mkdir(parents=True)
    codec = work / OFFER.relative_to(ROOT)
    codec.parent.mkdir(parents=True)
    shutil.copyfile(OFFER, codec)
    source = ARTICLE.read_text()
    for name, (old, new) in MUTATIONS.items():
        if source.count(old) != 1:
            raise ValueError("ambiguous mutation site: " + name)
        mutated = check_dir / ARTICLE.name
        mutated.write_text(source.replace(old, new))
        status, log = capture([*flags, mutated], work, ok=False)
        if (not status or not re.search(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied)", log, re.M)
                or not re.search(r"application_frame\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(f"{name} did not yield a semantic rejection:\n{log}")
    inputs = (ARTICLE, VECTORS, Path(__file__), HERE / "check_executable_observer.py", OFFER, EFFECTS, HANDSHAKE, CONFIG)
    return {"verified_including_production_codec": count, "runtime": runtime.strip(),
            "frame_caps": {"SecondFlight": 48, "Request": 61466, "Response": 61466, "Receipt": 32},
            "complete_payload_ranges": {"SecondFlight": [48, 48], "Request": [25, 16417],
                                        "Response": [26, 61466], "Receipt": [32, 32]},
            "semantic_controls": sorted(MUTATIONS), "noncloneable": ["FrameRead", "FrameWrite"],
            "production_control": "changed request record bound",
            "source_sha256": {str(p.resolve().relative_to(ROOT)): sha(p) for p in inputs},
            "tools_sha256": {n: sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as tmp:
        result = run(Path(tmp), args.verus.resolve(), args.rustc)
    print(json.dumps(result, indent=2, sort_keys=True))
