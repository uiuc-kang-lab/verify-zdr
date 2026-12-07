#!/usr/bin/env python3
"""Replay the same fixed public header offer over repeated ordinary write results."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_header_deadline_mass as single
import committed_header_public_replay as archive

parent = single.parent
ROOT = parent.ROOT
HERE = parent.HERE
RECEIPT = HERE / "header_deadline_mass_evidence.json"
ARTICLE = HERE / "committed_header_writes.rs"
VECTORS = HERE / "committed_header_vectors.rs"

CONTROLS = [
    ("reuse_prefix_instead_of_skipping_it", "commit",
     "w.advance(Transfer::Progress(prefix.len()))", "w.advance(Transfer::Interrupted)"),
    ("interrupt_only_the_offer", "Run::advance",
     "Transfer::Progress(n)=>Transfer::Progress(n)", "Transfer::Progress(_n)=>Transfer::Interrupted"),
    ("forget_a_previous_mismatch", "Run::advance",
     "self.different=self.different || different", "self.different=different"),
    ("compare_the_source_to_itself", "Run::advance",
     "!equal_chunks(actual,offered)", "!equal_chunks(actual,actual)"),
    ("continue_into_the_response_body", "Run::advance",
     "self.writer.sent>=4 ||", "self.writer.sent>4 ||"),
    ("reoffer_the_start_after_a_partial_write", "Run::pending",
     "out@==if self.live(){self.commitment().bytes().skip(self.count() as int)}",
     "out@==if self.live(){self.commitment().bytes().take((4-self.source_view().cursor()) as int)}"),
    ("drop_all_one_byte_histories", "executed_mass",
     "if r.count()==0 {rest}", "if r.count()<=1 {rest}"),
    ("charge_a_zero_byte_history", "executed_mass",
     "if r.different() {1} else {0}", "if r.different() || r.count()==0 {1} else {0}"),
]


def verify(work, verus, rustc):
    if parent.sha(RECEIPT) != "c5c8e08bf70b90b29f4f8b2d367091eb236b99c34b4687326ec396f354ea761f":
        raise ValueError("header deadline prerequisite changed")
    pin = json.loads(RECEIPT.read_bytes())
    for name, digest in pin["tools_sha256"].items():
        if parent.sha(verus.parent / name) != digest:
            raise ValueError(f"tool changed: {name}")
    for group in ("inputs_sha256", "parents_sha256"):
        for name, digest in pin[group].items():
            if parent.sha(ROOT / name) != digest:
                raise ValueError(f"prerequisite input changed: {name}")
    for source in (parent.CODEC, parent.LAW):
        target = work / source.relative_to(ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
    entry = work / parent.FRAME.relative_to(ROOT)
    entry.parent.mkdir(parents=True, exist_ok=True)
    entry.write_text("\n".join(src.read_text() for src in (parent.FRAME, parent.EXTENSION, single.MASS))
                     + '\ninclude!("committed_header_writes.rs");\n')
    for source in (single.PROFILE, ARTICLE):
        shutil.copyfile(source, entry.with_name(source.name))
    flags = [verus, "--crate-type", "lib", "--crate-name", "header_deadline_mass", "--num-threads", "1",
             "--triggers-mode", "silent", "--out-dir", work]
    count = parent.strict([*flags, "--no-cheating", "--compile", entry], work)
    rlib = work / "libheader_deadline_mass.rlib"
    binary = work / "vectors"
    parent.capture([rustc, "--edition=2021", "-O", "-L", f"dependency={verus.parent}", "--extern",
                    f"committed_header_writes={rlib}", VECTORS, "-o", binary], work)
    vectors = parent.capture([binary], work)[1].strip()
    if not re.fullmatch(r"[1-9]\d* partition and termination cases; 6 misses among 13 positive tickets and 0 among 124 empty tickets", vectors):
        raise ValueError(f"unexpected runtime evidence: {vectors}")
    recorded = archive.run(work, verus, rustc, rlib)
    controls = {}
    for name, function, old, new in CONTROLS:
        controls[name] = single.rejection(work, entry, entry.with_name(ARTICLE.name),
            [*flags, "--verify-only-module", "committed_header", "--verify-function", "*" + function], old, new)
    inputs = (Path(__file__).resolve(), ARTICLE, VECTORS, Path(single.__file__), Path(parent.__file__),
              parent.PACKETS / "check_executable_observer.py", parent.PACKETS / "check_scheduled_external.py",
              parent.FRAME, parent.EXTENSION, parent.CODEC, parent.LAW, single.MASS, single.PROFILE, *archive.inputs())
    return {"verified": count, "vectors": vectors, "public_wire_replay": recorded, "semantic_controls": controls,
            "parents_sha256": {str(RECEIPT.relative_to(ROOT)): parent.sha(RECEIPT)},
            "inputs_sha256": {str(src.relative_to(ROOT)): parent.sha(src) for src in inputs},
            "tools_sha256": pin["tools_sha256"], "rustc": parent.capture([rustc, "--version"], work)[1].strip()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    args = parser.parse_args()
    rustc = shutil.which("rustc")
    if not args.verus or not rustc:
        parser.error("source scripts/env.sh or supply --verus and rustc")
    with tempfile.TemporaryDirectory(prefix="committed-header-") as tmp:
        evidence = verify(Path(tmp), args.verus.resolve(), rustc)
    print(json.dumps(evidence, indent=2, sort_keys=True))
