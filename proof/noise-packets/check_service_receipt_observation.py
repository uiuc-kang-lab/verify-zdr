#!/usr/bin/env python3
"""Replay service receipt work at the actual scheduler dispatch and match the native cut."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_application_scheduler import check_hash, stage_scheduler
from check_executable_observer import capture, sha, strict

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PRIOR = HERE / "application_scheduler_evidence.json"
NATIVE = ROOT / "proof/model-decoder/service_receipt_evidence.json"
ARTICLE = HERE / "service_receipt_observation.rs"
PATCH = HERE / "service_receipt_observation.patch"
VECTORS = HERE / "service_receipt_observation_vectors.rs"
EXPECTED = "31 short receipts, full match and mismatch, 5 no-work failures, exact private inputs and 99 repeated dispatches"
CASES = {
    "write_error": ["write_frame"],
    "read_error": ["write_frame", "read_frame"],
    "short": ["write_frame", "read_frame", "sha256"],
    "match": ["write_frame", "read_frame", "sha256", "compare_32_bytes"],
    "mismatch": ["write_frame", "read_frame", "sha256", "compare_32_bytes"],
}
MUTATIONS = {
    "skip_hash_on_short": ("application_lane.rs", "check_service_receipt", "let digest = ops.hash_response(ciphertext);",
        "let digest = if body.len() == 32 { ops.hash_response(ciphertext) } else { [0;32] };"),
    "hash_the_receipt": ("application_lane.rs", "check_service_receipt", "let digest = ops.hash_response(ciphertext);",
        "let digest = ops.hash_response(body);"),
    "omit_the_comparison_observation": ("application_lane.rs", "check_service_receipt",
        "compared && ops.compare_receipt(body,&digest)", "compared && equal_digest(body,&digest)"),
    "repeat_hash_after_rejection": ("application_lane.rs", "received",
        "*report = None;\n        let State::Read(phase, reader)",
        "*report = None; if matches!(self.state, State::Closed) { if let Some(c) = &self.response { ops.hash_response(c); } }\n"
        "        let State::Read(phase, reader)"),
    "discard_short_before_dispatch": ("application_frame.rs", "receipt_body_cut",
        "&& n < 32 { ReadStatus::ShortReceipt }", "&& n < 32 { ReadStatus::RecordLength }"),
}


def native():
    check_hash(NATIVE, "29ac74ba5b2b616deb1e8693868eb4866f9eba6dee4ec11ca8d217d4fa4e5da5")
    record = json.loads(NATIVE.read_bytes())
    for p in ("proof/model-decoder/service_receipt.py", "proof/model-decoder/check_service_receipt.py"):
        check_hash(ROOT / p, record["source_sha256"][p])
    if set(record["images"]) != {"original", "framed"}:
        raise ValueError("missing service profile")
    for image in record["images"].values():
        if {name: body["events"] for name,body in image["cases"].items()} != CASES:
            raise ValueError("native hash or comparison path changed")
    return {name: image["elf_sha256"] for name,image in record["images"].items()}


def stage(work):
    check_hash(PRIOR, "05fc04f0e21139e895d07590df3e39c8ba0d4743ecd238260939ce62ad710efe")
    original = json.loads(PRIOR.read_bytes())
    for p in (HERE / "check_application_scheduler.py", HERE / "application_scheduler_vectors.rs"):
        check_hash(p,original["input_sha256"][str(p.relative_to(ROOT))])
    root = stage_scheduler(work)
    for name, expected in original["staged_sha256"].items():
        check_hash(root.with_name(name),expected)
    capture(["patch", "-p1", "--fuzz=0", "--batch", "-i", PATCH],root.parent)
    with root.with_name("application_lane.rs").open("a") as f:
        f.write("\n" + ARTICLE.read_text())
    return root


def vectors(work, root, verus, rustc):
    deps = ["-L", f"dependency={verus.parent}"]
    capture([rustc, "--edition=2021", *deps, "--crate-type", "rlib", "--crate-name", "application_scheduler",
             "--extern", f"vstd={verus.parent}/libvstd.rlib", "--out-dir", work, root], work)
    build = [rustc, "--edition=2021", *deps, "--extern", f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o",work / "vectors"]
    raw = HERE / "application_scheduler_vectors.rs"
    capture([*build,raw],work)
    _, legacy = capture([work / "vectors"],work)
    text = raw.read_text()
    old = "type Machine = Scheduler<Recorder, Identity, TestDigest>;"
    if text.count(old) != 1: raise ValueError("changed runtime fixture")
    (work / "receipt_fixture.rs").write_text(text.replace(old,"type Machine = InstrumentedScheduler<Recorder, Identity, RecordingHash>;"))
    shutil.copyfile(VECTORS,work / VECTORS.name)
    capture([*build,work / VECTORS.name],work)
    _, output = capture([work / "vectors"],work)
    if output.strip() != EXPECTED or legacy.strip() != json.loads(PRIOR.read_bytes())["runtime"]:
        raise ValueError(f"unexpected runtime coverage\n{legacy}{output}")
    return {"receipt_work":output.strip(), "original_scheduler":legacy.strip()}


def reject(work,root,flags):
    results = {}
    for name,(filename,fn,old,new) in MUTATIONS.items():
        path = root.with_name(filename)
        source = path.read_text()
        if source.count(old)!=1: raise ValueError(f"ambiguous control {name}")
        path.write_text(source.replace(old,new))
        try:
            status,log = capture([*flags,root],work,ok=False)
        finally:
            path.write_text(source)
        starts = list(re.finditer(r"^[ \t]*(?:pub )?(?:proof )?fn (\w+)[<(]",source,re.M))
        index = next(i for i,m in enumerate(starts) if m[1]==fn)
        lo = source.count("\n",0,starts[index].start())+1
        hi = source.count("\n",0,starts[index+1].start())+1 if index+1<len(starts) else source.count("\n")+2
        errors = re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)"
                            r"\n\s*--> [^\n]*"+re.escape(filename)+r":(\d+):\d+",log,re.M)
        local = sorted({kind for kind,line in errors if lo<=int(line)<hi})
        if (not status or not local or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?$",log,re.M)
                or re.search(r"timeout|timed out|rlimit|resource limit|partial verification|error\[E",log,re.I)):
            raise ValueError(f"expected a semantic failure of {fn} for {name}\n{log}")
        results[name] = {"method":fn,"diagnostics":local}
    return results


def run(work,verus,rustc):
    images = native()
    root = stage(work)
    tools = json.loads(PRIOR.read_bytes())["tools_sha256"]
    for name,digest in tools.items():
        check_hash(verus.parent / name,digest)
    flags = [verus, "--crate-type","lib","--crate-name","application_scheduler","--no-cheating","--num-threads","3",
             "--triggers-mode","silent","--out-dir",work]
    count = strict([*flags,root],work)
    if count != 174: raise ValueError(f"unexpected number of verified items: {count}")
    runtime = vectors(work,root,verus,rustc)
    controls = reject(work,root,flags)
    files = (Path(__file__), ARTICLE, PATCH, VECTORS, PRIOR, NATIVE, HERE/"check_application_scheduler.py",
             HERE/"application_scheduler_vectors.rs", HERE/"check_executable_observer.py")
    return {"verified_including_dependencies":count,"runtime":runtime,"semantic_controls":controls,
            "native_events":CASES,"service_elf_sha256":images,"tools_sha256":tools,
            "rustc":capture([rustc,"-Vv"],work)[1].strip(),
            "input_sha256":{str(p.resolve().relative_to(ROOT)):sha(p) for p in files},
            "staged_sha256":{p.name:sha(p) for p in sorted(root.parent.glob("*.rs"))}}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",default="rustc")
    args=parser.parse_args()
    if not args.verus: parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp),args.verus.resolve(),args.rustc),indent=2,sort_keys=True))
