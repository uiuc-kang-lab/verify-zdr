"""Verify the addressed application scheduler with the original staged first-flight modules."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_executable_observer import capture, sha, strict
from check_traffic_backend import BASES, stage_traffic_backend

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


RECEIPTS = {
    "traffic_backend_evidence.json": "e7ad51e7ab257f1bab05914b5aa52caf74501fa29d6ae7101c0c0fbcf63f51fb",
    "application_frame_evidence.json": "65e35e7266f80e4049deeaa5400a1375aca9259d635f90f3358ccbdddce94cba",
    "length-dummy-evidence.json": "170b38cb626aa53671bc028cfe872e290af9ece16ffe76f19d1f2a6967626150",
}

EXPECTED = ("two interleaved sessions, four canonical length endpoints, sixteen refused lengths, "
            "successful and failed flushes")
STAGED_FACADE = {
    "application_lane.rs": "46239d694980153725f50affa7519e1ea7d24317447e1420edbd9599cbc80bc1",
    "application_scheduler.rs": "e5ede82f8eb0a5c24e89300bd5d122d151d5f8386d2b39364cdec43db3e0e7a0",
    "public_record.rs": "55bdf7f0e88e45372bcc3ee60f557e69d6b199339e1f2f1398af04c8b8783b2b",
}


def check_hash(path, expected):
    if sha(path) != expected:
        raise ValueError(f"unexpected digest for {path.name}")


def receipt(name):
    path = HERE / name
    check_hash(path, RECEIPTS[name])
    return json.loads(path.read_bytes())


def stage_scheduler(work: Path) -> Path:
    """Return the crate root with the repository's relative module layout intact."""
    folder = Path(work) / "proof/noise-packets"
    traffic = receipt("traffic_backend_evidence.json")
    for name in ("check_traffic_backend.py", "check_executable_observer.py"):
        check_hash(HERE / name, traffic["input_sha256"][name])
    stage_traffic_backend(folder)
    for base in BASES:
        name = base + ".rs"
        check_hash(folder / name, traffic["staged_sha256"][name])
    frame = receipt("application_frame_evidence.json")["source_sha256"]
    for name in ("proof/noise-packets/application_frame.rs", "tee/boundary/src/offer.rs"):
        check_hash(ROOT / name, frame[name])
    for file in ("application_frame.rs", "application_lane.rs", "application_scheduler.rs"):
        shutil.copyfile(HERE / file, folder / file)
    # Bring the identical executable record constructor and its length/content
    # specifications into this crate without building the independent law modules.
    dummy_path = HERE / "length_dummy.rs"
    dummy = receipt("length-dummy-evidence.json")
    check_hash(dummy_path, dummy["source"]["inputs_sha256"][str(dummy_path.relative_to(ROOT))])
    source = dummy_path.read_text()
    defs = source[source.index("#[derive(Clone,Copy,PartialEq,Eq)]"):source.index("pub open spec fn synthetic_id")]
    body = source[source.index("pub fn from_length("):source.index("pub fn send<P:Primitives>")]
    (folder / "public_record.rs").write_text("use vstd::prelude::*;\nverus! {\n" + defs + body + "}\n")
    codec = Path(work) / "tee/boundary/src/offer.rs"
    codec.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / "tee/boundary/src/offer.rs", codec)
    for name, digest in STAGED_FACADE.items():
        check_hash(folder / name, digest)
    return folder / "application_scheduler.rs"


# Each mutation changes exactly one executable expression. The verifier must
# reject the mutated method itself with a proof diagnostic.
CONTROLS = {
    "allow_unbacked_traffic_feedback": ("setup", "Command::Feedback(Input::Start | Input::Context | Input::Prologue, _,_) => {}",
        "Command::Feedback(_, _,_) => {}"),
    "open_after_failed_first_flush": ("first_flush", "let next = if ok { Seat::Application(Lane::client(id)) }",
        "let next = if true { Seat::Application(Lane::client(id)) }"),
    "promote_unmatched_responder": ("respond", "Lane::server(id,reply.flight(),r.matched)",
        "Lane::server(id,reply.flight(),true)"),
    "invert_send_selection": ("advance", "lane.seal(sessions, plain, flag)", "lane.seal(sessions, plain, !flag)"),
    "substitute_dummy_response_for_request": ("advance", "Some(public_record::Role::Request),",
        "Some(public_record::Role::Response),"),
    "admit_short_inference_request": ("advance", "Stage::RequestInput if n >= 17 &&", "Stage::RequestInput if n >= 16 &&"),
    "forget_flush_failure": ("advance", "lane.flush(ok)", "lane.flush(true)"),
    "ignore_receipt_decision": ("advance", "lane.receipt_decision(attempted)", "lane.receipt_decision(true)"),
    "advance_the_wrong_peer": ("step", "Self::advance(&mut self.clients,&mut self.sessions,id,event)",
        "Self::advance(&mut self.clients,&mut self.sessions,0,event)"),
}


def reject(work, root, flags, baseline):
    source = root.read_text()
    starts = list(re.finditer(r"^    (?:pub )?fn (\w+)\b", source, re.M))
    receipt = {}
    for label, (method, old, new) in CONTROLS.items():
        found = next(i for i, start in enumerate(starts) if start[1] == method)
        lo = starts[found].start()
        hi = starts[found + 1].start() if found + 1 < len(starts) else len(source)
        code = source[lo:hi]
        if code.count(old) != 1:
            raise ValueError(f"ambiguous mutation for {label}")
        root.write_text(source[:lo] + code.replace(old, new) + source[hi:])
        try:
            status, log = capture([*flags, root], work, ok=False)
        finally:
            root.write_text(source)
        first, last = source.count("\n", 0, lo) + 1, source.count("\n", 0, hi) + 1
        errors = re.findall(r"^error: (assertion failed|postcondition not satisfied|precondition not satisfied)"
                            r"\n\s*--> [^\n]*application_scheduler\.rs:(\d+):\d+", log, re.M)
        if (not status or not errors or any(not first <= int(line) < last for _, line in errors)
                or not re.search(rf"^verification results:: {baseline-1} verified, 1 errors?$", log, re.M)
                or re.search(r"timeout|timed out|rlimit|resource limit|partial verification|error\[E", log, re.I)):
            raise ValueError(f"{label} failed to reject the intended method\n{log}")
        receipt[label] = {"method": method, "diagnostics": sorted({kind for kind, _ in errors})}
    return receipt


def run(work, verus, rustc):
    root = stage_scheduler(work)
    folder = root.parent
    tools = receipt("traffic_backend_evidence.json")["tool_sha256"]
    for name, digest in tools.items():
        check_hash(verus.parent / name, digest)
    flags = [verus, "--crate-name", "application_scheduler", "--crate-type", "lib", "--no-cheating",
             "--triggers-mode", "silent", "--num-threads", "3", "--out-dir", work]
    count = strict([*flags, root], work)
    if count != 166:
        raise ValueError(f"expected 166 verified items, got {count}")
    vectors = HERE / "application_scheduler_vectors.rs"
    deps = ["-L", f"dependency={verus.parent}"]
    capture([rustc, "--edition=2021", "--crate-name", "application_scheduler", "--crate-type", "rlib",
             "--out-dir", work, *deps, "--extern", f"vstd={verus.parent}/libvstd.rlib", root], work)
    capture([rustc, "--edition=2021", *deps, "--extern", f"application_scheduler={work}/libapplication_scheduler.rlib",
             "-o", work / "vectors", vectors], work)
    _, runtime = capture([work / "vectors"], work)
    if runtime.strip() != EXPECTED:
        raise ValueError("unexpected scheduler vector result")
    controls = reject(work, root, flags, count)
    inputs = [Path(__file__), HERE / "check_executable_observer.py", HERE / "check_traffic_backend.py",
              HERE / root.name, HERE / "application_frame.rs", HERE / "application_lane.rs", HERE / "length_dummy.rs",
              ROOT / "tee/boundary/src/offer.rs", vectors, *(HERE / name for name in RECEIPTS)]
    _, compiler = capture([rustc, "-Vv"], work)
    return {"verified_including_dependencies": count, "runtime": runtime.strip(), "semantic_controls": controls,
            "staged_sha256": {p.name: sha(p) for p in sorted(folder.glob("*.rs"))},
            "input_sha256": {str(p.resolve().relative_to(ROOT)): sha(p) for p in inputs},
            "tools_sha256": tools,
            "rustc": compiler.strip()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or supply --verus")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(run(Path(tmp), args.verus.resolve(), args.rustc), indent=2, sort_keys=True))
