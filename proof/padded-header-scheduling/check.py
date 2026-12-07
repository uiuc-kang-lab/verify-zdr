"""Verify the experimental padded request/response header scheduler."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / "proof/shared-responder-v2/stopped-response-game-evidence.json"
PARENT_SHA = "f0574883e9abb57e934352e71bab7a21e52a5495099187c6eb3722bfe4846e04"
ARTICLE = Path("proof/padded-header-scheduling/schedule.rs")
IMPORTS = [Path("proof/padded-record/codec.rs"), Path("tee/boundary/src/records.rs"), Path("tee/boundary/src/offer.rs")]
MUTATIONS = {
    "omit_inner_length_on_request": ("header", "Role::Request=>29u32", "Role::Request=>25u32"),
    "read_the_request_header_on_response": ("header", "Role::Response=>30u32", "Role::Response=>29u32"),
    "pad_to_the_private_record_length": ("exact", "overhead(role) + cap - record.len()", "record.len() - record.len()"),
    "invent_a_reached_read": ("every_deadline", "read(offer::word_bytes(predicted(role,cap)),c)",
                              "if c is Absent {Some(Seq::empty())} else {read(offer::word_bytes(predicted(role,cap)),c)}"),
}



def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(verus):
    if sha(PARENT) != PARENT_SHA:
        raise ValueError("the archived toolchain evidence changed")
    prior = json.loads(PARENT.read_text())
    for name, expected in prior["tools_sha256"].items():
        if sha(verus.parent / name) != expected:
            raise ValueError("different verification dependency " + name)
    rustc = Path(subprocess.check_output(["rustup", "which", "rustc"], text=True).strip())
    if sha(rustc) != prior["rustc_sha256"]:
        raise ValueError("the selected Rust compiler changed")
    sources = [Path(__file__).resolve(), ROOT / ARTICLE, *(ROOT / p for p in IMPORTS)]
    source_hashes = {str(p.relative_to(ROOT)): sha(p) for p in sources}
    source = (ROOT / ARTICLE).read_text()
    with tempfile.TemporaryDirectory(prefix="padded-header-scheduling-") as scratch:
        work = Path(scratch)
        for path in [ARTICLE, *IMPORTS]:
            (work / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, work / path)
        flags = [verus, "--crate-name", "padded_header_scheduling", "--crate-type", "lib",
                 "--num-threads", "1", "--triggers-mode", "silent", "--out-dir", work]

        def run(extra):
            return subprocess.run([*flags, *extra, work / ARTICLE], cwd=work,
                                  env=dict(os.environ, VERUS_Z3_PATH=str(verus.parent / "z3")), stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, timeout=180)

        good = run(["--no-cheating", "--compile"])
        count = re.search(r"^verification results:: (\d+) verified, 0 errors$", good.stdout, re.M)
        if good.returncode or not count or "partial verification" in good.stdout:
            raise RuntimeError(good.stdout)
        rejected = []
        for name, (target, old, new) in MUTATIONS.items():
            if source.count(old) != 1:
                raise ValueError("ambiguous mutation " + name)
            (work / ARTICLE).write_text(source.replace(old, new))
            bad = run(["--verify-root", "--verify-function", target])
            if (bad.returncode != 1 or not re.search(r"^verification results:: \d+ verified, 1 errors\b", bad.stdout, re.M)
                    or not re.search(r"error: (assertion failed|postcondition not satisfied)", bad.stdout)
                    or "schedule.rs:" not in bad.stdout):
                raise RuntimeError(name + "\n" + bad.stdout)
            rejected.append(name)
    if any(sha(ROOT / name) != expected for name, expected in source_hashes.items()):
        raise ValueError("source changed during verification")
    return {
        "schema": "experimental-padded-header-scheduling/v1",
        "parent_tool_record_sha256": PARENT_SHA,
        "source_sha256": source_hashes,
        "tools_sha256": prior["tools_sha256"],
        "rustc_sha256": prior["rustc_sha256"],
        "strict_source_bodies": int(count[1]),
        "rejected_changes": sorted(rejected),

    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("ZDR_VERUS", "verus"))
    args = parser.parse_args()
    verifier = Path(shutil.which(args.verus) or args.verus).resolve()
    print(json.dumps(verify(verifier), indent=2, sort_keys=True))
