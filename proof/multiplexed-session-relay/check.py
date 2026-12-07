#!/usr/bin/env python3
"""Verify the FIFO, reconstruct the production copy body and run its host exercise."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STAGER = runpy.run_path(str(HERE / "stage.py"))
PRODUCTION = ROOT / "tee/nitro/src/bin/relay.rs"
EXPECTED_RELAY = "55240d798b40a92a00bed4d4db19ed38b6c3fa416559ec03bc488bba2201fdfd"
ARTICLE = HERE / "relay.rs"
CONTROLS = [
    ("read another connection's equal-offset byte", "source_byte",
     "if e.id==id && e.to_service==d && e.write {", "if e.to_service==d && e.write {"),
    ("read from either direction", "source_byte",
     "if e.id==id && e.to_service==d && e.write {", "if e.id==id && e.write {"),
    ("restart the consumed offset on each read", "receive",
     "let offset=base+n;", "let offset=n;"),
    ("allow a pending backlog at a new exchange boundary", "direction_between",
     "0<=start<=end<=t.len(),drained(t.take(start),id),", "0<=start<=end<=t.len(),"),
]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(args, work):
    process = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=120)
    return process.returncode, process.stdout + process.stderr


def run(args, work):
    code, output = capture(args, work)
    if code:
        raise ValueError(output)
    return output


def copy_body():
    if sha(PRODUCTION) != EXPECTED_RELAY:
        raise ValueError("changed production relay")
    text = PRODUCTION.read_text()
    start = text.index("    let mut tcp_read = tcp.try_clone()?;")
    end = text.index("\n}", start)
    return text[start:end]


def controls(base, lib, work):
    article = lib.with_name("multiplexed_session_relay.rs")
    original = article.read_text()
    failed = {}
    for label, function, old, new in CONTROLS:
        start = original.index("fn " + function + "(")
        end = original.index("\n}", start) if function != "receive" else original.index("\n    }\n}", start)
        body = original[start:end]
        if body.count(old) != 1:
            raise ValueError("changed mutation site " + label)
        try:
            article.write_text(original[:start] + body.replace(old, new) + original[end:])
            status, log = capture([*base, "--verify-only-module", "multiplexed_session_relay",
                                   "--verify-function", "*" + function, lib], work)
        finally:
            article.write_text(original)
        errors = set(re.findall(r"^error: (assertion failed|postcondition not satisfied|"
                                r"precondition not satisfied|invariant not satisfied[^\n]*)$", log, re.M))
        if (not status or not errors or "multiplexed_session_relay.rs:" not in log
                or re.search(r"resource limit|rlimit|timed? ?out|timeout|error\[E",log,re.I)
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?",log,re.M)):
            raise ValueError(label + "\n" + log)
        failed[label] = dict(function=function, errors=sorted(errors))
    return failed


def check(verus, rustc, work):
    lib = STAGER["stage"](work)
    base = [verus, "--crate-type", "lib", "--crate-name", "relay", "--num-threads", "1", "--triggers-mode", "silent"]
    result = run([*base, "--no-cheating", "--compile", "--out-dir", work, lib], work)
    positive = re.search(r"^verification results:: (\d+) verified, 0 errors$",result,re.M)
    if not positive or "partial verification" in result:
        raise ValueError(result)
    failed = controls(base, lib, work)
    body = copy_body()
    vectors = (HERE / "vectors.rs").read_text()
    marker = "    // PRODUCTION_TWO_WAY_COPY"
    if vectors.count(marker) != 1:
        raise ValueError("changed host relay binding")
    harness = work / "vectors.rs"
    harness.write_text(vectors.replace(marker, body))
    executable = work / "vectors"
    run([rustc, "--edition=2021", "-Cstrip=symbols", harness, "--extern", f"relay={work}/librelay.rlib",
         "-L", f"dependency={verus.parent}", "-o", executable], work)
    runtime = json.loads(run([executable], work))
    if runtime != {"fifo_connections": 3, "host_relay_instances": 4, "undelivered_bytes_at_stop": 2}:
        raise ValueError("changed runtime coverage")
    inputs = [p for p in HERE.iterdir() if p.suffix in {".rs",".py",".md"}]
    inputs += [PRODUCTION, ROOT / "tee/boundary/src/effects.rs"]
    return {
        "schema":1, "strict_verus_obligations":int(positive[1]), "verus_threads":1,
        "staged_modules_sha256":{p.name:sha(p) for p in [lib, lib.with_name("effects.rs"),
                                                       lib.with_name("multiplexed_session_relay.rs")]},
        "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs},
        "tools_sha256":{n:sha(verus.parent/n) for n in ["verus","rust_verify","vstd.vir","z3"]},
        "host_rustc_sha256":sha(rustc), "compiled_host_copy_body_sha256":hashlib.sha256(body.encode()).hexdigest(),
        "runtime":runtime, "semantic_controls":failed,
        "theorems":["multiplexed_session_relay::peer_prefixes","multiplexed_session_relay::read_origin",
                    "multiplexed_session_relay::batch_projection"],
        "endpoint_source":["multiplexed_session_relay::Relay::send","multiplexed_session_relay::Relay::receive"],
        "requires_correct_connection_association":True, "requires_fifo_refinement_for_deployed_sockets":True,
        "live_vsock_exercised":False, "hardware_or_operator_release_selected":False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--rustc",type=Path,default=ROOT/".tools/rustup/toolchains/1.100.0-x86_64-unknown-linux-gnu/bin/rustc")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    if args.verus is None:
        parser.error("source scripts/env.sh or pass --verus")
    with tempfile.TemporaryDirectory(prefix="multiplexed-relay-") as directory:
        evidence = json.dumps(check(args.verus.resolve(),args.rustc.resolve(),Path(directory)),sort_keys=True,indent=2)+"\n"
    if args.check:
        if evidence != (HERE / "evidence.json").read_text():
            raise ValueError("different relay receipt")
        print("matched multiplexed relay evidence")
    else:
        print(evidence,end="")
