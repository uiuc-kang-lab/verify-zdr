#!/usr/bin/env python3
"""Verify and execute the bounded receipt observer against the selected public game."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import check_receipt_hybrid as hybrid

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CODE = HERE / "receipt_observer.rs"
VECTORS = HERE / "receipt_observer_vectors.rs"
CONTROLS = {
    "last_request_wins": ("select", " && p.raw.is_none()", ""),
    "cross_the_write_cut": ("byte_at", "if i>=w || i>=limit {return None;}", "if i>w || i>=limit {return None;}"),
    "use_receipt_header_as_digest": ("byte_at", "Some(frame[pos as usize])", "Some(frame[(pos-4) as usize])"),
    "always_use_hit_lane": ("guess", "{&c.on_hit} else {&c.on_miss}", "{&c.on_hit} else {&c.on_hit}"),
    "lose_complement": ("guess", "complement!=(v==Some(next.value))", "v==Some(next.value)"),
    "ignore_observed_digest_byte": ("matched_value", "(j<r.len() ==> r[j]==s[j])", "true"),
    "extend_header_by_one": ("header_test", "<8+a.request.unwrap().len()", "<9+a.request.unwrap().len()"),
}

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def capture(cmd, work, *, ok=True):
    p = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=1200)
    log = p.stdout + p.stderr
    if ok and p.returncode:
        raise ValueError(f"command failed ({p.returncode})\n{log}")
    return p.returncode, log


def strict(cmd, work):
    _, output = capture(cmd, work)
    m = re.search(r"^verification results:: (\d+) verified, 0 errors\s*$", output, re.M)
    if not m or "partial verification" in output:
        raise ValueError("incomplete strict replay\n" + output)
    return int(m[1])


def source(verus, rustc):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        module = work / "receipt_observer.rs"
        code = CODE.read_text()
        module.write_text(code)
        base = [verus, "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent",
                "--out-dir", work]
        boundary = strict([*base, "--crate-name", "confined_boundary", "--no-cheating", "--compile",
                           "--export", work / "boundary.vir", ROOT / "tee/boundary/src/lib.rs"], work)
        verify = [*base, "--crate-name", "receipt_observer", "--import", f"confined_boundary={work}/boundary.vir",
                  "--extern", f"confined_boundary={work}/libconfined_boundary.rlib"]
        observer = strict([*verify, "--no-cheating", "--compile", module], work)
        capture([rustc, "--edition=2021", "-O", VECTORS, "--extern", f"receipt_observer={work}/libreceipt_observer.rlib",
                 "-L", f"dependency={verus.parent}", "-L", f"dependency={work}", "-o", work / "vectors"], work)
        runtime = json.loads(capture([work / "vectors"], work)[1])
        if (min(runtime["true"],runtime["false"],runtime["absent_bytes"]) <= 0
                or runtime["hit"] + runtime["miss"] != runtime["guesses"]
                or runtime["guesses"] != runtime["complements"]):
            raise ValueError("incomplete executable coverage")
        rejected = {}
        for name, (function, old, new) in CONTROLS.items():
            if code.count(old) != 1:
                raise ValueError("expected one mutation site: " + name)
            module.write_text(code.replace(old, new))
            status, log = capture([*verify, "--verify-root", "--verify-function", function, module], work, ok=False)
            semantic = re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied[^\n]*)$", log, re.M)
            if (not status or not semantic or not re.search(r"receipt_observer\.rs:\d+:\d+", log)
                    or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                    or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
                raise ValueError("missing semantic rejection for " + name + "\n" + log)
            rejected[name] = {"function": function, "diagnostic": semantic[1]}
        return {"strict_boundary": boundary, "strict_observer": observer, "runtime": runtime,
                "rejected_controls": rejected, "tools_sha256":
                    {p: sha(verus.parent/p) for p in ["verus", "rust_verify", "vstd.vir", "z3"]}}


def packet():
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        subprocess.run([sys.executable, HERE / "check_receipt_hybrid.py", "--phase", "packet"],
                       env=os.environ | {"ZDR_PROOF_OUTPUT": tmp}, cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL, timeout=1800)
        data = json.loads((directory / "packet.json").read_bytes())
        symbolic = data["queries"]["bit_secrecy"]
        names = set(re.findall(r"\btime_\d+\b", symbolic))
        times = {}
        while names:
            name = names.pop()
            if name not in times:
                times[name] = data["time_aliases"][name]
                names.update(re.findall(r"\btime_\d+\b", times[name]))
        if not symbolic or not times:
            raise ValueError("missing bit-secrecy resource term")
        game = hybrid.game
        game.OUT = directory
        name = "receipt-leaks-plaintext"
        old, new, expected = game.MODEL_CONTROLS[name]
        original = (directory / "packet/game.cv").read_text()
        record, output = game.model_proof(name, game.replace_once(original, old, new))
        passed = game.noise.proven_targets(output, game.TARGETS)
        failed = [line for line in output.splitlines() if line.startswith("RESULT Could not prove ")]
        if (set(passed) != set(game.TARGETS) - expected or len(failed) != 1
                or any(game.TARGETS[k] not in failed[0] for k in expected)
                or "All queries proved." in output or "\nError:" in output):
            raise ValueError("the real leaked-plaintext mutation did not lose bit secrecy")
        return {"version": data["version"], "game_sha256": sha(directory / "packet/game.cv"),
                "public_outputs": data["wire_schema"], "bit_experiment": data["application"]["bit_experiment"],
                "input_hashes": data["input_hashes"], "proved_queries": sorted(data["queries"]),
                "bit_secrecy": symbolic, "time_aliases": dict(sorted(times.items())),
                "rejected_controls": {name: {"game_sha256": record["model_sha256"],
                                            "unproved": sorted(expected), "proved": sorted(passed)}}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--phase", required=True, choices=("source", "packet"))
    p.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS", ROOT/".tools/verus/verus-x86-linux/verus"))
    p.add_argument("--rustc", default="rustc")
    a = p.parse_args()
    print(json.dumps(source(a.verus.resolve(), a.rustc) if a.phase=="source" else packet(), indent=2))
