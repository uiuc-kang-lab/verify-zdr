#!/usr/bin/env python3
"""Verify generated second flights, addressed bounded commits and stopped reads."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from gen_stage import HERE, stage
from samples import runtime

RING = "proof/stopped-ring-schedule/evidence.json"
AUTH = "proof/noise-packets/response_authority_evidence.json"
TCP = "proof/committed-tcp-reader/evidence.json"
HANDOFF = "proof/noise-packets/source_transport_handoff_evidence.json"
PINS = {HANDOFF: "58d45950b5ca9794e322d9f8fb0aefd4b5e6d6787405ea8827d9fb5519b0e8a7", RING: "e5954946018583154f1f762319df78afb1e2049b2e45a5492f3d4a35a914a9fd",
        AUTH: "90db643daa137c8c531d7ed66074a31f2466c830d1f0a398c446431c5fee8a5b",
        TCP: "f4c3617e584b7f0668af6f44854e6973f0155c0bfa885bc21f99cf89b7c56108"}
OWN = ("README.md", "gen_stage.py", "generate.rs", "emit.rs", "check.py", "vectors.rs", "samples.py")
CONTROLS = (
    ("different_ephemeral", "this_generate.rs", "generated_flight",
     "generate", "p.import(ephemeral_seed)", "p.import(static_seed)"),
    ("false_frame_length", "this_generate.rs", "generated_flight",
     "generate", "write_word(&mut wire,0,48)", "write_word(&mut wire,0,47)"),
    ("forget_actual_draw", "noise_nk.rs", "noise_nk", "finish_recorded",
     "*picked=Ghost(Some(ephemeral.view()))", "*picked=Ghost(None)"),
    ("skip_gate", "this_emit.rs", "generated_commit", "tick",
     "if gate.done(){return Result::Stopped;}", "if false{return Result::Stopped;}"),
    ("consume_on_full", "this_emit.rs", "generated_commit", "tick",
     "self.held=Some(token);Result::Full", "self.flight.consume(n);self.held=Some(token);Result::Full"),
    ("publish_scratch_tail", "this_emit.rs", "generated_commit",
     "read", "gate.publish(&out[..n])", "gate.publish(&out[n..])"),
    ("waive_different_bytes", "this_emit.rs", "generated_commit",
     "payload_charge", "if a==b{0nat}else{w}", "if a.len()==b.len(){0nat}else{w}"),
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(root):
    result = {}
    for name, expected in PINS.items():
        require(sha(root / name) == expected, "parent changed: " + name)
        result[name] = json.loads((root / name).read_bytes())
    for r in (RING, TCP):
        for rel, expected in result[r]["inputs_sha256"].items():
            require(sha(root / rel) == expected, "source changed: " + rel)
    handoff = result[HANDOFF]["input_sha256"]
    require(handoff[AUTH] == PINS[AUTH], "different source authority")
    for rel in ("tee/boundary/src/noise_nk.rs", "tee/src/noise.rs", "tee/src/memory.rs", "tee/Cargo.lock"):
        require(sha(root/rel) == handoff[rel], "different crypto source "+rel)
    boundary = result[AUTH]["production_boundary_sha256"]
    require({str(p.relative_to(root)): sha(p) for p in (root / "tee/boundary/src").rglob("*.rs")} == boundary,
            "production boundary differs")
    require(result[RING]["images"] == result[TCP]["images"], "profile mismatch")
    return result


def run(args, cwd):
    return subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=700)


def mutations(entry, flags):
    results = {}
    for name, filename, module, function, old, new in CONTROLS:
        path = entry.with_name(filename)
        before = path.read_text()
        require(before.count(old) == 1, "mutation anchor changed: " + name)
        path.write_text(before.replace(old, new))
        try:
            p = run([*flags, "--verify-only-module", module, "--verify-function", "*"+function, entry], entry.parent)
        finally:
            path.write_text(before)
        finding = re.search(
            r'^error: (assertion failed|(?:precondition|postcondition) not satisfied)', p.stdout, re.M)
        require(p.returncode and finding and filename+":" in p.stdout and
                re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", p.stdout) and
                not re.search(r"error\[E|timed out|resource limit|internal error|no function", p.stdout, re.I),
                name+"\n"+p.stdout)
        results[name] = dict(function=module+"::"+function, diagnostic=finding[1])
        print("rejected", name, file=sys.stderr, flush=True)
    return results


def finish(root, entry, rec, count, rt, controls):
    inputs = {"proof/generated-responder-commit/"+n: sha(HERE/n) for n in OWN}
    for rel in ("tee/Cargo.lock", "tee/src/noise.rs", "tee/src/memory.rs", "proof/committed-tcp-reader/tcp_reader.py"):
        inputs[rel] = sha(root/rel)
    staged = {p.name: sha(p) for p in sorted(entry.parent.glob("*.rs"))}
    return dict(schema="generated-responder-commit-v1", source_revision="81865440169310e3f77ae65c3e5979c616960300",
                parents_sha256=PINS, inputs_sha256=inputs, staged_sha256=staged, images=rec[RING]["images"],
                game_sha256=rec[RING]["game_sha256"], tools_sha256=rec[RING]["tools_sha256"], rustc=rec[RING]["rustc"],
                strict_join=count, semantic_controls=controls, runtime=rt,
                scope=dict(entry="generated_commit::Setup::receive", source="noise_nk::finish_responder",
                           generator="generated_flight::generate", commit="generated_commit::Writer::tick",
                           read="generated_commit::read", loss="schedule_loss::unit", framed_bytes=52,
                           external_ciphertext_input=False, requires_session_and_key_coupling=True,
                           production_key_law=None, production_probability=None, whole_simulator_time=None))


def build(root, work, v):
    rec = read(root)
    entry, flags = stage(root, work, v)
    p = run([*flags, "--no-cheating", "--compile", entry], work)
    count = re.search(r"^verification results:: (\d+) verified, 0 errors$", p.stdout, re.M)
    require(p.returncode == 0 and count and "partial verification" not in p.stdout, p.stdout)
    print("strict", count[1], file=sys.stderr, flush=True)
    rt = runtime(root, entry, work, v, rec[TCP])
    return finish(root, entry, rec, int(count[1]), rt, mutations(entry, flags))


def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("--sources", type=Path, default=HERE.parents[1])
    cmd.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    cmd.add_argument("--check", action="store_true")
    a = cmd.parse_args()
    if not a.verus:
        cmd.error("source scripts/env.sh or set --verus")
    with tempfile.TemporaryDirectory(prefix="generated-second-") as tmp:
        evidence = build(a.sources.resolve(), Path(tmp), a.verus.resolve())
    data = (json.dumps(evidence, sort_keys=True, indent=2)+"\n").encode()
    if a.check:
        require(data == (HERE/"evidence.json").read_bytes(), "receipt differs")
        print("Verified", sha(HERE/"evidence.json"))
    else:
        (HERE/"evidence.json").write_bytes(data)


if __name__ == "__main__":
    main()
