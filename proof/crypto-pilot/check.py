#!/usr/bin/env python3
"""Verify the real receipt game hop and reject semantic counterexamples.

Run from a shell that sourced scripts/env.sh. This creates snapshot-bound,
unsigned local evidence in target/crypto-pilot. It never installs tools.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tee/boundary"))
from mutation_verus import rejected

OUT = ROOT / "target" / "crypto-pilot"
OUT.mkdir(parents=True, exist_ok=True)
(OUT / "check-receipt.json").unlink(missing_ok=True)
os.environ.setdefault("RUST_MIN_STACK", "67108864")
VERUS = Path(os.environ["ZDR_VERUS"]).resolve()
MUTATIONS = [
    ("reuse-first-sample", "Seq::new(samples.len(),|i:int|f(samples[i]))",
     "Seq::new(samples.len(),|i:int|f(samples[0]))"),
    ("overcount-acceptance", "if accept(samples.last()) { 1nat }",
     "if accept(samples.last()) { 2nat }"),
    ("receipt-hashes-empty-input", "D::digest(input.ciphertext)@",
     "D::digest(Seq::empty())@"),
    ("receipt-omits-framing", "effects::frame(D::digest(input.ciphertext)@).take(input.cut as int)",
     "D::digest(input.ciphertext)@.take(input.cut as int)"),
    ("undercount-hash-queries", "queries(inputs.drop_last())+if inputs.last().attempted { 1nat }",
     "queries(inputs.drop_last())+if inputs.last().attempted { 0nat }"),
    ("extra-simulator-hash-query", "let digest=oracle.evaluate(ciphertext);",
     "let _unused=oracle.evaluate(ciphertext); let digest=oracle.evaluate(ciphertext);"),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    paths = list((ROOT / "tee/boundary/src").rglob("*.rs"))
    paths += list((ROOT / "proof/crypto-pilot").rglob("*.rs"))
    paths += [ROOT / p for p in [
        "proof/crypto-pilot/check.py", "proof/crypto-pilot/verify.sh", "tee/boundary/mutation_verus.py",
        "proof/crypto-pilot/probe-tools.sh", "proof/crypto-pilot/README.md",
        "tee/Cargo.toml", "tee/Cargo.lock", "tee/nitro/src/protocol.rs",
        "tee/src/channel.rs", "tee/vendor/snow/src/handshakestate.rs",
        "tee/vendor/snow/src/transportstate.rs", "tee/vendor/snow/src/cipherstate.rs",
        "tee/vendor/snow/src/symmetricstate.rs",
    ]]
    return {str(p.relative_to(ROOT)): digest(p) for p in sorted(paths)}


def run(label, args, failure_at=None):
    started = time.monotonic()
    # Export checks the whole boundary crate. Keep Verus's solver budgets and
    # let the release job control elapsed time across differently sized hosts.
    result = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = OUT / (label + ".log")
    log.write_text(result.stdout)
    counts = re.findall(r"verification results:: (\d+) verified, (\d+) errors?", result.stdout)
    if failure_at is not None:
        if not rejected(result, failure_at):
            raise RuntimeError(f"{label}: expected a proof error in {failure_at}; inspect {log}")
    elif (result.returncode != 0 or not counts or not any(int(ok) for ok, _ in counts)
          or any(int(errors) for _, errors in counts)):
        raise RuntimeError(f"{label}: verification failed; inspect {log}")
    return {"label": label, "command": args, "returncode": result.returncode,
            "expected_semantic_failure": failure_at is not None, "counts": counts,
            "seconds": round(time.monotonic() - started, 3),
            "log": log.name, "log_sha256": digest(log)}


initial = inputs()
results = []
protocol = (ROOT / "tee/nitro/src/protocol.rs").read_text()
channel = (ROOT / "tee/src/channel.rs").read_text()
# These guards bind the manually reviewed native instantiation; they are not
# claimed to verify Rust/FFI or SHA implementation semantics.
for anchor in ["impl effects::Hash for ReceiptHash", "Sha256::digest(bytes).into()",
               "effects::request::<_,_,ReceiptHash>"]:
    if protocol.count(anchor) != 1:
        raise RuntimeError("Native receipt instantiation changed; review correspondence: " + anchor)
if 'pub const NOISE_PROTOCOL: &str = "Noise_NK_25519_ChaChaPoly_SHA256";' not in channel:
    raise RuntimeError("Noise profile changed; review the pilot scope")
with tempfile.TemporaryDirectory(prefix="zdr-receipt-reduction-") as tmp:
    build = Path(tmp)
    source = ROOT / "proof/crypto-pilot/src/lib.rs"
    boundary = ROOT / "tee/boundary/src/lib.rs"
    export = [str(VERUS), "--crate-name", "confined_boundary", "--crate-type", "lib",
              "--no-cheating", "--triggers-mode", "silent", "--export", str(build / "boundary.vir"),
              "--compile", "--out-dir", str(build), str(boundary)]
    results.append(run("boundary", export))
    command = [str(VERUS), "--crate-name", "receipt_reduction", "--crate-type", "lib",
               "--no-cheating", "--triggers-mode", "silent", "--import",
               "confined_boundary=" + str(build / "boundary.vir"), "--extern",
               "confined_boundary=" + str(build / "libconfined_boundary.rlib")]
    results.append(run("receipt-reduction", command + ["--compile", "--out-dir", str(build), str(source)]))
    original = source.read_text()
    for label, old, new in MUTATIONS:
        if original.count(old) != 1:
            raise RuntimeError(f"Mutation {label} no longer matches exactly once")
        mutant = build / label / "lib.rs"
        mutant.parent.mkdir()
        mutant.write_text(original.replace(old, new))
        results.append(run(label, command + [str(mutant)], failure_at=mutant))

    # The crucial executable correspondence mutant changes the real producer
    # of receipt bytes, rather than only the mathematical postprocessor.
    cloned = build / "boundary-mutant"
    shutil.copytree(boundary.parent, cloned)
    effects = cloned / "effects.rs"
    original_effects = effects.read_text()
    anchor = "let digest=D::sha256(&incoming[..n]);"
    if original_effects.count(anchor) != 1:
        raise RuntimeError("Production receipt call changed: update the correspondence audit")
    effects.write_text(original_effects.replace(anchor, "let digest=D::sha256(&plaintext[..n-16]);"))
    results.append(run("production-receipt-hashes-plaintext", [str(VERUS), "--crate-type", "lib",
        "--no-cheating", "--triggers-mode", "silent", str(cloned / "lib.rs")], failure_at=effects))

final = inputs()
if initial != final:
    raise RuntimeError("Inputs changed during the check; rerun against a stable snapshot")

version = subprocess.run([str(VERUS), "--version"], text=True, capture_output=True, check=True).stdout.strip()
receipt = {"schema": "zdr.crypto-receipt-reduction.v1", "kind": "unsigned-local-check",
    "claim": "Exact finite-probability ciphertext-receipt postprocessing reduction; not Noise security",
    "source_sha256": final, "verus": {"path": str(VERUS), "version": version,
        "sha256": digest(VERUS), "distribution_sha256": {
            p.name: digest(p) for p in sorted(VERUS.parent.iterdir()) if p.is_file()}}, "checks": results,
    "retained_assumptions": ["Verus, vstd and SMT soundness", "source compiler and native hash adapter",
        "base Noise/attestation security", "finite uniform tape interpretation",
        "receipt eligibility and failure scheduling belong to the base observation"]}
(OUT / "check-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(f"Receipt reduction verified; {len(MUTATIONS) + 1} semantic mutations rejected. Evidence: {OUT}")
