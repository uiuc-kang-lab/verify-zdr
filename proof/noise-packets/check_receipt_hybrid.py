#!/usr/bin/env python3
"""Check the Noise wire interface, reported bit advantage and finite receipt reduction."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = Path(os.environ.get("ZDR_PROOF_OUTPUT", ROOT / "target/receipt-channel-hybrid"))
sys.path.insert(0, str(HERE))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


game = load("packet_checker", HERE / "check.py")
checks = load("receipt_checker", HERE.parent / "attested-receipt/check.py")
game.OUT = OUT
checks.OUT = OUT
CHANNELS = (
    "out(c_N_init_send, (counter, ciphertext_data_send, packet_frame(ciphertext_data_send)))",
    "let wire_receipt = packet_frame(receipt_digest(ciphertext_data_rcvd)) in",
    "out(c_client_receipt, wire_receipt)",
)
BIT_EXPERIMENT = (
    "query secret secret_bit [cv_bit].",
    "new secret_bit : bool;",
    "let plaintext = if_fun(secret_bit_I, plaintext_0, plaintext_1) in",
)
CONTROLS = [
    ("incorrect-receipt-header-size", "receipt_channel_hybrid", "aligned_step",
     "let start=if 4+lo<f.len() {4+lo}", "let start=if 3+lo<f.len() {3+lo}"),
    ("suppress-first-discrepancy", "receipt_channel_hybrid", "same_run",
     "Some(reason)=>Some(reason),", "Some(_)=>None,"),
    ("self-comparison-bit-guess", "receipt_channel_hybrid", "channel_advantage",
     "{(w-pass0) as nat+pass1}", "{(w-pass1) as nat+pass1}"),
    ("cross-lane-request", "receipt_channel_hybrid", "append_readout",
     "if l==lane && p.request is None", "if l!=lane && p.request is None"),
    ("emit-receipt-on-request", "receipt_channel_trace", "attempted_frames",
     "receipt:if x.leak.receipt {Some", "receipt:if x.leak.request {Some"),
    ("omit-one-side-sampling-gap", "receipt_channel_trace", "application_test_bound",
     "<= lc+rc+gap0+epsilon+gap1", "<= lc+rc+epsilon+gap1"),
    ("equal-packet-marginal-overclaim", "receipt_channel_trace", "separated_packet_tables",
     "&&& wire::variation(a,b)==4", "&&& wire::variation(a,b)==0"),
    ("use-framed-request-as-raw", "receipt_channel_trace", "released_fields",
     "counter:_,ciphertext,frame:_}=>Wire::Request(lane,ciphertext)",
     "counter:_,ciphertext:_,frame}=>Wire::Request(lane,frame)"),
]


def wire_schema(source):
    if any(source.count(field) != 1 for field in (*CHANNELS, *BIT_EXPERIMENT)):
        raise ValueError("the game does not release the wire fields consumed by the receipt test")


def write_receipt(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def packet():
    noise = game.noise
    source = game.generate()
    wire_schema(source)
    for field in (*CHANNELS, *BIT_EXPERIMENT):
        try:
            wire_schema(source.replace(field, ""))
        except ValueError:
            continue
        raise ValueError(f"wire schema accepted removal of {field}")
    for p in (noise.LIBRARY, game.NOISE / "upstream/NK-PRFODH.cv"):
        if noise.digest(p) != noise.LOCK["reference_hashes"][str(p.relative_to(ROOT))]:
            raise ValueError(f"unexpected pinned model input {p}")
    version = subprocess.check_output([noise.TOOL, "-help"], text=True).splitlines()[0]
    if not version.startswith("Cryptoverif 2.13."):
        raise ValueError(f"unexpected checker {version}")
    selected = [HERE / "check_receipt_hybrid.py", HERE / "check.py", HERE / "prepare_packets.py",
                game.NOISE / "check.py", game.NOISE / "prepare.py", game.NOISE / "prepare_contexts.py",
                game.NOISE / "NK-contexts.cv", game.NOISE / "upstream/NK-PRFODH.cv",
                game.NOISE / "tools.lock.json", noise.LIBRARY, noise.TOOL]
    inputs = {str(p.relative_to(ROOT)): noise.digest(p) for p in selected}
    record, proof = game.model_proof("packet", source)
    results = noise.require_complete(proof, game.TARGETS)
    times = dict(re.findall(r"^RESULT (time_\d+) = (.+)$", proof, re.M))
    needed = set(re.findall(r"\btime_\d+\b", " ".join([*results.values(), *times.values()])))
    if not times or needed - times.keys():
        raise ValueError("incomplete CryptoVerif time aliases")
    if any(noise.digest(ROOT / name) != digest for name, digest in inputs.items()):
        raise ValueError("model inputs changed during replay")
    # With a fair bit and a guess on every draw, CryptoVerif's signed success
    # minus failure equals the difference of conditional test probabilities.
    # Use one common resource envelope for the driver and its final-bit complement.
    application = {
        "theorem": "receipt_channel_trace::application_test_bound",
        "guesser": "receipt_channel_trace::driver_test and its final-bit complement",
        "bit_experiment": BIT_EXPERIMENT,
        "cv_advantage": "Pr[correct] - Pr[wrong]",
        "channel_resource_envelope": "bounds both drivers including readout and replay",
        "normalized_bound": f"cut0 + cut1 + gap0 + ({results['bit_secrecy']}) + gap1",
    }
    write_receipt("packet.json", {"schema": 2, "version": version, "input_hashes": inputs,
                  "wire_schema": CHANNELS, "application": application, "game": record,
                  "queries": results, "time_aliases": times})
    print("Replayed all four packet queries and checked the three released fields", flush=True)


def control(name, module, function, old, new):
    owner = "receipt_channel_trace" if function == "append_readout" else module
    with tempfile.TemporaryDirectory(prefix="receipt-channel-hybrid-") as d:
        src = Path(d) / "src"
        shutil.copytree(checks.SRC, src)
        p = src / (module + ".rs")
        text = p.read_text()
        if text.count(old) != 1:
            raise ValueError(f"{name}: expected one mutation site")
        p.write_text(text.replace(old, new))
        log = OUT / (name + ".log")
        code, msg = checks.run([
            "bash", "-c", 'source scripts/env.sh && exec "$ZDR_VERUS" "$@"', "verus",
            "--crate-type", "lib", "--triggers-mode", "silent", "--verify-only-module", owner,
            "--verify-function", function, str(src / "lib.rs")], log)
        if (not code or not re.search(r"^verification results:: \d+ verified, 1 errors?\b", msg, re.M)
                or not re.search(r"error: (assertion failed|postcondition not satisfied|precondition not satisfied)", msg)
                or owner + ".rs:" not in msg
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", msg, re.I)):
            raise ValueError(f"{name}: expected semantic rejection in {function}; inspect {log}")
        print(f"Rejected {name}", flush=True)
        return {"module": owner, "function": function, "log_sha256": checks.digest(log)}


def boundary():
    selected = lambda: {**checks.fingerprints(), str(Path(__file__).relative_to(ROOT)): checks.digest(Path(__file__))}
    inputs = selected()
    version = subprocess.check_output(
        ["bash", "-c", 'source scripts/env.sh && "$ZDR_VERUS" --version'], cwd=ROOT, text=True)
    good = checks.verus(checks.SRC, "boundary")
    rejected = {row[0]: control(*row) for row in CONTROLS}
    if inputs != selected():
        raise ValueError("boundary inputs changed during replay")
    write_receipt("boundary.json", {"schema": 1, "version": version, "input_hashes": inputs,
                                   "strict_boundary": good, "semantic_controls": rejected})
    print(f'{good["verified"]} verified; {len(rejected)} semantic controls rejected', flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", choices=["packet", "boundary", "all"], default="all")
    phase = parser.parse_args().phase
    os.environ.setdefault("RUST_MIN_STACK", "67108864")
    OUT.mkdir(parents=True, exist_ok=True)
    for name, action in (("packet", packet), ("boundary", boundary)):
        if phase in (name, "all"):
            (OUT / (name + ".json")).unlink(missing_ok=True)
            action()
