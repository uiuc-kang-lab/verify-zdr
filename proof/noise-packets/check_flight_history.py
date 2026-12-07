"""Verify the addressed first-flight history and exercise the public cofactor projection."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

import check_executable_observer as base
import flight_history_game
import query_resources

HERE, ROOT = query_resources.HERE, query_resources.ROOT
CURVE = ROOT / "proof/public-key-sampling"
sys.path.insert(0, str(CURVE))
import public_class_vectors as curve

ARTICLE = HERE / "flight_history.rs"
DRIVER = HERE / "query_driver.rs"
VECTORS = HERE / "flight_history_vectors.rs"
CLASS_RECEIPT = CURVE / "public-class-evidence.json"

# Consecutive operations in the generated process. There is no intervening
# control transfer between binding the initiator key and publishing the packet.
INITIATOR = """
in(c_config_initiator, ());
let payload1 = empty_bitstring in
let prepare1succ(E_i_priv: Z_t, E_i_pub_sent: G_t, payload1_enc: bitstring,
                 H_i3: hashoutput_t, ck_i1: hashoutput_t) =
    prepare1(key_hash, prologue, S_r_pub, payload1) in
out(c_init2resp_send, (E_i_pub_sent, payload1_enc,
    packet_frame(packet_join(G_to_bitstring(E_i_pub_sent), payload1_enc))));
"""
RESPONDER = """
in(c_init2resp_recv, (E_i_pub_rcvd: G_t, payload1_enc_rcvd: bitstring));
let payload2 = empty_bitstring in
let honest_session_r : bool = (find j <= n_S suchthat defined(E_i_pub_sent[j,context])
    && pow8(E_i_pub_rcvd) = pow8(E_i_pub_sent[j,context]) then true else false) in
let process1succ
"""


def game_boundary():
    packet = query_resources.underlying()
    game = re.sub(r"\(\*.*?\*\)", "", query_resources.generate(), flags=re.S)
    compact = "".join(game.split())
    for section in (INITIATOR, RESPONDER):
        if compact.count("".join(section.split())) != 1:
            raise ValueError("the game's public-output or lookup boundary changed")
    receipt = json.loads(CLASS_RECEIPT.read_bytes())
    for path, digest in receipt["input_sha256"].items():
        if base.sha(ROOT / path) != digest:
            raise ValueError(f"changed cofactor proof input {path}")
    log = gzip.decompress((CURVE / "public-class-kernel.log.gz").read_bytes())
    if hashlib.sha256(log).hexdigest() != receipt["raw_kernel_log_sha256"]:
        raise ValueError("changed cofactor proof transcript")
    return {"game_sha256": packet["game_sha256"], "public_class_receipt_sha256": base.sha(CLASS_RECEIPT)}


MUTATIONS = {
    "use_attempt_as_context": ("context: call.context, class", "context: attempt, class"),
    "index_raw_key": ("let class = P::project(flight.key);", "let class = flight.key;"),
    "accept_cross_context": ("row.context == context && same_class", "same_class"),
    "compare_raw_peer": ("let class = P::project(peer);", "let class = peer;"),
    "substitute_forwarded_tag": ("self.game.respond(call, peer)", "self.game.respond(call, FirstFlight { key: peer.key, tag: [0; 16] })"),
    "discard_actual_reply": ("Some(Routed { call, matched, reply })", "Some(Routed { call, matched, reply: None })"),
    "skip_last_byte": ("while i < 32", "while i < 31"),
    "bypass_first_oracle": ("Command::Ask(Input::InitiatorFirst, _) | Command::Ask(Input::ResponderFlight, _)",
                            "Command::Ask(Input::ResponderFlight, _)"),
}


def verify(work, verus):
    flags = [verus, "--crate-type", "lib", "--crate-name", "flight_history", "--num-threads", "1",
             "--triggers-mode", "silent", "--no-cheating", "--out-dir", work]
    count = base.strict([*flags, "--compile", ARTICLE], work)
    if count != 51:
        raise ValueError(f"expected 51 checked items, obtained {count}")
    (work / DRIVER.name).write_bytes(DRIVER.read_bytes())
    source = ARTICLE.read_text()
    for name, (old, new) in MUTATIONS.items():
        if source.count(old) != 1:
            raise ValueError(f"mutation site changed: {name}")
        changed = work / ARTICLE.name
        changed.write_text(source.replace(old, new))
        status, log = base.capture([*flags, changed], work, ok=False)
        if (status == 0 or not re.search(r"^error: (assertion failed|postcondition not satisfied|invariant not satisfied)", log, re.M)
                or not re.search(r"flight_history\.rs:\d+:\d+", log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?", log)
                or re.search(r"rlimit|timed? ?out|timeout|resource limit|error\[E", log, re.I)):
            raise ValueError(f"{name} did not fail its verification condition\n{log}")
    return {"verified_including_driver": count, "rejected_mutations": sorted(MUTATIONS),
            "tool_sha256": {n: base.sha(verus.parent / n) for n in ("verus", "rust_verify", "vstd.vir", "z3")}}


def dependencies(path):
    return {(p["name"], p["version"], p["source"], p["checksum"])
            for p in tomllib.loads(path.read_text())["package"] if "source" in p}


def build(work, verus, cargo, rustc):
    # Compile the very same article with ordinary Rust ghost erasure, as in the application.
    erased = work / "erased"
    erased.mkdir()
    base.capture([rustc, "--edition=2021", "--crate-name", "flight_history", "--crate-type", "rlib",
                  "--out-dir", erased, "-L", f"dependency={verus.parent}",
                  "--extern", f"vstd={verus.parent}/libvstd.rlib", ARTICLE], work)
    manifest = f"""
[package]
name = "flight-history-vectors"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "vectors"
path = {json.dumps(str(VECTORS))}
[dependencies]
curve25519-dalek = {{version = "=4.1.3", default-features = false}}
snow = {{path = {json.dumps(str(ROOT / "tee/vendor/snow"))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2", "use-getrandom"]}}
"""
    (work / "Cargo.toml").write_text(manifest)
    pinned = ROOT / "tee/Cargo.lock"
    shutil.copyfile(pinned, work / "Cargo.lock")
    # Cargo prunes the workspace-only packages. Verify all selected registry
    # identities before compiling, then forbid further lockfile changes.
    base.capture([cargo, "metadata", "--offline", "--format-version=1"], work)
    selected = dependencies(work / "Cargo.lock")
    if not selected or not selected <= dependencies(pinned):
        raise ValueError("fixture resolved packages outside the application lockfile")
    base.capture([cargo, "rustc", "--bin", "vectors", "--locked", "--offline", "--release",
                  "--target-dir", work / "target", "--", "-L", f"dependency={verus.parent}",
                  "--extern", f"flight_history={erased}/libflight_history.rlib"], work)
    return work / "target/release/vectors", len(selected)


def runtime(executable, work):
    # Independent affine arithmetic, including the quadratic twist and infinity.
    rng = random.Random(0xC0FA)
    coordinates = [*range(40), *range(curve.P-20, curve.P+19)]
    wires = [curve.encode(n + top) for n in coordinates for top in (0, 2**255)]
    wires.extend(rng.randbytes(32) for _ in range(256))
    honest = curve.x25519.X25519PrivateKey.from_private_bytes(bytes([0x37])*32).public_key().public_bytes(
        curve.serialization.Encoding.Raw, curve.serialization.PublicFormat.Raw)
    d, point = curve.lift(honest)
    torsion_side, torsion = curve.lift(curve.TORSION8)
    if d != 1 or torsion_side != 1:
        raise ValueError("unexpected torsion fixture")
    translated = curve.projected(curve.add(d, point, torsion))
    twist = next(w for w in wires if curve.lift(w)[0] == 2)
    wires.extend([honest, translated, curve.TORSION8])
    expected = []
    sides = {1: 0, 2: 0}
    for wire in wires:
        side, pt = curve.lift(wire)
        sides[side] += 1
        expected.append(curve.projected(curve.multiply(side, pt, 8)).hex())
    out = subprocess.run([executable, "project"], input="".join(w.hex() + "\n" for w in wires),
                         capture_output=True, text=True, check=True).stdout.splitlines()
    if out != expected:
        raise ValueError("compiled class differs from independent affine arithmetic")
    _, result = base.capture([executable, "histories", translated.hex(), twist.hex()], work)
    if result.strip() != "9 histories, 16 responder decisions, 4 authenticated replies":
        raise ValueError("incomplete compiled schedule coverage")
    transcript = b"".join(w + bytes.fromhex(v) for w, v in zip(wires, out))
    return {"histories": 9, "responder_decisions": 16, "authenticated_replies": 4, "main_curve_inputs": sides[1], "twist_inputs": sides[2],
            "ordered_wire_and_class_sha256": hashlib.sha256(transcript).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=os.environ.get("ZDR_VERUS"))
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--rustc", default="rustc")
    args = parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or specify --verus")
    verus = args.verus.resolve()
    result = game_boundary()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        result["structural_game"] = flight_history_game.verify(work)
        result["proof"] = verify(work, verus)
        exe, result["registry_packages"] = build(work, verus, args.cargo, args.rustc)
        result["runtime"] = runtime(exe, work)
    files = [Path(__file__), ARTICLE, DRIVER, VECTORS, ROOT / "tee/Cargo.lock",
             HERE / "flight_history_game.py", HERE / "query_resources.py", HERE / "check_executable_observer.py", CURVE / "public_class_vectors.py",
             ROOT / "tee/vendor/snow/Cargo.toml", ROOT / "tee/vendor/snow/build.rs", *sorted((ROOT / "tee/vendor/snow/src").rglob("*.rs"))]
    result["input_sha256"] = {str(p.relative_to(ROOT)): base.sha(p) for p in files}
    print(json.dumps(result, sort_keys=True, indent=2))
