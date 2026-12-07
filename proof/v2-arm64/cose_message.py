"""Replay the COSE signed-message proof with addresses resolved in the revised client."""
import argparse
from collections import Counter
import hashlib
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tokenize

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
sys.path.insert(0, str(PROOF / "native-wipe"))
import elf

MODEL = PROOF / "client-cose-signature/machine.py"
MODEL_SHA = "0ca45903e205d73f282f5a59a5849bb383a9572023cbf8a445297dceef93e192"
RECEIPT_SHA = "9ed63a91859f261ac2909dbab3416c07b6a71b2e91be935c2f87758296321b31"
ARCHIVE = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
CLIENT = "bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa"
GROW = "_RNvMs7_NtCsiLzxPnDmzu0_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7_"
FINISH = "_RNvMs8_NtCsiLzxPnDmzu0_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"
# Each literal in the frozen proof identifies a symbol or a cut inside it.
# The last column is the number of uses in the authenticated proof program.
CUTS = ((0x5709b8, GROW, 0, 1), (0x5709ec, GROW, 0x34, 4),
        (0x570a0c, GROW, 0x54, 1), (0x570a14, FINISH, 0, 1), (0x598570, "sha384_md", 0, 1))
FIXED = (0x5212ac, 0x38f7fc, 0x38fb5c, 0x40c568, 0x38fe28,
         0x38b0c8, 0x51f008, 0x51f140, 0x38f3ec)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    data = path.read_bytes()
    if digest(data) != expected:
        raise ValueError(f"unexpected digest for {path}")
    return data


def symbols(image):
    functions, _ = elf.machine.symbols(image)
    method, = [row for row in elf._symbol_locations(image) if row["symbol"] == "sha384_md"]
    raw = elf._linked_data(image, method["address"], method["size"], 6, relro=True)
    return functions, method, raw


def rebind(old_image, image):
    old_functions, old_method, old_bytes = symbols(old_image)
    functions, method, new_bytes = symbols(image)
    # This descriptor moved intact, including its digest size and callbacks.
    if old_bytes != new_bytes:
        raise ValueError("different SHA-384 descriptor")
    for pc in FIXED:
        before, = [s for s in old_functions if s["address"] == pc]
        after, = [s for s in functions if s["symbol"] == before["symbol"]]
        if after["address"] != pc:
            raise ValueError(f"unbound call site for {before['symbol']}")
    addresses = {}
    for original, name, offset, _ in CUTS:
        before, = [r for r in [*old_functions, old_method] if r["symbol"] == name]
        after, = [r for r in [*functions, method] if r["symbol"] == name]
        if not (before["address"] + offset == original and offset < before["size"] == after["size"]):
            raise ValueError(f"unexpected cut inside {name}")
        addresses[original] = after["address"] + offset
    return addresses


def native_model(addresses):
    # Preserve every proof expression, machine instruction and callee contract.
    # Only numeric address tokens in the five enumerated cuts can change.
    source = checked(MODEL, MODEL_SHA)
    tokens = []
    used = Counter()
    literals = {hex(a) for a in addresses}
    for token in tokenize.tokenize(BytesIO(source).readline):
        if token.type == tokenize.NUMBER and token.string in literals:
            original = int(token.string, 16)
            used[original] += 1
            token = token._replace(string=hex(addresses[original]))
        tokens.append(token)
    if used != {addr: count for addr, _, _, count in CUTS}:
        raise ValueError("unexpected address uses in the frozen model")
    staged = tokenize.untokenize(tokens)
    namespace = {"__file__": str(MODEL), "__name__": "v2_cose_transfer"}
    exec(compile(staged, str(MODEL), "exec"), namespace)
    return namespace["obligations"], digest(staged)


def source_proof(stage, verus):
    files = {p.name: p.read_bytes() for p in stage.glob("*.rs")}
    manifest = {name: digest(data) for name, data in files.items()}
    identity = digest(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode())
    if identity != "093e8dece3914b8caf27b65a1cc66d7e0aff65152f813cfbffb505341a2f7cf9":
        raise ValueError("unexpected V2 verifier proof stage")
    parent = checked(PROOF / "offer-qualification/evidence.json",
                     "8d21edd7bbd64b7c72d54af027a9ff6da094be3918e22310fccf7601f53c87bb")
    for name, expected in json.loads(parent)["tools_sha256"].items():
        checked(verus.parent / name, expected)
    article = checked(PROOF / "client-cose-signature/message.rs",
                      "3b40398b58ae8feb66b3d97b10a68492161297ce35425f7338289e9e6a63a3d1")
    with TemporaryDirectory() as temp:
        work = Path(temp)
        files["lib.rs"] += b"\npub mod client_cose_signature;\n"
        files["client_cose_signature.rs"] = article
        for name, data in files.items():
            (work / name).write_bytes(data)
        run = subprocess.run([verus, "--num-threads", "1", "--no-cheating", "--crate-type", "lib",
                              "--crate-name", "confined_boundary", "--rlimit", "60", "--triggers-mode", "silent",
                              "lib.rs"], cwd=work, capture_output=True, text=True, timeout=900)
    output = run.stdout + run.stderr
    result = re.findall(r"^verification results:: (\d+) verified, 0 errors$", output, re.M)
    if run.returncode or len(result) != 1 or int(result[0]) == 0:
        raise ValueError(f"Verus did not verify the signed-message article\n{output[-1500:]}")
    return {"verifier_stage_sha256": identity, "article_sha256": digest(article),
            "verified_including_dependencies": int(result[0])}


def verify(original, client, stage, verus):
    if not __debug__:
        raise ValueError("proof replay requires enabled Python assertions")
    parent = json.loads(checked(MODEL.with_name("evidence.json"), RECEIPT_SHA))
    for path in ("proof/nsm-issuer/request_execution.py", "proof/nsm-issuer/response_loops.py",
                 "proof/nsm-issuer/wire_vectors.py", "proof/native-wipe/elf.py", "proof/machine/check.py"):
        checked(PROOF.parent / path, parent["inputs_sha256"][path])
    old_image = checked(original, ARCHIVE)
    image = checked(client, CLIENT)
    addresses = rebind(old_image, image)
    obligations, staged = native_model(addresses)
    # Check the actual mapped decoder and solver shared objects against the archive.
    mapped = {Path(line.split()[-1]) for line in Path("/proc/self/maps").read_text().splitlines()}
    for name in ("libcapstone-03fe7a41.so.5", "libz3-b6cc142a.so", "libbitwuzla-495c4b8f.so.0"):
        loaded, = [p for p in mapped if p.name == name]
        checked(loaded, parent["tools_sha256"][name])
    checks = obligations(image)
    if checks != parent["dual_solver_obligations"]:
        raise ValueError("different coverage of the archived transfer rules")
    return {"archive_client_sha256": ARCHIVE, "client_sha256": CLIENT,
            "archive_receipt_sha256": RECEIPT_SHA, "archive_model_sha256": MODEL_SHA, "resolved_model_sha256": staged,
            "addresses": {hex(old): hex(new) for old, new in addresses.items()},
            "native_obligations": checks, "source": source_proof(stage, verus.resolve())}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive_client", type=Path)
    parser.add_argument("client", type=Path)
    parser.add_argument("verifier_stage", type=Path)
    parser.add_argument("verus", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.archive_client, args.client, args.verifier_stage, args.verus), indent=2))
