#!/usr/bin/env python3
"""Verify the positive wNAF caller's one-use blinding obligation."""
import argparse
import hashlib
import importlib.util
import inspect
import json
import os
import shutil
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MUL = HERE.parent / "client-p384-point-mul"

PINS = {
    "client-p384-point-mul": "70a8fd19cbfdb76e3e1f909dd787e1d57234b505fe7c616a0c6e2fd94d35f73e",
    "client-p384-point-blind": "3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02",
    "client-p384-batch-affine": "201067ea5210f0f18f2d5aca2c07d5ad24ebe9eb0bfea10b0cdf80e616a6fa31",
    "client-p384-blind-storage": "a2fda587a87c0d225223aa0d59402460882cdc93841e9cdc287023a3300f560d",
    "client-p384-equation": "b45e4e97b2b03bdcd22dd6a5e9716c85a53c76ef325f634a3a4af0f97d382f6a",
    "client-p384-wnaf": "51a664ca145303a32a4e1004a218267f711d01d29e4197bc70df4d5d935dcb5c",
    "client-p384-products": "00082bc1a42eea3adf00b4a12cac4eb3fb93ebed12aea43c8f47a5705daeb8d9"
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def checked_parents():
    result = {}
    for directory, digest in PINS.items():
        path = HERE.parent / directory / "evidence.json"
        if sha(path) != digest:
            raise ValueError("changed parent " + directory)
        result[directory] = json.loads(path.read_bytes())
    return result


def archived_calls(parents, recoder, args):
    from observe import certificates
    from dispatch import N
    archive = recoder.replay
    encoded = archive.old.FIXTURE.read_bytes()
    chain = certificates(encoded, (ROOT / "tee/nitro/aws-root.der").read_bytes())
    records = [(c.name, c.tbs, c.raw_signature) for c in chain[1:]]
    records.append(("COSE", archive.old.signing_inputs()["cose"], encoded[4300:]))
    with tempfile.TemporaryDirectory(prefix="p384-public-recoder-") as tmp:
        replayed = recoder.archive(Path(tmp), args.client, args.clang, args.lld, args.qemu,
                                  parents["client-p384-products"])
    if replayed != parents["client-p384-wnaf"]["public_vectors"]:
        raise ValueError("ordinary native signed-digit outputs differ")
    public_inputs = {(int(r["u2"], 16), int(r["u1"], 16))
                     for r in parents["client-p384-products"]["native"]["public_history_cases"]}
    native_equations = parents["client-p384-equation"]["historical_equations"]
    output = []
    for label, message, signature in records:
        digest = hashlib.sha384(message).digest()
        r = int.from_bytes(signature[:48], "big")
        w = pow(int.from_bytes(signature[48:], "big"), -1, N)
        u2, u1 = r * w % N, int.from_bytes(digest, "big") * w % N
        if (u2, u1) not in public_inputs or not any(v["digest_sha384"] == digest.hex() and
                v["signature_sha256"] == hashlib.sha256(signature).hexdigest() and v["linked_verifier_return"] == 1
                for v in native_equations.values()):
            raise ValueError("case is absent from public native evidence")
        rows = [recoder.reference(v, recoder.width(v.bit_length())) for v in (u2, u1)]
        visits = ((i, j, row[i]) for i in reversed(range(max(map(len, rows))))
                  for j, row in enumerate(rows) if i < len(row) and row[i])
        column, row, digit = next(visits)
        output.append({"case": label, "first_public_column": column, "source": ("Q", "G")[row],
                       "first_signed_digit": digit, "odd_multiple": abs(digit), "caller_invocations": 1})
    return {"public_recoder_cases_per_cpu": replayed["cases_per_cpu"],
            "native_digit_outputs_sha256": replayed["complete_count_and_signed_digit_arrays"],
            "archived_signature_schedules": output}


def native(elf, parents):
    sys.path.insert(0, str(MUL))
    mul = load("blinding_caller_mul", MUL / "check.py")
    from rows import transitions
    symbols, code, table = mul.image(elf)
    topo = transitions(code, symbols, mul.GROUP_METHOD, table)
    observed = parents["client-p384-point-mul"]
    for width in (1, 2, 3, 4):
        for other in (1, 2, 3, 4):
            state = mul.setup(code, symbols, mul.GROUP_METHOD, table, width, other, True)
            state.check(state.reg("w19") == 1)
            if any(n == "ossl_ec_GFp_simple_blind_coordinates" for n, _ in state.calls):
                raise ValueError("positive table setup invoked blinding")
    if topo["row_cases"] != observed["signed_digit_cases"]:
        raise ValueError("incomplete native signed-digit class coverage")
    from binding import Calls
    handoff = Calls(code)
    handoff.reg("sp", 0x1000000)
    handoff.reg("x29", 0x1000100)
    group = handoff.reg("x24", 0x2000000, True)
    point = handoff.reg("x19", 0x3000000, True)
    context = handoff.mem(0x1000010, 8, 0x4000000, "borrowed_context")
    status = handoff.reg("w0", 1, True)
    handoff.domain.append(status != 0)
    handoff.start(0x3c9984)
    for pc in range(0x3c9984, 0x3c999c, 4):
        handoff.check(handoff.reg("pc") == pc)
        handoff.step(pc)
    handoff.check(handoff.reg("pc") == symbols["ossl_ec_point_blind_coordinates"][0],
                  handoff.reg("x0") == group, handoff.reg("x1") == point, handoff.reg("x2") == context,
                  handoff.reg("x30") == 0x3c999c)
    if handoff.writes:
        raise ValueError("caller modifies storage after the copy")
    for empty in (False, True):
        # Only the original plain column prelude may run before row zero.
        from loop import column
        column(code, symbols, empty)
    pc, body = symbols["ossl_ec_wNAF_mul"]
    sites = []
    for offset in range(0, len(body), 4):
        word = int.from_bytes(body[offset:offset + 4], "little")
        if word >> 26 == 0b100101:
            immediate = word & ((1 << 26) - 1)
            displacement = immediate if immediate < 1 << 25 else immediate - (1 << 26)
            if pc + offset + 4 * displacement == symbols["ossl_ec_point_blind_coordinates"][0]:
                sites.append(pc + offset)
    if sites != [0x3c9998]:
        raise ValueError("unexpected direct blinding call sites in the multiplier")
    return {**topo, "initialized_empty_at_window_pairs": 16, "caller_site": hex(sites[0]),
            "clear_after_success": "0x3c99a4", "copy_to_wrapper_instructions": handoff.steps,
            "copy_to_wrapper_caller_stores": len(handoff.writes)}


def main(args):
    parents = checked_parents()
    import triton
    programs = {name: Path(shutil.which(getattr(args, name)) or getattr(args, name))
                for name in ("clang", "lld", "qemu")}
    tools = {name: sha(path) for name, path in programs.items()}
    tools["triton"] = sha(Path(triton.__file__))
    if any(value != parents["client-p384-wnaf"]["tools_sha256"][key] for key, value in tools.items()):
        raise ValueError("different verifier or public recoding toolchain")
    dispatch = native(args.client, parents)
    sys.path.insert(0, str(HERE.parent / "client-p384-wnaf"))
    sys.path.insert(0, str(HERE.parent / "client-certificate-links"))
    recoder = load("blinding_caller_wnaf", HERE.parent / "client-p384-wnaf/check_wnaf.py")
    public = archived_calls(parents, recoder, args)
    backend = load("blinding_caller_hol", HERE.parent / "client-p384-point-double/algebra.py")
    article = (MUL / "horner.ml").read_text() + "\n" + (HERE / "caller.ml").read_text()
    count = backend.execute_article(args, article, "P384_PUBLIC_FIRST_USE_CLOSED")
    dependencies = [HERE / "check_caller.py", HERE / "rows.py", HERE / "caller.ml", HERE / "README.md",
                    MUL / "check.py", MUL / "loop.py", MUL / "mulpath.py", MUL / "horner.ml",
                    HERE.parent / "client-p384-point-double/algebra.py", HERE.parent / "client-p384-wnaf/check_wnaf.py",
                    HERE.parent / "client-certificate-links/observe.py", HERE.parent / "client-cose-signature/replay.py"]
    return {"schema": 1, "source_revision": parents["client-p384-point-mul"]["source_revision"],
            "client_sha256": sha(args.client), "tools_sha256": tools,
            "parents_sha256": {"proof/" + n + "/evidence.json": h for n, h in PINS.items()},
            "inputs_sha256": {str(p.relative_to(ROOT)): sha(p) for p in dependencies},
            "native": dispatch, "public_replay": public,
            "hol": {"stock_source_inventory": count, "closed": ["FIRST_USE_COUNT", "FIRST_USE_VALID_Q",
                    "VALID_Q_SCALAR", "FINITE_ODD_TABLE_POINT", "ONE_NORMALIZED_Z_WIDTH", "FIRST_USE_CRYPTOVERIFY"]},
            "arithmetic_workspace_establishment": "Open for the one reached caller invocation."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--clang", required=True)
    parser.add_argument("--lld", required=True)
    parser.add_argument("--qemu", required=True)
    parser.add_argument("--hol", type=Path, default=os.environ.get("HOLLIGHT_DIR"), required="HOLLIGHT_DIR" not in os.environ)
    parser.add_argument("--hol-fifo", type=Path)
    parser.add_argument("--hol-include", type=Path, action="append", default=[])
    parser.add_argument("--hol-shared", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    payload = json.dumps(main(args), indent=2, sort_keys=True) + "\n"
    if args.check:
        if payload != (HERE / "evidence.json").read_text():
            raise ValueError("different caller receipt")
        print("P-384 one-use blinding caller receipt matched")
    else:
        sys.stdout.write(payload)
