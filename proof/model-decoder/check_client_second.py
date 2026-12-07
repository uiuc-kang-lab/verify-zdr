#!/usr/bin/env python3
"""Verify the selected client's two-flight continuation, native Split and returned traffic keys."""

import argparse
import gzip
import hashlib
import importlib
import json
import re
import shutil
import sys
import tempfile
from pathlib import Path

import capstone
from check_decoder import HERE, ROOT, integration
from client_second_machine import DECRYPT, SET, check_framing_loops, execute
from client_second_vectors import run as paired
from kv_lifetime_machine import decoded, require
from responder_owner_vectors import STATIC

crypto = importlib.import_module("check_client_second_crypto")
writer_vectors = importlib.import_module("check_client_writer_vectors")
WRITER_LAYOUT = writer_vectors.LAYOUT
client = writer_vectors.client
client_constants = writer_vectors.client_constants


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(p):
    return json.loads(p.read_bytes())


MUTATIONS = (
    (
        "hashes_public_key_as_binding",
        0x385030,
        "63e20591",
        "63620591",
        "success",
        "hash right input",
    ),
    (
        "substitutes_first_flight_buffer",
        0x383580,
        "fac30091",
        "fa830191",
        "success",
        "stream prefix",
    ),
    (
        "drops_received_prefix",
        0x38363C,
        "6103198b",
        "e1031faa",
        "success",
        "stream prefix",
    ),
    (
        "uses_peer_as_chaining_key",
        0x38446C,
        "e20314aa",
        "e20315aa",
        "success",
        "second-flight extract key",
    ),
    (
        "verifies_public_bytes_as_tag",
        0x384494,
        "a5820091",
        "a5020091",
        "success",
        "second-flight input tag",
    ),
    (
        "swaps_committed_hash_halves",
        0x384628,
        "800601ad",
        "810601ad",
        "success",
        "reader committed CK/H",
    ),
    (
        "changes_empty_slice_pointer",
        0x383814,
        "23008052",
        "e3031f2a",
        "success",
        "transport Split empty input",
    ),
    (
        "uses_nonempty_split_input",
        0x383818,
        "e4031faa",
        "240080d2",
        "success",
        "transport Split empty input",
    ),
    (
        "duplicates_first_key_half",
        0x3838D0,
        "e01b843d",
        "e11b843d",
        "success",
        "installed client send and receive keys",
    ),
    (
        "truncates_returned_channel",
        0x383EDC,
        "62248052",
        "02048052",
        "success",
        "original client return send/receive",
    ),
    (
        "continues_after_failed_reader",
        0x3837F4,
        "ba1e0034",
        "1f2003d5",
        "bad_tag",
        "Split authenticates previous CK/H",
    ),
)


def raw_proofs(kernel):
    raw = (
        gzip.decompress(kernel.read_bytes())
        if kernel.suffix == ".gz"
        else kernel.read_bytes()
    )
    text = raw.decode()
    require(
        text.endswith("ALL SIX SELECTED CLIENT RESULTS VERIFIED\n"),
        "incomplete HOL Light replay",
    )
    matches = re.findall(
        r"^BEGIN (\w+)\n(.*?)\nEND \1$", text, flags=re.MULTILINE | re.DOTALL
    )
    proofs = dict(matches)
    require(tuple(proofs) == crypto.MACHINE, "missing or repeated HOL result")
    for name, body in matches:
        require(body.startswith("|- "), "unexpected theorem hypotheses " + name)
    crypto.validate(proofs)
    return {
        "log_sha256": sha(raw),
        "statement_sha256": {n: sha(s.encode()) for n, s in matches},
    }


def run(service, selected, args):
    files = (
        *client.LAYOUTS,
        WRITER_LAYOUT,
        crypto.hkdf.LAYOUT,
        crypto.PAIRED_LAYOUT,
        HERE / "client-second-layout.json",
    )
    layout = {k: v for p in files for k, v in load(p).items()}
    proofs = raw_proofs(args.kernel_log)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        image = integration.bind_code(selected, work, client.client.IMAGE, layout)
        const = client_constants(image, layout)

        def data(addr, n, flags=4, relro=False):
            return integration.native.elf._linked_data(
                image, addr, n, flags, relro=relro
            )

        require(
            int.from_bytes(data(0x5F0D70, 8, 6, True), "little") == SET
            and int.from_bytes(data(0x5F0D80, 8, 6, True), "little") == DECRYPT,
            "selected decrypt dispatch",
        )
        require(data(0x22E340, 32) == bytes(32), "missing cipher retirement key")
        code = {}
        for name, r in layout.items():
            code.update(
                decoded((work / (name + ".bin")).read_bytes(), int(r["pc"], 16))
            )
        progress = check_framing_loops(code)
        success = [execute(code, "success", n) for n in range(1, 49)]
        negative = {
            c: execute(code, c, 7) for c in ("none", "zero", "bad_tag", "wrong_length")
        }
        controls = {}
        for name, pc, original, new, case, msg in MUTATIONS:
            require(code[pc].bytes.hex() == original, "wrong mutation input " + name)
            try:
                execute({**code, **decoded(bytes.fromhex(new), pc)}, case, 48)
            except ValueError as e:
                require(str(e) == msg, f"{name}: {e}")
                controls[name] = msg
            else:
                raise ValueError("control did not fail " + name)
        qemu = paired(service, selected, work, args.clang, args.lld, args.qemu)
    inputs = {
        Path(m.__file__).resolve()
        for m in tuple(sys.modules.values())
        if getattr(m, "__file__", None)
        and Path(m.__file__).resolve().is_relative_to(ROOT)
        and Path(m.__file__).suffix == ".py"
    }
    inputs.update(files)
    inputs.update(
        HERE / p
        for p in (
            "client_second_socket.S",
            "responder_owner_service.S",
            "responder-owner-evidence.json",
            "finished-channel-layout.json",
        )
    )
    inputs.update(
        STATIC / p
        for p in (
            *crypto.ARTICLES,
            "client_initiate_record_vectors.S",
            "responder-initial-layout.json",
            "client-hkdf-evidence.json",
            "client-standard-writer-evidence.json",
            "client-hmac-evidence.json",
            "cipher_dispatch.ml",
            "noise_dh_gate.ml",
            "client_hkdf_short.ml",
        )
    )
    return {
        "client_elf": sha(selected.read_bytes()),
        "original_service_elf": sha(service.read_bytes()),
        "native_hol": proofs,
        "code": {k: v["sha256"] for k, v in layout.items()},
        "constants": const,
        "original_success_flow": success[-1],
        "framing": {
            "fixed_max_chunk_sizes": list(range(1, 49)),
            "all_strict_prefix_extensions": progress,
            "steps_for_one_byte_chunks": success[0]["steps"],
        },
        "failure_paths": negative,
        "mutation_diagnostics": controls,
        "original_socket_sessions": qemu,
        "sources": {
            str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in sorted(inputs)
        },
        "tool_hashes": {
            name: sha(Path(shutil.which(getattr(args, name))).read_bytes())
            for name in ("clang", "lld", "qemu")
        },
        "decoder": "capstone " + capstone.__version__,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("service", type=Path)
    p.add_argument("client", type=Path)
    for k, v in [("qemu", "qemu-aarch64"), ("clang", "clang"), ("lld", "ld.lld")]:
        p.add_argument("--" + k, default=v)
    p.add_argument(
        "--kernel-log", type=Path, default=HERE / "client-second-kernel.log.gz"
    )
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    data = json.dumps(run(args.service, args.client, args), indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end="")
