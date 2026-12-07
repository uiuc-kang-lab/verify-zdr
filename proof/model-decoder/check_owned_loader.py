#!/usr/bin/env python3
"""Verify the ARM64 owned-file loader, syscall and decoder handoff on one qualified service ELF."""

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import tempfile
from pathlib import Path

from check_decoder import HERE, IMAGES, integration
from check_large_zero import solve
from first_max_machine import bv, decode, eq
from kv_lifetime_machine import require
from owned_loader_machine import claims
from prefill_machine import declarations, rd, uf_declarations
from response_frame_syscall import ASM, MUSL

# Each corruption must make its named semantic claim false for a concrete model.
MUTANTS = (
    ("overwrite_read_prefix", "artifact_load", 0xB0BAAC, 0xAA1803E1, "fill.read.args"),
    (
        "advance_from_capacity",
        "artifact_load",
        0xB0BAD0,
        0x8B140115,
        "fill.short.route",
    ),
    ("skip_eof_probe", "artifact_load", 0xB0BAE4, 0x52800042, "probe.read.args"),
    (
        "ignore_last_digest_byte",
        "artifact_load",
        0xB0BD88,
        0x6B09013F,
        "digest.reject_31.route",
    ),
    (
        "publish_wrong_digest",
        "artifact_load",
        0xB0BDB0,
        0xF9001ADF,
        "digest.accept.result",
    ),
    (
        "retain_dropped_byte",
        "clear_bytes",
        0xB41544,
        0x39000008,
        "wipe.clear_last.output",
    ),
    ("wrong_system_call", "musl_read", 0xB8FDC4, 0xD2800800, "file.musl.args"),
    (
        "clear_progress_wrong_field",
        "read_step",
        0xB41598,
        0x3900051F,
        "file.progress.step",
    ),
    ("wrong_decoder_weights", "session", 0xB0D2A8, 0xF9400300, "session.decoder.slice"),
    (
        "unrelated_policy_digest",
        "session",
        0xB0D110,
        0x910003E3,
        "session.load_file.args",
    ),
)


def bind(elf):
    digest = hashlib.sha256(elf.read_bytes()).hexdigest()
    require(digest in IMAGES, "unknown service ELF")
    layout = json.loads((HERE / "owned-loader-layout.json").read_bytes())
    layout["session"] = json.loads((HERE / "layout.json").read_bytes())["session"]
    for k in ("cancel", "cancel_stub", "sys_ret"):
        addr, size, symbol, sha = MUSL[k]
        layout[k] = {"pc": hex(addr), "bytes": size, "symbol": symbol, "sha256": sha}
    classifier = layout.pop("decode_error_kind")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        data = integration.bind_code(elf, work, digest, layout)
        raw = {k: (work / (k + ".bin")).read_bytes() for k in layout}

    # Three codegen units define the same local Rust symbol. File::read installs
    # the third one through its RELRO table; the errno queries check that pointer.
    symbols, _ = integration.native.elf.machine.symbols(data)
    instances = sorted(
        (s["address"], s["size"])
        for s in symbols
        if s["symbol"] == classifier["symbol"]
    )
    require(
        instances == [(0xB0F3B4, 36), (0xB0F62C, 36), (0xB6BA6C, 36)],
        "wrong native errno classifiers",
    )
    addr = int(classifier["pc"], 16)
    raw["decode_error_kind"] = integration.native.elf._linked_data(
        data, addr, classifier["bytes"], 5
    )
    require(
        hashlib.sha256(raw["decode_error_kind"]).hexdigest() == classifier["sha256"],
        "wrong registered errno classifier",
    )
    layout["decode_error_kind"] = classifier
    raw["cp_asm"] = integration.native.elf._linked_data(data, ASM, 48, 5)
    require(
        hashlib.sha256(raw["cp_asm"]).hexdigest()
        == "723fdbb0082f10230781a8b760737cbbb865f5edf3d8552e5f90abb013d51cea",
        "wrong musl syscall instructions",
    )
    layout["cp_asm"] = {"pc": hex(ASM)}
    consts = []
    for addr in (0xBB0A28, 0xBAEA48):
        word = integration.native.elf._linked_data(data, addr, 8, 6, relro=True)
        consts.append((addr, int.from_bytes(word, "little"), 64))
    table = integration.native.elf._linked_data(data, 0xAD637C, 122, 4)
    consts.extend((0xAD637C + i, v, 8) for i, v in enumerate(table))
    return digest, raw, layout, consts


def static(elf, solver, controls):
    digest, raw, layout, consts = bind(elf)

    def queries(parts, one=None):
        program = {}
        for k, code in parts.items():
            program.update(decode(code, int(layout[k]["pc"], 16)))
        names, rows = claims(program)
        if one is not None:
            rows = {one: rows[one]}
        smt = (
            uf_declarations()
            + "(declare-fun read128 ((_ BitVec 64)) (_ BitVec 128))\n"
            + declarations(names)
        )
        smt += "".join(
            "(assert " + eq(rd(bv(a), n), bv(v, n)) + ")\n" for a, v, n in consts
        )
        smt += "".join(f"(push)(assert {v})(check-sat)(pop)\n" for v in rows.values())
        return dict(zip(rows, solve(solver, smt), strict=True))

    verified = queries(raw)
    for k, v in verified.items():
        require(
            v == ("sat" if k.endswith(".reachable") else "unsat"),
            "unexpected result: " + k,
        )
    rejected = []
    for label, key, pc, word, property_name in MUTANTS if controls else ():
        off = pc - int(layout[key]["pc"], 16)
        code = bytearray(raw[key])
        require(
            word != struct.unpack_from("<I", code, off)[0],
            "unchanged mutation: " + label,
        )
        struct.pack_into("<I", code, off, word)
        result = queries(raw | {key: bytes(code)}, property_name)
        require(result[property_name] == "sat", "counterexample missing: " + label)
        rejected.append(label)
    return {
        "elf_sha256": digest,
        "symbols": {k: hashlib.sha256(v).hexdigest() for k, v in raw.items()},
        "results": verified,
        "rejected_native_mutations": rejected,
    }


def source(verus, controls):
    proof = (HERE / "owned_loader_trace.rs").read_text()
    corruptions = (
        (
            "write_at_start",
            "s.memory.take(s.offset as int)+data+s.memory.skip(next as int)",
            "data+s.memory.skip(data.len() as int)",
        ),
        (
            "accept_trailing_byte",
            "if data.len()==0 {Phase::Hash}else{Phase::Reject}",
            "if data.len()<=1 {Phase::Hash}else{Phase::Reject}",
        ),
        (
            "count_interrupted_byte",
            "Read::Interrupted=>s,",
            "Read::Interrupted=>State {offset:s.offset+1,..s},",
        ),
    )
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)

        def verify(code):
            path = work / "owned_loader_trace.rs"
            path.write_text(code)
            result = subprocess.run(
                [verus, "--crate-type", "lib", "--no-cheating", path],
                cwd=work,
                env=os.environ | {"RUST_MIN_STACK": "67108864"},
                check=False,
                capture_output=True,
                text=True,
                timeout=180,
            )
            log = result.stdout + result.stderr
            scored = re.search(
                r"verification results:: (\d+) verified, (\d+) errors?", log
            )
            require(scored is not None, "no Verus proof result: " + log[-1200:])
            return result.returncode, int(scored[1]), int(scored[2])

        exitcode, n, bad = verify(proof)
        require(exitcode == 0 and n > 0 and bad == 0, "owned read history proof failed")
        rejected = []
        for label, old, new in corruptions if controls else ():
            require(proof.count(old) == 1, "source mutation not unique: " + label)
            exitcode, _, errors = verify(proof.replace(old, new))
            require(
                exitcode != 0 and errors > 0,
                "source mutation did not fail a proof: " + label,
            )
            rejected.append(label)
        return {"verified": n, "errors": bad, "rejected_source_mutations": rejected}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("elf", type=Path)
    p.add_argument("--solver", default="z3")
    p.add_argument(
        "--verus", type=Path, help="also verify the finite read-history theorem"
    )
    p.add_argument("--controls", action="store_true")
    a = p.parse_args()
    report = static(a.elf, a.solver, a.controls)
    if a.verus:
        report["source"] = source(a.verus.resolve(), a.controls)
    print(json.dumps(report, indent=2))
