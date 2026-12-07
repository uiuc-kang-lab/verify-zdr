#!/usr/bin/env python3
"""Join the linked formatter, UTF-8, NFC, piece, BPE and clear returns at the real chat caller."""

import argparse
import hashlib
import json
import struct
from pathlib import Path
import tempfile
from check_decoder import HERE, ROOT, IMAGES, integration
from check_chat_input_pipeline import run as chat_run
from check_encode_driver import run as encoder_run
from check_nfc import run as nfc_run
from check_piece import run as piece_run
from check_text_decode import proof as caller_proof
from first_max_machine import app, bv, decode, eq, join
from encoder_workspace import check as workspace_proof
from generation_zero import all_lengths
from kv_lifetime_machine import require
from text_handoff import bfield, caller, policy


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(elf, solver):
    image = sha(elf.read_bytes())
    require(image in IMAGES, "unknown service ELF")
    hashes = {}
    receipts = {}
    for name in (
        "chat-input-pipeline",
        "encode-driver",
        "piece",
        "nfc",
        "text-decode",
        "generation-cleanup",
        "bpe",
        "input-utf8",
        "chat-input",
    ):
        data = (HERE / (name + "-evidence.json")).read_bytes()
        rec = json.loads(data)
        require(
            any(i["elf_sha256"] == image for i in rec["images"].values()),
            "incompatible precursor image",
        )
        for p, h in rec["verification_inputs"].items():
            require(sha((ROOT / p).read_bytes()) == h, "changed proof input: " + p)
        hashes[name] = sha(data)
        receipts[name] = rec

    results = {}
    for name, checker in (
        ("chat-input-pipeline", chat_run),
        ("encode-driver", encoder_run),
        ("nfc", nfc_run),
        ("piece", piece_run),
    ):
        r = (
            checker(elf, solver)
            if name == "chat-input-pipeline"
            else checker(elf, solver, True)
        )
        require(r.pop("elf_sha256") == image, "different replay image")
        got = r["common_machine_results"] if name in ("piece", "encode-driver") else r
        require(
            json.loads(json.dumps(got)) == receipts[name]["common_machine_results"],
            "changed replay: " + name,
        )
        results[name] = got

    driver = results["encode-driver"]
    symbols = driver["symbols"]
    require(
        driver["predecessors"] == {k: hashes[k] for k in driver["predecessors"]}
        and results["piece"]["predecessor_sha256"] == hashes["encode-driver"],
        "mismatched evidence chain",
    )
    require(
        results["chat-input-pipeline"]["core_symbol"] == symbols["core_utf8"]
        and results["piece"]["symbols"]["piece_len"] == symbols["piece_len"],
        "different UTF-8 or selector function",
    )
    nfc_layout = json.loads((HERE / "nfc-layout.json").read_bytes())
    require(
        all(
            nfc_layout[k] == symbols[k]
            for k in ("token_encode", "normalize", "single_record")
        ),
        "NFC ABI image mismatch",
    )
    for name, info in results["nfc"]["tables"].items():
        known = driver["tables"][name + ".bin"]
        require(
            all(info[k] == known[k] for k in ("address", "bytes", "sha256"))
            and info["rows"] == known["records"],
            "NFC table mismatch",
        )

    text = receipts["text-decode"]["common_machine_results"]
    require(
        text["symbols"]["token_encode"] == symbols["token_encode"],
        "different outer encoder",
    )
    endpoints = {
        "chat_bounded": text["symbols"]["chat_bounded"],
        "memset": symbols["memset"],
    }
    service_layout = json.loads((HERE / "chat-input-layout.json").read_bytes())
    endpoints.update({k: service_layout[k] for k in ("workspace", "session")})
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        image_data = integration.bind_code(elf, out, image, endpoints)
        raw = {k: (out / (k + ".bin")).read_bytes() for k in endpoints}
        pcs = {k: int(v["pc"], 16) for k, v in endpoints.items()}
        chat = decode(raw["chat_bounded"], pcs["chat_bounded"])
        zero = all_lengths(raw["memset"], solver)
        workspace = {k: decode(raw[k], pcs[k]) for k in ("workspace", "session")}
        descriptors = workspace_proof(workspace, image_data, solver)
        mutations = {}
        for name, site, word, goal in [
            ("allocate_half_the_scratch_bytes", 0xB12CB0, 0x52A00080, "allocation_1"),
            ("pass_scratch_as_normalized_buffer", 0xB12D48, 0xF9003677, "normalized"),
        ]:
            off = site - pcs["workspace"]
            alt = bytearray(raw["workspace"])
            require(
                struct.unpack_from("<I", alt, off)[0] != word,
                "stale workspace mutation",
            )
            struct.pack_into("<I", alt, off, word)
            m = workspace_proof(
                workspace | {"workspace": decode(alt, pcs["workspace"])},
                image_data,
                solver,
                mutated=True,
            )
            require(m[goal] == "sat", "workspace mutation did not affect " + goal)
            mutations[name] = goal
    known_zero = receipts["generation-cleanup"]["common_native_results"]
    require(
        known_zero["memset"] == zero
        and known_zero["symbol_sha256"]["memset"] == symbols["memset"]["sha256"],
        "wrong clear transfer",
    )
    names = (
        "encode_call",
        "encoding_error",
        "too_many_prompt_tokens",
        "encode_overcount_trap",
        "generate_call",
    )
    flow = caller(chat)
    cuts = {k: flow[k] for k in names}
    public_domain = join(
        app("bvule", "count", bv(2048)),
        eq(bfield(24), bv(2048)),
        eq(policy(8), bv(2048)),
    )
    after_success = {
        k: (t, join(dom, public_domain), guard, claims)
        for k, (t, dom, guard, claims) in cuts.items()
        if k in ("too_many_prompt_tokens", "encode_overcount_trap", "generate_call")
    }
    admissible = caller_proof(after_success, solver, paths=True)
    require(
        admissible
        == {
            "too_many_prompt_tokens": "unsat",
            "encode_overcount_trap": "unsat",
            "generate_call": "sat",
        },
        "qualified producer can fail between bounded tokens and generation",
    )
    returned = caller_proof(cuts, solver)
    feasible = caller_proof(cuts, solver, paths=True)
    require(
        all(v == "unsat" and text["proofs"][k] == v for k, v in returned.items()),
        "caller lost normalized tokens, error or bank",
    )
    require(
        all(v == "sat" and text["feasible"][k] == v for k, v in feasible.items()),
        "unexpected local caller branch guard",
    )
    require(
        results["chat-input-pipeline"]["encode_call"] == "0xb0b82c"
        and int(symbols["token_encode"]["pc"], 16) == chat[0xB0B82C].operands[0].imm
        and chat[0xB0B82C].mnemonic == "bl"
        and chat[0xB0B8E0].mnemonic == "bl"
        and chat[0xB0B8E0].operands[0].imm
        == int(text["symbols"]["generate"]["pc"], 16),
        "incorrect public encode dispatch",
    )
    return {
        "elf_sha256": image,
        "common_machine_results": {
            "predecessors": hashes,
            "chat_entry": endpoints["chat_bounded"]["pc"],
            "public_encode_bl": "0xb0b82c",
            "encode_entry": symbols["token_encode"]["pc"],
            "external_return": "0xb0b830",
            "generate_bl": "0xb0b8e0",
            "caller_feasible": feasible,
            "admitted_producer_after_success": admissible,
            "caller_transfers": returned,
            "workspace": descriptors,
            "workspace_controls": mutations,
            "clear": zero,
            "ordinary_chat_buffers": {
                "token_words": 2048,
                "scratch_words": 131072,
                "normalized_bytes": 131072,
            },
        },
    }


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("elf", type=Path)
    ap.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    o = ap.parse_args()
    print(json.dumps(run(o.elf, o.solver.resolve()), indent=2))
