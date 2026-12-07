#!/usr/bin/env python3
"""Bind the application theorem's parser, buffers, tokenizer, decoder and response record to one ELF."""

import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from application_workspace import check as workspace_check
from check_decoder import HERE, IMAGES, ROOT, integration
from check_encoder_result import run as encoder_run
from check_greedy_text import native_handoff
from check_response_record import run as response_run
from kv_lifetime_machine import require


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def receipt(name):
    return json.loads((HERE / (name + "-evidence.json")).read_bytes())


def unsat(checks, names):
    for name in names:
        require(checks[name] == "unsat", "missing machine transfer " + name)


def run(elf, solver, encoder_report=None):
    image = sha(elf)
    require(image in IMAGES, "unrecognized service ELF")
    label = ("original", "framed")[IMAGES.index(image)]
    names = (
        "encoder-result",
        "chat-input-pipeline",
        "chat-input",
        "generation-result",
        "greedy-text",
        "text-decode",
        "response-record",
        "encrypted-chat",
    )
    saved = {name: receipt(name) for name in names}
    hashes = {name: sha(HERE / (name + "-evidence.json")) for name in names}
    # The generator record incorporates the compatible current numerical checker
    # sources and the frozen original numerical observations.
    for name, field in (
        ("chat-input-pipeline", "verification_inputs"),
        ("generation-result", "checked_inputs_sha256"),
        ("greedy-text", "source_and_artifact_records_sha256"),
        ("response-record", "checked_files_sha256"),
    ):
        for path, digest in saved[name][field].items():
            require(sha(ROOT / path) == digest, "stale qualified input: " + path)
    for name in (
        "chat-input-pipeline",
        "chat-input",
        "text-decode",
        "response-record",
        "encoder-result",
        "encrypted-chat",
    ):
        require(
            saved[name]["images"][label]["elf_sha256"] == image,
            "image mismatch in " + name,
        )
    generation = saved["generation-result"]
    require(
        generation["selected_images"][label]["elf_sha256"] == image,
        "different generator",
    )
    for path, digest in generation["common_native_result"]["dependencies"].items():
        require(sha(HERE / path) == digest, "different generator operand: " + path)
    handoff = native_handoff()
    require(
        handoff["images"][label] == image
        and handoff["generation_record_sha256"] == hashes["generation-result"]
        and handoff["text_record_sha256"] == hashes["text-decode"],
        "incompatible generation/rendering",
    )

    if encoder_report is None:
        encoder = encoder_run(elf, solver)
    else:
        require(
            sha(encoder_report)
            == saved["encoder-result"]["images"][label]["native_report_sha256"],
            "external encoder report does not match the selected ELF's qualified replay",
        )
        encoder = json.loads(encoder_report.read_bytes())
    require(
        encoder["elf_sha256"] == image
        and encoder["common_machine_results"]
        == saved["encoder-result"]["common_machine_results"],
        "encoder replay differs",
    )
    response = response_run(elf, solver, True)
    require(
        response.pop("elf_sha256") == image
        and response == saved["response-record"]["machine"],
        "response replay differs",
    )
    require(
        response["greedy_chat_receipt_sha256"] == hashes["greedy-text"],
        "different rendering proof",
    )
    enc, chat, render = (
        saved[n]["common_machine_results"]
        for n in ("encoder-result", "chat-input", "text-decode")
    )
    require(
        enc["predecessors"]["chat-input-pipeline"] == hashes["chat-input-pipeline"]
        and enc["predecessors"]["text-decode"] == hashes["text-decode"],
        "different input-to-generation call",
    )
    require(
        enc["chat_entry"] == render["symbols"]["chat_bounded"]["pc"]
        and render["symbols"]["chat_bounded"]["sha256"]
        == chat["symbols"]["chat_bounded"]
        and response["symbols"]["serve"]["sha256"] == chat["symbols"]["serve"],
        "different producer ABI",
    )
    require(
        generation["common_native_result"]["symbols_sha256"]["generate"]
        == render["symbols"]["generate"]["sha256"],
        "different generator implementation",
    )
    unsat(
        chat["service_cuts"],
        (
            "packet_size_reject.route",
            "packet_budget_reject.route",
            *(f"packet_magic_failure_{i}.route" for i in range(4)),
            "producer_utf8_payload.abi",
            "producer_utf8_payload.saved_budget",
            "producer_chat_no_system.args",
            "producer_chat_no_system.limits",
        ),
    )
    unsat(
        render["proofs"],
        (
            "generate_call.generate_args",
            "generate_call.capture",
            "generation_error.record",
            "cancelled.record",
            "decode_success.record",
            "decode_error.record",
            "decode_error_clear.zero_all",
            "finish_full_clean.suffix_zero",
            "finish_full_pending.suffix_zero",
            "finish_room_clean.suffix_zero",
            "finish_short_pending.suffix_zero",
            "finish_replacement.suffix_zero",
        ),
    )
    unsat(
        response["solver_results"],
        (
            "chat_entry.return_frame",
            "chat_complete.arguments",
            "chat_cancel.arguments",
            "chat_error.arguments",
            *(
                f"record_{kind}.each_response_byte"
                for kind in ("complete", "overcount", "rejected", "cancelled", "failed")
            ),
        ),
    )
    require(
        enc["ordinary_chat_buffers"]
        == dict(token_words=2048, scratch_words=131072, normalized_bytes=131072),
        "different encoder capacities",
    )
    layout = json.loads((HERE / "chat-input-layout.json").read_bytes())
    layout = {k: layout[k] for k in ("workspace", "session")}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        selected = integration.bind_code(elf, work, image, layout)
        raw = {n: (work / (n + ".bin")).read_bytes() for n in layout}
        geometry = workspace_check(raw, layout, selected, solver)
    model = generation["native_checkpoint"]["model"]
    test = saved["greedy-text"]["native_calls"][label]["report"]
    linux = json.loads(
        (ROOT / "assurance/evidence/encrypted-model-linux-2026-11-28.json").read_bytes()
    )
    require(
        model == test["weights"] == linux["packed_weights"]
        and model["bytes"] == 1192099840
        and test["elf_sha256"] == image,
        "different native checkpoint",
    )
    guest = saved["encrypted-chat"]["full_model_guest"]
    observations = {case["case"]: case for case in guest["cases"]}
    require(
        guest["weights"] == model
        and guest["context_capacity"] == 2048
        and observations["completed"]["response_status"] == 0
        and observations["completed"]["response"] == "2 + 2 = 4."
        and observations["invalid_utf8"]["response_status"] == 1
        and not observations["invalid_utf8"]["response"]
        and observations["cancelled"]["response_status"] == 2
        and not observations["cancelled"]["response"],
        "different full-service checkpoint output",
    )
    return {
        "elf_sha256": image,
        "predecessors": hashes,
        "constructor_buffers": geometry,
        "model_fixture": model,
        "entry": response["symbols"]["serve"]["pc"],
        "chat": enc["chat_entry"],
        "encoder": enc["encode_entry"],
        "generator": render["symbols"]["generate"]["pc"],
        "renderer": render["symbols"]["token_decode"]["pc"],
        "record": response["symbols"]["record"]["pc"],
        "response_controls": response["rejected_controls"],
        "generation_sources_and_image": handoff,
        "full_checkpoint_report_sha256": saved["encrypted-chat"]["images"][label][
            "full_model_report_sha256"
        ],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    parser.add_argument(
        "--solver", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/z3"
    )
    parser.add_argument(
        "--encoder-report",
        type=Path,
        help="Reuse this ELF's hash-checked complete encoder replay.",
    )
    args = parser.parse_args()
    print(
        json.dumps(run(args.elf, args.solver.resolve(), args.encoder_report), indent=2)
    )
