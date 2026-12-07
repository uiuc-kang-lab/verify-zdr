#!/usr/bin/env python3
"""Check the accepted service stream through the native authenticated inference-input borrow."""

import argparse
import hashlib
import json
import shutil
import tempfile
from pathlib import Path

import capstone
import check_accepted_socket as accepted
import check_chat_input_pipeline as chat
import check_transport_open as wrapper
import check_transport_open_verdict as verdict
import cryptography
from accepted_request_machine import verify
from accepted_request_vectors import run as run_vectors
from check_decoder import HERE, IMAGES, ROOT, integration
from check_encrypted_channel import OPEN_LAYOUT
from first_max_machine import decode
from kv_lifetime_machine import require


def digest(b):
    return hashlib.sha256(b).hexdigest()


def reference(name):
    return json.loads((HERE / (name + "-evidence.json")).read_bytes())


# For each genuine native instruction substitution, the indicated assertion
# must acquire a satisfiable counterexample under the original preconditions.
MUTATIONS = (
    (
        "worker_substitutes_reply",
        "worker",
        0xB05CDC,
        0xAA1603E5,
        "worker_reuses_completed_frame.effect",
    ),
    (
        "decrypts_private_instead_of_wire",
        "channel",
        0xB08034,
        0xAA1503E4,
        "channel_opens_completed_frame.effect",
    ),
    (
        "header_uses_full_length_as_offset",
        "checked_read",
        0xB06494,
        0x8B190341,
        "header_next_recv.effect",
    ),
    ("host_order_header", "checked_read", 0xB064C0, 0x2A0803F8, "framed_length.guard"),
    (
        "wrong_socket_pointer",
        "checked_read",
        0xB064FC,
        0xAA1403E0,
        "body_next_recv.effect",
    ),
    (
        "advance_from_total_not_prefix",
        "checked_read",
        0xB06510,
        0x8B180036,
        "body_finish.guard",
    ),
    (
        "publish_zero_frame_size",
        "checked_read",
        0xB06520,
        0xF900067F,
        "frame_returns_extent.effect",
    ),
    (
        "read_fd_from_adjacent_handle",
        "stream_read",
        0xB0F3E4,
        0xB9400400,
        "socket_uses_owner.effect",
    ),
    (
        "clear_input_in_place",
        "serve",
        0xB0E194,
        0xAA1A03E0,
        "private_to_first_clear.effect",
    ),
    (
        "second_clear_at_nine",
        "serve",
        0xB0E1B4,
        0x91002420,
        "private_to_second_clear.effect",
    ),
    (
        "include_last_budget_byte",
        "serve",
        0xB0E254,
        0x91004060,
        "private_to_utf8.effect",
    ),
    ("drop_final_user_byte", "serve", 0xB0E258, 0xD1004881, "private_to_utf8.effect"),
)


def machine(elf, h, solver):
    layout = json.loads(accepted.LAYOUT.read_bytes())
    layout.update(
        channel=OPEN_LAYOUT,
        serve=json.loads((HERE / "chat-input-layout.json").read_bytes())["serve"],
        io_step=reference("response-frame")["common_machine_replay"]["symbols"][
            "io_step"
        ],
    )
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        integration.bind_code(elf, root, h, layout)
        code = {
            name: decode((root / (name + ".bin")).read_bytes(), int(row["pc"], 16))
            for name, row in layout.items()
        }
    socket = accepted.proof(code)
    image = next(i for i in reference("accepted-socket")["images"] if i["image"] == h)
    require(socket == image["machine"], "different accepted socket/worker")

    def run(c, goal=None):
        return verify(
            c["checked_read"],
            c["serve"],
            c["stream_read"],
            c["io_step"],
            c["worker"],
            c["channel"],
            solver,
            goal,
        )

    results = run(code)
    require(
        all(
            v == ("sat" if k.endswith(".reach") else "unsat")
            for k, v in results.items()
        ),
        str(results),
    )
    controls = {}
    for label, name, pc, word, goal in MUTATIONS:
        ins = decode(word.to_bytes(4, "little"), pc)
        require(ins[pc].bytes != code[name][pc].bytes, "unchanged control " + label)
        answer = run(code | {name: code[name] | ins}, goal)[goal]
        require(answer == "sat", "undetected " + label)
        controls[label] = {"pc": hex(pc), "goal": goal, "counterexample": answer}
    return {"socket": socket, "obligations": results, "controls": controls}


def downstream(elf, h, solver):
    # Regenerate physical call/return and chat reports from this ELF. The
    # archived verifier supplies the detached statement and its exact hash.
    traced = wrapper.run(elf, solver, False)
    checked = reference("transport-open")["same_image_results"]
    require(
        traced["elf_sha256"] == h
        and all(
            traced[k] == checked[k]
            for k in ("symbols", "service_evidence_sha256", "results")
        ),
        "different service or public Snow cuts",
    )
    claimed = verdict.run(elf, HERE / "snow-open-verdict-kernel.log.gz")
    require(
        claimed.pop("elf_sha256") == h
        and claimed == reference("transport-open-verdict")["common_results"],
        "different detached tag or caller-return judgment",
    )
    parsed = chat.run(elf, solver)
    require(
        parsed.pop("elf_sha256") == h
        and parsed == reference("chat-input-pipeline")["common_machine_results"],
        "different native private-input or UTF-8 cuts",
    )
    return {
        "public_open_checks": len(traced["results"]),
        "detached_verdict_sha256": claimed["statements_sha256"][
            "CANDIDATE_SNOW_TRANSPORT_OPEN_VERDICT"
        ],
        "chat_input_pc": parsed["ordinary_chat_entry"],
    }


def run(elf, args):
    h = digest(elf.read_bytes())
    require(h in IMAGES, "unqualified ELF")
    return {
        "elf_sha256": h,
        "machine": machine(elf, h, args.solver),
        "callees": downstream(elf, h, args.solver),
        "sessions": run_vectors(elf, h, args.clang, args.lld, args.qemu),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path, nargs="+")
    for key, cmd in (
        ("solver", "z3"),
        ("qemu", "qemu-aarch64"),
        ("clang", "clang"),
        ("lld", "ld.lld"),
    ):
        parser.add_argument("--" + key, default=cmd)
    args = parser.parse_args()
    reports = [run(p, args) for p in args.elf]
    files = [
        "check_accepted_request.py",
        "accepted_request_machine.py",
        "accepted_request_vectors.py",
        "accepted_request_fixture.S",
        "check_accepted_socket.py",
        "accepted_socket_machine.py",
        "accepted-socket-layout.json",
        "accepted-socket-evidence.json",
        "check_transport_open.py",
        "check_transport_open_verdict.py",
        "transport-open-evidence.json",
        "transport-open-verdict-evidence.json",
        "check_encrypted_channel.py",
        "service_channel_handoff.py",
        "encrypted-chat-evidence.json",
        "check_chat_input_pipeline.py",
        "chat-input-pipeline-evidence.json",
        "chat_input_handoff.py",
        "format_machine.py",
        "prefill_machine.py",
        "first_max_machine.py",
        "check_response_record.py",
        "check_large_zero.py",
        "response-frame-evidence.json",
        "chat_format_cuts.py",
        "embedding_breakpoint.py",
        "norm_call_vectors.py",
        "kv_lifetime_machine.py",
        "check_decoder.py",
        "embedding_vectors.py",
    ]
    inputs = [HERE / k for k in files] + [
        ROOT / "experiments/static-sha256/check_primitive_vectors.py",
        ROOT / "tee/nitro/src/protocol.rs",
        ROOT / "tee/boundary/src/stream.rs",
        ROOT / "tee/boundary/src/effects.rs",
    ]
    print(
        json.dumps(
            {
                "images": reports,
                "source_inputs_sha256": {
                    str(p.relative_to(ROOT)): digest(p.read_bytes()) for p in inputs
                },
                "tools_sha256": {
                    k: digest(Path(shutil.which(getattr(args, k))).read_bytes())
                    for k in ("solver", "qemu", "clang", "lld")
                },
                "capstone": capstone.__version__,
                "cryptography": cryptography.__version__,
            },
            indent=2,
        )
    )
