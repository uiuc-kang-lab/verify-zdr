#!/usr/bin/env python3
"""Replay the selected worker's first-flight frame, short rejection and responder dispatch."""
import argparse
import hashlib
import json
from importlib.metadata import version
from pathlib import Path
import shutil
import struct
import tempfile

import capstone
import check_accepted_request as exact
from check_decoder import HERE, IMAGES, ROOT, integration
from first_flight_responder import READER_OFFSETS, dispatch
from first_flight_responder_tag import tag_route
from request_execution import Counterexample
from test_binding import file_offset
from kv_lifetime_machine import decoded, require


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def bind(elf, directory):
    h = sha(elf.read_bytes())
    require(h in IMAGES, "unqualified service ELF")
    outer = read(HERE / "finished-channel-layout.json")
    layout = {name: outer[name] for name in ("worker", "finish", "read_msg", "memcpy")}
    layout["checked_read"] = read(HERE / "accepted-socket-layout.json")["checked_read"]
    layout["read_handshake"] = read(integration.LAYOUT)["read_handshake"]
    data = integration.bind_code(elf, directory, h, layout)
    code = {}
    for name, record in layout.items():
        code.update(decoded((directory / (name + ".bin")).read_bytes(), int(record["pc"], 16)))
    return h, data, code, layout


OFFER = ROOT / "proof/offer-wire/evidence.json"
ACCEPTED = HERE / "accepted-request-evidence.json"
NATIVE_RECV = HERE / "first_flight_recv_evidence.json"
OWNERS = [HERE / name for name in ("responder-owner-evidence.json", "framed-responder-owner-evidence.json")]
UPSTREAM = {
    OFFER: "8867af9fc80e74b510560b619b8ae47acc01f97368736050778907dbbba56aa7",
    NATIVE_RECV: "99915bea19b00228d4dae0b0e900f12070a746d35fda81b0ba1b8b31488f2f4b",
    ACCEPTED: "096453ae6bbce6ec342ece31d189edbb659c1d11e7c627ea10a56cadab896ab9",
    OWNERS[0]: "84c63443adbed364015d359bc54af3e5614e7175addfb1c05ea55eaabdc0db5b",
    OWNERS[1]: "6a9032c748c8a1fc096a988efc270ab3bdbb26b8e930dd4d334604ce1caba0bd",
}


def controls(image, code):
    result = {}
    for label, pc, before, after, kind, n, expected in (
        ("wrong accepted socket", 0xB05A70, 0xF9409FE1, 0xF9409BE1, "body", 48, "first-frame arguments"),
        ("shifted incoming buffer", 0xB05A78, 0x910F83E2, 0x910FC3E2, "body", 48, "first-frame arguments"),
        ("raised first-frame capacity", 0xB05A7C, 0x52800603, 0x52800623, "body", 48, "first-frame arguments"),
        ("wrong frame error byte", 0xB05A98, 0x3955C7F3, 0x3955C3F3, "read_error", 0, "worker failure code"),
        ("wrong returned length", 0xB05BEC, 0xF942BFF9, 0xAA1F03F9, "body", 48, "finish slice ABI"),
        ("short flight accepted", 0xB0E8F8, 0xF100C2FF, 0xF100BEFF, "body", 47, "reader requires exact frame"),
        ("other reader pointer", 0xB08A74, 0xAA1503E4, 0xAA1603E4, "body", 48, "original responder reader slice"),
        ("substituted peer half", 0xB066B8, 0xAD0407E0, 0xAD0403E0, "body", 48, "hash receives exact peer"),
    ):
        require(int.from_bytes(code[pc].bytes, "little") == before, "wrong mutation source")
        mutant = code | decoded(after.to_bytes(4, "little"), pc)
        try:
            dispatch(mutant, kind, n)
        except ValueError as exc:
            require(str(exc) == expected, f"unexpected mutation failure {label}: {exc}")
        else:
            raise ValueError("undetected " + label)
        result[label] = {"pc": hex(pc), "refused": expected}
    for label, pc, before, after, outcome, expected in (
        ("DH rejection publishes a peer", 0xB06AD4, 0x3900027F, 0x39000273, "none", "returned None"),
        ("zero DH publishes a peer", 0xB06ADC, 0x3900027F, 0x39000273, "zero", "returned None"),
        ("shifted tag", 0xB0698C, 0x910082A4, 0x91007EA4, "nonzero", "first-flight open argument 4"),
        ("wrong tag length", 0xB069A0, 0x52800205, 0x528001E5, "nonzero", "first-flight open argument 5"),
        ("nonzero nonce", 0xB06998, 0xAA1F03E1, 0xD2800021, "nonzero", "first-flight open argument 1"),
        ("short transcript AD", 0xB0699C, 0x52800403, 0x528003E3, "nonzero", "first-flight open argument 3"),
        ("nonempty output capacity", 0xB069A4, 0xAA1F03E7, 0xD2800027, "nonzero", "first-flight open argument 7"),
    ):
        off = file_offset(image, pc)
        require(struct.unpack_from("<I", image, off)[0] == before, "wrong tag control source")
        mutant = bytearray(image)
        struct.pack_into("<I", mutant, off, after)
        try:
            tag_route(bytes(mutant), outcome)
        except Counterexample as exc:
            require(expected in str(exc), "unexpected counterexample " + str(exc))
        else:
            raise ValueError("undetected " + label)
        result[label] = {"pc": hex(pc), "refused": expected}
    return result


def incoming_syscall(profile, service, record):
    row = record["images"][profile]
    expected = {"/".join((part, mode, event, init)) for part in ("header", "body")
                for mode in ("direct", "checked")
                for event in ("positive", "zero", "eintr", "ordinal", "hole", "high", "default")
                for init in (("installed",) if event in ("positive", "zero") else ("installed", "reinstall"))}
    require(row["elf_sha256"] == service and row["syscall"] == 207
            and row["classified_return"] == {"header": "0xb064a8", "body": "0xb06508"}
            and row["raw_errno_inclusive"] == [1, 4095] and row["interrupted_errno"] == 4
            and set(row["cases"]) == expected
            and all(set(r["unsat_batches"]) == {"Z3", "Bitwuzla"} and min(r["unsat_batches"].values()) > 0
                    for r in row["cases"].values()), "different receive syscall, error cases or frame-reader cut")
    return sha(json.dumps(row, sort_keys=True, separators=(",", ":")).encode())


def run(elf, solver):
    with tempfile.TemporaryDirectory() as tmp:
        h, data, code, layout = bind(Path(elf), Path(tmp))
    index = IMAGES.index(h)
    profile = ("original", "framed")[index]
    for path in (OFFER, ACCEPTED, NATIVE_RECV, OWNERS[index]):
        require(sha(path.read_bytes()) == UPSTREAM[path], "different upstream record " + str(path))
    recv = read(NATIVE_RECV)
    recv_report = incoming_syscall(profile, h, recv)
    require(all(sha((ROOT / p).read_bytes()) == v for p, v in recv["source_sha256"].items()),
            "different source of native receive proof")
    offer = read(OFFER)["profiles"][profile]
    recorded = read(ACCEPTED)
    require(capstone.__version__ == recorded["capstone"] and version("triton-library") == "1.0.0rc4",
            "different machine decoder or symbolic execution engine")
    expected, = [r["machine"] for r in recorded["images"] if r["elf_sha256"] == h]
    require(offer["service_sha256"] == h and read(OWNERS[index])["service_elf"] == h, "crossed service proof")
    require(sha(Path(shutil.which(str(solver))).read_bytes()) == recorded["tools_sha256"]["solver"],
            "different exact-read solver")
    replay = exact.machine(Path(elf), h, str(solver))
    require(replay == expected, "selected receive-loop replay differs from the qualified image")
    prefixes = ("frame_", "framed_", "socket_", "io_step_", "header_", "body_")
    lower = {k: v for k, v in replay["obligations"].items() if k.startswith(prefixes)}
    require(len(lower) == 63 and all(v == ("sat" if k.endswith(".reach") else "unsat") for k, v in lower.items()),
            "missing finite-transfer loop cut")
    error_cases = {f"{kind}_{int(owned)}": dispatch(code, kind, owned=owned)
                   for kind in ("read_error", "length_error") for owned in (False, True)}
    short = {}
    for owned in (False, True):
        paths = [dispatch(code, "body", n, owned) for n in range(1, 48)]
        require(all(p == paths[0] for p in paths), "short-frame route differs")
        short[str(int(owned))] = paths[0]
    full = [dispatch(code, "body", 48, owned) for owned in (False, True)]
    require(full[0] == full[1], "exact frame depends on the allocation")
    return {
        "elf_sha256": h, "offer_report_sha256": offer["complete_cli_sha256"],
        "accepted_request_evidence_sha256": UPSTREAM[ACCEPTED],
        "native_recv_sha256": UPSTREAM[NATIVE_RECV], "native_recv_report_sha256": recv_report,
        "responder_owner_evidence_sha256": UPSTREAM[OWNERS[index]],
        "linked_symbols": layout, "replayed_lower_frame_queries": lower,
        "receiver": {"offer_write_return": "0xb05a68", "frame_entry": "0xb06440",
                     "frame_capacity": 48, "descriptor_offset": 0x570, "socket_offset": 0x138,
                     "packet_offset": 0x3e0, "reader_entry": "0xb06660", "reader_stack_offsets": READER_OFFSETS,
                     "peer_bytes": 32, "tag_offset": 32, "tag_bytes": 16, "nonce": 0,
                     "ad_bytes": 32, "output_capacity": 0, "decrypt_entry": "0xb41eac"},
        "frame_errors": error_cases, "short_lengths": [1, 47], "short_routes": short,
        "exact_frame": full[0], "reader_cuts": {k: tag_route(data, k) for k in ("none", "zero", "nonzero")},
        "controls": controls(data, code),
    }


def receipt(original, framed, solver):
    images = {k: run(p, solver) for k, p in (("original", original), ("framed", framed))}
    require([r["elf_sha256"] for r in images.values()] == list(IMAGES), "swapped service images")
    files = [HERE / p for p in (
        "check_first_flight_responder.py", "first_flight_responder.py", "first_flight_responder_tag.py",
        "finish_byte_machine.py", "responder_owner_machine.py", "check_finished_channel.py",
        "finished-channel-layout.json", "accepted-socket-layout.json", "check_accepted_request.py",
        "accepted_request_machine.py", "service_channel_handoff.py", "check_decoder.py", "transition.py",
        "kv_lifetime_machine.py", "first_max_machine.py", "check_large_zero.py",
    )]
    files += [ROOT / p for p in ("proof/offer-wire/machine.py", "proof/client-approval/approval.py",
        "proof/nsm-issuer/request_execution.py", "proof/nsm-issuer/test_binding.py",
        "proof/native-wipe/elf.py", "experiments/static-sha256/check_integration.py",
        "experiments/static-sha256/integration-layout.json")]
    # Include every current native source/fixture hashed by the imported exact-read
    # qualification. Its retained digest authenticates the original checks, and
    # the replay above rechecks the decoded machine facts on the selected ELF.
    files.extend(ROOT / name for name in read(ACCEPTED)["source_inputs_sha256"])
    files.extend(UPSTREAM)
    return {"images": images, "capstone": capstone.__version__, "triton": version("triton-library"),
            "solver_sha256": sha(Path(shutil.which(str(solver))).read_bytes()),
            "scope": {"entry": "successful offer-body write and the same owned stage-4 responder",
                      "frame": "classified Linux recvfrom, valid socket and TLS, no pending cancellation, bounded counts and finite completion or error",
                      "crypto": "hash, DH option and HMAC use their stated result, memory and ABI contracts",
                      "endpoint": "DH None/zero return None. Otherwise dispatch to Snow decrypt with exactly the received tag.",
                      "external": "delivery of the selected client's bytes and their peer identity are separate conditions"},
            "source_inputs_sha256": {p.relative_to(ROOT).as_posix(): sha(p.read_bytes()) for p in sorted(set(files))}}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("original", type=Path)
    p.add_argument("framed", type=Path)
    p.add_argument("--solver", default="z3")
    args = p.parse_args()
    print(json.dumps(receipt(args.original, args.framed, args.solver), sort_keys=True, indent=2))
