"""Check the prepared mailbox's unbuffered private reader and paired overflow captures."""
import argparse
import json
import os
import re
from pathlib import Path
import select
import signal
import subprocess

from addressed_reference import WEIGHTS, digest
from capture_mailbox_transport import check_completed_retirement
from check_cache import instructions
from check_trusted_mailbox_epoch import prepared_fixture, prepared_controls
from check_wipe import block
from compare_response_decoder import Image
from development_profiles import DISPATCH_REAL, SEPARATE_DEADLINES_POLICY
from public_grant import stopped_offer
from replay_session import VERIFIER
from standby_worker import DISPATCH_WORKER
from trusted_mailbox_epoch import (FIXED_STACK_WORKER, PAD_REJECTIONS_CLIENT, PREPARED_CLIENT,
                                   PROMPT_ENCODER, SHARED_CLIENT, SHARED_ENCODERS, WORKER)


def native(reader):
    image = Image(reader, PROMPT_ENCODER)
    code = instructions(reader, image.names[0x42c5f0], "t")
    block(code, 0x42c69d, """xor %r14d,%r14d
lea 0x428(%rsp),%r13
mov 0xdcd39(%rip),%r12
jmp 42c6cd""")
    block(code, 0x42c6c0, """add %rdx,%r14
cmp $0x41,%r14
jae 42c796
mov $0x41,%ebp
sub %r14,%rbp
lea (%rbx,%r14,1),%r15
mov %r13,%rdi
mov %r15,%rsi
mov %rbp,%rdx
call *%r12""")
    block(code, 0x42c710, """cmp %rdx,%rbp
jb 42c7a9
test %rdx,%rdx
jne 42c6c0
jmp 42cabf""")
    for pc, offset, suffix in ((0x42c616, 0xdcda4, "5stdin"), (0x42c634, 0xdcd8e, "18try_clone_to_owned"),
                               (0x42caec, 0xdc92e, "9from_utf8"), (0x42cb46, 0xdc8dc, "9v3_prompt7prepare"),
                               (0x42cec1, 0xdc571, "7v3_wire14encode_request")):
        end = block(code, pc, f"call *{offset:#x}(%rip)")
        if not image.names[image.slots[end + offset]].endswith(suffix):
            raise ValueError("different prompt reader helper")
    if "4File" not in image.names[image.slots[0x5093e8]] or not image.names[image.slots[0x5093e8]].endswith("4Read4read"):
        raise ValueError("different file read adapter")


def pipe_controls(reader):
    for size in (0, 1, 63, 64, 65, 66, 1024):
        data = b"a" * size
        r, w = os.pipe()
        with os.fdopen(r, "rb", buffering=0) as source, os.fdopen(w, "wb", buffering=0) as dest:
            with subprocess.Popen([reader, "encode-input"], stdin=source, stdout=subprocess.PIPE) as proc:
                try:
                    dest.write(data)
                    if size < 65:
                        assert not select.select([proc.stdout], [], [], 0.03)[0]
                        dest.close()
                    result, _ = proc.communicate(timeout=5)
                    dest.close()
                    assert proc.returncode == 0 and len(result) == 1052 and source.read() == data[65:]
                    assert (result.startswith(b"V3Q1") if size <= 64 else result == bytes(1052))
                finally:
                    proc.kill()
    prepared_controls(reader)


def rejection_pair(cover, genuine, verifier, *, preloaded=False, shared=False, malformed=False, shared_pin=None):
    if malformed and not shared:
        raise ValueError("padded rejection requires the shared reader")
    if shared_pin is None:
        shared_pin = PAD_REJECTIONS_CLIENT if malformed else SHARED_CLIENT
    size, suffix = (1,0) if malformed else (1024,959)
    prepared_fixture(cover, verifier, preloaded=preloaded, shared=shared, shared_pin=shared_pin)
    eof_delays = []
    for folder, pin in ((cover, PREPARED_CLIENT), (genuine, DISPATCH_REAL)):
        owner = json.loads((folder / "owner.json").read_bytes())
        if (owner["client_sha256"] != (shared_pin if shared else pin) or owner["pipe_input_bytes"] != size or owner["pipe_suffix_bytes"] != suffix or
                owner["answer"] is not None or owner["notification"] is not None or owner["client_exit"] != 1):
            raise ValueError("different pipe consumption or private outcome")
        if malformed and owner.get("input_hex") != "ff":
            raise ValueError("different bounded malformed input")
        transport = json.loads((folder / "transport.json").read_bytes())
        check_completed_retirement(transport)
        if any(owner.get(key) != value for key, value in transport.items()):
            raise ValueError("different copies of public transport times")
        if preloaded and owner["input_ready_ns"] > transport["challenge_forwarded_ns"]:
            raise ValueError("input was not ready before the public handshake")
        eof_delays.append(transport["public_eof_ns"] - transport["second_forwarded_ns"])
        if folder == cover and (owner["prompt_encoder_sha256"] != (SHARED_ENCODERS[shared_pin] if shared else PROMPT_ENCODER) or owner["prompt_accepted"] is not False):
            raise ValueError("different cover preparation")
    launch = json.loads((genuine / "result.json").read_bytes())
    policy = genuine / "policy.json"
    if (digest(verifier) != VERIFIER or digest(policy) != SEPARATE_DEADLINES_POLICY or
            not launch["passed"] or launch["remaining_enclaves"] or
            launch["initial_small_hugepages"] != launch["final_small_hugepages"]):
        raise ValueError("different genuine profile or incomplete cleanup")
    offer, widths = stopped_offer(genuine, verifier, policy, launch, before_request=True)
    trace = json.loads((genuine / "transport.json").read_bytes())
    if (offer["max_request_bytes"] != 1052 or offer["max_response_bytes"] != 16 or
            set(trace) - {"retire_return", "confirm_write_ns", "confirm_return"} != {*(name + "_forwarded_ns" for name in widths), "public_eof_ns", "retire_write_ns"} or
            not trace["second_forwarded_ns"] <= trace["public_eof_ns"] <= trace["retire_write_ns"] - 100_000_000):
        raise ValueError("different genuine EOF or public frame prefix")
    print(f"both signed epochs ended after the handshake and left {suffix} bytes unread")
    if preloaded:
        print(f"observed last-handshake-frame to EOF (ns): cover={eof_delays[0]}, genuine={eof_delays[1]}")


def overflow_pair(cover, genuine, verifier, *, preloaded=False, shared=False):
    rejection_pair(cover,genuine,verifier,preloaded=preloaded,shared=shared)


def traced_wait_pair(cover, genuine, verifier):
    overflow_pair(cover, genuine, verifier, preloaded=True)
    for folder in (cover, genuine):
        wait = re.fullmatch(
            r"clock_nanosleep\(CLOCK_MONOTONIC, TIMER_ABSTIME, "
            r"\{tv_sec=(\d+), tv_nsec=(\d{1,9})\}, NULL\) = 0\n",
            (folder / "wait.trace").read_text())
        if wait is None:
            raise ValueError("expected one successful absolute client sleep")
        target = int(wait[1]) * 10**9 + int(wait[2])
        arm = target - 10**9
        owner = json.loads((folder / "owner.json").read_bytes())
        if not owner["input_ready_ns"] <= arm < target <= owner["public_eof_ns"]:
            raise ValueError("client deadline outside input-to-EOF interval")
        if folder == cover and not arm <= owner["prompt_decision_ns"] <= target:
            raise ValueError("cover rejection was not sampled before its deadline")
        print(f"{folder.name}: EOF observed {owner['public_eof_ns'] - target} ns after client deadline")


def reserved_pair(cover, genuine, verifier, *, shared=False, require_return=False, require_confirmation=False, malformed=False, shared_pin=None):
    rejection_pair(cover, genuine, verifier, preloaded=True, shared=shared, malformed=malformed, shared_pin=shared_pin)
    shadow = json.loads((genuine / "shadow.json").read_bytes())
    pin = json.loads((cover / "owner.json").read_bytes()).get("worker_sha256", WORKER)
    if (pin not in ((WORKER, FIXED_STACK_WORKER) if shared else (WORKER,)) or
            (shadow["worker_sha256"], shadow["weights_sha256"], shadow["encoder_sha256"]) !=
            (pin, WEIGHTS, DISPATCH_WORKER)):
        raise ValueError("unexpected genuine reservation assets")
    for folder in (cover, genuine):
        owner = json.loads((folder / "owner.json").read_bytes())
        if shared and owner.get("trusted_role") != ("cover" if folder == cover else "genuine"):
            raise ValueError("different shared client role")
        reservation = owner if folder == cover else shadow
        check_completed_retirement(json.loads((folder / "transport.json").read_bytes()), supervisor=reservation,
                                   require_return=require_return, require_confirmation=require_confirmation)
        if folder == genuine and not owner["input_ready_ns"] <= shadow["ready_ns"] <= owner["start_ns"]:
            raise ValueError("genuine reservation did not precede client start")
        if ("public_grant" in reservation or reservation.get("host_granted", False) is not False
                or "record_seen_ns" in reservation or "registered_sample_ns" in reservation):
            raise ValueError("unexpected work on the rejection path")
        order = [owner["input_ready_ns"], owner["start_ns"], owner["challenge_forwarded_ns"],
                 owner["offer_forwarded_ns"], owner["first_forwarded_ns"], owner["second_forwarded_ns"],
                 owner["public_eof_ns"], owner["retire_write_ns"], reservation["retirement_entry_ns"],
                 reservation["retirement_command_ns"], reservation["worker_exit_seen_ns"]]
        if order != sorted(order) or reservation["worker_exit_status"] != -signal.SIGKILL:
            raise ValueError("unexpected reservation lifetime")
        print(f"{folder.name}: challenge to offer "
              f"{owner['offer_forwarded_ns'] - owner['challenge_forwarded_ns']} ns")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reader", type=Path)
    parser.add_argument("--pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    parser.add_argument("--preloaded-pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    parser.add_argument("--traced-wait-pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    parser.add_argument("--reserved-pair", nargs=3, type=Path, metavar=("COVER", "GENUINE", "VERIFIER"))
    args = parser.parse_args()
    native(args.reader)
    pipe_controls(args.reader)
    if args.pair:
        overflow_pair(*args.pair)
    if args.preloaded_pair:
        overflow_pair(*args.preloaded_pair, preloaded=True)
    if args.traced_wait_pair:
        traced_wait_pair(*args.traced_wait_pair)
    if args.reserved_pair:
        reserved_pair(*args.reserved_pair)
