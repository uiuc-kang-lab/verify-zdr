#!/usr/bin/env python3
"""Hold and resume a single successful, public ARM64 application exchange."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import random
import re
import select
import socket
import struct
import subprocess
import sys
import tempfile
import time

from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SITES = "proof/native-client-record-sites/evidence.json"
PARENT_SHA = "4d1a75f82a5382a0e58687e545e4d79b5d31b206e8a3d1011f3132d5608de387"
RSP = "proof/nsm-issuer/wire_vectors.py"
RSP_SHA = "e9e4938033d34822d1361ee6e42f8086f437f9253db13b597b8032321a7d2018"
PLAIN = b"\x02" + bytes(8) + b"\x00public"


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def frame(data):
    return len(data).to_bytes(4, "big") + data


def checked_inputs(root, tools):
    raw = (root / SITES).read_bytes()
    require(sha(raw) == PARENT_SHA and sha((root / RSP).read_bytes()) == RSP_SHA,
            "different native record sites or emulator observation adapter")
    prior = json.loads(raw)
    for group in ("inputs_sha256", "runtime_imports_sha256", "parents_sha256"):
        for path, digest in prior[group].items():
            require(sha((root / path).read_bytes()) == digest, "changed source " + path)
    require(tools == prior["tools_sha256"], "different native tools")
    return prior


def vector(api):
    # Same public seeds, test key agreement and positive record as the prior native check.
    rng = random.Random(20261129384)
    initiator, responder_static, responder, binding = (rng.randbytes(32) for _ in range(4))
    remote = api.exchange(responder_static, api.BASE)
    chaining, history, first = api.flight(api.NAME, api.digest(api.digest(api.NAME + binding) + remote),
                                         initiator, remote)
    chaining, _, second = api.flight(chaining, history, responder, api.exchange(initiator, api.BASE))
    t1, t2 = api.hkdf(chaining, b"")
    request = ChaCha20Poly1305(t1).encrypt(bytes(12), b"\x01" + bytes(8) + b"A", b"")
    response = ChaCha20Poly1305(t2).encrypt(bytes(12), PLAIN, b"")
    return initiator + remote + binding, tuple(map(frame, (first, second, request, response,
                                                         hashlib.sha256(response).digest())))


@contextmanager
def session(work, name, qemu, cpu, guest, inputs, debug=False):
    outside, inside = socket.socketpair()
    with outside, inside, tempfile.TemporaryFile(dir=work) as source:
        outside.settimeout(20)
        fd = inside.fileno()
        source.write(inputs + struct.pack("<Q", fd))
        source.seek(0)
        log = work / (name + ".log")
        endpoint = work / (name + ".sock")
        options = ["-g", str(endpoint)] if debug else []
        with log.open("wb") as error:
            with subprocess.Popen([qemu, "-cpu", cpu, *options, "-strace", guest], stdin=source,
                                  stdout=subprocess.PIPE, stderr=error, pass_fds=(fd,)) as child:
                inside.close()
                try:
                    yield outside, child, fd, log, endpoint
                finally:
                    if child.poll() is None:
                        child.kill()
                        child.wait()


def matched(peer, expected):
    got = bytearray()
    while len(got) < len(expected):
        part = peer.recv(len(expected) - len(got))
        require(part, "early peer EOF")
        got.extend(part)
    require(got == expected, "different public fixture frame")
    return bytes(got)


def quiet(peer, child):
    require(child.poll() is None, "guest returned while held")
    readable, _, _ = select.select([peer, child.stdout], [], [], 0)
    require(not readable, "unexpected peer bytes, result, or EOF while held")


def counts(text, name, fd):
    # Select only actual completed socket syscalls for this assigned Unix descriptor.
    return [int(n) for n in re.findall(rf"\b{name}\({fd},[^\n]*?\) = (\d+)", text)]


def completed(peer, child, fd, log, frames):
    raw, _ = child.communicate(timeout=20)
    require(child.returncode == 0 and len(raw) == 34 and raw[0] == 0 and raw[8] == 0 and
            int.from_bytes(raw[16:24], "little") == len(PLAIN) and raw[24:] == PLAIN[:10],
            "wrong result from original effects::request")
    require(peer.recv(1) == b"", "unexpected bytes after terminal receipt")
    text = log.read_text()
    read = counts(text, "recvfrom", fd)
    sent = counts(text, "sendto", fd)
    first, second, request, response, receipt = frames
    require(0 not in read and sum(read) == len(second + response) and
            sum(sent) == len(first + request + receipt), "wrong guest socket totals")
    return {"complete_status": True, "private_record_length": len(PLAIN),
            "private_record_prefix_hex": raw[24:].hex(), "guest_socket_received": sum(read),
            "guest_socket_sent": sum(sent), "receipt_sha256": sha(receipt)}


def wait_until(test, child, what):
    deadline = time.monotonic() + 15
    while not test():
        if child.poll() is not None or time.monotonic() > deadline:
            raise RuntimeError("did not reach " + what)
        time.sleep(0.005)


def pending_read(text, fd, consumed, remaining):
    # QEMU writes the receive's arguments on entry and its result on return.
    # The exact current call has no result while the withheld bytes cannot arrive.
    pending = re.search(rf"\brecvfrom\({fd},[^,\n]+,(\d+),[^\n]*\)\s*\Z", text)
    return (pending is not None and int(pending.group(1)) == remaining and
            sum(counts(text, "recvfrom", fd)) == consumed)


def ordinary(work, label, qemu, cpu, guest, inputs, frames, held):
    first, second, request, response, receipt = frames
    snapshots = []
    with session(work, label, qemu, cpu, guest, inputs) as (peer, child, fd, log, _):
        matched(peer, first)
        peer.sendall(second)
        matched(peer, request)
        sent = 0
        for cut in held:
            peer.sendall(response[sent:cut])
            sent = cut
            left = (4 if cut < 4 else len(response)) - cut
            wait_until(lambda: pending_read(log.read_text(), fd, len(second) + cut, left),
                       child, f"unfinished socket read at byte {cut}; log: {log}")
            quiet(peer, child)
            live_text = log.read_text()
            require(pending_read(live_text, fd, len(second) + cut, left), "receive ended during observation")
            for completed_size in (0, left):
                require(not pending_read(live_text + f" = {completed_size}\n", fd, len(second) + cut, left),
                        "a completed or EOF receive was counted as still pending")
            require(not pending_read(live_text, fd, len(second) + cut, left + 1),
                    "a different outstanding size passed")
            snapshots.append({"response_wire_bytes_consumed": cut, "next_read_bytes_requested": left,
                              "unfinished_recvfrom": True, "peer_open": True,
                              "receipt_bytes": 0, "guest_result_bytes": 0})
        peer.sendall(response[sent:])
        matched(peer, receipt)
        result = completed(peer, child, fd, log, frames)
    return snapshots, result


def stage_pc(stub, pc):
    # Ask only for the program counter; the target XML names AArch64 register 32.
    observed = stub.command("p20")
    require(len(observed) == 16 and int.from_bytes(bytes.fromhex(observed), "little") == pc,
            f"QEMU did not hold the selected PC {pc:#x}: {observed}")


def held_at_sites(work, qemu, cpu, guest, inputs, frames, stops, guest_type):
    first, second, request, response, receipt = frames
    snapshots = []
    with session(work, cpu + "-sites", qemu, cpu, guest, inputs, debug=True) as live:
        peer, child, fd, log, endpoint = live
        wait_until(endpoint.exists, child, "QEMU Unix socket")
        with socket.socket(socket.AF_UNIX) as control:
            control.settimeout(20)
            control.connect(str(endpoint))
            with control.makefile("rwb") as channel, ThreadPoolExecutor(max_workers=1) as drive:
                stub = guest_type(channel)
                xml = stub.command("qXfer:features:read:target.xml:0,fff")
                require("aarch64-core.xml" in xml, "wrong QEMU register description")
                core = stub.command("qXfer:features:read:aarch64-core.xml:0,fff")
                require(re.search(r'<reg\s+name="pc"\s+bitsize="64"', core),
                        "missing AArch64 PC declaration")
                for name, pc in stops:
                    stub.breakpoint(pc, True)
                    if name == "request":
                        # The guest must run its handshake before it can reach this call.
                        advancing = drive.submit(stub.stopped, "c")
                        matched(peer, first)
                        peer.sendall(second)
                        advancing.result(timeout=20)
                    else:
                        stub.stopped("c")
                    stage_pc(stub, pc)
                    stub.breakpoint(pc, False)
                    if name == "request_sent":
                        matched(peer, request)
                    if name == "receipt_return":
                        matched(peer, receipt)
                    quiet(peer, child)
                    text = log.read_text()
                    snapshots.append({"site": name, "pc": hex(pc),
                                      "public_sent": sum(counts(text, "sendto", fd)),
                                      "public_received": sum(counts(text, "recvfrom", fd)),
                                      "guest_result_bytes": 0})
                    if name == "request_sent":
                        peer.sendall(response)
                require(stub.command("c") == "W00", "guest did not exit normally after resume")
                return snapshots, completed(peer, child, fd, log, frames)


def validate_sites(rows, frames, stops):
    first, second, request, response, receipt = frames
    sent, received = len(first), len(second)
    require(len(rows) == len(stops), "missing held PC")
    for row, (name, pc) in zip(rows, stops):
        if name == "request_sent":
            sent += len(request)
        if name == "open_entry":
            received += len(response)
        if name == "receipt_return":
            sent += len(receipt)
        require(row == {"site": name, "pc": hex(pc), "public_sent": sent,
                        "public_received": received, "guest_result_bytes": 0},
                "different held milestone or public counts")


def validate_reads(rows, frames, cuts):
    require(len(rows) == len(cuts), "missing unfinished read")
    for row, cut in zip(rows, cuts):
        left = (4 if cut < 4 else len(frames[3])) - cut
        require(row == {"response_wire_bytes_consumed": cut, "next_read_bytes_requested": left,
                        "unfinished_recvfrom": True, "peer_open": True, "receipt_bytes": 0,
                        "guest_result_bytes": 0}, "different unfinished read")


def controls(held, reads, frames, stops, cuts):
    import copy
    result = {}
    for title, rows, key, index, replacement, validator in (
        ("credit request bytes inside seal", held, "public_sent", 2, 82, validate_sites),
        ("replace pending open by returned open", held, "site", 6, "open_return", validate_sites),
        ("release client result while waiting", reads, "guest_result_bytes", 0, 34, validate_reads),
        ("erase the pending receive from a held read", reads, "unfinished_recvfrom", 2, False, validate_reads),
    ):
        changed = copy.deepcopy(rows)
        changed[index][key] = replacement
        try:
            validator(changed, frames, stops if validator is validate_sites else cuts)
        except ValueError:
            result[title] = "rejected"
        else:
            raise ValueError("accepted semantic control " + title)
    return result


def check(args, work):
    root = args.sources.resolve()
    tools = {name: sha(getattr(args, name).read_bytes()) for name in ("clang", "lld", "qemu")}
    parent = checked_inputs(root, tools)
    sys.path.insert(0, str(root / "proof/native-client-record-sites"))
    import sites
    import observe
    original = args.client.read_bytes()
    require(sites.graph(original) == parent["control_flow"], "different client control flow")
    guest, api = observe.build(args.client.resolve(), work, args.clang.resolve(), args.lld.resolve(), root)
    sys.path.insert(0, str(root / "proof/nsm-issuer"))
    from wire_vectors import Guest
    inputs, frames = vector(api)
    oracle = parent["executions"]["max"]["success"]["record_operations"]
    require(sha(frames[2][4:]) == oracle["request_cipher_sha256_on_socket"] and
            sha(frames[3][4:]) == oracle["submitted_cipher_sha256"] and
            sha(PLAIN) == oracle["reference_opened_plaintext_sha256"], "changed success vector")
    stops = []
    for label in ("request", "seal_entry", "seal_first_instruction_completed", "seal_return",
                  "request_sent", "open_entry", "open_first_instruction_completed", "open_return",
                  "some_arm", "receipt_return", "request_return"):
        if label.endswith("completed"):
            entry = label.split("_")[0] + "_entry"
            pc = int(parent["sites"][entry], 16)
            # Both instructions are straight-line SUB SP,SP,#constant prologues.
            expected = {"seal_entry": "ffc301d1", "open_entry": "ff0302d1"}
            require(sites.code(original, pc, 4).hex() == expected[entry], "changed prologue")
            pc += 4
        else:
            pc = int(parent["sites"][label], 16)
        stops.append((label, pc))
    results = {}
    cuts = (0, 2, 4, 11, len(frames[3]) - 1)
    for cpu in ("max", "cortex-a53"):
        _, baseline = ordinary(work, cpu + "-baseline", args.qemu, cpu, guest, inputs, frames, ())
        read_rows, after_reads = ordinary(work, cpu + "-socket", args.qemu, cpu, guest, inputs,
                                          frames, cuts)
        site_rows, after_sites = held_at_sites(work, args.qemu, cpu, guest, inputs, frames, stops, Guest)
        validate_sites(site_rows, frames, stops)
        validate_reads(read_rows, frames, cuts)
        require(after_reads == after_sites == baseline, "held executions differ from ordinary success")
        results[cpu] = {"emulator_holds": site_rows, "natural_read_holds": read_rows,
                        "identical_completion_across_three_runs": baseline}
    require(results["max"] == results["cortex-a53"], "CPU profiles differ")
    # Also include the assembly actually selected by the inherited fixture builder.
    inherited = json.loads((root / "proof/model-decoder/client_application_verdict_evidence.json").read_text())
    source_files = set(inherited["source_inputs_sha256"])
    required_asm = {"experiments/static-sha256/client_initiate_record_vectors.S",
                    "proof/model-decoder/client_application_verdict_fixture.S",
                    "proof/model-decoder/second_flight_ingress_runtime.S", "proof/model-decoder/client_second_socket.S"}
    require(required_asm <= source_files, "missing linked runner inputs")
    for file, digest in inherited["source_inputs_sha256"].items():
        require(sha((root / file).read_bytes()) == digest, "different inherited source " + file)
    return {"schema": 1, "baseline_runs": 2, "peer_gated_runs": 2, "emulator_gated_runs": 2,
            "selected_client_sha256": sha(original), "runner_sha256": sha(guest.read_bytes()),
            "parents_sha256": {SITES: PARENT_SHA}, "tools_sha256": tools,
            "inputs_sha256": {RSP: RSP_SHA, **{"proof/paused-native-client/" + file:
                              sha((HERE / file).read_bytes()) for file in ("check.py", "README.md")}},
            "executions": results, "public_fixture_frames_sha256": [sha(f) for f in frames],
            "controls": controls(site_rows, read_rows, frames, stops, cuts),
            "live_syscall_log_controls": ["completed receive", "EOF receive", "different requested size"],
            "scope": "Post-approval public deterministic Ready fixture; successful first request and response. "
                     "Phase rendezvous and socket holds are local emulator evidence. Physical attestation, "
                     "a deployment observer, scheduling frequencies, and a universal native refinement remain external."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    for name in ("qemu", "clang", "lld"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--sources", type=Path, default=ROOT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="pnclient-") as temp:
        evidence = json.dumps(check(args, Path(temp)), sort_keys=True, indent=2) + "\n"
    if args.check:
        require(evidence == (HERE / "evidence.json").read_text(), "held execution evidence differs")
        print("matched paused selected ARM64 client evidence")
    else:
        print(evidence, end="")
