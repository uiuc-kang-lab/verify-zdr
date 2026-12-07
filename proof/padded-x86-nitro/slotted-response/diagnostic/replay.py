"""Replay the four archived diagnostic launches and compare independent clock intervals."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
base = runpy.run_path(str(HERE.parent / "replay.py"))
session = base["session"]
tcp = session.modules.campaign.session.tcp
SLOT = 2_200_000_000


def read(path):
    return json.loads(path.read_bytes())


def check_transfers(trace, frames, forwarded):
    rows = iter(trace["calls"])
    digest = hashlib.sha256(tcp.DOMAIN)
    end = 0

    def transfer(leg, method, wire):
        nonlocal end
        first = None
        while wire:
            row = next(rows, None)
            if row is None or row[:3] != [leg, method, len(wire)]:
                raise ValueError("unexpected transfer or demand")
            count, start, finish = row[3:]
            if not 0 < count <= len(wire) or not end <= start <= finish:
                raise ValueError("invalid transfer size or clock bracket")
            tcp.add_bytes(digest, leg, method, len(wire), wire[:count], start, finish)
            if first is None:
                first = start
            end = finish
            wire = wire[count:]
        return first

    for i, frame in enumerate(frames):
        src, dst = (tcp.RELAY, tcp.CLIENT) if i % 2 else (tcp.CLIENT, tcp.RELAY)
        wire = bytes.fromhex(frame["wire_hex"])
        start = transfer(src, "recv", wire[:4])
        if frame["phase"] == "response":
            read_delay = start - request_end
        transfer(src, "recv", wire[4:])
        if frame["phase"] != "receipt" or forwarded:
            transfer(dst, "send", wire)
        if frame["phase"] == "request":
            request_end = end
    if next(rows, None) is not None or digest.hexdigest() != trace["calls_and_public_bytes_sha256"]:
        raise ValueError("different TCP return journal")
    return read_delay


def trial(case, folder, verifier, extractor, work):
    archive = folder / "session"
    summary = read(archive / "summary.json")
    run = read(folder / "result.json")
    launch = read(folder / "launch.json")
    live, = run["running"]
    image = read(HERE / "image-evidence.json")
    policy = (archive / "policy.json").read_bytes()
    manifest = json.loads(policy)
    if (launch != run["launch"] or any(live[k] != v for k, v in launch.items())
            or live["Flags"] != "NONE" or live["State"] != "RUNNING"
            or run["initial_enclaves"] or run["remaining_enclaves"] or run["relay_exit"]
            or run["initial_small_hugepages"] != run["final_small_hugepages"]
            or read(folder / "diagnostic-peer.json")[0] != launch["EnclaveCID"]):
        raise ValueError("launch, diagnostic peer or cleanup mismatch")
    if (policy != (HERE / "policy.json").read_bytes()
            or manifest["manifest"]["executable_sha256"] != image["customer_files"]["rootfs/service"]["sha256"]
            or any(live["Measurements"][k] != v or manifest[k.lower()] != v for k, v in image["pcrs"].items())):
        raise ValueError("image or policy mismatch")
    prompt = " hello" * 64 if case == "long" else "hello"
    forwarded = summary["receipt_forwarded"]
    if (summary["case"] != case or run["case"] != case or summary["prompt"] != prompt
            or summary["token_limit"] != 2 or summary["ownership_checks"] != ["offer", "second", "response"]
            or summary["client_sha256"] != read(base["native"].PROFILE)["client_sha256"]
            or forwarded != (case != "cancel") or (summary["client_exit"] == 0) != forwarded):
        raise ValueError("unexpected workload or client outcome")
    wire = (archive / "public-frames.bin").read_bytes()
    frames = session.returns.frames(wire)
    nonce, offer = [bytes.fromhex(f["wire_hex"])[4:] for f in frames[:2]]
    if session.returns.padded.check_frames(wire, nonce, offer) != summary["observed_payload_bytes"]:
        raise ValueError("different wire lengths")
    begin, end = summary["offer_observed_at"], summary["first_flight_observed_at"]
    def unix(key):
        return int(datetime.fromisoformat(run[key]).timestamp())
    if not unix("started_utc") <= begin <= end <= unix("finished_utc") or end - begin > 330:
        raise ValueError("offer time outside launch")
    for at in range(begin, end + 1):
        session.returns.padded.check_offer(policy, nonce, at, offer, session.sha(policy), base["VERIFIER"], verifier)
    path = work / "offer.bin"
    path.write_bytes(offer)
    module = subprocess.check_output([extractor, path]).decode("ascii")
    if session.modules.launch_key(module, True) != session.modules.launch_key(launch["EnclaveID"], False):
        raise ValueError("different attested launch")
    read_delay = check_transfers(read(archive / "socket-returns.json"), frames, forwarded)
    if case == "slow-reader" and read_delay < 3_000_000_000:
        raise ValueError("short reader hold")
    parent = base["trace_times"](folder, archive / "summary.json", receipt_forwarded=forwarded)
    anchor, ready, wake, dispatch = struct.unpack(">4Q", (folder / "guest-clock.bin").read_bytes())
    if anchor != 0 or not max(SLOT, ready) <= wake <= dispatch < 2**64 - 1:
        raise ValueError("missing or inconsistent clock marks")
    return dict(case=case, signed_module_id=module, guest_sealed_ready_ns=ready, missed_slot=ready > SLOT,
                guest_gate_wait_ns=wake-ready, guest_wakeup_excess_ns=wake-max(SLOT, ready),
                guest_wait_end_to_dispatch_ns=dispatch-wake, guest_write_dispatch_ns=dispatch,
                tcp_request_end_to_response_read_entry_ns=read_delay, receipt_forwarded=forwarded,
                client_exit=summary["client_exit"], **parent)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier", type=Path)
    cli.add_argument("captures", type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        extractor = session.observer(work)
        rows = [trial(c, args.captures / c, args.verifier.resolve(), extractor, work)
                for c in ("short", "long", "cancel", "slow-reader")]
        if len({row["signed_module_id"] for row in rows}) != len(rows):
            raise ValueError("reused launch")
        print(json.dumps(rows, indent=2))
