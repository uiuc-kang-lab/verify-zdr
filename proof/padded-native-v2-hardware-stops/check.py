"""Replay the protected December 3 development capture set on the original gate."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
sys.path.insert(0, str(PROOF / "padded-x86-nitro"))
import replay_session

QUALIFY = runpy.run_path(str(PROOF / "padded-native-v2-serial-qualification/qualify.py"))
ATTEMPTS = ("serial-stop-1", "serial-wait-1", "serial-wait-2", "serial-wait-3")
FRAME_PREFIX = runpy.run_path(str(PROOF / "padded-transfer-observations/audit.py"))["frames"]
VERIFIER = "314c39036023a8f351f291633ee08af6a11b6129a2b86a81c96355086f4bf25a"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=QUALIFY["STOP"]["object_fields"])


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def approval(archive, policy, verifier, observer, launch_id, work):
    wire = (archive / "public-frames.bin").read_bytes()
    names = ("challenge", "offer", "first", "second", "request")
    frames = FRAME_PREFIX(wire, names)
    rows = read(archive.parent / "private-stop.json")["serial"]["returned"]
    for leg, phases in (("upstream_relay", ("challenge", "first", "request")),
                        ("client_loopback", ("offer", "second"))):
        sent = b"".join(bytes.fromhex(row["transferred_hex"]) for row in rows
                        if row["leg"] == leg and row["method"] == "send")
        require(sent == b"".join(frames[name] for name in phases), "public prefix differs from gate writes")
    challenge, offer = frames["challenge"][4:], frames["offer"][4:]
    summary = read(archive / "summary.json")
    begin, end = (summary[k] for k in ("offer_observed_at", "first_flight_observed_at"))
    require(0 <= end - begin <= 10, "unexpected fixture offer clock bracket")
    for at in range(begin, end + 1):
        replay_session.returns.padded.check_offer(policy.read_bytes(), challenge, at, offer,
            QUALIFY["BASE"]["launcher"].POLICY, VERIFIER, verifier)
    offer_path = work / "issued-offer.bin"
    offer_path.write_bytes(offer)
    module = subprocess.check_output([observer, offer_path]).decode("ascii")
    key = replay_session.modules.launch_key
    require(key(module, True) == key(launch_id, False), "signed module differs from launch")
    return challenge.hex()


def replay(folder, client, verifier, observer, work):
    archive = folder / "capture"
    installation = read(folder / "installation.json")
    launch = read(folder / "launch.json")
    lifecycle = read(folder / "result.json")
    live, = lifecycle["running"]
    require(lifecycle["initial_enclaves"] == lifecycle["remaining_enclaves"] == []
            and lifecycle["final_small_hugepages"] == lifecycle["initial_small_hugepages"]
            and lifecycle["launch"] == launch and all(live.get(k) == v for k, v in launch.items())
            and live["Flags"] == "NONE" and live["State"] == "RUNNING"
            and live["Measurements"].items() >= installation["selected_fixed_profile"]["pcrs"].items(),
            "different native launch or unfinished lifecycle")
    policy = work / "policy.json"
    policy.write_bytes((archive / "policy.json").read_bytes())
    policy.with_suffix(".json.sig").write_bytes((folder / "policy.json.sig").read_bytes())
    relay = installation["relay"]
    identity = dict(client=client, policy=policy, operator_key=folder / "development-operator.pub",
                    observer_key=folder / "development-observer.pub",
                    expected_operator_spki=installation["operator_spki_der_sha256"],
                    expected_observer_spki=installation["observer_spki_der_sha256"], address=0,
                    launch_id=launch["EnclaveID"], port=relay["port"], relay_pid=relay["pid"],
                    relay_start_ticks=relay["start_ticks"], enclave_cid=launch["EnclaveCID"])
    require(QUALIFY["installation"](**identity) == (folder / "installation.json").read_bytes(),
            "different original development installation")
    completed = folder.name == "serial-stop-1"
    pending = folder.name == "serial-wait-3"
    challenge = approval(archive, policy, verifier, observer, launch["EnclaveID"], work) if completed or pending else None
    nominee = folder / "nomination.json" if pending else None
    payload = QUALIFY["qualify"](**identity, installation_signature=folder / "installation.sig",
        socket_returns=archive / "socket-returns.json", serial_capture=folder / "private-stop.json",
        challenge=challenge, authorized_pending=nominee)
    view = json.loads(payload)["stopped_evidence"]["projection"]
    case = "before_enrollment"
    details = {}
    if completed or pending:
        require(lifecycle["passed"] and payload == (folder / "stopped.json").read_bytes()
                and view["enrolled"] and view["completed_frames"] == ["challenge","offer","first","second","request"]
                and view["local_completion"] is None and view["service_confirmation"] is None
                and view["frame_prefix"]["forwarded_bytes"] == 0, "changed stopped response view")
        if pending:
            sample = read(folder / "wait-sample.json")
            request = read(nominee)
            case = "pending_response_header_callback"
            require(request == {"ordinal":15, "leg":"upstream_relay", "method":"recv", "demand":4}
                    and view["admitted_callback"] == request and view["returned_calls"] == 15 and view["frame_prefix"]["received_header_bytes"] == 0
                    and view["frame_prefix"]["received_body_bytes"] == 0
                    and sample["same_admission"] is True and sample["syscall_number"] == 7
                    and sample["stop_elapsed_ns"] == view["stop_bracket_ns"],
                    "different pending admission or diagnostic poll sample")
            details["sampled_x86_syscall"] = "poll"
        else:
            case = "returned_complete_response"
            frame = (archive / "complete-response-frame.bin").read_bytes()
            rows = read(folder / "private-stop.json")["serial"]["returned"]
            require(view["admitted_callback"] is None and view["frame_prefix"]["received_header_bytes"] == 4
                    and view["frame_prefix"]["received_body_bytes"] == 61470 and view["returned_calls"] == 17
                    and frame == bytes.fromhex(rows[-2]["transferred_hex"] + rows[-1]["transferred_hex"])
                    and len(frame) == 61474 and frame[:4] == (61470).to_bytes(4, "big"),
                    "changed completed physical receive")
            details["received_frame_bytes"] = len(frame)
    else:
        require(not view["enrolled"] and not view["returned_calls"] and "error" in lifecycle
                and "ValueError: the original TCP relay binding changed" in (folder / "capture.log").read_text(),
                "different enrollment failure")
    receipts = ["launch.json", "result.json", "installation.json", "installation.sig", "private-stop.json",
                "capture/socket-returns.json"]
    if completed or pending:
        receipts += ["stopped.json", "capture/public-frames.bin", "capture/summary.json"]
    if pending:
        receipts += ["wait-sample.json", "nomination.json"]
    return {"case":case, "returned_calls":view["returned_calls"],
            "upstream_custody_samples":len(view["relay_custody"]["checks"]), **details,
            "source_sha256":{name:digest(folder / name) for name in receipts}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("captures", "client", "verifier"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        observer = replay_session.observer(work)
        results = {name:replay(args.captures / name, args.client, args.verifier, observer, work)
                   for name in ATTEMPTS}
    print(json.dumps(results, indent=2, sort_keys=True))
