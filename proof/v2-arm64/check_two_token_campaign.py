"""Replay the predeclared development campaign, retaining every intended start."""
import argparse
from datetime import datetime
from fractions import Fraction
import json
from pathlib import Path
import tempfile

import two_token_session as session

local = session.local
HERE = Path(__file__).resolve().parent
PLAN = "64bec195efd1c07f8a7229bfcd641f8b4bbd1bb54fd37bd8539be56cbdd945e9"


def first_response_read(data):
    """Project the first upstream response-header recv, even if the header was split."""
    frames = []
    for name, direction, field in zip(session.observer.PHASE_NAMES, session.sessions.DIRECTIONS,
                                      session.observer.PAYLOAD_FIELDS, strict=True):
        body = bytes.fromhex(data["payloads"][field])
        frames.append({"phase": name, "direction": direction,
                       "wire_hex": (len(body).to_bytes(4, "big") + body).hex()})
    phases = session.tcp.replay(data["tcp"], frames)["phases"]
    call = 0
    for frame, phase in zip(frames, phases, strict=True):
        if phase["phase"] == "response":
            size = phase["header_recv_returns"][0]
            returned = bytes.fromhex(frame["wire_hex"])[:size]
            return {"call_ordinal": call + 1, "socket": phase["receive_socket"], "demand": 4,
                    "returned_hex": returned.hex(),
                    "accepted": size == 4 and 26 <= int.from_bytes(returned, "big") <= 314}
        call += sum(len(phase[k]) for k in ("header_recv_returns", "payload_recv_returns", "frame_send_returns"))
    raise ValueError("missing response phase")


def replay(directory, verifier, policy):
    local.pin(HERE / "two-token-campaign.md", PLAN)
    local.pin(HERE / "two-token-session.json", "0bc6dee6df93c4b4c591dfa2579d103233b0a8ff868119d139e71f3456299c96")
    local.pin(Path(session.__file__), "6a503a006646eec3b8c56de020fa5d272febdf1e954ef5794e7e75d9b07fe230")
    pilot = json.loads((HERE / "two-token-session.json").read_bytes())
    for path, digest in pilot["session"]["source_sha256"].items():
        local.pin(local.ROOT / path, digest)
    rows = []
    finished = None
    used_ids = set()
    stopped = False
    for i in range(1, 4):
        slot = directory / f"prospective-{i}"
        if stopped:
            if slot.exists():
                raise ValueError("another launch attempted after incomplete cleanup")
            rows.append({"slot": i, "credit": 0, "outcome": "withheld after incomplete cleanup"})
            continue
        raw_report = (slot / "result.json").read_bytes()
        report = json.loads(raw_report)
        start = datetime.fromisoformat(report["started_utc"])
        end = datetime.fromisoformat(report["finished_utc"])
        if end < start or (finished is not None and start < finished):
            raise ValueError("overlapping or unordered attempts")
        finished = end
        if (report["prompt"], report["token_limit"], report["requested_mib"], report["vcpus"]) != ("hello", 2, 5120, 2):
            raise ValueError("different launch parameters")
        stopped = (report.get("remaining_enclaves") != []
                   or report["initial_small_hugepages"] != report["final_small_hugepages"])
        row = {"slot": i, "credit": 0, "started_utc": report["started_utc"],
               "finished_utc": report["finished_utc"], "launch_record_sha256": local.sha(raw_report),
               "resources_restored": not stopped}
        if report.get("launch"):
            ident = report["launch"]["EnclaveID"]
            if ident in used_ids:
                raise ValueError("duplicate launch identifier")
            used_ids.add(ident)
        if not report.get("passed"):
            row["outcome"] = report.get("error", "no completed session witness")
        else:
            [instance] = [r for r in report["running"] if r["EnclaveID"] == report["launch"]["EnclaveID"]]
            if (report["initial_enclaves"] or report["relay_exit"] != 0 or instance["Flags"] != "NONE"
                    or instance["State"] != "RUNNING" or instance["Measurements"] != pilot["development_launch"]["measurements"]):
                raise ValueError("unexpected launch/relay record")
            raw_archive = (slot / "session.json").read_bytes()
            checked = session.replay(raw_archive, verifier, policy)
            if checked != json.loads((slot / "checked.json").read_bytes()):
                raise ValueError("offline and original verifier results disagree")
            offer_ready = session.sessions.second(json.loads(raw_archive)["offer_ready_at"])
            if not int(start.timestamp()) <= offer_ready <= int(end.timestamp()):
                raise ValueError("verified session outside this launch interval")
            row.update(credit=1, outcome="verified response and receipt",
                       session_sha256=checked["archive_sha256"], header_hex=checked["response_header_hex"],
                       first_response_read=first_response_read(json.loads(raw_archive)),
                       wire_returns=checked["observer_socket_returns"], receipt_hex=checked["receipt_hex"])
        rows.append(row)
    if {p.name for p in directory.glob("prospective-*")} != {
        f"prospective-{r['slot']}" for r in rows if "started_utc" in r
    }:
        raise ValueError("unexpected campaign slot")
    bound = Fraction(578, 65536) ** 3
    return {"plan_sha256": PLAN, "checker_sha256": local.sha(Path(__file__).read_bytes()),
            "slots": rows, "credited": sum(row["credit"] for row in rows),
            "conditional_comparison_bound_for_three_credits": [bound.numerator, bound.denominator]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verifier", required=True, type=Path)
    parser.add_argument("--policy", required=True, type=Path)
    parser.add_argument("--emulator")
    args = parser.parse_args()
    local.pin(args.policy, local.POLICY)
    local.pin(args.verifier, local.VERIFIER)
    with tempfile.TemporaryDirectory() as tmp:
        verifier = local.executable(args.verifier, args.emulator, Path(tmp))
        print(json.dumps(replay(args.directory, verifier, args.policy), indent=2, sort_keys=True))
