"""Replay the four predeclared Qwen response read trials on their recorded launches."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import native_client_session as native
import replay_session as session

VERIFIER_SHA256 = "314c39036023a8f351f291633ee08af6a11b6129a2b86a81c96355086f4bf25a"


def measure(folder):
    journal = json.loads((folder / "socket-returns.json").read_bytes())
    frames = session.returns.frames((folder / "public-frames.bin").read_bytes())
    trace = session.modules.campaign.session.tcp.replay(journal, frames)
    first = 0
    for phase in trace["phases"]:
        header = phase["header_recv_returns"]
        body = phase["payload_recv_returns"]
        if phase["phase"] == "response":
            calls = journal["calls"]
            sent = calls[first - 1]
            received = calls[first + len(header) - 1]
            if sent[:2] != ["upstream_relay", "send"] or sum(body) != 61470:
                raise ValueError("different request-to-response cut or padded response size")
            return {"body_requested": sum(body), "first_body_return": body[0],
                    "body_returns": body, "one_read": len(body) == 1,
                    "request_send_to_header_return_ns": received[5] - sent[5]}
        first += len(header) + len(body) + len(phase["frame_send_returns"])
    raise ValueError("missing response")


def replay(client, verifier, captures):
    trials = []
    launches = set()
    for index in range(1, 5):
        folder = captures / f"trial-{index}"
        result = json.loads((folder / "result.json").read_bytes())
        if result["initial_enclaves"] or result["remaining_enclaves"] or (
                result["initial_small_hugepages"] != result["final_small_hugepages"]):
            raise ValueError("pilot cleanup condition failed")
        if not result.get("passed"):
            trials.append({"trial": index, "outcome": "unresolved",
                           "result_sha256": hashlib.sha256((folder / "result.json").read_bytes()).hexdigest()})
            continue
        run, = native.replay(verifier, VERIFIER_SHA256, client, folder)["runs"]
        if run["module_id"] in launches:
            raise ValueError("repeated launch")
        launches.add(run["module_id"])
        trials.append({"trial": index, "outcome": "completed", **measure(folder),
                       "public_capture_sha256": run["public_capture_sha256"],
                       "archive_sha256": run["archive_sha256"]})
    return trials


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("client", "verifier", "captures"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.client.resolve(), args.verifier.resolve(), args.captures.resolve()),
                     indent=2, sort_keys=True))
