"""Replay the development relay's returned TCP/VSOCK calls against its seven public frames."""
import argparse
from collections import defaultdict
from copy import deepcopy
from datetime import datetime
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
RELEASE = HERE.parents[1] / "tee/release"
sys.path.insert(0, str(RELEASE))
import observe_client_session as observer
import padded_qualification as padded

FORMAT = "fv-zdr/development-tcp-vsock-returns/v1"
GUEST = "guest_vsock"
OBSERVER = RELEASE / "observer_tcp_returns.py"
MAX_CALLS = 2 * padded.MAX_CAPTURE + 1


def load_replay():
    # Use a private module instance. The release observer keeps its original
    # TCP-to-TCP endpoint names, transcript domain and unpadded case limits.
    spec = importlib.util.spec_from_file_location("development_returns", OBSERVER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.RELAY = GUEST
    module.TAGS = {(GUEST if leg == "upstream_relay" else leg, method): tag
                   for (leg, method), tag in module.TAGS.items()}
    module.DOMAIN = FORMAT.encode("ascii") + b"\0"
    module.MAX_CALLS = MAX_CALLS
    return module


def frames(wire):
    chunks = []
    pos = 0
    for index, (name, (low, high)) in enumerate(zip(padded.NAMES, padded.WIDTHS)):
        size = int.from_bytes(wire[pos:pos + 4], "big")
        end = pos + 4 + size
        if not low <= size <= high or end > len(wire):
            raise ValueError(f"invalid {name} frame extent")
        packet = wire[pos:end]
        chunks.append({"phase": name, "direction": ("service-to-client" if index % 2 else "client-to-service"),
                       "wire_hex": packet.hex()})
        pos = end
    padded.check_frames(wire, bytes.fromhex(chunks[0]["wire_hex"])[4:], bytes.fromhex(chunks[1]["wire_hex"])[4:])
    return chunks


def replay(raw, wire):
    if (type(raw) is not dict or set(raw) != {"format", "calls", "calls_and_public_bytes_sha256"}
            or raw["format"] != FORMAT):
        raise ValueError("different development return format")
    module = load_replay()
    checked = module.replay({k: raw[k] for k in ("calls", "calls_and_public_bytes_sha256")}, frames(wire))
    # The release replay has already consumed each row against its exact wire
    # bytes, demand, monotonic brackets and digest. Expose its two cursor systems.
    calls = raw["calls"]
    cuts = []
    offsets = defaultdict(int)

    def cut(phase, fr_off):
        index = len(cuts)
        leg, method, demand, n, before, after = calls[index]
        offsets_key = (leg, method)
        cuts.append(dict(ordinal=index, phase=phase, leg=leg, method=method, frame_offset=fr_off,
                         stream_offset=offsets[offsets_key], requested=demand, returned=n,
                         before_ns=before, after_ns=after))
        offsets[offsets_key] += n
        return n

    for phase in checked["phases"]:
        for returns in (phase["header_recv_returns"] + phase["payload_recv_returns"], phase["frame_send_returns"]):
            start = 0
            for n in returns:
                if cut(phase["phase"], start) != n:
                    raise ValueError("cursor disagrees with replayed call")
                start += n
    cut("eof", None)
    if len(cuts) != len(calls):
        raise ValueError("cursor left extra socket calls")
    return {**checked, "actor": "development_parent_tcp_vsock_relay", "cuts": cuts}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate JSON field")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique)


def bounded(path, limit):
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"{path.name} exceeds its size bound")
    return data


def validate(directory):
    wire = bounded(directory / "public-frames.bin", padded.MAX_CAPTURE)
    journal = bounded(directory / "socket-returns.json", 160 * MAX_CALLS + 1024)
    summary_bytes = bounded(directory / "summary.json", 64_000)
    policy = bounded(directory / "policy.json", 4096)
    result = replay(parse(journal), wire)
    summary = parse(summary_bytes)
    lengths = {p["phase"]: sum(p["payload_recv_returns"]) for p in result["phases"]}
    if not (summary["completed"] is True and summary["stage"] == "complete" and
            summary["reference_answer_matches"] is True and summary["receipt_matches_observed_response"] is True and
            type(summary["client_exit"]) is int and summary["client_exit"] == 0 and
            summary["observed_payload_bytes"] == lengths):
        raise ValueError("session completion or observed lengths disagree")
    image = parse((HERE / "evidence.json").read_bytes())["image"]["sha256"]
    start, end = (int(datetime.fromisoformat(summary[k]).timestamp()) for k in ("start", "end"))
    if (type(summary["offer_observed_at"]) is not int or type(summary["first_flight_observed_at"]) is not int
            or not start <= summary["offer_observed_at"] <= summary["first_flight_observed_at"] <= end
            or summary["image_sha256"] != image or summary["debug_mode"] is not False
            or summary["public_case"] != observer.PUBLIC_CASE or summary["public_capture_sha256"] != sha(wire)):
        raise ValueError("recorded session identity, clock order or public bytes disagree")
    if policy != (HERE / "policy.json").read_bytes() or sha(policy) != summary["policy_sha256"]:
        raise ValueError("different development policy")
    original_client = parse((HERE.parent / "padded-client-successor/runtime-evidence.json").read_bytes())
    if summary["client_sha256"] != original_client["client_sha256"]:
        raise ValueError("different successor client")
    padded.check_identity(policy, bytes.fromhex(frames(wire)[1]["wire_hex"])[4:])
    return {**result, "files_sha256": {"public-frames.bin": sha(wire), "socket-returns.json": sha(journal),
                                      "summary.json": sha(summary_bytes), "policy.json": sha(policy)}}


def controls(directory):
    wire = bounded(directory / "public-frames.bin", padded.MAX_CAPTURE)
    raw = parse(bounded(directory / "socket-returns.json", 160 * MAX_CALLS + 1024))
    cases = []

    def rejects(name, trace, data, reason):
        try:
            replay(trace, data)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"accepted mutation {name}")
        cases.append({"mutation": name, "rejected_by": reason})

    bad = deepcopy(raw)
    bad["calls"][0][0] = GUEST
    rejects("wrong ingress socket", bad, wire, "different observer leg, socket call or demand")
    bad = deepcopy(raw)
    bad["calls"][0][2] += 1
    rejects("incorrect remaining demand", bad, wire, "different observer leg, socket call or demand")
    bad = deepcopy(raw)
    bad["calls"][0][3] = bad["calls"][0][2] + 1
    rejects("overlong returned prefix", bad, wire, "invalid observer socket return count")
    bad = deepcopy(raw)
    bad["calls"][-1][4] = bad["calls"][-2][5] - 1
    rejects("overlapping monotonic brackets", bad, wire, "invalid observer monotonic call brackets")
    bad = deepcopy(raw)
    bad["calls"][-1][3] = 1
    rejects("positive final EOF return", bad, wire, "invalid observer socket return count")
    split = deepcopy(raw)
    leg, method, demand, returned, before, after = split["calls"][0]
    if returned < 2:
        index = next(i for i, row in enumerate(split["calls"]) if row[3] >= 2)
        leg, method, demand, returned, before, after = split["calls"][index]
    else:
        index = 0
    split["calls"][index:index + 1] = [[leg, method, demand, 1, before, before],
                                       [leg, method, demand - 1, returned - 1, before, after]]
    rejects("same public bytes with a different call boundary", split, wire,
            "trailing observer call or different socket-call byte commitment")
    altered = bytearray(wire)
    altered[4] ^= 1
    rejects("different challenge bytes at unchanged cuts", raw, bytes(altered),
            "trailing observer call or different socket-call byte commitment")
    return cases


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path, nargs="?", default=HERE / "returned-session")
    cli.add_argument("--full", action="store_true", help="emit every derived cut and clock bracket")
    args = cli.parse_args()
    try:
        result = validate(args.directory)
        result["semantic_controls"] = controls(args.directory)
        cuts = result["cuts"]
        canonical = json.dumps(cuts, sort_keys=True, separators=(",", ":")).encode("ascii")
        result["ordered_cuts_sha256"] = sha(canonical)
        if not args.full:
            del result["cuts"], result["observer_monotonic_brackets_ns"]
        sources = [Path(__file__).resolve(), OBSERVER, RELEASE / "observe_client_session.py",
                   RELEASE / "padded_qualification.py", HERE / "evidence.json",
                   HERE / "policy.json", HERE.parent / "padded-client-successor/runtime-evidence.json"]
        result["replay_inputs_sha256"] = {str(p.relative_to(HERE.parents[1])): sha(p.read_bytes()) for p in sources}
    except (ValueError, OSError, KeyError, TypeError) as error:
        cli.exit(1, str(error) + "\n")
    print(json.dumps(result, sort_keys=True, indent=2))
