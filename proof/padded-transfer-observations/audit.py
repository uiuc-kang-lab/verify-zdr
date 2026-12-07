"""Attribute raw strace transfers by their socket endpoints and framed challenges."""
import hashlib
import json
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
VM2 = HERE.parent / "padded-vm2-interruptions"
PHASES = {
    "client": ("challenge", "client_handshake", "request", "receipt"),
    "service": ("offer", "service_handshake", "response"),
}
SOCKET = r'\d+<TCP:\[127\.0\.0\.1:(\d+)->127\.0\.0\.1:(\d+)\]>'
TIME = r'(\d+\.\d{6})'
DATA = re.compile(TIME + r' (sendto|recvfrom)\(' + SOCKET
                  + r', "((?:\\x[0-9a-f]{2})*)", (\d+), (?:MSG_NOSIGNAL|0), NULL, (?:NULL|0)\) = (\d+) <' + TIME + r'>')
STOP = re.compile(TIME + r' shutdown\(' + SOCKET + r', SHUT_RDWR\) = 0 <' + TIME + r'>')
SIGNAL = re.compile(TIME + r' --- SIG\w+ \{[^}]*\} ---')


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def micros(value):
    sec, frac = value.split(".")
    return int(sec) * 1_000_000 + int(frac)


def parse(work):
    pairs = {}
    files = sorted(work.glob("thread.*"))
    require(files, "missing per-thread traces")
    for file in files:
        for index, line in enumerate(file.read_text().splitlines()):
            if SIGNAL.fullmatch(line):
                continue
            data = DATA.fullmatch(line)
            if data:
                timestamp, call, local, remote, escaped, attempted, result, duration = data.groups()
                attempted, result = int(attempted), int(result)
                buf = bytes.fromhex(escaped.replace("\\x", ""))
                require(0 < result <= attempted, "unexpected transfer result")
                require(len(buf) == (attempted if call == "sendto" else result), "truncated syscall buffer")
                payload = buf[:result]
            else:
                stop = STOP.fullmatch(line)
                require(stop, f"unsupported syscall or trace format at {file.name} line {index+1}")
                timestamp, local, remote, duration = stop.groups()
                call, attempted, result, payload = "shutdown", None, 0, b""
            row = dict(start_us=micros(timestamp), duration_us=micros(duration), syscall=call,
                       attempted=attempted, returned=result)
            pairs.setdefault(tuple(sorted((local, remote))), []).append((local, row, payload))
    return pairs


def frames(raw, phases):
    result = {}
    for phase in phases:
        require(len(raw) >= 4, "missing send frame header")
        end = 4 + int.from_bytes(raw[:4], "big")
        require(4 <= end <= len(raw), "missing send frame body")
        result[phase], raw = raw[:end], raw[end:]
    require(not raw, "unexpected bytes after last frame")
    return result


def collect(entries, local, call):
    return sorted(((row, payload) for endpoint, row, payload in entries
                   if endpoint == local and row["syscall"] == call), key=lambda item: item[0]["start_us"])


def combined(entries):
    return b"".join(data for row, data in entries)


def phase_rows(entries, role, expected):
    rows = []
    offset = 0
    require(combined(entries) == b"".join(expected.values()), "wrong traced bytes or successful transfer count")
    boundaries = []
    for phase, frame in expected.items():
        boundaries.append((offset, offset + len(frame), phase))
        offset += len(frame)
    offset = 0
    for event, data in entries:
        end = offset + len(data)
        portions = [{"phase": phase, "bytes": min(right, end) - max(left, offset)}
                    for left, right, phase in boundaries if max(left, offset) < min(right, end)]
        rows.append(dict(event, role=role, phases=portions))
        offset = end
    return rows


def audit(work):
    capture = json.loads((work / "capture.json").read_bytes())
    old = runpy.run_path(str(VM2 / "audit.py"))
    old["verify_capture"](capture)
    old["verify_negative_controls"](capture)
    pairs = parse(work)
    cases = match_pairs(capture, pairs)
    verify_public(cases)
    victim = capture["cases"][0]["workers"][capture["cases"][0]["interrupted"]]
    challenge = bytes.fromhex(victim["challenge_hex"])
    for pair, entries in pairs.items():
        candidates = [socket for socket in pair
                      if combined(collect(entries, socket, "sendto"))[4:36] == challenge]
        if candidates:
            client, = candidates
            break
    # Change only raw observer bytes, including a byte never read by the interrupted client.
    service, = set(pair) - {client}
    for local, syscall, problem in [(client, "recvfrom", "wrong traced bytes or successful transfer count"),
                                    (service, "sendto", "service response differs")]:
        last = collect(entries, local, syscall)[-1][0]
        altered = [(e, row, data[:-1]+bytes([data[-1]^1]) if row is last else data) for e, row, data in entries]
        try:
            match_pairs(capture, {**pairs, pair: altered})
        except ValueError as error:
            require(str(error) == problem, "unexpected negative control failure")
        else:
            raise ValueError("altered syscall bytes accepted")
    return cases


def match_pairs(capture, pairs):
    lookup = {bytes.fromhex(stream["challenge_hex"]): (i, case, stream)
              for i, case in enumerate(capture["cases"]) for stream in case["workers"]}
    require(len(pairs) == len(lookup) == 12, "expected twelve distinct loopback pairs and challenges")
    cases = [dict(interrupted=case["interrupted"], cut=case["cut"], workers=[]) for case in capture["cases"]]
    for endpoints, entries in pairs.items():
        leaders = []
        for endpoint in endpoints:
            raw = combined(collect(entries, endpoint, "sendto"))
            if raw[:4] == bytes.fromhex("00000020") and raw[4:36] in lookup:
                leaders.append((endpoint, raw[4:36]))
        require(len(leaders) == 1, "socket pair lacks a unique unused framed challenge")
        client, challenge = leaders[0]
        service, = set(endpoints) - {client}
        index, case, stream = lookup.pop(challenge)
        interrupted = stream["worker"] == case["interrupted"]
        rows = []
        for role, sender, receiver in (("client", client, service), ("service", service, client)):
            send = collect(entries, sender, "sendto")
            recv = collect(entries, receiver, "recvfrom")
            phases = PHASES[role]
            if role == "client" and interrupted:
                phases = phases[:-1]
            sent = frames(combined(send), phases)
            expected = sent.copy()
            if role == "service":
                require(sent["response"] == bytes.fromhex(stream["response_hex"]), "service response differs")
                expected["response"] = bytes.fromhex(stream["received_hex"])
            elif not interrupted:
                require(sent["receipt"] == bytes.fromhex(stream["receipt_hex"]), "client receipt differs")
                expected["receipt"] = bytes.fromhex(stream["confirmed_receipt_hex"])
            for phase, length in (("client_handshake", 52), ("service_handshake", 52), ("request", 16425)):
                if phase in sent:
                    require(len(sent[phase]) == length, "wrong framed phase length")
            rows += phase_rows(send, role, sent)
            rows += phase_rows(recv, "service" if role == "client" else "client", expected)
        stops = collect(entries, client, "shutdown")
        require(len(stops) == int(interrupted) and not collect(entries, service, "shutdown"), "wrong shutdown endpoint")
        if stops:
            stop = stops[0][0]
            require(all(r["start_us"] <= stop["start_us"] for r in rows if r["role"] == "client"), "early shutdown")
            rows.append(dict(stop, role="client", phases=[{"phase": "cancel", "bytes": 0}]))
        cases[index]["workers"].append(dict(worker=stream["worker"], stage=stream["stage"],
                                            calls=sorted(rows, key=lambda r: r["start_us"])))
    require(not lookup, "missing challenge")
    for case in cases:
        case["workers"].sort(key=lambda worker: worker["worker"])
    return cases


def verify_public(cases):
    """Check transfer totals, role attribution and record shape from public fields alone."""
    from collections import Counter

    require(len(cases) == 6 and {(c["interrupted"], c["cut"]) for c in cases}
            == {(i, k) for i in (0, 1) for k in (3, 4, 61473)}, "wrong interruption matrix")
    for case in cases:
        require([w["worker"] for w in case["workers"]] == [0, 1], "wrong worker set")
        for w in case["workers"]:
            short = w["worker"] == case["interrupted"]
            require(w["stage"] == ("ResponseReadStopped" if short else "Released"), "wrong client stage")
            totals = Counter()
            last = -1
            for call in w["calls"]:
                require(set(call) == {"start_us", "duration_us", "syscall", "role", "attempted", "returned", "phases"},
                        "unexpected public record fields")
                require(type(call["start_us"]) is int and call["start_us"] >= last and
                        type(call["duration_us"]) is int and call["duration_us"] >= 0, "invalid measured times")
                last = call["start_us"]
                role, op = call["role"], call["syscall"]
                require(role in PHASES, "unknown socket role")
                if op == "shutdown":
                    require(role == "client" and call["phases"] == [{"phase": "cancel", "bytes": 0}]
                            and call["attempted"] is None and call["returned"] == 0, "invalid shutdown")
                    totals[("client", "shutdown", "cancel")] += 1
                    continue
                require(op in ("sendto", "recvfrom") and type(call["attempted"]) is int and type(call["returned"]) is int
                        and 0 < call["returned"] <= call["attempted"], "invalid syscall byte count")
                source = role if op == "sendto" else ("client" if role == "service" else "service")
                for part in call["phases"]:
                    require(set(part) == {"phase", "bytes"} and part["phase"] in PHASES[source]
                            and type(part["bytes"]) is int and part["bytes"] > 0, "invalid transfer phase")
                    totals[(role, op, part["phase"])] += part["bytes"]
                require(sum(s["bytes"] for s in call["phases"]) == call["returned"], "phase total differs from syscall")
            expected = Counter()
            for role, phases in PHASES.items():
                other = "client" if role == "service" else "service"
                for phase in phases:
                    sizes = {"challenge": 36, "client_handshake": 52, "request": 16425, "receipt": 0 if short else 36,
                             "offer": totals[("service", "sendto", "offer")], "service_handshake": 52, "response": 61474}
                    require(sizes["offer"] > 4, "missing service offer")
                    expected[(role, "sendto", phase)] = sizes[phase]
                    expected[(other, "recvfrom", phase)] = case["cut"] if short and phase == "response" else sizes[phase]
            expected[("client", "shutdown", "cancel")] = int(short)
            require(+expected == +totals, "wrong syscall phase totals")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw", type=Path, help="re-audit a capture.json and thread.* directory")
    parser.add_argument("--evidence", type=Path, default=HERE / "evidence.json")
    args = parser.parse_args()
    if args.raw:
        result = audit(args.raw)
    else:
        saved = json.loads(args.evidence.read_bytes())
        require(saved["inputs_sha256"] == {p.name: sha(p) for p in (HERE / "audit.py", HERE / "check.py")},
                "checker hash differs from receipt")
        require(saved["run"]["vm2_evidence_sha256"] == sha(VM2 / "evidence.json"), "original receipt changed")
        result = saved["cases"]
    verify_public(result)
    print(f"Verified {sum(len(w['calls']) for c in result for w in c['workers'])} calls across six two-worker cases.")
