"""Check public bytes, relay socket returns and selected-client outcomes of interrupted Nitro pairs."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys

import replay_returns as previous

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
padded = previous.padded
TCP = "client_loopback"
VSOCK = "guest_vsock"
CUTS = (3, 4, 61473)
RESPONSE = 61474
ERROR = b"nitro-client: request failed\n"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def same(a,b):
    # Python's True compares equal to 1, but they are different JSON types.
    return json.dumps(a,sort_keys=True) == json.dumps(b,sort_keys=True)


def parse_stream(wire, healthy):
    packets = []
    pos = 0
    for i, (low, high) in enumerate(padded.WIDTHS[:7 if healthy else 6]):
        size = int.from_bytes(wire[pos:pos+4],"big")
        end = pos + 4 + size
        require(low <= size <= high and end <= len(wire), f"invalid {padded.NAMES[i]} frame")
        packets.append(wire[pos:end])
        pos = end
    require(pos == len(wire), "trailing public frames")
    if healthy:
        padded.check_frames(wire,packets[0][4:],packets[1][4:])
    return packets


def replay(raw, packets, prefix):
    require(type(raw) is dict and set(raw)=={"format","calls","calls_and_public_bytes_sha256"}
            and raw["format"] == previous.FORMAT, "invalid returned-call schema")
    calls = raw["calls"]
    require(type(calls) is list and 0 < len(calls) <= previous.MAX_CALLS, "invalid socket-call count")
    dig = hashlib.sha256(previous.FORMAT.encode("ascii") + b"\0")
    module = previous.load_replay()
    cursor = 0
    last_time = 0

    def consume(leg, method, part, eof=False):
        nonlocal cursor, last_time
        remaining = memoryview(part)
        widths = []
        while len(remaining) or eof:
            require(cursor < len(calls), "missing returned call")
            row = calls[cursor]
            require(type(row) is list and len(row)==6, "invalid socket call")
            source, verb, need, count, before, after = row
            size = 1 if eof else len(remaining)
            require((source,verb)==(leg,method) and type(need) is int and need==size,
                    "unexpected socket, direction or remaining demand")
            require(type(count) is int and (count==0 if eof else 0<count<=size), "invalid socket return")
            require(type(before) is int and type(after) is int and last_time<=before<=after<2**64,
                    "unordered socket clock brackets")
            module.add_bytes(dig,leg,method,need,remaining[:count],before,after)
            last_time, cursor = after, cursor+1
            if eof:
                break
            widths.append(count)
            remaining = remaining[count:]
        return widths

    phases = []
    for i,packet in enumerate(packets):
        src,dst = (TCP,VSOCK) if i%2==0 else (VSOCK,TCP)
        header = consume(src,"recv",packet[:4])
        payload = consume(src,"recv",packet[4:])
        outbound = prefix if i==5 else packet
        sent = consume(dst,"send",outbound)
        phases.append({"phase":padded.NAMES[i],"source":src,"recv_header_counts":header,
                       "recv_payload_counts":payload,"destination":dst,"send_counts":sent})
    consume(TCP,"recv",b"",eof=True)
    require(cursor==len(calls), "trailing returned call")
    require(raw["calls_and_public_bytes_sha256"]==dig.hexdigest(),"returned calls differ from the recorded byte commitment")
    return phases


def load(directory):
    limit = {"public-frames.bin":padded.MAX_CAPTURE, "client-response-prefix.bin":RESPONSE,
             "client.stdout":4096,"client.stderr":4096,"summary.json":64000,"policy.json":675,
             "socket-returns.json":160*previous.MAX_CALLS+1024}
    return {k:previous.bounded(directory/k,b) for k,b in limit.items()}


def check_worker(data, role, victim, cut, verifier=None, verifier_pin=None):
    interrupted = role==victim
    count = cut if interrupted else RESPONSE
    policy = data["policy.json"]
    require(policy==(HERE/"policy.json").read_bytes(),"different successor policy")
    summary = previous.parse(data["summary.json"])
    pkt = parse_stream(data["public-frames.bin"],not interrupted)
    padded.check_identity(policy,pkt[1][4:])
    full, prefix = pkt[5], data["client-response-prefix.bin"]
    require(len(full)==RESPONSE and prefix==full[:count] and len(prefix)==count,
            "accepted client-side TCP bytes differ from that guest response prefix")
    phases = replay(previous.parse(data["socket-returns.json"]),pkt,prefix)
    stdout, stderr = data["client.stdout"],data["client.stderr"]
    require(stdout==(b"" if interrupted else previous.observer.PUBLIC_CASE["completed_response"].encode()),
            "unexpected selected-client stdout")
    require(stderr==(ERROR if interrupted else b""), "unexpected selected-client stderr")
    expected = {"role":role,"interrupted":interrupted,"cut":count,"response_wire_bytes":len(full),
                "client_response_wire_bytes":len(prefix),"client_exit":1 if interrupted else 0,
                "client_stdout_bytes":len(stdout),"client_stderr_bytes":len(stderr),
                "client_receipt_wire_bytes":0 if interrupted else len(pkt[6]),"client_eof":True,"client_write_half_closed":interrupted,
                "client_sha256":previous.parse((HERE.parent/"padded-client-successor/runtime-evidence.json").read_bytes())["client_sha256"],
                "eif_sha256":previous.parse((HERE/"evidence.json").read_bytes())["image"]["sha256"],
                "policy_sha256":previous.sha(policy)}
    for key,value in expected.items():
        require(key in summary and same(summary[key],value),f"inconsistent worker field {key}")
    cid = summary["enclave_cid"]
    require(type(cid) is int and 4<=cid<=2**32-2, "invalid enclave address")
    lo,hi = summary["offer_observed_at"],summary["first_flight_observed_at"]
    require(type(lo) is int and type(hi) is int and 0<=lo<=hi<2**64 and hi-lo<=330,"invalid client offer-verification window")
    offer = None
    if verifier is not None:
        for t in range(lo,hi+1):
            verified = padded.check_offer(policy,pkt[0][4:],t,pkt[1][4:],expected["policy_sha256"],verifier_pin,verifier)
            if t==lo:
                offer = verified
    return {"role":role,"cid":cid,"interrupted":interrupted,"challenge_sha256":previous.sha(pkt[0][4:]),
            "full_guest_response_wire_sha256":previous.sha(full),"accepted_client_tcp_prefix_sha256":previous.sha(prefix),
            "full_response_bytes":len(full),"accepted_client_tcp_prefix_bytes":len(prefix),
            "client_receipt_wire_bytes":expected["client_receipt_wire_bytes"],"client_exit":expected["client_exit"],
            "stdout_bytes":len(stdout),"stderr_bytes":len(stderr),"last_call":{"socket":TCP,"demand":1,"returned":0},
            "verified_offer_at_window_start":offer,"offer_window":[lo,hi],"phase_returns":phases,
            "files_sha256":{k:previous.sha(v) for k,v in data.items()}}


def gates(pair, cut, victim):
    require(same(pair["cut"],cut) and same(pair["interrupted_role"],victim), "different pair selection")
    events = pair["events"]
    require(type(events) is list and len(events)==6, "incomplete paired gate schedule")
    expected = [(victim,"release_response_prefix"),(victim,"interrupted_outcome_checked"),
                (1-victim,"release_complete_response"),(1-victim,"healthy_outcome_checked")]
    sequence = []
    last = 0
    for row in events:
        require(type(row) is dict and set(row)=={"role","event","monotonic_ns"}, "invalid gate event")
        require(type(row["monotonic_ns"]) is int and last <= row["monotonic_ns"] < 2**64, "unordered gate clock")
        require(type(row["role"]) is int and row["role"] in (0,1), "invalid gate owner")
        last = row["monotonic_ns"]
        sequence.append((row["role"],row["event"]))
    require(set(sequence[:2])=={(0,"full_response_ready"),(1,"full_response_ready")} and sequence[2:]==expected,
            "incorrect pair readiness, cut or healthy release order")
    return {(row["role"],row["event"]):row["monotonic_ns"] for row in events}


def absolute_cuts(data, report, timestamps):
    summary = previous.parse(data["summary.json"])
    origin = summary["socket_clock_origin_ns"]
    require(type(origin) is int and 0<=origin<2**64, "invalid socket clock origin")
    trace = previous.parse(data["socket-returns.json"])["calls"]
    before_response = sum(len(p[k]) for p in report["phase_returns"][:5]
                          for k in ("recv_header_counts","recv_payload_counts","send_counts"))
    response = report["phase_returns"][5]
    first_send = before_response + len(response["recv_header_counts"]) + len(response["recv_payload_counts"])
    full_at = origin + trace[first_send-1][5]
    send_from = origin + trace[first_send][4]
    eof_at = origin + trace[-1][5]
    role = report["role"]
    release = "release_response_prefix" if report["interrupted"] else "release_complete_response"
    done = "interrupted_outcome_checked" if report["interrupted"] else "healthy_outcome_checked"
    require(full_at<=timestamps[role,"full_response_ready"]<=timestamps[role,release]<=send_from<=eof_at<=timestamps[role,done],
            "gate timestamps disagree with actual returned calls")
    return {"last_guest_response_read_end_ns":full_at,"first_client_response_send_begin_ns":send_from,
            "final_client_eof_end_ns":eof_at}


def pair_result(directory, cut, victim, verifier, verifier_pin):
    meta = previous.bounded(directory/"pair.json",12000)
    marks = gates(previous.parse(meta),cut,victim)
    reports = []
    for role in (0,1):
        data = load(directory / f"worker-{role}")
        report = check_worker(data,role,victim,cut,verifier,verifier_pin)
        report["socket_events_on_gate_clock"] = absolute_cuts(data,report,marks)
        reports.append(report)
    for field in ("cid","challenge_sha256","full_guest_response_wire_sha256"):
        require(reports[0][field]!=reports[1][field], f"worker streams coincide in {field}")
    return {"cut":cut,"interrupted_role":victim,"pair_sha256":previous.sha(meta),"workers":reports}


def controls(directory):
    cut,victim = 3,0
    cases = []

    def reject(name, call, reason):
        try:
            call()
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"accepted negative control: {name}")
        cases.append({"mutation":name,"rejected_by":reason})

    interrupted = load(directory/"worker-0")
    healthy = load(directory/"worker-1")
    bad = dict(interrupted)
    prefix = bytearray(bad["client-response-prefix.bin"])
    prefix[-1] ^= 1
    bad["client-response-prefix.bin"] = bytes(prefix)
    reject("changed byte in accepted response prefix",lambda: check_worker(bad,0,victim,cut),
           "accepted client-side TCP bytes differ from that guest response prefix")
    bad = dict(interrupted)
    log = previous.parse(bad["socket-returns.json"])
    log["calls"][-1][3] = 1
    bad["socket-returns.json"] = json.dumps(log).encode()
    reject("client data in place of EOF",lambda: check_worker(bad,0,victim,cut),"invalid socket return")
    bad = dict(interrupted)
    bad["client.stdout"] = healthy["client.stdout"]
    reject("healthy output attributed to interrupted client",lambda:check_worker(bad,0,victim,cut),
           "unexpected selected-client stdout")
    bad = dict(healthy)
    wire = bytearray(bad["public-frames.bin"])
    wire[-1] ^= 1
    bad["public-frames.bin"] = bytes(wire)
    reject("incorrect healthy receipt digest",lambda:check_worker(bad,1,victim,cut),
           "receipt digest does not match response ciphertext")
    bad = dict(interrupted)
    summary = previous.parse(bad["summary.json"])
    summary["client_exit"] = 0
    bad["summary.json"] = json.dumps(summary).encode()
    reject("reported successful interrupted client",lambda:check_worker(bad,0,victim,cut),"inconsistent worker field client_exit")
    meta = previous.parse((directory/"pair.json").read_bytes())
    altered = deepcopy(meta)
    altered["events"][2]["role"] = 1
    reject("release survivor before refusal is checked",lambda:gates(altered,cut,victim),
           "incorrect pair readiness, cut or healthy release order")
    summary = previous.parse(interrupted["summary.json"])
    # The exercised collector uses the same monotonic clock for both workers.
    # Move only the socket origin beyond its endpoint's completed outcome.
    summary["socket_clock_origin_ns"] = meta["events"][-1]["monotonic_ns"] + 1
    wrong_origin = {**interrupted,"summary.json":json.dumps(summary).encode()}
    marks = gates(meta,cut,victim)
    checked = check_worker(interrupted,0,victim,cut)
    reject("socket return attributed to a later gate clock",lambda:absolute_cuts(wrong_origin,checked,marks),
           "gate timestamps disagree with actual returned calls")
    return cases


def audit(directory, verifier, verifier_pin):
    pairs = [pair_result(directory/str(cut),cut,victim,verifier,verifier_pin)
             for cut,victim in zip(CUTS,(0,1,0))]
    workers = [w for p in pairs for w in p["workers"]]
    for field in ("challenge_sha256","full_guest_response_wire_sha256"):
        require(len({w[field] for w in workers})==len(workers), f"reused {field} across sessions")
    inputs = [Path(__file__).resolve(), HERE/"interrupt_session.py", HERE/"replay_returns.py",
              HERE.parent/"padded-client-successor/dev_session.py", HERE/"evidence.json", HERE/"policy.json",
              HERE.parent/"padded-client-successor/runtime-evidence.json",
              ROOT/"tee/release/observer_tcp_returns.py",ROOT/"tee/release/observe_client_session.py",
              ROOT/"tee/release/padded_qualification.py",ROOT/"tee/release/qualify_offer.py"]
    return {"scope":"paired development relay returns and selected-client process observations",
            "verifier_sha256":verifier_pin,"pairs":pairs,"semantic_controls":controls(directory/"3"),
            "inputs_sha256":{str(p.relative_to(ROOT)):previous.sha(p.read_bytes()) for p in inputs}}


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("verifier",type=Path)
    cli.add_argument("expected_verifier_sha256")
    cli.add_argument("--directory",type=Path,default=HERE/"interrupted-sessions")
    args = cli.parse_args()
    try:
        result = audit(args.directory,args.verifier,args.expected_verifier_sha256)
    except (KeyError,TypeError,ValueError,OSError) as error:
        cli.exit(1,str(error)+"\n")
    print(json.dumps(result,indent=2,sort_keys=True))
