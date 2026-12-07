"""Compare public-EOF publication at an undrained recipient, in integer nanoseconds."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import select
import socket
import struct
import termios
import time

from consuming_reads import fitting_reads
from replay_session import replay


def wait_until(target):
    while (left := target - time.monotonic_ns()) > 0:
        time.sleep(left / 1_000_000_000)


def capture():
    # This public diagnostic has a fixed protected result. Neither the
    # scheduler nor its anchor reads a timing observation from the archives.
    answer = b"Hello!"
    left, right = socket.socketpair()
    with left, right:
        left.shutdown(socket.SHUT_WR)
        if right.recv(1):
            raise ValueError("missing reference EOF")
        anchor = time.monotonic_ns()
    reader, writer = os.pipe()
    with os.fdopen(reader, "rb", buffering=0) as source, os.fdopen(writer, "wb", buffering=0) as dest:
        poller = select.poll()
        poller.register(source, select.POLLIN)

        def probe():
            size, = struct.unpack("i", fcntl.ioctl(source, termios.FIONREAD, struct.pack("i", 0)))
            events = poller.poll(0)
            return [size, events[0][1] if events else 0, time.monotonic_ns()-anchor]

        before = probe()
        wait_until(anchor+1_000_000_000)
        ws = time.monotonic_ns()-anchor
        if dest.write(answer) != len(answer):
            raise ValueError("incomplete reference write")
        we = time.monotonic_ns()-anchor
        after = probe()
        wait_until(anchor+1_100_000_000)
        cs = time.monotonic_ns()-anchor
        dest.close()
        ce = time.monotonic_ns()-anchor
        wait_until(anchor+1_200_000_000)
        final = probe()
        if source.read() != answer:
            raise ValueError("reference record differs")
    return dict(answer=answer.decode(), bounds_ns=[ws,we,cs,ce], probes=[before,after,final])


def phase(t, write, close):
    return int(t >= write) + int(t >= close)


def possible(t, bounds):
    ws, we, cs, ce = bounds
    return set(range(phase(t,we,ce), phase(t,ws,cs)+1))


def classify(t, left, right):
    a, b = possible(t,left), possible(t,right)
    if a.isdisjoint(b):
        return "different"
    if len(a | b) == 1:
        return "equal"
    return "unresolved"


def compare(left, right, stop):
    # Bracket endpoints are the only integer cuts at which the supports
    # can change. Each interval in the output excludes its right endpoint.
    edges = sorted({0,stop,*(x for x in left+right if 0 < x < stop)})
    cells = []
    totals = dict(equal=0,different=0,unresolved=0)
    for lo,hi in zip(edges,edges[1:]):
        label = classify(lo,left,right)
        totals[label] += hi-lo
        if cells and cells[-1][2] == label:
            cells[-1][1] = hi
        else:
            cells.append([lo,hi,label])
    return dict(intervals_ns=cells,integer_cuts=totals)


def check_reference(ref):
    ws,we,cs,ce = ref["bounds_ns"]
    before,after,final = ref["probes"]
    if (ref["answer"] != "Hello!" or any(type(t) is not int for t in [ws,we,cs,ce,*before,*after,*final])
            or before[:2] != [0,0] or after[:2] != [6,select.POLLIN]
            or final[:2] != [6,select.POLLIN|select.POLLHUP]
            or not 0 <= before[2] < 1_000_000_000 <= ws <= we <= after[2] < 1_100_000_000 <= cs <= ce <= final[2]):
        raise ValueError("inconsistent reference pipe")


def fitting_delays(observations):
    # Since both terminal probes observed HUP, each upper bound is finite.
    write_target, close_target = 1_000_000_000, 1_100_000_000
    write_lo = max([write_target] + [t+1 for t,k in observations if k == 0])
    write_hi = min(t for t,k in observations if k >= 1)
    close_lo = max([close_target] + [t+1 for t,k in observations if k < 2])
    close_hi = min(t for t,k in observations if k == 2)
    if write_lo > write_hi or close_lo > close_hi or write_lo > close_hi:
        return None
    return dict(write_ns=[write_lo-write_target,write_hi-write_target],
                close_ns=[close_lo-close_target,close_hi-close_target])


def compare_reads(answer, calls, anchor, reference):
    # Keep one fixed reference write/close pair across each entire prefix.
    # Events beyond the last read are possible in a truncated history.
    ws,we,cs,ce = reference
    if not ws <= we < cs <= ce:
        raise ValueError("reference event brackets overlap")
    horizon = max(anchor+ce, calls[-1][3])
    verdicts = []
    for i in range(len(calls)):
        fit = fitting_reads(answer, calls[:i+1], anchor, horizon)
        w0,w1 = fit["write_ns"]
        c0,c1 = fit["close_ns"]
        if we < w0 or w1 < ws or ce < c0 or c1 < cs:
            verdicts.append("impossible")
        elif w0 <= ws <= we <= w1 and c0 <= cs <= ce <= c1:
            verdicts.append("all event times fit")
        else:
            verdicts.append("some event times fit")
    return verdicts


def score(verifier, reference, archives):
    ref = json.loads(reference.read_bytes())
    check_reference(ref)
    reports = {}
    observations = []
    for archive in archives:
        run = replay(verifier,archive,require_public_eof=True)
        report = json.loads((archive/"summary.json").read_bytes())
        if "target_randomness" in report:
            raise ValueError("comparison uses deterministic public-EOF targets")
        s = report["staged_output"]
        if run["private_client_output_on_fixture"] != ref["answer"]:
            raise ValueError("different protected results")
        anchor = s["armed_ns"]
        if "recipient_reads" in report:
            calls = report["recipient_reads"]["calls"]
            if calls[-1][3]-anchor > ref["probes"][-1][2]:
                raise ValueError("reference drained before the last read")
            reports[archive.name] = dict(
                independent_reference_read_prefixes=compare_reads(ref["answer"].encode(),calls,anchor,ref["bounds_ns"]),
                immediate_dispatch_read_prefixes=compare_reads(ref["answer"].encode(),calls,anchor,
                    [1_000_000_000]*2+[1_100_000_000]*2))
            continue
        bounds = [t-anchor for t in s["write_ns"]+s["close_ns"]]
        cuts = [s[name][2]-anchor for name in ("before","after","final")]
        observations.extend(zip(cuts,(0,1,2)))  # staged_bounds checked byte counts and flags.
        if cuts[-1] > ref["probes"][-1][2]:
            raise ValueError("reference drained before the last comparison cut")
        reports[archive.name] = dict(bounds_ns=bounds, last_probe_ns=cuts[-1],
            at_recorded_probes=[classify(t,bounds,ref["bounds_ns"]) for t in cuts],
            independent_reference=compare(bounds,ref["bounds_ns"],cuts[-1]+1),
            immediate_dispatch=compare(bounds,[1_000_000_000]*2+[1_100_000_000]*2,cuts[-1]+1))
    result = dict(sessions=reports)
    if observations:
        result["shared_delays_matching_probes_inclusive"] = fitting_delays(observations)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="command",required=True)
    sub.add_parser("capture")
    parser = sub.add_parser("score")
    parser.add_argument("verifier",type=Path)
    parser.add_argument("reference",type=Path)
    parser.add_argument("archives",nargs="+",type=Path)
    args = cli.parse_args()
    result = capture() if args.command=="capture" else score(args.verifier,args.reference,args.archives)
    print(json.dumps(result,indent=2))
