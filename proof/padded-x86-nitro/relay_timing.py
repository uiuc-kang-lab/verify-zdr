"""Propagate the observer clock brackets through the same-run relay call order."""
from collections import defaultdict
from graphlib import TopologicalSorter
import argparse
import json
import subprocess

from relay_session import ARCHIVE, session, transfers


class Brackets:
    def __init__(self):
        self.before = defaultdict(set)
        self.lower = {}
        self.upper = {}

    def call(self, name, previous, bounds=None):
        enter, leave = (name, "entry"), (name, "return")
        self.before[enter].update([previous] if previous is not None else [])
        self.before[leave].add(enter)
        if bounds:
            self.lower[enter], self.upper[leave] = bounds
        return enter, leave

    def solve(self):
        order = list(TopologicalSorter(self.before).static_order())
        for node in order:
            for pred in self.before[node]:
                if pred in self.lower:
                    self.lower[node] = max(self.lower.get(node, self.lower[pred]), self.lower[pred])
        for node in reversed(order):
            for pred in self.before[node]:
                if node in self.upper:
                    self.upper[pred] = min(self.upper.get(pred, self.upper[node]), self.upper[node])
        for node in self.lower.keys() & self.upper.keys():
            if self.lower[node] > self.upper[node]:
                raise ValueError("clock brackets conflict with the recorded byte order")


def verify_extrema(graph, low, high, solver):
    """Check inclusion and attainability against the original linear constraints."""
    nodes = list(graph.before)
    names = {node: f"t{i}" for i, node in enumerate(nodes)}
    lines = ["(set-logic QF_LIA)", "(declare-const k Int)", "(assert (>= k 0))"]
    lines += [f"(declare-const {name} Int)" for name in names.values()]

    def constraints(values):
        terms = [f"(<= {values[a]} {values[b]})" for b in nodes for a in graph.before[b]]
        terms.extend(f"(<= {value} {values[node]})" for node, value in low.items())
        terms.extend(f"(<= {values[node]} {value})" for node, value in high.items())
        return "(and " + " ".join(terms) + ")"

    bounds = [f"(<= {value} {names[node]})" for node, value in graph.lower.items()]
    bounds.extend(f"(<= {names[node]} {value})" for node, value in graph.upper.items())
    lines += ["(push)", f"(assert {constraints(names)})",
              "(assert (not (and " + " ".join(bounds) + ")))", "(check-sat)", "(pop)"]
    # At either extremum use the same assignment for the whole trace. Moving
    # every unbounded coordinate outward by arbitrary k preserves feasibility.
    earliest = min([*low.values(), *high.values()])
    latest = max([*low.values(), *high.values()])
    for finite, outside in ((graph.lower, f"(- {earliest} k)"), (graph.upper, f"(+ {latest} k)")):
        witness = {node: finite.get(node, outside) for node in nodes}
        lines += ["(push)", f"(assert (not {constraints(witness)}))", "(check-sat)", "(pop)"]
    result = subprocess.run([solver, "-in"], input="\n".join(lines), text=True,
                            capture_output=True, timeout=60)
    if result.returncode or result.stdout.split() != ["unsat"] * 3:
        raise ValueError(f"solver could not certify all bounds and both witnesses: {result.stdout} {result.stderr}")
    return {"nodes": len(nodes), "order_edges": sum(map(len, graph.before.values())),
            "observer_clock_brackets": len(low), "solver_results": result.stdout.split()}


def link_tcp(graph, sends, reads):
    """A matching send must have started by the return of the peer read."""
    i = j = 0
    while i < len(sends) and j < len(reads):
        send_end, enter = sends[i]
        read_end, leave = reads[j]
        graph.before[leave].add(enter)
        i += send_end <= read_end
        j += read_end <= send_end
    if i != len(sends) or j != len(reads) or sends[-1][0] != reads[-1][0]:
        raise ValueError("peer stream lengths differ")


def timing(solver, archive=ARCHIVE):
    rows = json.loads((archive / "socket-returns.json").read_bytes())["calls"]
    cid = json.loads((archive / "launch.json").read_bytes())["EnclaveCID"]
    frames = session.returns.frames((archive / "public-frames.bin").read_bytes())
    session.modules.campaign.session.tcp.replay(
        json.loads((archive / "socket-returns.json").read_bytes()), frames)
    streams = defaultdict(list)
    ends = defaultdict(int)
    graph = Brackets()

    def record(key, count, node):
        if count:
            ends[key] += count
            streams[key].append((ends[key], node))

    prev = None
    for i, (leg, op, _, count, low, high) in enumerate(rows):
        enter, prev = graph.call(("observer", i), prev, (low, high))
        if leg == "upstream_relay":
            record(("observer", op), count, enter if op == "send" else prev)

    guest = []
    for direction, calls in transfers(archive, cid).items():
        prev = None
        for i, (op, _, count) in enumerate(calls):
            enter, prev = graph.call((direction, i), prev)
            outgoing = op == "sendto"
            tcp = outgoing == (direction == "service-to-client")
            if tcp:
                record(("relay", "send" if outgoing else "recv"), count, enter if outgoing else prev)
            else:
                guest.append((op, count, enter, prev))
                record(("guest", direction), count, enter if outgoing else prev)

    for sender, reader in (("observer", "relay"), ("relay", "observer")):
        link_tcp(graph, streams[sender, "send"], streams[reader, "recv"])
    # The measured worker finishes reading challenge, first flight or request
    # before writing the corresponding offer, second flight or response.
    # A sender can still be blocked after the guest consumed its last byte.
    uplink = streams["guest", "client-to-service"]
    downlink = streams["guest", "service-to-client"]
    input_end = output_start = 0
    for incoming, outgoing in zip(frames[::2], frames[1::2]):
        input_end += len(bytes.fromhex(incoming["wire_hex"]))
        input_entry = next(node for end, node in uplink if end >= input_end)
        output_return = next(node for end, node in downlink if end > output_start)
        graph.before[output_return].add(input_entry)
        output_start += len(bytes.fromhex(outgoing["wire_hex"]))

    low, high = graph.lower.copy(), graph.upper.copy()
    graph.solve()
    certificate = verify_extrema(graph, low, high, solver)

    def interval(node):
        return [graph.lower.get(node), graph.upper.get(node)]
    certificate["vsock_calls"] = [{"operation": op, "returned": size, "entry_ns": interval(enter), "return_ns": interval(leave)}
            for op, size, enter, leave in guest]
    return certificate


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="z3")
    print(json.dumps(timing(parser.parse_args().solver), indent=2))
