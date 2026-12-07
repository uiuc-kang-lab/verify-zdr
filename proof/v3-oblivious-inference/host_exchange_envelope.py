"""Host user-retirement bounds while the enrolled adapter serves the signed exchange."""
import argparse
import json
from pathlib import Path

from host_task_lifecycle import COUNT_FORMATS, compare_counted, joined, replay, summarize


def require(condition, message):
    if not condition:
        raise ValueError(message)


def analyze(record, host):
    require(record["format"] in COUNT_FORMATS, "exchange envelope requires complete per-task PMU records")
    tasks = replay(record)
    summary = summarize(record, host)
    events = record["events"]
    starts, stops, births = {}, {}, {}
    for i, row in enumerate(events, start=1):
        kind, birth = row[0], row[2]
        if kind == "counter_start":
            starts[birth] = i
        elif kind == "counter_stop":
            stops[birth] = i
        elif kind in ("root", "clone", "fork", "vfork"):
            births[birth] = i

    def children(parent):
        return [b for b, task in tasks.items() if task["parent"] == parent]

    direct = children(1)
    threads = [b for b in direct if tasks[b]["kind"] == "clone"]
    require(len(threads) == 1, "expected one proxy thread created by the adapter")
    proxy = threads[0]
    copies = children(proxy)
    require(len(copies) == 2 and all(tasks[b]["kind"] == "clone" and not children(b) for b in copies),
            "expected the proxy's two relay threads")
    relays = {proxy, *copies}
    require(not any(e[0] == "exec" and e[2] in relays for e in events), "relay lifetime crossed exec")
    opening = births[proxy]
    later = [b for b in direct if births[b] > opening]
    require(later and tasks[later[0]]["kind"] in ("fork", "vfork"), "missing first teardown subprocess")
    closing = births[later[0]]
    require(all(stops[b] < closing for b in relays), "teardown preceded final relay counter stop")

    def manager(role):
        pid = host[role]["ProcessID"]
        found = [b for b, t in tasks.items() if t["tid"] == pid]
        require(len(found) == 1, f"missing or reused {role} manager TID")
        b = found[0]
        require(b != 1 and tasks[b]["kind"] in ("fork", "vfork") and
                starts[b] < opening < closing < stops[b], f"{role} manager does not span exchange")
        return b

    service, recipient = manager("service"), manager("recipient")
    require(service != recipient, "manager lifetimes alias")
    spanning_managers = {b for b, t in tasks.items() if t["kind"] in ("fork", "vfork") and
                         starts[b] < opening < closing < stops[b]}
    require(starts[service] < starts[recipient] and spanning_managers == {service, recipient},
            "manager creation order or process coverage does not match the launcher")
    components = {k: [] for k in ("before", "after", "inside", "crossing")}
    for birth in tasks:
        if stops[birth] < opening:
            bucket = "before"
        elif starts[birth] > closing:
            bucket = "after"
        elif opening < starts[birth] and stops[birth] < closing:
            bucket = "inside"
        else:
            bucket = "crossing"
        components[bucket].append(birth)
    require(set(components["inside"]) == relays, "different lifetimes enclosed by exchange")
    sampled = {1, service, recipient}
    crossing = set(components["crossing"])
    require(sampled <= crossing, "incomplete manager or adapter counter coverage")

    def total(births):
        return sum(tasks[b]["instructions"] for b in births)

    totals = {k: total(v) for k, v in components.items()}
    require(sum(totals.values()) == summary["host_tree_user_instructions"], "incomplete host partition")
    rest = total(crossing - sampled)
    return dict(proxy_birth=proxy, copy_births=copies, opening_event=opening, closing_event=closing,
                service_manager_birth=service, recipient_manager_birth=recipient,
                members=components, instructions=totals,
                full_exchange_bounds=[totals["inside"], totals["inside"] + totals["crossing"]],
                other_crossing_after_root=total(crossing-{1}), other_crossing_after_three=rest,
                arbitrary_prefix_after_three=rest+totals["inside"])


def certified(archive, identity, recipient_verifier, service_verifier, *, stack_response_wire=False):
    out = {}
    signed_arms = []
    for selector, arm in enumerate(("admitted", "refused")):
        path = archive / ("counted-" + arm)
        record = json.loads((path / "host-lifecycle.json").read_bytes())
        signed = joined(record, path, identity, recipient_verifier, service_verifier, selector,
                        stack_response_wire=stack_response_wire)
        signed_arms.append(dict(**signed, root_user_instructions=replay(record)[1]["instructions"]))
        host = json.loads((path / "host.json").read_bytes())
        out[arm] = dict(service_epoch=signed["service_epoch"], recipient_epoch=signed["recipient_epoch"],
                        challenge_sha256=signed["challenge_sha256"], **analyze(record, host))
    compare_counted(*signed_arms)
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("archive", "identity", "recipient_verifier", "service_verifier"):
        cli.add_argument(arg, type=Path)
    print(json.dumps(certified(**vars(cli.parse_args())), indent=2))
