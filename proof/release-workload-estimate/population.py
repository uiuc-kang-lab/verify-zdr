"""Reduce complete ordinary-run projections to the guard's public resource inputs."""
from collections import Counter

# Same order as query_resources.PORTS, including its c_config_initiator unit input.
TRAFFIC = ("c_config_initiator", "c_resp2init_recv", "c_N_init_send_config",
           "c_N_init_recv", "c_init2resp_recv", "c_N_resp_recv", "c_N_resp_send_config")
SETUP = ("c_start", "c_new_context", "c_public_prologue")
TAGS = (None, "second_payload", "request_send", "response_open",
        "first_payload", "request_open", "response_send")
ARMS = ("real", "dummy")


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def fields(obj, keys, label):
    need(type(obj) is dict and set(obj) == set(keys), "different " + label + " fields")


def number(value, label):
    need(type(value) is int and value >= 0, label + " must be a natural number")
    return value


def word(value, label):
    n = number(value, label)
    need(n < 2**64, label + " exceeds the 64-bit implementation domain")
    return n


def wire_entry(wire, caps, ranges):
    fields(wire, ("port", "context", "session", "argument_bytes"), "forwarded wire")
    port = wire["port"]
    need(type(port) is str and port in TRAFFIC + SETUP, "unknown forwarded port")
    for key, cap in (("context", "n_C"), ("session", "n_S")):
        need(word(wire[key], key) < caps[cap], "wire outside replication index")
    tag = TAGS[TRAFFIC.index(port)] if port in TRAFFIC else None
    size = wire["argument_bytes"]
    if tag is None:
        need(size is None, "unit/setup wire has no guarded argument")
        safe = True
    else:
        size = word(size, "guarded argument length")
        lo, hi = ranges[tag]
        safe = lo <= size <= hi
    return {k: wire[k] for k in ("port", "context", "session")}, safe


def run(row, caps, ranges, program, horizon):
    fields(row, ("id", "weight", "events"), "ordinary run")
    need(type(row["id"]) is str and row["id"].strip(), "missing run identifier")
    weight = number(row["weight"], "run weight")
    need(type(row["events"]) is list, "missing reached event sequence")
    original, kept, sizes = [], [], Counter()
    phase = Counter()
    setup_submits = 0
    attempts = {}
    cut = None
    for event in row["events"]:
        need(type(event) is dict, "missing event")
        kind = event.get("event")
        if kind == "tick":
            fields(event, ("event", "phase", "wire"), "reached tick")
            which = event["phase"]
            need(which in ("setup","suffix"), "unknown sequential driver phase")
            need(not (which == "setup" and phase["suffix"]), "setup after suffix")
            phase[which] += 1
            if event["wire"] is None:  # ineligible asks, feedback, or local commands
                continue
            call, safe = wire_entry(event["wire"], caps, ranges)
            name = call["port"]
            if which == "setup":
                need(name in SETUP, "traffic submitted by setup acquisition")
                setup_submits += 1
            sizes[name] += 1
            original.append(call)
            if cut is None:
                if safe:
                    kept.append(call)
                else:
                    cut = {"tick":sum(phase.values())-1, "port":name}
        else:
            need(kind in ("begin", "certificate", "cose", "return"), "unknown verifier event")
            extra = ("bytes",) if kind in ("certificate","cose") else (("outcome",) if kind == "return" else ())
            fields(event, ("event","attempt",*extra), "verifier event")
            i = word(event["attempt"], "verifier invocation identifier")
            if kind == "begin":
                need(i not in attempts, "verifier invocation identifier reused")
                attempts[i] = {"certificate":0, "cose":0, "bytes":0, "outcome":"inflight"}
                continue
            need(i in attempts and attempts[i]["outcome"] == "inflight", "verifier event outside active invocation")
            active = attempts[i]
            if kind == "return":
                need(event["outcome"] in ("accepted","rejected"), "invalid verifier return")
                need(event["outcome"] == "rejected" or active["cose"] == 1, "accepted return without a submitted COSE check")
                active["outcome"] = event["outcome"]
            else:
                n = word(event["bytes"], "signed raw bytes")
                need(active["cose"] == 0 and active[kind] < (16 if kind == "certificate" else 1),
                     "excess or out-of-order verifier dispatch")
                need(n <= (1024 if kind == "certificate" else 16297), "signed preimage exceeds verifier cap")
                active[kind] += 1
                active["bytes"] += n
    rounds = horizon["suffix_rounds"] if horizon["setup_limit"] else 0
    need(phase["suffix"] <= rounds and phase["setup"] <= program["maximum_scheduler_commands"]-rounds,
         "positive row exceeds sequential command horizon")
    need(setup_submits <= program["maximum_setup_phase_submissions"] and
         len(original) <= program["maximum_all_submissions"] and
         sum(sizes[n] for n in TRAFFIC) <= program["maximum_traffic_submissions"], "too many legal submissions")
    for port, limit in program["whole_program_setup_channel_caps"].items():
        need(sizes[port] <= limit, "excess setup channel forwards")
    for port in TRAFFIC:
        need(sizes[port] <= caps["#"+port], "original run exceeds signed traffic cap")
    n = len(attempts)
    return ({"calls":kept, "weight":weight}, {"id":row["id"], "weight":weight, "first_refusal":cut,
            "original_submits":len(original), "guarded_submits":len(kept), "started":n,
            "outcomes":dict(Counter(a["outcome"] for a in attempts.values())),
            "submitted":sum(a["certificate"]+a["cose"] for a in attempts.values()),
            "submitted_bytes":sum(a["bytes"] for a in attempts.values())})


def collect(populations, total, caps, ranges, program, horizon):
    fields(populations, ARMS, "complete original arm populations")
    basis = {"mode":"population"}
    summary = {}
    for arm in ARMS:
        need(type(populations[arm]) is list, "missing complete arm population")
        kept, rows, seen = [], [], set()
        for row in populations[arm]:
            item, info = run(row,caps,ranges,program,horizon)
            need(info["id"] not in seen, "duplicate run identifier in "+arm)
            seen.add(info["id"])
            if info["weight"]:
                kept.append(item)
                rows.append(info)
        need(sum(r["weight"] for r in rows) == total, "incomplete original "+arm+" ticket population")
        basis[arm] = kept
        summary[arm] = {"rows":rows,"total_weight":total,
                        "first_refusal_weight":sum(r["weight"] for r in rows if r["first_refusal"] is not None),
                        "maximum_started":max(r["started"] for r in rows),
                        "maximum_observed_submitted":max(r["submitted"] for r in rows),
                        "maximum_observed_signed_bytes":max(r["submitted_bytes"] for r in rows)}
    return basis, summary
