#!/usr/bin/env python3
"""Evaluate the selected application mass on a common, weighted packet game law."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COST = runpy.run_path(str(HERE.parent / "packet-authentication-cost/cost.py"))
QUERY = {"response": "initiator_receives", "request": "responder_receives"}
SITES = {"client_send": "SendI", "client_open": "ReceiveI", "service_open": "ReceiveR", "service_send": "SendR"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int and value >= 0


def event(record):
    check(isinstance(record, dict) and set(record) == {"site", "fields", "receipt"}, "invalid event")
    site, fields, receipt = record["site"], record["fields"], record["receipt"]
    check(site in {*SITES.values(), "Receipt"} and isinstance(fields, list) and len(fields) == 13, "invalid event fields")
    check(all(isinstance(x, str) for i, x in enumerate(fields) if i != 10) and integer(fields[10]) and fields[10]<2**64, "invalid event value")
    check(receipt is None or isinstance(receipt, str), "invalid receipt value")
    return site, tuple(fields), receipt


def count_failure(events, receive, send):
    counts = {}
    for site, fields, _ in events:
        if site in (receive, send):
            counts[fields] = counts.get(fields, 0) + (1 if site == receive else -1)
    return any(value > 0 for value in counts.values())


def observe(call, game):
    check(isinstance(call, list), "expected a call's event sequence")
    owned, others, native = {}, [], []
    for row in call:
        check(isinstance(row, dict) and set(row) == {"source", "event"}, "invalid source observation")
        mark, rec = row["source"], event(row["event"])
        if mark == "other":
            others.append(rec)
        else:
            check(mark in SITES and rec[0] == SITES[mark] and mark not in owned, "different endpoint event")
            check(rec[1][10] == 0 and rec[2] is None, "different first record or receipt marker")
            owned[mark] = (len(native), rec[1])
        native.append(rec)
    check("client_send" in owned and "client_open" in owned and owned["client_send"][0] < owned["client_open"][0],
          "missing ordered client operations")
    reached = "service_send" in owned
    check(("service_open" in owned) == reached, "incomplete service response-attempt operations")
    if reached:
        check(owned["service_open"][0] < owned["service_send"][0], "unordered service operations")
    response = owned["client_open"][1]
    different_response = not reached or response[11] != owned["service_send"][1][11]
    different_request = reached and owned["service_open"][1][11] != owned["client_send"][1][11]
    other = ((different_response and any(site == "SendR" and fields == response for site, fields, _ in others))
             or (different_request and any(site == "SendI" and fields == owned["service_open"][1]
                                           for site, fields, _ in others)))
    return different_response or different_request, native != game, other


def assess(law):
    totals = dict.fromkeys(("total", "selected", "incorrect", "unresolved", "divergence", "other", "response", "request"), 0)
    for row in law["trials"]:
        w = row["weight"]
        check(integer(w) and type(row["selected"]) is bool and type(row["unresolved"]) is bool, "invalid weight or selection")
        check(isinstance(row["game"], list) and isinstance(row["calls"], list), "invalid event population")
        game = [event(e) for e in row["game"]]
        totals["total"] += w
        for key, receive, send in (("response", "ReceiveI", "SendR"), ("request", "ReceiveR", "SendI")):
            if count_failure(game, receive, send):
                totals[key] += w
        if not row["selected"] or not w:
            continue
        totals["selected"] += w
        calls = [observe(c, game) for c in row["calls"]]
        if row["unresolved"] or any(item[0] for item in calls):
            totals["incorrect"] += w
        if row["unresolved"]:
            totals["unresolved"] += w
        elif any(item[1] for item in calls):
            totals["divergence"] += w
        elif any(item[2] for item in calls):
            totals["other"] += w
    return totals


def evaluate(law, response, request):
    check(type(law) is dict and type(law.get("schema")) is int and law["schema"] == 1 and isinstance(law.get("trials"), list), "expected a finite law")
    totals = assess(law)
    check(totals["total"] > 0, "empty full experiment")
    limits = {}
    for name, doc in (("response", response), ("request", request)):
        domain = doc["domain"]
        check(domain["query"] == QUERY[name], "wrong receive correspondence")
        check(domain["game_sha256"] == law["game_sha256"] and domain["budget"] == law["budget"],
              "different experiment or resource budget")
        result = COST["evaluate"](doc, totals["total"])
        cap = result["failure_tickets_upper"]
        check(totals[name] <= cap, "stated correspondence bound does not cover complete " + name + " population")
        limits[name] = result
    local = totals["unresolved"] + totals["divergence"] + totals["other"]
    bound = min(totals["selected"], local + sum(r["failure_tickets_upper"] for r in limits.values()))
    check(totals["incorrect"] <= bound, "application reduction failed")
    probability = str(Fraction(bound, totals["selected"])) if totals["selected"] else None
    canonical = json.dumps(law, sort_keys=True, separators=(",", ":")).encode()
    return {"law_sha256": hashlib.sha256(canonical).hexdigest(), "masses": totals, "query_bounds": limits,
            "application_failure_tickets_upper": bound, "selected_failure_probability_upper": probability}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("law", "response_assumptions", "request_assumptions"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    try:
        result = evaluate(*(json.loads(p.read_bytes()) for p in (args.law, args.response_assumptions, args.request_assumptions)))
    except (OSError, ValueError, TypeError, KeyError) as error:
        parser.exit(1, str(error) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
