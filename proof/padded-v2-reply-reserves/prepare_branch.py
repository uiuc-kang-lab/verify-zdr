"""Prepare conditional pairings bottom-up for one protected optional-ticket branch."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BUILDER = runpy.run_path(str(HERE.parent / "padded-v2-transport-cut/build_action.py"))
PRICING = BUILDER["PRICING"]
BRANCH = BUILDER["BRANCH"]


def digest_set(values, label):
    if type(values) is not list:
        raise ValueError(f"expected a list for {label}")
    for value in values:
        PRICING.hash_pin(value, label)
    result = set(values)
    if len(result) != len(values):
        raise ValueError(f"duplicate entry in {label}")
    return result


def reply_masses(rows, width):
    masses = Counter()
    for row in rows:
        masses[row["reply_sha256"]] += row["weight"]
    factor = BRANCH["positive_scale"](masses.total(), width)
    return {reply: count * factor for reply, count in masses.items() if reply is not None}


def weighted_ceiling(table, width, history, action, nodes, children, blocked, reserves):
    left, right = (reply_masses(table[arm], width) for arm in ("left", "right"))
    children_by_history = {nodes[i]["history_sha256"]: i for i in children}
    ceiling = 0
    for reply in (left.keys() & right.keys()) - blocked:
        child = children_by_history.get(BRANCH["history_after"](PRICING, history, action, reply))
        if child is not None:
            ceiling += min(left[reply], right[reply]) * reserves[child]
    return ceiling


def prepare(branch, plans, allowed_actions, public_replies):
    branch = deepcopy(branch)
    nodes = branch["nodes"]
    width = PRICING.natural(branch["width"], "original branch width", 1)
    if type(nodes) is not list or type(plans) is not list or len(nodes) != len(plans):
        raise ValueError("need one plan per original branch node")
    if type(allowed_actions) is not dict or type(public_replies) is not dict:
        raise ValueError("expected public action and reply maps")
    allowed = {}
    for view, actions in allowed_actions.items():
        PRICING.hash_pin(view, "original public view")
        allowed[view] = digest_set(actions, "allowed public actions")
    for reply, projection in public_replies.items():
        PRICING.hash_pin(reply, "complete reply")
        PRICING.hash_pin(projection, "projected reply")

    reserves = {}
    bounds = [{} for _ in nodes]
    blocked = {}
    for index in sorted(range(len(nodes)), key=lambda i: PRICING.natural(nodes[i]["depth"], "node depth")):
        node, plan = nodes[index], plans[index]
        if type(plan) is not dict:
            raise ValueError("expected a plan indexed by action")
        choices = allowed.get(node["public_history_sha256"])
        if node["depth"] == 0 or choices is None:
            if plan:
                raise ValueError("terminal or uncovered node cannot claim action credit")
            reserves[index] = int(node["depth"] == 0)
            continue
        if plan.keys() != choices or node["actions"].keys() != choices:
            raise ValueError("branch and plan must cover the exact allowed public actions")
        for action, selection in plan.items():
            PRICING.fields(selection, ("eligible_children", "blocked_replies"), "action plan")
            children = selection["eligible_children"]
            excluded = digest_set(selection["blocked_replies"], "timing exclusions")
            blocked[index, action] = excluded
            table = BUILDER["prepare"](branch, index, action, children, public_replies=public_replies)["action_table"]
            node["actions"][action] = table
            ceiling = weighted_ceiling(table, width, node["history_sha256"], action, nodes, children, excluded, reserves)
            actual = BRANCH["action_credit"](action, table, node, nodes, reserves, width, {}, PRICING, True,
                                             public_replies, lambda *_: excluded)
            if actual != ceiling:
                raise ValueError("prepared coupling does not attain the weighted reply ceiling")
            bounds[index][action] = actual
        reserves[index] = min(bounds[index].values(), default=0)

    # Replay the complete prepared graph against the proposed root reserves.
    # Independent root authorization and timing qualification take place in the signed release.
    root_reserves = []
    initial_view = None
    for root in branch["roots"]:
        index = root["node"]
        if index is None:
            root_reserves.append(0)
        else:
            PRICING.natural(index, "root node index")
            if index not in reserves:
                raise ValueError("root outside the original branch")
            initial_view = nodes[index]["public_history_sha256"]
            root_reserves.append(reserves[index])
    tape = branch["host_tape_sha256"]
    arm = {"depth": branch["depth"], "width": width, "roots": [
        {"weight": root["weight"], "reserve": reserve} for root, reserve in zip(branch["roots"], root_reserves, strict=True)]}
    policy = {"choices": {tape: {}}, "initial_public_history_sha256": initial_view, "public_replies": public_replies}
    checked, _ = BRANCH["replay"](branch, orientation=branch["orientation"], tape_pin=tape, arm=arm,
                                  attached_roots=None, pricing=PRICING, optional_ticket=True, host_policy=policy,
                                  all_actions=allowed, timing=lambda index, action, *_: blocked[index, action])
    return {"branch": branch, "node_reserves": [reserves[i] for i in range(len(nodes))], "action_bounds": bounds,
            "root_reserves": root_reserves, "computed_retained_weight": checked["computed_retained_weight"],
            "qualification": "prepared_for_review_under_supplied_action_timing_and_successor_scope"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    args = parser.parse_args()
    try:
        raw = args.request.read_bytes()
        document = json.loads(raw, object_pairs_hook=PRICING.unique)
        PRICING.fields(document, ("branch", "plans", "allowed_actions", "public_replies"), "branch preparation request")
        report = prepare(**document)
        report["request_sha256"] = PRICING.digest(raw)
        print(json.dumps(report, indent=2, sort_keys=True))
    except (ValueError, KeyError, IndexError, TypeError, OSError) as exc:
        parser.exit(1, str(exc) + "\n")
