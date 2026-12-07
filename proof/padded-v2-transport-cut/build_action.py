"""Prepare a compact branch action before the original release evidence is signed."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BRANCH = runpy.run_path(str(HERE.parent / "padded-v2-serial-release-bound/branch_audit.py"))
PRICING = runpy.run_path(str(HERE.parent / "padded-v2-pricing-evidence/check.py"))["pricing_module"]()
PAIR = runpy.run_path(str(HERE / "pairing.py"))


def prepare(branch, node_index, action, eligible_children, *, optional_ticket=True, public_replies=None):
    nodes = branch["nodes"]
    PRICING.natural(node_index, "original node index")
    if node_index >= len(nodes) or type(optional_ticket) is not bool:
        raise ValueError("invalid original branch node or ticket mode")
    node = nodes[node_index]
    PRICING.hash_pin(action, "original public action")
    original = node["actions"][action]
    height = PRICING.natural(node["depth"], "remaining parent depth", 1)
    width = PRICING.natural(branch["width"], "branch width", 1)
    if ("public_history_sha256" in node) != (public_replies is not None):
        raise ValueError("supply the original public projection for a projected branch")
    if public_replies is not None and not isinstance(public_replies, dict):
        raise ValueError("invalid original public reply projection")

    arms = []
    states = []
    for side in ("left", "right"):
        rows = original[side]
        outcomes, hist = BRANCH["outcomes"](rows, {}, PRICING, optional_ticket)
        arms.append([(reply, successor, row["weight"]) for (successor, reply), row in zip(outcomes, rows, strict=True)])
        by_reply = defaultdict(set)
        for (successor, reply), weight in hist.items():
            if reply is not None and weight:
                by_reply[reply].add(successor)
        states.append(by_reply)
    by_history = {}
    for reply in states[0].keys() & states[1].keys():
        if optional_ticket and any(len(side[reply]) != 1 for side in states):
            continue
        history = BRANCH["history_after"](PRICING, node["history_sha256"], action, reply)
        by_history[history] = reply

    if type(eligible_children) is not list:
        raise ValueError("expected original eligible child indices")
    children = {}
    for index in eligible_children:
        PRICING.natural(index, "eligible child index")
        if index >= len(nodes):
            raise ValueError("eligible child index outside branch")
        child = nodes[index]
        reply = by_history.get(child["history_sha256"])
        if reply is None or child["depth"] != height - 1:
            raise ValueError("eligible child lacks a creditable original complete reply or depth")
        key = (reply, child["left_state_sha256"], child["right_state_sha256"])
        if key[1] not in states[0][reply] or key[2] not in states[1][reply] or key in children:
            raise ValueError("duplicate or ineligible successor pair")
        if public_replies is not None:
            visible = public_replies.get(reply)
            PRICING.hash_pin(visible, "authorized public reply")
            expected = BRANCH["public_history_after"](PRICING, node["public_history_sha256"], action, visible)
            if child["public_history_sha256"] != expected:
                raise ValueError("child crosses the original public projection")
        children[key] = index

    cert = PAIR["solve"](*arms, set(children))
    factor = BRANCH["positive_scale"](cert["width"], width)
    joint = []
    for i, j, weight in cert["pairs"]:
        left_reply, left_state, _ = arms[0][i]
        right_reply, right_state, _ = arms[1][j]
        child = children.get((left_reply, left_state, right_state)) if left_reply == right_reply else None
        joint.append({"left": i, "right": j, "weight": weight, "continuation": child})
    table = {"left": original["left"], "right": original["right"], "joint": joint}
    # A unit reserve measures supported ticket mass at this cut. The actual
    # release replay separately uses each child's verified continuation reserve.
    measured = BRANCH["action_credit"](action, table, node, nodes, {i: 1 for i in children.values()},
                                       width, {}, PRICING, optional_ticket, public_replies)
    if measured != factor * cert["retained"]:
        raise ValueError("prepared action disagrees with release replay on supported ticket mass")
    return {"action_table": table, "certificate": cert, "supported_tickets_at_branch_width": measured}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    args = parser.parse_args()
    try:
        raw = args.request.read_bytes()
        request = json.loads(raw, object_pairs_hook=PRICING.unique)
        PRICING.fields(request, ("branch", "node_index", "action", "eligible_children", "optional_ticket",
                                 "public_replies"), "branch preparation request")
        report = prepare(**request)
        report["request_sha256"] = PRICING.digest(raw)
        print(json.dumps(report, indent=2, sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, str(error) + "\n")
