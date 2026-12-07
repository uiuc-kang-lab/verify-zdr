"""Check compact conditional marginals and conservative branch reserves."""
from collections import Counter, defaultdict

FORMAT = "fv-zdr/padded-v2-compact-branch-audit/v1"
HISTORY = "fv-zdr/padded-v2-compact-branch-history-step/v1"
PUBLIC_HISTORY = "fv-zdr/padded-v2-compact-branch-public-history-step/v1"


def keep(pin, role, roles, pricing):
    pricing.hash_pin(pin, role)
    roles[f"{role}.{pin}"] = pin
    return pin


def history_after(pricing, prior, action, reply):
    return pricing.digest(pricing.canonical([HISTORY, prior, action, reply]))


def public_history_after(pricing, prior, action, reply):
    return pricing.digest(pricing.canonical([PUBLIC_HISTORY, prior, action, reply]))


def outcomes(rows, roles, pricing, optional_ticket):
    if type(rows) is not list:
        raise ValueError("expected an ordered original outcome table")
    originals = []
    histogram = Counter()
    for item in rows:
        pricing.fields(item, ("successor_sha256", "reply_sha256", "weight"), "original conditional outcome")
        successor, reply = item["successor_sha256"], item["reply_sha256"]
        weight = pricing.natural(item["weight"], "original outcome weight")
        if successor is None and (reply is not None or (weight and optional_ticket)):
            raise ValueError("original optional ticket lacks the state used by its returned or absent ballot")
        if successor is not None:
            keep(successor, "state", roles, pricing)
        if reply is not None:
            keep(reply, "complete_reply", roles, pricing)
        outcome = (successor, reply)
        originals.append(outcome)
        histogram[outcome] += weight
    return originals, histogram


def positive_scale(mass, width):
    if mass <= 0 or width % mass:
        raise ValueError("conditional table does not normalize to the exact ticket width")
    return width // mass


def unique_successors(histogram):
    successors = defaultdict(set)
    for (state, reply), weight in histogram.items():
        if weight and reply is not None:
            successors[reply].add(state)
    return {reply for reply, states in successors.items() if len(states) == 1}


def action_credit(action, data, node, nodes, reserves, width, roles, pricing, optional_ticket, public_replies,
                  timing=None):
    pricing.fields(data, ("left", "right", "joint"), "branch action")
    keep(action, "action", roles, pricing)
    left, left_hist = outcomes(data["left"], roles, pricing, optional_ticket)
    right, right_hist = outcomes(data["right"], roles, pricing, optional_ticket)
    blocked = set() if timing is None else timing(data, roles)
    safe_optional = unique_successors(left_hist) & unique_successors(right_hist) if optional_ticket else None
    if type(data["joint"]) is not list:
        raise ValueError("expected the original joint outcome table")
    count, credit = 0, 0
    left_joint, right_joint = Counter(), Counter()
    for row in data["joint"]:
        pricing.fields(row, ("left", "right", "weight", "continuation"), "joint outcome row")
        i = pricing.natural(row["left"], "left original outcome index")
        j = pricing.natural(row["right"], "right original outcome index")
        if i >= len(left) or j >= len(right):
            raise ValueError("joint row indexes a different original table")
        weight = pricing.natural(row["weight"], "original joint weight")
        left_joint[left[i]] += weight
        right_joint[right[j]] += weight
        count += weight
        child = row["continuation"]
        if child is None:
            continue
        child = pricing.natural(child, "continuation index")
        left_state, reply = left[i]
        right_state, right_reply = right[j]
        if child not in reserves or reply is None or reply != right_reply:
            raise ValueError("continuation lacks a matched complete reply or supported child")
        if weight and safe_optional is not None and reply not in safe_optional:
            raise ValueError("optional-ticket credit requires one original successor per arm for the complete reply")
        following = nodes[child]
        if (following["depth"] != node["depth"] - 1 or following["left_state_sha256"] != left_state
                or following["right_state_sha256"] != right_state
                or following["history_sha256"] != history_after(pricing, node["history_sha256"], action, reply)):
            raise ValueError("continuation crosses the original successor or history")
        if public_replies is not None:
            visible = public_replies.get(reply)
            if visible is None or following["public_history_sha256"] != public_history_after(
                    pricing, node["public_history_sha256"], action, visible):
                raise ValueError("continuation crosses the authorized public projection")
        if reply not in blocked:
            credit += weight * reserves[child]
    factor = positive_scale(count, width)
    for original, joint in ((left_hist, left_joint), (right_hist, right_joint)):
        own = positive_scale(original.total(), width)
        if any(own * original[key] != factor * joint[key] for key in original.keys() | joint.keys()):
            raise ValueError("joint table changes an original conditional marginal")
    return factor * credit


def replay(document, *, orientation, tape_pin, arm, attached_roots, pricing, optional_ticket=False,
           host_policy=None, timing=None, all_actions=None, authorize_root=None):
    if all_actions is not None and (not optional_ticket or host_policy is None):
        raise ValueError("complete action audit needs optional tickets and the original public projection")
    pricing.fields(document, ("format", "orientation", "host_tape_sha256", "history_sha256", "width", "depth",
                              "nodes", "roots"), "compact branch audit")
    if (document["format"], document["orientation"], document["host_tape_sha256"]) != (FORMAT, orientation, tape_pin):
        raise ValueError("compact branch belongs to a different orientation or original host tape")
    width = pricing.natural(document["width"], "branch ticket width", 1)
    depth = pricing.natural(document["depth"], "branch depth")
    if width != arm["width"] or depth != arm["depth"]:
        raise ValueError("compact branch uses a different width or depth")
    roles = {}
    initial = keep(document["history_sha256"], "initial_history", roles, pricing)
    nodes = document["nodes"]
    if type(nodes) is not list:
        raise ValueError("expected indexed compact branch nodes")
    distinct = set()
    fields = ("depth", "left_state_sha256", "right_state_sha256", "history_sha256", "actions")
    if host_policy is not None:
        fields += ("public_history_sha256",)
    for node in nodes:
        pricing.fields(node, fields, "compact branch node")
        height = pricing.natural(node["depth"], "remaining branch depth")
        left = keep(node["left_state_sha256"], "state", roles, pricing)
        right = keep(node["right_state_sha256"], "state", roles, pricing)
        history = node["history_sha256"]
        pricing.hash_pin(history, "branch history")
        if host_policy is not None:
            pricing.hash_pin(node["public_history_sha256"], "original public history")
        if height > depth or type(node["actions"]) is not dict or (height == 0 and node["actions"]):
            raise ValueError("invalid reached compact branch node")
        key = (height, left, right, history)
        if key in distinct:
            raise ValueError("repeated state pair and history in the conditional branch")
        distinct.add(key)

    reserves = {}
    missing_policy = 0
    missing_authority = 0
    for index in sorted(range(len(nodes)), key=lambda index: nodes[index]["depth"]):
        node = nodes[index]
        if not node["depth"]:
            reserves[index] = 1
            continue
        if host_policy is None:
            credits = [action_credit(action, data, node, nodes, reserves, width, roles, pricing,
                                     optional_ticket, None) for action, data in node["actions"].items()]
            reserves[index] = min(credits, default=0)
            continue
        view = node["public_history_sha256"]
        choices = host_policy["choices"][tape_pin]
        if all_actions is not None:
            allowed = all_actions.get(view)
            if allowed is None:
                reserves[index] = 0
                missing_authority += 1
                continue
            if node["actions"].keys() != allowed:
                raise ValueError("compact branch does not cover the exact allowed public actions")
            own = choices.get(view)
            if own is not None and own not in allowed:
                raise ValueError("selected host action is outside the allowed public actions")
            credits = []
            for action, data in node["actions"].items():
                audit = None if timing is None else lambda tables, roles: timing(index, action, tables, roles)
                credits.append(action_credit(action, data, node, nodes, reserves, width, roles, pricing,
                                             optional_ticket, host_policy["public_replies"], audit))
            reserves[index] = min(credits, default=0)
            continue
        if view in choices and choices[view] is None:
            reserves[index] = width ** node["depth"]
            continue
        action = choices.get(view)
        if action not in node["actions"]:
            reserves[index] = 0
            missing_policy += 1
            continue
        audit = None if timing is None else lambda data, roles: timing(index, action, data, roles)
        reserves[index] = action_credit(action, node["actions"][action], node, nodes, reserves, width, roles,
                                        pricing, optional_ticket, host_policy["public_replies"], audit)

    roots = document["roots"]
    if type(roots) is not list or len(roots) != len(arm["roots"]):
        raise ValueError("branch roots differ from the original priced roots")
    retained = 0
    authorized_roots = 0
    for index, (root, priced) in enumerate(zip(roots, arm["roots"], strict=True)):
        pricing.fields(root, ("attachment_sha256", "node", "weight"), "compact branch root")
        pin = keep(root["attachment_sha256"], "root_attachment", roles, pricing)
        weight = pricing.natural(root["weight"], "original root weight")
        if weight != priced["weight"] or (attached_roots is not None and pin != attached_roots[index]):
            raise ValueError("branch root differs from the original attachment")
        node = root["node"]
        limit = 0
        if node is not None:
            node = pricing.natural(node, "root node index")
            if node not in reserves or nodes[node]["depth"] != depth or nodes[node]["history_sha256"] != initial:
                raise ValueError("branch root names a different initial cut")
            if (host_policy is not None
                    and nodes[node]["public_history_sha256"] != host_policy["initial_public_history_sha256"]):
                raise ValueError("branch root names a different initial public history")
            limit = reserves[node]
        if authorize_root is not None:
            if authorize_root(index, root, None if node is None else nodes[node], roles):
                authorized_roots += 1
            else:
                limit = 0
        if priced["reserve"] > limit:
            raise ValueError("priced root reserve exceeds audited conditional continuation credit")
        retained += weight * limit
    report = {"computed_retained_weight": retained, "root_count": len(roots), "nodes": len(nodes)}
    if all_actions is not None:
        report["exterior_action_scope"] = "all_allowed_public_actions"
        report["nodes_without_complete_action_scope"] = missing_authority
    elif host_policy is not None:
        report["nodes_without_a_qualified_action"] = missing_policy
    if timing is not None:
        report["source_brackets_audited"] = True
    if authorize_root is not None:
        report["authorized_exterior_roots"] = authorized_roots
    return report, roles
