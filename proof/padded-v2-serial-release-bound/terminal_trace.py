"""Replay a protected terminal path in its selected original modeled transition law."""

FORMAT = "fv-zdr/padded-v2-original-terminal-trace/v1"
LAW = "fv-zdr/padded-v2-original-terminal-transitions/v1"
SYNCHRONIZED = "fv-zdr/padded-v2-synchronized-original-terminal-tables/v1"
POSITION = ("state_sha256", "history_sha256", "public_history_sha256", "remaining_fuel")
TRANSITION = ("from", "action_sha256", "steps", "kind", "successor_sha256", "reply_sha256", "authority_sha256")


def pin_role(pin, name, roles, pricing):
    pricing.hash_pin(pin, name)
    roles[f"same_row_trace.{name}.{pin}"] = pin


def load_law(source, context, policy, roles, pricing, read_document):
    pin_role(source, "transition_law", roles, pricing)
    law = read_document(source)
    pricing.fields(law, ("format", "context", "initial", "transitions"), "original terminal transition law")
    if law["format"] != LAW or pricing.canonical(law["context"]) != pricing.canonical(context):
        raise ValueError("terminal transition law belongs to a different original experiment or row")
    if type(law["transitions"]) is not list:
        raise ValueError("expected an indexed original terminal transition table")

    pos = law["initial"]
    pricing.fields(pos, POSITION, "original terminal start")
    fuel = context["shared"]["fuel"]
    if (type(pos["remaining_fuel"]) is not int or pos["remaining_fuel"] != fuel
            or pos["public_history_sha256"] != policy["initial_public_history_sha256"]):
        raise ValueError("terminal trace starts from a different original fuel or public history")
    pin_role(pos["state_sha256"], "state", roles, pricing)
    pin_role(pos["history_sha256"], "initial_history", roles, pricing)
    return pos, law["transitions"]


def step(row, pos, action, policy, roles, pricing, branch):
    pricing.fields(row, TRANSITION, "original terminal transition")
    if pricing.canonical(row["from"]) != pricing.canonical(pos):
        raise ValueError("terminal trace crosses the original state, history or fuel")
    pin_role(row["action_sha256"], "action", roles, pricing)
    if row["action_sha256"] != action:
        raise ValueError("terminal trace uses a different original public-policy action")
    steps = pricing.natural(row["steps"], "original terminal transition steps", 1)
    if steps > pos["remaining_fuel"]:
        raise ValueError("terminal trace spends more than the original remaining fuel")
    successor = row["successor_sha256"]
    pin_role(successor, "state", roles, pricing)
    pin_role(row["authority_sha256"], "transition_authority", roles, pricing)
    reply = row["reply_sha256"]
    history, visible = pos["history_sha256"], pos["public_history_sha256"]
    if row["kind"] == "returned":
        pin_role(reply, "reply", roles, pricing)
        projected = policy["public_replies"].get(reply)
        if projected is None:
            raise ValueError("terminal return lacks its authorized public projection")
        history = branch["history_after"](pricing, history, action, reply)
        visible = branch["public_history_after"](pricing, visible, action, projected)
    elif row["kind"] != "silent_stop" or reply is not None:
        raise ValueError("terminal trace needs a returned reply or a qualified silent stop")
    return {"state_sha256": successor, "history_sha256": history, "public_history_sha256": visible,
            "remaining_fuel": pos["remaining_fuel"] - steps}, row["kind"] == "silent_stop"


def replay(trace, context, final_history, policy, roles, pricing, read_document, branch):
    pricing.fields(trace, ("format", "context", "transition_law_sha256", "transition_indices"),
                   "original terminal trace")
    if trace["format"] != FORMAT or pricing.canonical(trace["context"]) != pricing.canonical(context):
        raise ValueError("terminal trace belongs to a different original experiment or row")
    pos, rows = load_law(trace["transition_law_sha256"], context, policy, roles, pricing, read_document)
    indices = trace["transition_indices"]
    if type(indices) is not list:
        raise ValueError("expected an indexed original terminal path")
    choices = policy["choices"][context["host_tape_sha256"]]
    silent_stop = False

    for index in indices:
        index = pricing.natural(index, "original terminal transition index")
        if index >= len(rows) or silent_stop or not pos["remaining_fuel"]:
            raise ValueError("terminal trace continues outside an original live transition")
        action = choices.get(pos["public_history_sha256"])
        pos, silent_stop = step(rows[index], pos, action, policy, roles, pricing, branch)

    if pos["history_sha256"] != final_history:
        raise ValueError("terminal trace does not reproduce the selected full journal")
    view = pos["public_history_sha256"]
    return silent_stop or not pos["remaining_fuel"] or (view in choices and choices[view] is None)


def transition_index(rows, pricing):
    indexed = {}
    for row in rows:
        pricing.fields(row, TRANSITION, "original terminal transition")
        pricing.fields(row["from"], POSITION, "original terminal transition start")
        pricing.hash_pin(row["action_sha256"], "original terminal action")
        key = (pricing.canonical(row["from"]), row["action_sha256"])
        if key in indexed:
            raise ValueError("synchronized law has multiple transitions for one original position and action")
        indexed[key] = row
    return indexed


def synchronized(document, context, policy, actions, test_at, roles, pricing, read_document, branch,
                 *, identical_history_rows=None):
    pricing.fields(document, ("format", "context", "real_law_sha256", "ideal_law_sha256"),
                   "synchronized original terminal tables")
    if document["format"] != SYNCHRONIZED or pricing.canonical(document["context"]) != pricing.canonical(context):
        raise ValueError("synchronized terminal tables belong to a different original experiment or row")
    real, real_rows = load_law(document["real_law_sha256"], {**context, "orientation": "real"},
                              policy, roles, pricing, read_document)
    ideal, ideal_rows = load_law(document["ideal_law_sha256"], {**context, "orientation": "ideal"},
                                policy, roles, pricing, read_document)
    left, right = transition_index(real_rows, pricing), transition_index(ideal_rows, pricing)
    choices = policy["choices"][context["host_tape_sha256"]]
    identical = True
    pending = [(real, ideal)]
    visited = set()
    while pending:
        a, b = pending.pop()
        key = pricing.canonical(a), pricing.canonical(b)
        if key in visited:
            continue
        visited.add(key)
        view = a["public_history_sha256"]
        if view != b["public_history_sha256"]:
            return False
        full_a, full_b = a["history_sha256"], b["history_sha256"]
        if full_a != full_b:
            identical = False
            vote_a, vote_b = test_at(full_a), test_at(full_b)
            if vote_a is None or vote_b is None or vote_a != vote_b:
                return False
        if not (a["remaining_fuel"] or b["remaining_fuel"]):
            continue
        if view not in actions:
            return False
        selected = choices.get(view)
        if selected is not None and selected not in actions[view]:
            raise ValueError("selected host action is outside the synchronized legal action set")
        for action in sorted(actions[view]):
            first, second = left.get((key[0], action)), right.get((key[1], action))
            if first is None or second is None:
                return False
            next_a, stop_a = step(first, a, action, policy, roles, pricing, branch)
            next_b, stop_b = step(second, b, action, policy, roles, pricing, branch)
            if stop_a != stop_b:
                return False
            if not stop_a:
                pending.append((next_a, next_b))
    if identical and identical_history_rows is not None:
        identical_history_rows.add(context["packet_row_sha256"])
    return True
