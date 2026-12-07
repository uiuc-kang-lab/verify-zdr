"""Replay complete histories, public projections and Stop ballots on a closed kernel graph."""

FORMAT = "fv-zdr/padded-v2-execution-kernel-histories/v1"


def check(document, graph, graph_pin, policy, votes, pricing, branch):
    """The graph has already passed the exact reachable-node and legal-action audit."""
    pricing.fields(document, ("format", "kernel_graph_sha256", "terminal_test_sha256", "by_tape"),
                   "execution kernel graph history witness")
    if (document["format"] != FORMAT or document["kernel_graph_sha256"] != graph_pin
            or document["terminal_test_sha256"] != policy["terminal_test_sha256"]):
        raise ValueError("execution kernel histories refer to a different graph or terminal test")
    witness = document["by_tape"]
    pricing.fields(witness, graph["by_tape"], "original graph history tape support")
    roles = {}

    def keep(pin, role):
        pricing.hash_pin(pin, role)
        roles[f"execution_kernel_graph.{role}.{pin}"] = pin

    for tape, arms in graph["by_tape"].items():
        pricing.fields(witness[tape], arms, "graph history arms")
        test = votes.get(tape, {})
        for arm, inventory in arms.items():
            levels = inventory["levels"]
            histories = witness[tape][arm]
            if type(histories) is not list or len(histories) != len(levels):
                raise ValueError("graph history witness must cover every fuel level")
            for depth, (nodes, records) in enumerate(zip(levels, histories, strict=True)):
                pricing.fields(records, nodes, "reachable graph histories")
                for key, node in nodes.items():
                    record = records[key]
                    pricing.fields(record, ("deployed_history_sha256", "modeled_history_sha256", "arrival"),
                                   "complete graph history")
                    for side in ("deployed", "modeled"):
                        history = record[f"{side}_history_sha256"]
                        keep(history, "full_history")
                        if test.get(history) is not node[f"{side}_stop_vote"]:
                            raise ValueError("graph Stop ballot differs from the selected finite terminal test")
                    arrival = record["arrival"]
                    if depth == 0:
                        pricing.fields(arrival, ("kind",), "initial graph arrival")
                        if arrival["kind"] != "initial" or node["public_history_sha256"] != policy["initial_public_history_sha256"]:
                            raise ValueError("graph root uses a different initial public history")
                    elif type(arrival) is dict and arrival.get("kind") == "returned":
                        pricing.fields(arrival, ("kind", "deployed_reply_sha256", "modeled_reply_sha256"),
                                       "returned graph arrival")
                        for side in ("deployed", "modeled"):
                            keep(arrival[f"{side}_reply_sha256"], "reply")
                    else:
                        pricing.fields(arrival, ("kind",), "silent graph stop")
                        if arrival["kind"] != "silent_stop" or not node["stopped"]:
                            raise ValueError("silent graph arrival must end both executions")

            for depth, nodes in enumerate(levels[:-1]):
                for key, node in nodes.items():
                    parent = histories[depth][key]
                    for action, pair in node["actions"].items():
                        if pair is None:
                            continue
                        # Closure follows just the coupled positive diagonal.
                        # Off-diagonal and one-sided outcomes receive no credit.
                        def positive(side):
                            return {row["joint_outcome_sha256"] for row in pair[side] if row["weight"]}

                        for child in positive("deployed") & positive("modeled"):
                            record = histories[depth + 1][child]
                            view = levels[depth + 1][child]["public_history_sha256"]
                            arrival = record["arrival"]
                            for side in ("deployed", "modeled"):
                                full, public = parent[f"{side}_history_sha256"], node["public_history_sha256"]
                                if arrival["kind"] == "returned":
                                    reply = arrival[f"{side}_reply_sha256"]
                                    visible = policy["public_replies"].get(reply)
                                    if visible is None:
                                        raise ValueError("graph reply lacks its selected public projection")
                                    full = branch["history_after"](pricing, full, action, reply)
                                    public = branch["public_history_after"](pricing, public, action, visible)
                                if full != record[f"{side}_history_sha256"] or public != view:
                                    raise ValueError("graph transition crosses its complete or public history")
    return roles
