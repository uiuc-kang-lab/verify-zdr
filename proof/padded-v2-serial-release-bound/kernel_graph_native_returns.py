"""Replay selected physical returns on the real arm of a checked graph and history witness."""

FORMAT = "fv-zdr/padded-v2-execution-kernel-native-returns/v1"


PURPOSE = "fv-zdr/padded-v2-execution-kernel-native-edge-endorsement/v1"


def scope(graph_pin, history_pin, entry, reply):
    return {"purpose": PURPOSE, "kernel_graph_sha256": graph_pin, "kernel_graph_histories_sha256": history_pin,
            **{k: v for k, v in entry.items() if k != "scope_endorsement"}, "deployed_reply_sha256": reply}


def check(document, graph, graph_pin, histories, history_pin, pricing, timing, verify_native, verify_scope):
    pricing.fields(document, ("format", "kernel_graph_sha256", "kernel_graph_histories_sha256", "edges"),
                   "native graph return selection")
    if (document["format"] != FORMAT or document["kernel_graph_sha256"] != graph_pin
            or document["kernel_graph_histories_sha256"] != history_pin):
        raise ValueError("native graph returns belong to a different graph or history witness")
    if type(document["edges"]) is not list or not document["edges"]:
        raise ValueError("native graph return evidence requires at least one selected edge")

    fields = ("tape_sha256", "depth", "from_outcome_sha256", "action_sha256", "to_outcome_sha256")
    roles, seen, checked = {}, set(), []
    shared_children = {}
    for entry in document["edges"]:
        pricing.fields(entry, (*fields, "sample", "scope_endorsement"), "original native graph edge")
        tape, depth, parent, action, child = (entry[key] for key in fields)
        for key in ("tape_sha256", "from_outcome_sha256", "action_sha256", "to_outcome_sha256"):
            pricing.hash_pin(entry[key], key)
        pricing.natural(depth, "native graph edge depth")
        identity = (tape, depth, parent, action, child)
        if identity in seen:
            raise ValueError("repeated native graph edge")
        seen.add(identity)
        if tape not in graph["by_tape"]:
            raise ValueError("native graph edge uses a tape outside the selected support")
        levels = graph["by_tape"][tape]["real"]["levels"]
        if depth + 1 >= len(levels) or parent not in levels[depth]:
            raise ValueError("native graph edge starts outside the reached real graph")
        pair = levels[depth][parent]["actions"].get(action)
        origin = (tape, depth, parent, action)
        if origin not in shared_children:
            if pair is None:
                raise ValueError("native graph return must select a positive shared original edge")
            deployed, modeled = (
                {row["joint_outcome_sha256"] for row in pair[side] if row["weight"] > 0}
                for side in ("deployed", "modeled")
            )
            shared_children[origin] = deployed & modeled
        if child not in shared_children[origin]:
            raise ValueError("native graph return must select a positive shared original edge")
        arrival = histories["by_tape"][tape]["real"][depth + 1][child]["arrival"]
        if arrival["kind"] != "returned":
            raise ValueError("native graph return cannot certify a silent stop")
        sample = entry["sample"]
        if type(sample) is not dict or "native_return_sha256" not in sample:
            raise ValueError("a native graph edge needs an original native return descriptor")
        reply = arrival["deployed_reply_sha256"]

        def replay(s, r, evidence):
            verify_native(s, r, action, evidence)

        if not timing["definite"](pricing, sample, reply, roles, replay):
            raise ValueError("native graph edge lacks a definite original timing observation")
        endorsement = entry["scope_endorsement"]
        pricing.fields(endorsement, ("statement_sha256", "signature_sha256", "observer_key_sha256"),
                       "native graph edge scope endorsement")
        for label, pin in endorsement.items():
            pricing.hash_pin(pin, label)
            roles[f"native_graph_edge.{label}.{pin}"] = pin
        verify_scope(endorsement, sample["native_return_sha256"], scope(graph_pin, history_pin, entry, reply))
        checked.append({**dict(zip(fields, identity)), "deployed_reply_sha256": reply,
                        "native_return_sha256": sample["native_return_sha256"]})
    return checked, roles
